import OpenProofs.Lib.PiExponentImported.Bundle02

/-!
Port of the PiExponent library from openai/math, Apache-2.0.
Source commit: 4eaee87548250b2682affda7d05d947c05554bae.
Modified for the pinned Mathlib API, namespace isolation, and source consolidation.
Each original source retains its section; private names are made distinct.
License: docs/licenses/openai-math-Apache-2.0.txt.
-/

set_option autoImplicit false
namespace OpenProofs.Lib.PiExponentImported

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.IdealTensorPowers
section Source032_000


namespace OAI


namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

-- Explicit recursor for the local declaration rules.
noncomputable def idealPowerInclusion (J : LineBundle X) (ι : J.sheaf ⟶ O X) :
    ∀ n : ℕ, (J.pow n).sheaf ⟶ O X :=
  Nat.rec (𝟙 _) (fun n ih => tensorInclusion J (J.pow n) ι ≫ ih)

lemma idealPowerInclusion_mono (J : LineBundle X) (ι : J.sheaf ⟶ O X) [Mono ι]
    (n : ℕ) : Mono (idealPowerInclusion J ι n) := by
  induction n with
  | zero => change Mono (𝟙 (O X)); infer_instance
  | succ n ih =>
    let := ih
    let := tensorInclusion_mono J (J.pow n) ι
    change Mono (tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n)
    infer_instance

-- Explicit recursor for the local declaration rules.
noncomputable def idealPowerFrame (J : LineBundle X) (U : X.Opens)
    (e : J.sheaf.restrict U.ι ≅ O U.toScheme) :
    ∀ n : ℕ, (J.pow n).sheaf.restrict U.ι ≅ O U.toScheme :=
  Nat.rec (Scheme.Modules.restrictUnitIso U.ι) (fun n ih => tensorFrame J (J.pow n) U e ih)

def affineMapCoefficient {M N : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme) (a : M ⟶ N) : Γ(X,U.1) :=
  U.1.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map a ≫ f.hom))

lemma affineMapCoefficient_comp {M N P : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme)
    (f : N.restrict U.1.ι ≅ O U.1.toScheme)
    (g : P.restrict U.1.ι ≅ O U.1.toScheme) (a : M ⟶ N) (b : N ⟶ P) :
    affineMapCoefficient U e g (a ≫ b) =
      affineMapCoefficient U e f a * affineMapCoefficient U f g b := by
  unfold affineMapCoefficient
  rw [← map_mul,← endValue_comp]
  simp -congrConsts only [Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

private lemma opPacked_Source032_000_affineMapCoefficient_id {M : X.Modules} (U : X.affineOpens)
    (e : M.restrict U.1.ι ≅ O U.1.toScheme) :
    affineMapCoefficient U e e (𝟙 M) = 1 := by
  simp -congrConsts only [affineMapCoefficient]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, endValue_id, map_one]

lemma idealPowerInclusion_ideal (J : LineBundle X) (ι : J.sheaf ⟶ O X)
    (U : X.affineOpens) (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) (n : ℕ) :
    Ideal.span {affineMapCoefficient U (idealPowerFrame J U.1 e n)
      (Scheme.Modules.restrictUnitIso U.1.ι) (idealPowerInclusion J ι n)} =
      (Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) ι})^n := by
  induction n with
  | zero =>
    simp -congrConsts only [idealPowerFrame, idealPowerInclusion]
    exact (congrArg (fun r : Γ(X,U.1) => Ideal.span {r})
      (opPacked_Source032_000_affineMapCoefficient_id U (Scheme.Modules.restrictUnitIso U.1.ι))).trans (by simp -congrConsts)
  | succ n ih =>
    change Ideal.span {affineMapCoefficient U (tensorFrame J (J.pow n) U.1 e (idealPowerFrame J U.1 e n))
      (Scheme.Modules.restrictUnitIso U.1.ι) (tensorInclusion J (J.pow n) ι ≫ idealPowerInclusion J ι n)} = _
    erw [affineMapCoefficient_comp U _ (idealPowerFrame J U.1 e n),
      ← Ideal.span_singleton_mul_span_singleton,ih]
    rw [show Ideal.span {affineMapCoefficient U (tensorFrame J (J.pow n) U.1 e (idealPowerFrame J U.1 e n))
      (idealPowerFrame J U.1 e n) (tensorInclusion J (J.pow n) ι)} =
      Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) ι} from
        tensor_inclusion_ideal J (J.pow n) ι U e (idealPowerFrame J U.1 e n)]
    rw [pow_succ']

end
end PiExponentSeshadri.Geometry

end OAI

end Source032_000

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ExceptionalPowerSections
section Source032_001


namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry
namespace PiExponentSeshadri.Geometry
variable {X Y : Scheme}

lemma InvertibleLocal.pullback_frame_equation {I : X.IdealSheafData} {f : Y ⟶ X}
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι)
    (U : Y.affineOpens) (V : X.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    (I.ideal V).map (f.appLE V.1 U.1 hUV).hom =
      Ideal.span {affineMapCoefficient U e (Scheme.Modules.restrictUnitIso U.1.ι) ι} := by
  let g : O U.1.toScheme ⟶ O U.1.toScheme :=
    e.inv ≫ PiExponentSeshadri.InvertibleLocal.restrictedInclusion J ι U.1.ι
  have H : ((I.comap f).comap U.1.ι).ideal ⟨⊤,isAffineOpen_top _⟩ =
      Ideal.span {endValue g} := by
    change _ = Ideal.span {UnitEndomorphism.equation g ⊤}
    rw [← UnitEndomorphism.image_principal g ⊤,
      ← PiExponentSeshadri.InvertibleLocal.restricted_image_on_chart J ι hJ U.1.ι
        ⟨⊤,isAffineOpen_top _⟩ V (by simpa -congrConsts only [Scheme.Opens.ι_image_top] using hUV)]
    ext r
    change (∃ s, (PiExponentSeshadri.InvertibleLocal.restrictedInclusion J ι U.1.ι).val.app (.op ⊤) s = r) ↔
      ∃ s, (PiExponentSeshadri.InvertibleLocal.restrictedInclusion J ι U.1.ι).val.app (.op ⊤)
        (e.inv.val.app (.op ⊤) s) = r
    constructor
    · rintro ⟨s,hs⟩
      refine ⟨e.hom.val.app (.op ⊤) s,?_⟩
      have ht : e.inv.val.app (.op ⊤) (e.hom.val.app (.op ⊤) s) = s :=
        congrArg (fun k : J.sheaf.restrict U.1.ι ⟶ J.sheaf.restrict U.1.ι =>
          k.val.app (.op ⊤) s) e.hom_inv_id
      rw [ht]; exact hs
    · rintro ⟨s,hs⟩; exact ⟨e.inv.val.app (.op ⊤) s,hs⟩
  rw [IdealPullback.comap_ι_top,IdealPullback.comap_ideal I f U V hUV] at H
  have H' := congrArg (Ideal.map U.1.topIso.hom.hom) H
  rw [Ideal.map_map,Ideal.map_span,Set.image_singleton] at H'
  have hi : U.1.topIso.hom.hom.comp U.1.topIso.inv.hom = RingHom.id _ := by
    ext x; exact U.1.topIso.inv_hom_id_apply x
  rw [hi,Ideal.map_id] at H'
  exact H'

theorem framed_section_range {Z : Scheme} {M : Z.Modules}
    (e : M ≅ O Z) (a : M ⟶ O Z) :
    (a.val.app (.op ⊤)).hom.range =
      Ideal.span {endValue (e.inv ≫ a)} := by
  rw [show endValue (e.inv ≫ a) =
    UnitEndomorphism.equation (e.inv ≫ a) ⊤ from rfl,
    ← UnitEndomorphism.image_principal]
  ext r
  change (∃ s, a.val.app (.op ⊤) s = r) ↔
    ∃ s, a.val.app (.op ⊤) (e.inv.val.app (.op ⊤) s) = r
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e.hom.val.app (.op ⊤) s, ?_⟩
    have h : e.inv.val.app (.op ⊤) (e.hom.val.app (.op ⊤) s) = s := by
      exact congrArg (fun k : M ⟶ M => k.val.app (.op ⊤) s) e.hom_inv_id
    rw [h]
    exact hs
  · rintro ⟨s, hs⟩
    exact ⟨e.inv.val.app (.op ⊤) s, hs⟩

theorem idealPower_restricted_range (f : Y ⟶ X) (I : X.IdealSheafData)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι)
    (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    ((PiExponentSeshadri.InvertibleLocal.restrictedInclusion (J.pow n)
      (idealPowerInclusion J ι n) U.1.ι).val.app (.op ⊤)).hom.range =
      (((I.ideal V)^n).map (f.appLE V.1 U.1 hUV).hom).map U.1.topIso.inv.hom := by
  erw [framed_section_range (idealPowerFrame J U.1 e n)]
  have h := idealPowerInclusion_ideal J ι U e n
  rw [← InvertibleLocal.pullback_frame_equation J ι hJ U V hUV, ← Ideal.map_pow] at h
  have h' := congrArg (Ideal.map U.1.topIso.inv.hom) h
  rw [Ideal.map_span, Set.image_singleton] at h'
  simpa -congrConsts only [affineMapCoefficient, U.1.topIso.hom_inv_id_apply,
    PiExponentSeshadri.InvertibleLocal.restrictedInclusion, Category.assoc] using! h'

def powerChartIdeal (f : Y ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (U : Y.affineOpens) (V : X.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1) :
    Ideal Γ(U.1.toScheme, ⊤) :=
  (((I.ideal V)^n).map (f.appLE V.1 U.1 hUV).hom).map U.1.topIso.inv.hom

private abbrev opPacked_Source032_001_powerSections (J : LineBundle Y) (n : ℕ) (U : Y.Opens) :
    ModuleCat Γ(U.toScheme, ⊤) := ((J.pow n).sheaf.restrict U.ι).val.obj (.op ⊤)

def idealPowerSectionsEquiv (f : Y ⟶ X) (I : X.IdealSheafData)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι)
    (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    opPacked_Source032_001_powerSections J n U.1 ≃ₗ[Γ(U.1.toScheme, ⊤)]
      ↥(powerChartIdeal f I n U V hUV) := by
  letI : Mono ι := hJ.1
  letI := idealPowerInclusion_mono J ι n
  let a := PiExponentSeshadri.InvertibleLocal.restrictedInclusion (J.pow n)
    (idealPowerInclusion J ι n) U.1.ι
  have ha : Mono (C := U.1.toScheme.Modules) a :=
    @PiExponentSeshadri.InvertibleLocal.restrictedInclusion_mono Y U.1.toScheme
      (J.pow n) (idealPowerInclusion J ι n) U.1.ι inferInstance
      (@idealPowerInclusion_mono Y J ι hJ.1 n)
  have hinj : Function.Injective (a.val.app (.op ⊤)) := by
    let : Mono a.val :=
      @Functor.map_mono _ _ _ _ (Scheme.Modules.toPresheafOfModules U.1.toScheme)
        inferInstance _ _ a ha
    exact PresheafOfModules.injective_of_mono a.val (.op ⊤)
  let φ : opPacked_Source032_001_powerSections J n U.1 →ₗ[Γ(U.1.toScheme, ⊤)]
      Γ(U.1.toScheme, ⊤) := (a.val.app (.op ⊤)).hom
  have hr : φ.range = (powerChartIdeal f I n U V hUV : Submodule Γ(U.1.toScheme, ⊤) _) :=
    idealPower_restricted_range f I J ι hJ n U V hUV e
  exact (LinearEquiv.ofInjective φ hinj).trans (LinearEquiv.ofEq _ _ hr)

theorem idealPowerSectionsEquiv_apply (f : Y ⟶ X) (I : X.IdealSheafData)
    (J : LineBundle Y) (ι : J.sheaf ⟶ O Y) (hJ : PresentsPullbackIdeal I f J ι)
    (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (e : J.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (s : opPacked_Source032_001_powerSections J n U.1) :
    (idealPowerSectionsEquiv f I J ι hJ n U V hUV e s).val =
      (PiExponentSeshadri.InvertibleLocal.restrictedInclusion (J.pow n)
        (idealPowerInclusion J ι n) U.1.ι).val.app (.op ⊤) s := rfl

end PiExponentSeshadri.Geometry
end

end OAI

end Source032_001

-- Source: OAI.NumberTheory.PiExponent.Geometry.IdealSheafPowers
section Source032_002


namespace OAI

namespace PiExponentSeshadri.IdealPullback
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {X Y : Scheme}

lemma comap_pow (I : X.IdealSheafData) (f : Y ⟶ X) (m : ℕ) :
    (I^m).comap f = (I.comap f)^m := by
  have hc : ∀ y : Y, ∃ (U : Y.affineOpens) (V : X.affineOpens),
      y ∈ U.1 ∧ U.1 ≤ f ⁻¹ᵁ V.1 := by
    intro y
    obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
      (show f y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ f ⁻¹ᵁ V from hyV)
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hyU, hUV⟩
  choose U V hy hUV using hc
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hy y⟩
  · intro y
    rw [comap_ideal (I^m) f (U y) (V y) (hUV y)]
    change (I.ideal (V y)^m).map _ = ((I.comap f).ideal (U y))^m
    rw [Ideal.map_pow, comap_ideal I f (U y) (V y) (hUV y)]

lemma specIdeal_pow {R : Type} [CommRing R] (I : Ideal R) (m : ℕ) :
    specIdeal (I^m) = (specIdeal I)^m := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simpa -congrConsts only [specIdeal_top, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] using
    Ideal.map_pow (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I m

end
end PiExponentSeshadri.IdealPullback

end OAI

end Source032_002

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ExceptionalAffineChart
section Source032_003


namespace OAI

noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.ExceptionalAffineChart
open PiExponentSeshadri.IdealPullback
variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}
variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (φ : R →+* A) (hf : j ≫ f = Spec.map (CommRingCat.ofHom φ))

def chartOpen : Y.affineOpens :=
  ⟨j.opensRange, isAffineOpen_opensRange _⟩

def affineGammaEquiv {Y : Scheme} {A : CommRingCat} (g : Y ≅ Spec A) :
    Γ(Y,⊤) ≃+* A :=
  (Scheme.Γ.mapIso g.symm.op ≪≫ Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv

def chartFunctionsEquiv : Γ((chartOpen j).1.toScheme, ⊤) ≃+* A :=
  affineGammaEquiv (j.isoOpensRange.symm)

def chartPowerIdeal (n : ℕ) : Ideal Γ((chartOpen j).1.toScheme, ⊤) :=
  powerChartIdeal (f) (specIdeal I) n (chartOpen j)
    ⟨⊤, isAffineOpen_top _⟩ (by simp -congrConsts)

theorem chartPowerIdeal_eq (n : ℕ) :
    chartPowerIdeal I f j n =
      ((((specIdeal I).comap f)^n).comap (chartOpen j).1.ι).ideal
        ⟨⊤, isAffineOpen_top _⟩ := by
  change powerChartIdeal f (specIdeal I) n (chartOpen j)
    ⟨⊤, isAffineOpen_top _⟩ _ = _
  simp -congrConsts only [powerChartIdeal]
  have hlocal := PiExponentSeshadri.IdealPullback.comap_ideal ((specIdeal I)^n)
    f (chartOpen j) ⟨⊤, isAffineOpen_top _⟩ (by simp -congrConsts)
  have hpow := congrArg (fun K : Y.IdealSheafData => K.ideal (chartOpen j))
    (PiExponentSeshadri.IdealPullback.comap_pow (specIdeal I) f n)
  exact (congrArg (Ideal.map (chartOpen j).1.topIso.inv.hom)
    (hlocal.symm.trans hpow)).trans
      (PiExponentSeshadri.IdealPullback.comap_ι_top
        (((specIdeal I).comap f)^n) (chartOpen j)).symm

include hf in

theorem map_chartPowerIdeal (n : ℕ) :
    (chartPowerIdeal I f j n).map (chartFunctionsEquiv j).toRingHom =
      (I^n).map (φ) := by
  let : IsAffine j.opensRange.toScheme := isAffineOpen_opensRange j
  have hlocal : ((((specIdeal I).comap f)^n).comap j).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
      ((I^n).map (φ)).map
        (Scheme.ΓSpecIso (CommRingCat.of (A))).inv.hom := by
    rw [← PiExponentSeshadri.IdealPullback.comap_pow,
      ← PiExponentSeshadri.IdealPullback.specIdeal_pow,
      ← Scheme.IdealSheafData.comap_comp, hf,
      specIdeal_comap, specIdeal_top]
  have hmap : (chartPowerIdeal I f j n).map
      (j.isoOpensRange.hom.appTop.hom) =
      ((((specIdeal I).comap f)^n).comap j).ideal
        ⟨⊤, isAffineOpen_top _⟩ := by
    erw [chartPowerIdeal_eq, ← PiExponentSeshadri.IdealPullback.comap_top,
      ← Scheme.IdealSheafData.comap_comp]
    change (((specIdeal I).comap f ^ n).comap (j.isoOpensRange.hom ≫ j.opensRange.ι)).ideal _ = _
    rw [j.isoOpensRange_hom_ι]
  change (chartPowerIdeal I f j n).map
    ((Scheme.ΓSpecIso (CommRingCat.of (A))).hom.hom.comp
      (j.isoOpensRange.hom.appTop.hom)) = _
  erw [← Ideal.map_map, hmap, hlocal, Ideal.map_map]
  have hi : (Scheme.ΓSpecIso (CommRingCat.of (A))).hom.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (A))).inv.hom = RingHom.id _ := by
    apply RingHom.ext
    intro r
    exact (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id_apply r
  rw [hi, Ideal.map_id]

def idealMapAddEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (J : Ideal A) : J ≃+ J.map e.toRingHom :=
  AddEquiv.ofBijective
    (show J →+ J.map e.toRingHom from
      { toFun := fun x => ⟨e x, Ideal.mem_map_of_mem _ x.property⟩
        map_zero' := by ext; exact e.map_zero
        map_add' := by intro x y; ext; exact e.map_add x y })
    ⟨by intro x y h; exact Subtype.ext (e.injective (congrArg Subtype.val h)), by
      intro y
      obtain ⟨x, hx, he⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

def sectionsEquiv (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
    (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
    (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme) (n : ℕ) :
    ((L.pow n).sheaf.restrict (chartOpen j).1.ι).val.obj (.op ⊤) ≃+ ↥((I^n).map φ) :=
  (idealPowerSectionsEquiv f (specIdeal I) L ι hL n (chartOpen j)
    ⟨⊤, isAffineOpen_top _⟩ (by simp -congrConsts) e).toAddEquiv |>.trans
      ((idealMapAddEquiv (chartFunctionsEquiv j) (chartPowerIdeal I f j n)).trans
        ((LinearEquiv.ofEq _ _ (map_chartPowerIdeal I f j φ hf n)).toAddEquiv))

theorem sectionsEquiv_apply (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
    (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
    (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme) (n : ℕ)
    (s : ((L.pow n).sheaf.restrict (chartOpen j).1.ι).val.obj (.op ⊤)) :
    (sectionsEquiv I f j φ hf L ι hL e n s).val =
      chartFunctionsEquiv j
        ((PiExponentSeshadri.InvertibleLocal.restrictedInclusion (L.pow n)
          (idealPowerInclusion L ι n) (chartOpen j).1.ι).val.app (.op ⊤) s) := rfl

def idealChartFrame (L : Y.IdealSheafData)
    (r : Γ(Spec (CommRingCat.of A), ⊤))
    (hprincipal : (L.comap j).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r})
    (hregular : IsLeftRegular r) :
    (PiExponentSeshadri.IdealModule.closedModule L).restrict (chartOpen j).1.ι ≅
      O (chartOpen j).1.toScheme :=
  PiExponentSeshadri.IdealModule.frameOnRange _ j
    (PiExponentSeshadri.IdealModule.frame_restriction L j r hprincipal hregular).some

end PiExponent.ExceptionalAffineChart
end

end OAI

end Source032_003

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ExceptionalAffineChartRestriction
section Source032_004


namespace OAI

namespace PiExponent.ExceptionalAffineChart
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.RestrictionCohomology
open PiExponentSeshadri.IdealPullback


private abbrev opPacked_Source032_004_schemeFreeOpen (Y : Scheme) (U : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf U

section Functions
variable {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
variable (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
  (θ : A →+* B) (h : Spec.map (CommRingCat.ofHom θ) ≫ j = j')

include h in
lemma opensRange_le : j'.opensRange ≤ j.opensRange := by
  change Set.range j' ⊆ Set.range j
  rintro y ⟨b,rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom θ) b, ?_⟩
  exact congr($(h) b)

lemma chart_square :
    j'.isoOpensRange.hom ≫ Y.homOfLE (opensRange_le j j' θ h) =
      Spec.map (CommRingCat.ofHom θ) ≫ j.isoOpensRange.hom := by
  apply (cancel_mono j.opensRange.ι).mp
  simp -congrConsts only [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.isoOpensRange_hom_ι, h]

def functionsOnOpenEquiv : Γ(Y,j.opensRange) ≃+* A :=
  j.opensRange.topIso.symm.commRingCatIsoToRingEquiv.trans (chartFunctionsEquiv j)

lemma chartFunctions_naturality (s : Γ(j.opensRange.toScheme,⊤)) :
    chartFunctionsEquiv j' ((Y.homOfLE (opensRange_le j j' θ h)).appTop s) =
      θ (chartFunctionsEquiv j s) := by
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom
      (j'.isoOpensRange.hom.appTop ((Y.homOfLE (opensRange_le j j' θ h)).appTop s)) =
    θ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom (j.isoOpensRange.hom.appTop s))
  have hc := congrArg (fun g => g.appTop) (chart_square j j' θ h)
  simp -congrConsts only [Scheme.Hom.comp_appTop] at hc
  have he : (Y.homOfLE (opensRange_le j j' θ h)).appTop ≫
        j'.isoOpensRange.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom =
      j.isoOpensRange.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        CommRingCat.ofHom θ := by
    rw [← Category.assoc, hc, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact CategoryTheory.congr_fun he s

lemma topIso_restriction {U V : Y.Opens} (hUV : U ≤ V) (s : Γ(Y,V)) :
    U.topIso.inv (Y.presheaf.map (homOfLE hUV).op s) =
      (Y.homOfLE hUV).appTop (V.topIso.inv s) := by
  change (Y.presheaf.map (homOfLE hUV).op ≫ U.topIso.inv) s =
    (V.topIso.inv ≫ (Y.homOfLE hUV).appTop) s
  congr 1
  simp -congrConsts only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  congr 1
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((congrArg (fun g => Y.presheaf.map g) (Subsingleton.elim _ _)).trans
      (Y.presheaf.map_comp _ _))

lemma functionsOnOpenEquiv_naturality (s : Γ(Y,j.opensRange)) :
    functionsOnOpenEquiv j' (Y.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s) =
      θ (functionsOnOpenEquiv j s) := by
  change chartFunctionsEquiv j' (j'.opensRange.topIso.inv
    (Y.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s)) =
      θ (chartFunctionsEquiv j (j.opensRange.topIso.inv s))
  rw [topIso_restriction]
  exact chartFunctions_naturality j j' θ h _

end Functions

variable {R A : Type} [CommRing R] [CommRing A] {Y : Scheme}

theorem restrictedInclusion_value (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
    (U : Y.Opens) (s : Γ(L.sheaf, U)) :
    (PiExponentSeshadri.InvertibleLocal.restrictedInclusion L ι U.ι).app ⊤
      ((restrictionSectionsIso U L.sheaf).inv s) = U.topIso.inv (ι.app U s) := by
  change (U.ι.appIso ⊤).hom
    (ι.app (U.ι ''ᵁ ⊤) (L.sheaf.presheaf.map (eqToHom U.ι_image_top).op s)) = _
  rw [Scheme.Opens.ι_appIso]
  change ι.app (U.ι ''ᵁ ⊤) (L.sheaf.presheaf.map (eqToHom U.ι_image_top).op s) =
    Y.presheaf.map (eqToHom U.ι_image_top).op (ι.app U s)
  exact CategoryTheory.congr_fun (ι.mapPresheaf.naturality (eqToHom U.ι_image_top).op) s

variable (I : Ideal R) (f : Y ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
  (φ : R →+* A) (hf : j ≫ f = Spec.map (CommRingCat.ofHom φ))
  (L : LineBundle Y) (ι : L.sheaf ⟶ O Y)
  (hL : PresentsPullbackIdeal (specIdeal I) f L ι)
  (e : L.sheaf.restrict (chartOpen j).1.ι ≅ O (chartOpen j).1.toScheme)

def sectionsOnOpenEquiv (n : ℕ) :
    Γ((L.pow n).sheaf, j.opensRange) ≃+ ↥((I^n).map φ) :=
  (restrictionSectionsIso (chartOpen j).1 (L.pow n).sheaf).addCommGroupIsoToAddEquiv.symm.trans
    (sectionsEquiv I f j φ hf L ι hL e n)

theorem sectionsOnOpenEquiv_apply (n : ℕ) (s : Γ((L.pow n).sheaf, j.opensRange)) :
    (sectionsOnOpenEquiv I f j φ hf L ι hL e n s).val =
      chartFunctionsEquiv j ((chartOpen j).1.topIso.inv
        ((idealPowerInclusion L ι n).app j.opensRange s)) := by
  change (sectionsEquiv I f j φ hf L ι hL e n
    ((restrictionSectionsIso (chartOpen j).1 (L.pow n).sheaf).inv s)).val = _
  erw [sectionsEquiv_apply]
  exact congrArg (chartFunctionsEquiv j)
    (restrictedInclusion_value (L.pow n) (idealPowerInclusion L ι n) (chartOpen j).1 s)

def representedSectionsEquiv (n : ℕ) :
    (opPacked_Source032_004_schemeFreeOpen Y j.opensRange ⟶ (L.pow n).sheaf) ≃+ ↥((I^n).map φ) :=
  ({ freeOpenEquiv Y.ringCatSheaf (L.pow n).sheaf j.opensRange with
      map_add' := fun _ _ => rfl } :
      (opPacked_Source032_004_schemeFreeOpen Y j.opensRange ⟶ (L.pow n).sheaf) ≃+
        Γ((L.pow n).sheaf, j.opensRange)).trans
    (sectionsOnOpenEquiv I f j φ hf L ι hL e n)

variable {B : Type} [CommRing B]
  (j' : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j']
  (θ : A →+* B) (h : Spec.map (CommRingCat.ofHom θ) ≫ j = j')
  (φ' : R →+* B) (hf' : j' ≫ f = Spec.map (CommRingCat.ofHom φ'))
  (e' : L.sheaf.restrict (chartOpen j').1.ι ≅ O (chartOpen j').1.toScheme)

theorem sectionsOnOpenEquiv_restrict (n : ℕ) (s : Γ((L.pow n).sheaf, j.opensRange)) :
    (sectionsOnOpenEquiv I f j' φ' hf' L ι hL e' n
      ((L.pow n).sheaf.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s)).val =
      θ (sectionsOnOpenEquiv I f j φ hf L ι hL e n s).val := by
  rw [sectionsOnOpenEquiv_apply, sectionsOnOpenEquiv_apply]
  have hn := CategoryTheory.congr_fun
    ((idealPowerInclusion L ι n).mapPresheaf.naturality
      (homOfLE (opensRange_le j j' θ h)).op) s
  change (idealPowerInclusion L ι n).app j'.opensRange
      ((L.pow n).sheaf.presheaf.map (homOfLE (opensRange_le j j' θ h)).op s) =
    Y.presheaf.map (homOfLE (opensRange_le j j' θ h)).op
      ((idealPowerInclusion L ι n).app j.opensRange s) at hn
  rw [hn]
  exact functionsOnOpenEquiv_naturality j j' θ h _

theorem representedSectionsEquiv_restrict (n : ℕ)
    (s : opPacked_Source032_004_schemeFreeOpen Y j.opensRange ⟶ (L.pow n).sheaf) :
    (representedSectionsEquiv I f j' φ' hf' L ι hL e' n
      (freeOpenMap Y.ringCatSheaf (homOfLE (opensRange_le j j' θ h)) ≫ s)).val =
      θ (representedSectionsEquiv I f j φ hf L ι hL e n s).val := by
  change (sectionsOnOpenEquiv I f j' φ' hf' L ι hL e' n
    (freeOpenEquiv Y.ringCatSheaf (L.pow n).sheaf j'.opensRange
      (freeOpenMap Y.ringCatSheaf (homOfLE (opensRange_le j j' θ h)) ≫ s))).val = _
  erw [freeOpenEquiv_naturality]
  exact sectionsOnOpenEquiv_restrict I f j φ hf L ι hL e j' θ h φ' hf' e' n _

end
end PiExponent.ExceptionalAffineChart

end OAI

end Source032_004

-- Source: OAI.NumberTheory.PiExponent.Approximation.TwistSectionScalars
section Source032_005


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PiExponentSeshadri.TensorPure PiExponentSeshadri.Frames
variable {X : Scheme}

lemma moduleSectionMultiplyRight_pure (M : X.Modules) {L : X.Modules}
    (s : structureSheaf X ⟶ L) (U : X.Opens) (m : Γ(M,U)) :
    (moduleSectionMultiplyRight M s).app U m =
      pure M L U m (s.app U (1 : Γ(X,U))) := by
  have h : (moduleTensorRightUnit M).hom.app U
      (pure M (structureSheaf X) U m (1 : Γ(X,U))) = m := by
    erw [right_unit_pure, one_smul]
  have hi : (moduleTensorRightUnit M).inv.app U m =
      pure M (structureSheaf X) U m (1 : Γ(X,U)) := by
    calc
      _ = (moduleTensorRightUnit M).inv.app U
          ((moduleTensorRightUnit M).hom.app U
            (pure M (structureSheaf X) U m (1 : Γ(X,U)))) := congrArg _ h.symm
      _ = _ := congrArg (fun q => q.app U
        (pure M (structureSheaf X) U m (1 : Γ(X,U)))) (moduleTensorRightUnit M).hom_inv_id
  change (moduleTensorMap (𝟙 M) s).app U ((moduleTensorRightUnit M).inv.app U m) = _
  erw [hi, TensorPure.map_pure]
  rfl

lemma moduleTensorFrame_pure (M : X.Modules) {L : X.Modules}
    (e : L ≅ structureSheaf X) (U : X.Opens) (m : Γ(M,U)) (l : Γ(L,U)) :
    (moduleTensorFrame M e).hom.app U (pure M L U m l) =
      (show Γ(X,U) from e.hom.app U l) • m := by
  change (moduleTensorRightUnit M).hom.app U
    ((moduleTensorMap (𝟙 M) e.hom).app U (pure M L U m l)) = _
  have h := TensorPure.map_pure (𝟙 M) e.hom U m l
  exact (congrArg (fun t => (moduleTensorRightUnit M).hom.app U t) h).trans
    (right_unit_pure M U m (e.hom.app U l))

lemma moduleSectionMultiplyRight_frame (M : X.Modules) {L : X.Modules}
    (s : structureSheaf X ⟶ L) (e : L ≅ structureSheaf X)
    (U : X.Opens) (m : Γ(M,U)) :
    (moduleTensorFrame M e).hom.app U ((moduleSectionMultiplyRight M s).app U m) =
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (coefficient e s) • m := by
  rw [moduleSectionMultiplyRight_pure, moduleTensorFrame_pure]
  exact congrArg (fun a : Γ(X,U) => a • m) (end_naturality (s ≫ e.hom) U)

lemma moduleSectionMultiplyRight_restrict_frame (M : X.Modules) {L : X.Modules}
    (s : structureSheaf X ⟶ L) (U : X.Opens)
    (e : L.restrict U.ι ≅ structureSheaf U.toScheme) (V : U.toScheme.Opens)
    (m : Γ(M,U.ι ''ᵁ V)) :
    ((moduleTensorRestrictFrame U L e).app M).hom.app V
      ((moduleSectionMultiplyRight M s).app (U.ι ''ᵁ V) m) =
      U.toScheme.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (coefficient e (restrictSection U.ι s)) •
        (show Γ(M.restrict U.ι,V) from m) := by
  change (moduleTensorFrame (M.restrict U.ι) e).hom.app V
    ((moduleTensorRestrict U M L).hom.app V
      ((moduleSectionMultiplyRight M s).app (U.ι ''ᵁ V) m)) = _
  have h₁ := moduleSectionMultiplyRight_pure M s (U.ι ''ᵁ V) m
  have h₂ := restrict_pure U M L V m (s.app (U.ι ''ᵁ V) (1 : Γ(X, U.ι ''ᵁ V)))
  have h₃ := moduleTensorFrame_pure (M.restrict U.ι) e V m
    (s.app (U.ι ''ᵁ V) (1 : Γ(X, U.ι ''ᵁ V)))
  refine ((congrArg (fun t => (moduleTensorFrame (M.restrict U.ι) e).hom.app V
      ((moduleTensorRestrict U M L).hom.app V t)) h₁).trans
    ((congrArg (fun t => (moduleTensorFrame (M.restrict U.ι) e).hom.app V t) h₂).trans h₃)).trans ?_
  have h := end_naturality (restrictSection U.ι s ≫ e.hom) V
  apply congrArg (fun a : Γ(U.toScheme,V) => a • (show Γ(M.restrict U.ι,V) from m))
  calc
    _ = (show Γ(U.toScheme,V) from e.hom.app V ((restrictSection U.ι s).app V
        (1 : Γ(U.toScheme,V)))) := by
      change e.hom.app V (s.app (U.ι ''ᵁ V) (1 : Γ(X,U.ι ''ᵁ V))) =
        e.hom.app V (s.app (U.ι ''ᵁ V) ((U.ι.appIso V).inv (1 : Γ(U.toScheme,V))))
      rw [show (U.ι.appIso V).inv (1 : Γ(U.toScheme,V)) =
        (1 : Γ(X,U.ι ''ᵁ V)) from (U.ι.appIso V).inv.hom.map_one]
    _ = _ := h

lemma moduleTwistForward_frame (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (M : X.Modules) (V : U.toScheme.Opens) (n k : ℕ)
    (m : Γ((moduleTwistFunctor L n).obj M,U.ι ''ᵁ V)) :
    ((moduleTwistRestrictFrame L U e (n+k)).app M).hom.app V
      (((moduleTwistForward L s n k).app M).app (U.ι ''ᵁ V) m) =
      (U.toScheme.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
        (coefficient e (restrictSection U.ι s))) ^ k •
          ((moduleTwistRestrictFrame L U e n).app M).hom.app V m := by
  induction k with
  | zero => simp -congrConsts only [moduleTwistForward, NatTrans.id_app, pow_zero, one_smul]; rfl
  | succ k ih =>
    change ((moduleTwistRestrictFrame L U e (n+k)).app M).hom.app V
      (((moduleTensorRestrictFrame U L.sheaf e).app ((moduleTwistFunctor L (n+k)).obj M)).hom.app V
        ((moduleSectionMultiplyRight ((moduleTwistFunctor L (n+k)).obj M) s).app
          (U.ι ''ᵁ V) (((moduleTwistForward L s n k).app M).app (U.ι ''ᵁ V) m))) = _
    rw [moduleSectionMultiplyRight_restrict_frame, Scheme.Modules.Hom.app_smul,
      ih, smul_smul, pow_succ']

lemma moduleTwistSection_frame (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (M : X.Modules) (V : U.toScheme.Opens) (n : ℕ) (m : Γ(M,U.ι ''ᵁ V)) :
    ((moduleTwistRestrictFrame L U e n).app M).hom.app V
      (((moduleTwistSection L s n).app M).app (U.ι ''ᵁ V) m) =
      (U.toScheme.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
        (coefficient e (restrictSection U.ι s))) ^ n •
          (show Γ(M.restrict U.ι,V) from m) := by
  induction n with
  | zero =>
      simp -congrConsts only [moduleTwistSection, moduleTwistRestrictFrame, NatTrans.id_app, pow_zero]
      exact (one_smul Γ(U.toScheme, V) (show Γ(M.restrict U.ι, V) from m)).symm
  | succ n ih =>
    change ((moduleTwistRestrictFrame L U e n).app M).hom.app V
      (((moduleTensorRestrictFrame U L.sheaf e).app ((moduleTwistFunctor L n).obj M)).hom.app V
        ((moduleSectionMultiplyRight ((moduleTwistFunctor L n).obj M) s).app
          (U.ι ''ᵁ V) (((moduleTwistSection L s n).app M).app (U.ι ''ᵁ V) m))) = _
    rw [moduleSectionMultiplyRight_restrict_frame, Scheme.Modules.Hom.app_smul,
      ih, smul_smul, pow_succ']

end
end PiExponentSeshadri.Geometry

end OAI

end Source032_005

-- Source: OAI.NumberTheory.PiExponent.Approximation.TwistSectionClearing
section Source032_006


namespace OAI

namespace PiExponent.TwistSectionClearing
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.GlobalSectionClearing
variable {X : Scheme}

lemma iso_section_restrict_zero {P Q : X.Modules} (e : P ≅ Q) (V : X.Opens)
    (x : Γ(P,⊤)) (hx : P.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op x = 0) :
    Q.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (e.hom.app ⊤ x) = 0 := by
  have h := CategoryTheory.congr_fun (e.hom.mapPresheaf.naturality
    (homOfLE (show V ≤ ⊤ from le_top)).op) x
  change e.hom.app V (P.presheaf.map (homOfLE le_top).op x) =
    Q.presheaf.map (homOfLE le_top).op (e.hom.app ⊤ x) at h
  rw [hx, map_zero] at h
  exact h.symm

lemma frame_local_input_zero (L : LineBundle X) (s : structureSheaf X ⟶ L.sheaf)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (P : X.Modules) (x : Γ(P,⊤))
    (hx : P.presheaf.map (homOfLE (show PiExponentSeshadri.SectionOpens.isoOpen s ≤ ⊤ from le_top)).op x = 0) :
    (P.restrict U.ι).presheaf.map
      (homOfLE (U.toScheme.basicOpen_le (coefficient e (restrictSection U.ι s)))).op
      (P.presheaf.map (homOfLE (show U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op x) = 0 := by
  have hD : U.ι ''ᵁ U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)) ≤
      PiExponentSeshadri.SectionOpens.isoOpen s := by
    rw [← preimage_isoOpen s U.ι e]
    exact U.ι.image_preimage_le _
  change openRestriction P (U.ι.image_mono
    (U.toScheme.basicOpen_le (coefficient e (restrictSection U.ι s))))
    (openRestriction P (show U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top) x) = 0
  erw [openRestriction_comp_apply]
  erw [← openRestriction_comp_apply P hD le_top x]
  change openRestriction P hD (P.presheaf.map (homOfLE le_top).op x) = 0
  rw [hx]
  exact map_zero (openRestriction P hD)

lemma section_zero_of_imageTop (P : X.Modules) (U : X.Opens) (x : Γ(P,⊤))
    (hx : P.presheaf.map (homOfLE (show U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op x = 0) :
    P.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op x = 0 :=
  openRestriction_zero_congr P U.ι_image_top _ _ _ hx

lemma iso_section_restrict_zero_on {P Q : X.Modules} (e : P ≅ Q)
    {V W : X.Opens} (hVW : V ≤ W) (x : Γ(P,W))
    (hx : P.presheaf.map (homOfLE hVW).op x = 0) :
    Q.presheaf.map (homOfLE hVW).op (e.hom.app W x) = 0 := by
  have h := CategoryTheory.congr_fun (e.hom.mapPresheaf.naturality (homOfLE hVW).op) x
  change e.hom.app V (P.presheaf.map (homOfLE hVW).op x) =
    Q.presheaf.map (homOfLE hVW).op (e.hom.app W x) at h
  rw [hx, map_zero] at h
  exact h.symm

lemma frame_local_input_zero_on (L : LineBundle X) (s : structureSheaf X ⟶ L.sheaf)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (P : X.Modules) (W : X.Opens) (V : U.toScheme.Opens) (hVW : U.ι ''ᵁ V ≤ W)
    (x : Γ(P,W))
    (hx : P.presheaf.map (homOfLE
      (show W ⊓ PiExponentSeshadri.SectionOpens.isoOpen s ≤ W from inf_le_left)).op x = 0) :
    (P.restrict U.ι).presheaf.map (homOfLE
      (show V ⊓ U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)) ≤ V from inf_le_left)).op
      (P.presheaf.map (homOfLE hVW).op x) = 0 := by
  have hD : U.ι ''ᵁ (V ⊓ U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))) ≤
      W ⊓ PiExponentSeshadri.SectionOpens.isoOpen s := by
    apply le_inf
    · exact (U.ι.image_mono inf_le_left).trans hVW
    · apply (U.ι.image_mono inf_le_right).trans
      rw [← preimage_isoOpen s U.ι e]
      exact U.ι.image_preimage_le _
  change openRestriction P (U.ι.image_mono
    (show V ⊓ U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)) ≤ V from inf_le_left))
    (openRestriction P hVW x) = 0
  erw [openRestriction_comp_apply]
  erw [← openRestriction_comp_apply P hD inf_le_left x]
  change openRestriction P hD (P.presheaf.map (homOfLE inf_le_left).op x) = 0
  rw [hx]
  exact map_zero (openRestriction P hD)

theorem frame_twistForward_zero_on (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (V : U.toScheme.Opens) (hV : IsCompact (V : Set U.toScheme))
    (x : Γ(((moduleTwistFunctor L n).obj M).restrict U.ι, V))
    (hx : (((moduleTwistFunctor L n).obj M).restrict U.ι).presheaf.map (homOfLE
      (show V ⊓ U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)) ≤ V from inf_le_left)).op x = 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      (((moduleTwistForward L s n k).app M).app (U.ι ''ᵁ V)) x = 0 := by
  let c := coefficient e (restrictSection U.ι s)
  let E := (moduleTwistRestrictFrame L U e n).app M
  have hz := iso_section_restrict_zero_on E
    (show V ⊓ U.toScheme.basicOpen c ≤ V from inf_le_left) x hx
  obtain ⟨K, hK⟩ := compact_open_section_zero (M.restrict U.ι) c V hV (E.hom.app V x) hz
  refine ⟨K, fun k hk => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso
    (((moduleTwistRestrictFrame L U e (n+k)).app M).hom.app V)).injective
  refine (moduleTwistForward_frame L s U e M V n k x).trans ?_
  have hh := hK k hk
  change (restrictScalar U.toScheme V (c ^ k)) • E.hom.app V x = 0 at hh
  rw [map_pow] at hh
  exact hh.trans (map_zero (((moduleTwistRestrictFrame L U e (n+k)).app M).hom.app V).hom).symm

lemma hom_section_restriction {P Q : X.Modules} (f : P ⟶ Q)
    {V W : X.Opens} (hVW : V ≤ W) (x : Γ(P,W)) :
    Q.presheaf.map (homOfLE hVW).op (f.app W x) =
      f.app V (P.presheaf.map (homOfLE hVW).op x) := by
  have h := CategoryTheory.congr_fun (f.mapPresheaf.naturality (homOfLE hVW).op) x
  exact h.symm

theorem frame_twistForward_ambient_zero [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (W : X.Opens)
    (x : Γ((moduleTwistFunctor L n).obj M, W))
    (hx : ((moduleTwistFunctor L n).obj M).presheaf.map (homOfLE
      (show W ⊓ PiExponentSeshadri.SectionOpens.isoOpen s ≤ W from inf_le_left)).op x = 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      ((moduleTwistFunctor L (n+k)).obj M).presheaf.map
        (homOfLE (show U ⊓ W ≤ W from inf_le_right)).op
        (((moduleTwistForward L s n k).app M).app W x) = 0 := by
  let : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set X)
  let V := U.ι ⁻¹ᵁ W
  have hVW : U.ι ''ᵁ V ≤ W := U.ι.image_preimage_le W
  have hlocal := frame_local_input_zero_on L s U e ((moduleTwistFunctor L n).obj M) W V hVW x hx
  obtain ⟨K, hK⟩ := frame_twistForward_zero_on L s U e M n V
    (NoetherianSpace.isCompact _) _ hlocal
  refine ⟨K, fun k hk => ?_⟩
  have hh : ((moduleTwistFunctor L (n+k)).obj M).presheaf.map (homOfLE hVW).op
      (((moduleTwistForward L s n k).app M).app W x) = 0 := by
    rw [hom_section_restriction]
    exact hK k hk
  have he : U.ι ''ᵁ V = U ⊓ W := by
    dsimp only [V]
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact openRestriction_zero_congr ((moduleTwistFunctor L (n+k)).obj M) he _ _ _ hh

theorem twistForward_section_zero [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) (W : X.Opens) (x : Γ((moduleTwistFunctor L n).obj M, W))
    (hx : ((moduleTwistFunctor L n).obj M).presheaf.map (homOfLE
      (show W ⊓ PiExponentSeshadri.SectionOpens.isoOpen s ≤ W from inf_le_left)).op x = 0) :
    ∃ K : ℕ, ∀ k ≥ K, ((moduleTwistForward L s n k).app M).app W x = 0 := by
  classical
  choose U hxU he using L.locallyRankOne
  let e (a : X) := Classical.choice (he a)
  have hcover : IsOpenCover U := by
    rw [IsOpenCover]
    apply top_unique
    intro a ha
    exact Opens.mem_iSup.mpr ⟨a, hxU a⟩
  obtain ⟨I, hI⟩ := hcover.exists_finite_of_compactSpace
  have hI' : (⨆ i : I, U i.val) = ⊤ := hI
  choose K hK using fun i : I => frame_twistForward_ambient_zero L s (U i.val)
    (e i.val) M n W x hx
  refine ⟨Finset.univ.sup K, fun k hk => ?_⟩
  let P := (moduleTwistFunctor L (n+k)).obj M
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨P.presheaf, P.isSheaf⟩
    (fun i : I => U i.val ⊓ W) W (fun i => homOfLE inf_le_right)
    (by rw [← iSup_inf_eq, hI', top_inf_eq])
  intro i
  have hi := hK i k ((Finset.le_sup (f := K) (Finset.mem_univ i)).trans hk)
  change P.presheaf.map _ (((moduleTwistForward L s n k).app M).app W x) = P.presheaf.map _ 0
  rw [map_zero]
  exact hi

theorem twistSection_zero [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) [M.IsQuasicoherent]
    (W : X.Opens) (x : Γ(M,W))
    (hx : M.presheaf.map (homOfLE
      (show W ⊓ PiExponentSeshadri.SectionOpens.isoOpen s ≤ W from inf_le_left)).op x = 0) :
    ∃ K : ℕ, ∀ k ≥ K, ((moduleTwistSection L s k).app M).app W x = 0 := by
  obtain ⟨K, hK⟩ := twistForward_section_zero L s M 0 W x hx
  refine ⟨K, fun k hk => ?_⟩
  have he := moduleTwistSection_add L s 0 k
  simp -congrConsts only [moduleTwistSection] at he
  have he' : moduleTwistSection L s (0+k) = moduleTwistForward L s 0 k :=
    he.trans (Category.id_comp _)
  have hh := (congrArg (fun t => (t.app M).app W x) he').trans (hK k hk)
  let P (j : ℕ) : Prop := ((moduleTwistSection L s j).app M).app W x = 0
  exact Eq.mp (congrArg P (Nat.zero_add k)) hh

end
end PiExponent.TwistSectionClearing

end OAI

end Source032_006

-- Source: OAI.NumberTheory.PiExponent.Geometry.SheafSectionGluing
section Source032_007


namespace OAI

namespace PiExponent.SheafSectionGluing
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PiExponent.GlobalSectionClearing
universe u
variable {X : Scheme.{u}} {P Q : X.Modules}

def mapSection (f : P ⟶ Q) (U : X.Opens) :
    OpenSections P U →ₗ[Γ(X,⊤)] OpenSections Q U where
  toFun := f.app U
  map_add' := map_add _
  map_smul' r x := by
    exact f.app_smul (r := restrictScalar X U r) (x := x)

lemma mapSection_naturality (f : P ⟶ Q) {U V : X.Opens} (h : U ≤ V)
    (x : OpenSections P V) :
    mapSection f U (openRestriction P h x) = openRestriction Q h (mapSection f V x) :=
  CategoryTheory.congr_fun (f.mapPresheaf.naturality (homOfLE h).op) x

@[simp] lemma mapSection_comp {R : X.Modules} (f : P ⟶ Q) (g : Q ⟶ R)
    (U : X.Opens) (x : OpenSections P U) :
    mapSection (f ≫ g) U x = mapSection g U (mapSection f U x) := rfl

lemma mapSection_congr (f : P ⟶ Q) {U V : X.Opens} (h : U = V)
    (x : OpenSections P U) :
    openSectionsCongr Q h (mapSection f U x) = mapSection f V (openSectionsCongr P h x) := by
  subst V
  rfl

theorem glue_after_map (f : P ⟶ Q) {ι : Type*} (U : ι → X.Opens)
    (hcover : (⨆ i, U i) = ⊤) (y : ∀ i, OpenSections P (U i))
    (hy : ∀ i j,
      mapSection f (U i ⊓ U j) (openRestriction P inf_le_left (y i)) =
        mapSection f (U i ⊓ U j) (openRestriction P inf_le_right (y j))) :
    ∃ z : OpenSections Q ⊤,
      ∀ i, openRestriction Q (show U i ≤ ⊤ from le_top) z = mapSection f (U i) (y i) := by
  have h := TopCat.Sheaf.existsUnique_gluing' ⟨_, Q.isSheaf⟩ U ⊤
    (fun i => homOfLE (show U i ≤ ⊤ from le_top)) (by rw [hcover])
    (fun i => mapSection f (U i) (y i)) ?_
  · obtain ⟨z, hz, _⟩ := h
    exact ⟨z, hz⟩
  · intro i j
    change openRestriction Q (show U i ⊓ U j ≤ U i from inf_le_left) (mapSection f (U i) (y i)) =
      openRestriction Q (show U i ⊓ U j ≤ U j from inf_le_right) (mapSection f (U j) (y j))
    rw [← mapSection_naturality, ← mapSection_naturality]
    exact hy i j

theorem restriction_of_glued_map (f : P ⟶ Q) {ι : Type*} (U : ι → X.Opens)
    (hcover : (⨆ i, U i) = ⊤) (D : X.Opens) (x : OpenSections P D)
    (y : ∀ i, OpenSections P (U i))
    (hy : ∀ i, openRestriction P (show U i ⊓ D ≤ U i from inf_le_left) (y i) =
      openRestriction P inf_le_right x)
    (z : OpenSections Q ⊤)
    (hz : ∀ i, openRestriction Q (show U i ≤ ⊤ from le_top) z = mapSection f (U i) (y i)) :
    openRestriction Q (show D ≤ ⊤ from le_top) z = mapSection f D x := by
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, Q.isSheaf⟩ (fun i => U i ⊓ D) D
    (fun i => homOfLE inf_le_right) (by rw [← iSup_inf_eq, hcover, top_inf_eq])
  intro i
  change openRestriction Q inf_le_right (openRestriction Q (show D ≤ ⊤ from le_top) z) =
    openRestriction Q inf_le_right (mapSection f D x)
  rw [openRestriction_comp_apply,
    ← openRestriction_comp_apply Q (show U i ⊓ D ≤ U i from inf_le_left) le_top z,
    hz i, ← mapSection_naturality, hy i, mapSection_naturality]

theorem overlap_difference_zero {ι : Type*} (U : ι → X.Opens) (D : X.Opens)
    (x : OpenSections P D) (y : ∀ i, OpenSections P (U i))
    (hy : ∀ i, openRestriction P (show U i ⊓ D ≤ U i from inf_le_left) (y i) =
      openRestriction P inf_le_right x) (i j : ι) :
    openRestriction P (show (U i ⊓ U j) ⊓ D ≤ U i ⊓ U j from inf_le_left)
      (openRestriction P inf_le_left (y i) - openRestriction P inf_le_right (y j)) = 0 := by
  rw [map_sub, openRestriction_comp_apply, openRestriction_comp_apply]
  have hi := congrArg (openRestriction P
    (show (U i ⊓ U j) ⊓ D ≤ U i ⊓ D from inf_le_inf inf_le_left le_rfl)) (hy i)
  have hj := congrArg (openRestriction P
    (show (U i ⊓ U j) ⊓ D ≤ U j ⊓ D from inf_le_inf inf_le_right le_rfl)) (hy j)
  simp -congrConsts only [openRestriction_comp_apply] at hi hj
  rw [hi, hj, sub_self]

end
end PiExponent.SheafSectionGluing

end OAI

end Source032_007

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.TwistLocalExtension
section Source032_008


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PiExponentSeshadri.Frames PiExponent.GlobalSectionClearing
variable {X : Scheme}

theorem local_twist_extension (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens) [NoetherianSpace U.toScheme]
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (M : X.Modules) [M.IsQuasicoherent]
    (x : Γ(M.restrict U.ι, U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)))) :
    let a := coefficient e (restrictSection U.ι s)
    let D := U.toScheme.basicOpen a
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : Γ(((moduleTwistFunctor L n).obj M).restrict U.ι,⊤),
      (((moduleTwistFunctor L n).obj M).restrict U.ι).presheaf.map
        (homOfLE (U.toScheme.basicOpen_le a)).op y =
      ((moduleTwistRestrictFrame L U e n).app M).inv.app D
        ((restrictScalar U.toScheme D a)^n • x) := by
  dsimp only
  obtain ⟨N, hN⟩ := global_section_extends_native (M.restrict U.ι)
    (coefficient e (restrictSection U.ι s)) x
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨y, hy⟩ := hN n hn
  let E := (moduleTwistRestrictFrame L U e n).app M
  refine ⟨E.inv.app ⊤ y, ?_⟩
  have h := CategoryTheory.congr_fun (E.inv.mapPresheaf.naturality
    (homOfLE (U.toScheme.basicOpen_le (coefficient e (restrictSection U.ι s)))).op) y
  exact h.symm.trans (congrArg (E.inv.app _) hy)

theorem local_twist_extension_section (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens) [NoetherianSpace U.toScheme]
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (M : X.Modules) [M.IsQuasicoherent]
    (x : Γ(M.restrict U.ι, U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)))) :
    let a := coefficient e (restrictSection U.ι s)
    let D := U.toScheme.basicOpen a
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : Γ(((moduleTwistFunctor L n).obj M).restrict U.ι,⊤),
      (((moduleTwistFunctor L n).obj M).restrict U.ι).presheaf.map
        (homOfLE (U.toScheme.basicOpen_le a)).op y =
      ((moduleTwistSection L s n).app M).app (U.ι ''ᵁ D) x := by
  dsimp only
  obtain ⟨N, hN⟩ := local_twist_extension L s U e M x
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨y, hy⟩ := hN n hn
  refine ⟨y, hy.trans ?_⟩
  let D := U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))
  let E := (moduleTwistRestrictFrame L U e n).app M
  have h := moduleTwistSection_frame L s U e M D n x
  calc
    _ = E.inv.app D (E.hom.app D (((moduleTwistSection L s n).app M).app (U.ι ''ᵁ D) x)) :=
      congrArg (E.inv.app D) h.symm
    _ = _ := congrArg (fun q => q.app D
      (((moduleTwistSection L s n).app M).app (U.ι ''ᵁ D) x)) E.hom_inv_id

end
end PiExponentSeshadri.Geometry

end OAI

end Source032_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.TwistGlobalExtension
section Source032_009


namespace OAI

namespace PiExponent.TwistGlobalExtension
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.GlobalSectionClearing PiExponent.SheafSectionGluing
variable {X : Scheme}

lemma section_open_image {L : X.Modules} (s : structureSheaf X ⟶ L)
    (U : X.Opens) (e : L.restrict U.ι ≅ structureSheaf U.toScheme) :
    U.ι ''ᵁ U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)) =
      U ⊓ sectionOpen X s := by
  change U.ι ''ᵁ U.toScheme.basicOpen (coefficient e (restrictSection U.ι s)) =
    U ⊓ PiExponentSeshadri.SectionOpens.isoOpen s
  rw [← preimage_isoOpen s U.ι e, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]
  rfl

theorem local_twist_extension_ambient (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (U : X.Opens) [NoetherianSpace U.toScheme]
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme)
    (M : X.Modules) [M.IsQuasicoherent] (x : OpenSections M (sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : OpenSections ((moduleTwistFunctor L n).obj M) U,
      openRestriction ((moduleTwistFunctor L n).obj M)
        (show U ⊓ sectionOpen X s ≤ U from inf_le_left) y =
      mapSection ((moduleTwistSection L s n).app M) (U ⊓ sectionOpen X s)
        (openRestriction M inf_le_right x) := by
  let V := U.toScheme.basicOpen (coefficient e (restrictSection U.ι s))
  let W := U.ι ''ᵁ V
  have hWU : W ≤ U := U.ι_image_le V
  have hW : W = U ⊓ sectionOpen X s := section_open_image s U e
  have hWD : W ≤ sectionOpen X s := hW.le.trans inf_le_right
  let x0 : Γ(M.restrict U.ι,V) := M.presheaf.map (homOfLE hWD).op x
  obtain ⟨N, hN⟩ := local_twist_extension_section L s U e M x0
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := hN n hn
  let P := (moduleTwistFunctor L n).obj M
  let z0 : OpenSections P (U.ι ''ᵁ ⊤) := z
  let y : OpenSections P U := openSectionsCongr P U.ι_image_top z0
  refine ⟨y, ?_⟩
  have ht := openSectionsCongr_naturality P (rfl : W = W) U.ι_image_top
    (U.ι.image_mono (show V ≤ ⊤ from le_top)) hWU z0
  have hres : openRestriction P hWU y =
      mapSection ((moduleTwistSection L s n).app M) W (openRestriction M hWD x) := by
    exact ht.symm.trans hz
  have hh := congrArg (openSectionsCongr P hW) hres
  rw [openSectionsCongr_naturality P hW rfl hWU inf_le_left, mapSection_congr] at hh
  change openRestriction P (show U ⊓ sectionOpen X s ≤ U from inf_le_left) y =
    mapSection ((moduleTwistSection L s n).app M) (U ⊓ sectionOpen X s)
      (openSectionsCongr M hW (openRestriction M hWD x)) at hh
  rw [openSectionsCongr_naturality M hW rfl hWD inf_le_right] at hh
  exact hh

theorem finite_local_twist_extensions [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type*} [Fintype ι] (U : ι → X.Opens)
    (e : ∀ i, L.sheaf.restrict (U i).ι ≅ structureSheaf (U i).toScheme)
    (x : OpenSections M (sectionOpen X s)) :
    ∃ N : ℕ, ∃ y : ∀ i, OpenSections ((moduleTwistFunctor L N).obj M) (U i),
      ∀ i, openRestriction ((moduleTwistFunctor L N).obj M)
        (show U i ⊓ sectionOpen X s ≤ U i from inf_le_left) (y i) =
      mapSection ((moduleTwistSection L s N).app M) (U i ⊓ sectionOpen X s)
        (openRestriction M inf_le_right x) := by
  classical
  have H (i : ι) := by
    letI : NoetherianSpace (U i).toScheme := NoetherianSpace.set (U i : Set X)
    exact local_twist_extension_ambient L s (U i) (e i) M x
  choose N hN using H
  let m := Finset.univ.sup N
  choose y hy using fun i => hN i m (Finset.le_sup (f := N) (Finset.mem_univ i))
  exact ⟨m, y, hy⟩

lemma mapSection_twistSection_add (L : LineBundle X) (s : structureSheaf X ⟶ L.sheaf)
    (M : X.Modules) (D : X.Opens) (x : OpenSections M D) (n k : ℕ) :
    mapSection ((moduleTwistForward L s n k).app M) D
      (mapSection ((moduleTwistSection L s n).app M) D x) =
    mapSection ((moduleTwistSection L s (n+k)).app M) D x := by
  exact congrArg (fun t => mapSection (t.app M) D x) (moduleTwistSection_add L s n k).symm

theorem finite_cover_twist_gluing [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type*} [Fintype ι] (U : ι → X.Opens) (hcover : (⨆ i, U i) = ⊤)
    (x : OpenSections M (sectionOpen X s)) (N : ℕ)
    (y : ∀ i, OpenSections ((moduleTwistFunctor L N).obj M) (U i))
    (hy : ∀ i, openRestriction ((moduleTwistFunctor L N).obj M)
        (show U i ⊓ sectionOpen X s ≤ U i from inf_le_left) (y i) =
      mapSection ((moduleTwistSection L s N).app M) (U i ⊓ sectionOpen X s)
        (openRestriction M inf_le_right x)) :
    ∃ K : ℕ, ∃ z : OpenSections ((moduleTwistFunctor L (N+K)).obj M) ⊤,
      openRestriction ((moduleTwistFunctor L (N+K)).obj M)
        (show sectionOpen X s ≤ ⊤ from le_top) z =
      mapSection ((moduleTwistSection L s (N+K)).app M) (sectionOpen X s) x := by
  classical
  let P := (moduleTwistFunctor L N).obj M
  let a := mapSection ((moduleTwistSection L s N).app M) (sectionOpen X s) x
  have hya (i : ι) : openRestriction P (show U i ⊓ sectionOpen X s ≤ U i from inf_le_left) (y i) =
      openRestriction P inf_le_right a :=
    (hy i).trans (mapSection_naturality ((moduleTwistSection L s N).app M) inf_le_right x)
  let diff (ij : ι × ι) := openRestriction P (show U ij.1 ⊓ U ij.2 ≤ U ij.1 from inf_le_left) (y ij.1) -
    openRestriction P (show U ij.1 ⊓ U ij.2 ≤ U ij.2 from inf_le_right) (y ij.2)
  have H (ij : ι × ι) :=
    PiExponent.TwistSectionClearing.twistForward_section_zero L s M N (U ij.1 ⊓ U ij.2)
      (diff ij) (overlap_difference_zero U (sectionOpen X s) a y hya ij.1 ij.2)
  choose K hK using H
  let k := Finset.univ.sup K
  have hcompat (i j : ι) :
      mapSection ((moduleTwistForward L s N k).app M) (U i ⊓ U j)
        (openRestriction P inf_le_left (y i)) =
      mapSection ((moduleTwistForward L s N k).app M) (U i ⊓ U j)
        (openRestriction P inf_le_right (y j)) := by
    have h := hK (i,j) k (Finset.le_sup (f := K) (Finset.mem_univ (i,j)))
    change mapSection ((moduleTwistForward L s N k).app M) (U i ⊓ U j)
      (openRestriction P inf_le_left (y i) - openRestriction P inf_le_right (y j)) = 0 at h
    rwa [map_sub, sub_eq_zero] at h
  obtain ⟨z, hz⟩ := glue_after_map ((moduleTwistForward L s N k).app M) U hcover y hcompat
  refine ⟨k, z, ?_⟩
  exact (restriction_of_glued_map ((moduleTwistForward L s N k).app M) U hcover
    (sectionOpen X s) a y hya z hz).trans (mapSection_twistSection_add L s M _ x N k)

theorem exists_global_twist_extension [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) [M.IsQuasicoherent]
    (x : OpenSections M (sectionOpen X s)) :
    ∃ N : ℕ, ∃ z : OpenSections ((moduleTwistFunctor L N).obj M) ⊤,
      openRestriction ((moduleTwistFunctor L N).obj M)
        (show sectionOpen X s ≤ ⊤ from le_top) z =
      mapSection ((moduleTwistSection L s N).app M) (sectionOpen X s) x := by
  classical
  choose U hUx he using L.locallyRankOne
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hUx x⟩)
  have hcover : (⨆ i : I, U i.val) = ⊤ := by
    apply le_antisymm le_top
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hx)
    obtain ⟨hi, hxU⟩ := Set.mem_iUnion.mp hi
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxU⟩
  let e (i : I) := Classical.choice (he i.val)
  obtain ⟨N, y, hy⟩ := finite_local_twist_extensions L s M (fun i : I => U i.val) e x
  obtain ⟨K, z, hz⟩ := finite_cover_twist_gluing L s M (fun i : I => U i.val) hcover x N y hy
  exact ⟨N+K, z, hz⟩

theorem global_twist_extension [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) [M.IsQuasicoherent]
    (x : OpenSections M (sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z : OpenSections ((moduleTwistFunctor L n).obj M) ⊤,
      openRestriction ((moduleTwistFunctor L n).obj M)
        (show sectionOpen X s ≤ ⊤ from le_top) z =
      mapSection ((moduleTwistSection L s n).app M) (sectionOpen X s) x := by
  obtain ⟨N, z, hz⟩ := exists_global_twist_extension L s M x
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨mapSection ((moduleTwistForward L s N k).app M) ⊤ z, ?_⟩
  rw [← mapSection_naturality, hz]
  exact mapSection_twistSection_add L s M _ x N k

theorem global_twist_extension_native [NoetherianSpace X] (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) [M.IsQuasicoherent]
    (x : Γ(M,sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z : Γ((moduleTwistFunctor L n).obj M,⊤),
      ((moduleTwistFunctor L n).obj M).presheaf.map
        (homOfLE (show sectionOpen X s ≤ ⊤ from le_top)).op z =
      ((moduleTwistSection L s n).app M).app (sectionOpen X s) x :=
  global_twist_extension L s M x

end
end PiExponent.TwistGlobalExtension

end OAI

end Source032_009

-- Source: OAI.NumberTheory.PiExponent.Approximation.TensorMixedSection
section Source032_010


namespace OAI

noncomputable section

namespace PiExponentSeshadri.TensorPure

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MonoidalCategory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

lemma assoc_pure (L M N : LineBundle X) (U : X.Opens)
    (l : Γ(L.sheaf,U)) (m : Γ(M.sheaf,U)) (n : Γ(N.sheaf,U)) :
    (lineTensorAssoc L M N).hom.val.app (op U)
      (pure (L.tensor M).sheaf N.sheaf U (pure L.sheaf M.sheaf U l m) n) =
      pure L.sheaf (M.tensor N).sheaf U l (pure M.sheaf N.sheaf U m n) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let P := L.sheaf.val ⊗ M.sheaf.val
  let Q := M.sheaf.val ⊗ N.sheaf.val
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let a := (lineTensorAssoc L M N)
  let v := ((adj X).unit.app (P ⊗ N.sheaf.val)).app (op U)
    ((l ⊗ₜ[Γ(X,U)] m) ⊗ₜ[Γ(X,U)] n)
  have hr : (sheafificationTensorRight P N).hom.val.app (op U) v =
      pure (L.tensor M).sheaf N.sheaf U (pure L.sheaf M.sheaf U l m) n := by
    have h := (adj X).unit.naturality
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
        ((adj X).unit.app P) (𝟙 N.sheaf.val))
    exact (congrArg (fun q => q.app (op U) ((l ⊗ₜ[Γ(X,U)] m) ⊗ₜ[Γ(X,U)] n)) h).symm
  have ha : (F.map (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom).val.app (op U) v =
      ((adj X).unit.app (L.sheaf.val ⊗ Q)).app (op U)
        (l ⊗ₜ[Γ(X,U)] (m ⊗ₜ[Γ(X,U)] n)) := by
    have h := (adj X).unit.naturality (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom
    exact (congrArg (fun q => q.app (op U) ((l ⊗ₜ[Γ(X,U)] m) ⊗ₜ[Γ(X,U)] n)) h).symm
  have hl : (sheafificationTensorLeft Q L).hom.val.app (op U)
      (((adj X).unit.app (L.sheaf.val ⊗ Q)).app (op U)
        (l ⊗ₜ[Γ(X,U)] (m ⊗ₜ[Γ(X,U)] n))) =
      pure L.sheaf (M.tensor N).sheaf U l (pure M.sheaf N.sheaf U m n) := by
    have h := (adj X).unit.naturality
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
        (𝟙 L.sheaf.val) ((adj X).unit.app Q))
    exact (congrArg (fun q => q.app (op U) (l ⊗ₜ[Γ(X,U)] (m ⊗ₜ[Γ(X,U)] n))) h).symm
  change a.hom.val.app (op U) _ = _
  have hc : a.hom.val.app (op U) ((sheafificationTensorRight P N).hom.val.app (op U) v) =
      (sheafificationTensorLeft Q L).hom.val.app (op U)
        ((F.map (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom).val.app (op U) v) := by
    change ((sheafificationTensorRight P N).hom ≫ a.hom).val.app (op U) v = _
    change ((sheafificationTensorRight P N).hom ≫
      (sheafificationTensorRight P N).inv ≫
      F.map (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom ≫
      (sheafificationTensorLeft Q L).hom).val.app (op U) v = _
    have hs := (sheafificationTensorRight P N).hom_inv_id_assoc
      (F.map (α_ L.sheaf.val M.sheaf.val N.sheaf.val).hom ≫
        (sheafificationTensorLeft Q L).hom)
    exact congrArg (fun q => q.val.app (op U) v) hs
  exact (congrArg (a.hom.val.app (op U)) hr).symm.trans (hc.trans ((congrArg
    ((sheafificationTensorLeft Q L).hom.val.app (op U)) ha).trans hl))

lemma assoc_inv_pure (L M N : LineBundle X) (U : X.Opens)
    (l : Γ(L.sheaf,U)) (m : Γ(M.sheaf,U)) (n : Γ(N.sheaf,U)) :
    (lineTensorAssoc L M N).inv.app U
      (pure L.sheaf (M.tensor N).sheaf U l (pure M.sheaf N.sheaf U m n)) =
      pure (L.tensor M).sheaf N.sheaf U (pure L.sheaf M.sheaf U l m) n := by
  have h := congrArg ((lineTensorAssoc L M N).inv.app U) (assoc_pure L M N U l m n)
  have hc : (lineTensorAssoc L M N).inv.app U
      ((lineTensorAssoc L M N).hom.val.app (op U)
        (pure (L.tensor M).sheaf N.sheaf U (pure L.sheaf M.sheaf U l m) n)) =
      pure (L.tensor M).sheaf N.sheaf U (pure L.sheaf M.sheaf U l m) n := by
    change ((lineTensorAssoc L M N).hom ≫ (lineTensorAssoc L M N).inv).app U _ = _
    rw [Iso.hom_inv_id]
    rfl
  exact h.symm.trans hc

end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

lemma unit_inv_apply (M : X.Modules) (U : X.Opens) (m : Γ(M,U)) :
    (moduleTensorUnit M).inv.app U m = pure (O X) M U (1 : Γ(X,U)) m := by
  have h := congrArg ((moduleTensorUnit M).inv.app U) (unit_pure M U (1 : Γ(X,U)) m)
  have hc : (moduleTensorUnit M).inv.app U
      ((moduleTensorUnit M).hom.app U (pure (O X) M U (1 : Γ(X,U)) m)) =
      pure (O X) M U (1 : Γ(X,U)) m := by
    change ((moduleTensorUnit M).hom ≫ (moduleTensorUnit M).inv).app U _ = _
    rw [Iso.hom_inv_id]
    rfl
  exact (congrArg ((moduleTensorUnit M).inv.app U) (one_smul Γ(X,U) m)).symm.trans (h.symm.trans hc)

lemma power_succ_apply {M : X.Modules} (s : O X ⟶ M) (n : ℕ) (U : X.Opens) :
    (powerSection s (n+1)).app U (1 : Γ(X,U)) =
      pure M (modulePow X M n) U (s.app U (1 : Γ(X,U)))
        ((powerSection s n).app U (1 : Γ(X,U))) := by
  change (moduleTensorMap s (modulePowMap s n)).app U
    ((moduleTensorUnit (modulePow X (O X) n)).inv.app U
      ((unitPowerIso n).inv.app U (1 : Γ(X,U)))) = _
  exact (congrArg ((moduleTensorMap s (modulePowMap s n)).app U)
    (unit_inv_apply _ U _)).trans (map_pure _ _ U _ _)

lemma openSection_tensor (M N : X.Modules) (U : X.Opens)
    (s : O U.toScheme ⟶ M.restrict U.ι) (t : O U.toScheme ⟶ N.restrict U.ι) :
    openSectionEquiv (moduleTensor X M N) U
      (tensorSection s t ≫ (moduleTensorRestrict U M N).inv) =
    pure M N U (openSectionEquiv M U s) (openSectionEquiv N U t) := by
  change (moduleTensor X M N).presheaf.map (eqToHom U.ι_image_top.symm).op
    ((moduleTensorRestrict U M N).inv.app ⊤ ((tensorSection s t).app ⊤ (1 : Γ(U.toScheme,⊤)))) = _
  have h := (congrArg ((moduleTensorRestrict U M N).inv.app ⊤)
    (section_apply s t ⊤)).trans (restrict_pure_inv U M N ⊤ _ _)
  exact (congrArg ((moduleTensor X M N).presheaf.map (eqToHom U.ι_image_top.symm).op) h).trans
    (pure_restrict M N (eqToHom U.ι_image_top.symm) _ _)

instance tensorSection_isIso {M N : X.Modules} (s : O X ⟶ M) (t : O X ⟶ N)
    [hs : IsIso s] [ht : IsIso t] : IsIso (tensorSection s t) := by
  exact ((moduleTensorUnit (O X)).symm ≪≫
    moduleTensorIso (@asIso _ _ _ _ s hs) (@asIso _ _ _ _ t ht)).isIso_hom

lemma mixed_value_restrict {M N : X.Modules} (U : X.Opens) (a : O X ⟶ M)
    (b : O U.toScheme ⟶ N.restrict U.ι) (t : O X ⟶ moduleTensor X M N)
    (ht : t.app U (1 : Γ(X,U)) = pure M N U (a.app U (1 : Γ(X,U))) (openSectionEquiv N U b)) :
    restrictSection U.ι t = tensorSection (restrictSection U.ι a) b ≫ (moduleTensorRestrict U M N).inv := by
  apply (openSectionEquiv (moduleTensor X M N) U).injective
  rw [openSectionEquiv_restrict,openSection_tensor,openSectionEquiv_restrict]
  exact ht

lemma mixed_value_open {M N : X.Modules} (U : X.Opens) (a : O X ⟶ M)
    (b : O U.toScheme ⟶ N.restrict U.ι) [IsIso (restrictSection U.ι a)] [IsIso b]
    (t : O X ⟶ moduleTensor X M N)
    (ht : t.app U (1 : Γ(X,U)) = pure M N U (a.app U (1 : Γ(X,U))) (openSectionEquiv N U b)) :
    U ≤ SectionOpens.isoOpen t := by
  have hi : IsIso (restrictSection U.ι t) := by
    rw [mixed_value_restrict U a b t ht]
    infer_instance
  intro x hx
  apply (SectionOpens.mem_isoOpen_iff t x).mpr
  refine ⟨U,hx,?_⟩
  let hu : IsIso (C := U.toScheme.Modules) (Scheme.Modules.restrictUnitIso U.ι).inv :=
    (Scheme.Modules.restrictUnitIso U.ι).isIso_inv
  exact (@isIso_comp_left_iff U.toScheme.Modules _ _ _ _ _ _ hu).mp hi

end PiExponentSeshadri.TensorPure

end

end OAI

end Source032_010

-- Source: OAI.NumberTheory.PiExponent.Approximation.TwistPowerSection
section Source032_011


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open PiExponentSeshadri.TensorPure PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

lemma moduleTensorComm_pure (M N : X.Modules) (U : X.Opens)
    (m : Γ(M,U)) (n : Γ(N,U)) :
    (moduleTensorComm M N).hom.app U (pure M N U m n) = pure N M U n m := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let : SymmetricCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.symmetricCategory (R := X.presheaf)
  have h := (adj X).unit.naturality (β_ M.val N.val).hom
  exact (congrArg (fun q => q.app (op U) (m ⊗ₜ[Γ(X,U)] n)) h).symm

theorem moduleTwistSection_unitIso (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (n : ℕ) :
    (moduleTwistSection L s n).app (structureSheaf X) ≫ (moduleTwistUnitIso L n).hom =
      powerSection s n := by
  induction n with
  | zero =>
    simp -congrConsts [moduleTwistSection, moduleTwistUnitIso, powerSection_zero]
    exact Category.id_comp _
  | succ n ih =>
    apply (moduleSectionEquiv (modulePow X L.sheaf (n+1))).injective
    change (moduleTensorComm (modulePow X L.sheaf n) L.sheaf).hom.app ⊤
      ((moduleTensorMap (moduleTwistUnitIso L n).hom (𝟙 L.sheaf)).app ⊤
        ((moduleSectionMultiplyRight ((moduleTwistFunctor L n).obj (structureSheaf X)) s).app ⊤
          (((moduleTwistSection L s n).app (structureSheaf X)).app ⊤ (1 : Γ(X,⊤))))) =
      (powerSection s (n+1)).app ⊤ (1 : Γ(X,⊤))
    let v := ((moduleTwistSection L s n).app (structureSheaf X)).app ⊤ (1 : Γ(X,⊤))
    have hm := congrArg (fun z => (moduleTensorComm (modulePow X L.sheaf n) L.sheaf).hom.app ⊤
      ((moduleTensorMap (moduleTwistUnitIso L n).hom (𝟙 L.sheaf)).app ⊤ z))
      (moduleSectionMultiplyRight_pure ((moduleTwistFunctor L n).obj (structureSheaf X)) s ⊤ v)
    have ht := congrArg (fun z => (moduleTensorComm (modulePow X L.sheaf n) L.sheaf).hom.app ⊤ z)
      (TensorPure.map_pure (moduleTwistUnitIso L n).hom (𝟙 L.sheaf) ⊤ v
        (s.app ⊤ (1 : Γ(X,⊤))))
    have hc := moduleTensorComm_pure (modulePow X L.sheaf n) L.sheaf ⊤
      ((moduleTwistUnitIso L n).hom.app ⊤ v) (s.app ⊤ (1 : Γ(X,⊤)))
    refine hm.trans (ht.trans (hc.trans (Eq.trans ?_ (power_succ_apply s n ⊤).symm)))
    have hi := congrArg (fun f : structureSheaf X ⟶ modulePow X L.sheaf n =>
      f.app ⊤ (1 : Γ(X,⊤))) ih
    change (moduleTwistUnitIso L n).hom.app ⊤
      (((moduleTwistSection L s n).app (structureSheaf X)).app ⊤ (1 : Γ(X,⊤))) =
      (powerSection s n).app ⊤ (1 : Γ(X,⊤)) at hi
    exact congrArg (fun z => pure L.sheaf (modulePow X L.sheaf n) ⊤
      (s.app ⊤ (1 : Γ(X,⊤))) z) hi

lemma moduleTwistSection_unitIso_app (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (n : ℕ) (U : X.Opens) (a : Γ(X,U)) :
    (moduleTwistUnitIso L n).hom.app U
      (((moduleTwistSection L s n).app (structureSheaf X)).app U a) =
      (powerSection s n).app U a :=
  congrArg (fun f : structureSheaf X ⟶ modulePow X L.sheaf n => f.app U a)
    (moduleTwistSection_unitIso L s n)

end
end PiExponentSeshadri.Geometry

end OAI

end Source032_011

-- Source: OAI.NumberTheory.PiExponent.Approximation.NoetherianPowerExtension
section Source033_000


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames
variable {X : Scheme}

theorem LineBundle.noetherian_power_extension [NoetherianSpace X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (f : Γ(X,sectionOpen X s)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : GlobalSections X (modulePow X L.sheaf n),
      t.app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) =
        f • (powerSection s n).app (sectionOpen X s) (1 : Γ(X,sectionOpen X s)) := by
  have : (structureSheaf X).IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  have : (structureSheaf X).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (structureSheaf X)).choose.isQuasicoherent
  obtain ⟨N, hN⟩ := PiExponent.TwistGlobalExtension.global_twist_extension_native L s
    (structureSheaf X) f
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := hN n hn
  let P := (moduleTwistFunctor L n).obj (structureSheaf X)
  let Q := modulePow X L.sheaf n
  let D := sectionOpen X s
  let e := moduleTwistUnitIso L n
  let t : GlobalSections X Q := (moduleSectionEquiv Q).symm (e.hom.app ⊤ z)
  refine ⟨t, ?_⟩
  have htop : t.app ⊤ (1 : Γ(X,⊤)) = e.hom.app ⊤ z :=
    (moduleSectionEquiv Q).apply_symm_apply _
  have ht : Q.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op
      (e.hom.app ⊤ z) = t.app D (1 : Γ(X,D)) :=
    (congrArg (fun x : Γ(Q,⊤) =>
      Q.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op x) htop).symm.trans
        (section_value_natural t (homOfLE (show D ≤ ⊤ from le_top)))
  have he := CategoryTheory.congr_fun
    (e.hom.mapPresheaf.naturality (homOfLE (show D ≤ ⊤ from le_top)).op) z
  change e.hom.app D (P.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op z) =
    Q.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op (e.hom.app ⊤ z) at he
  have hp := moduleTwistSection_unitIso_app L s n D f
  calc
    t.app D (1 : Γ(X,D)) =
        Q.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op (e.hom.app ⊤ z) := ht.symm
    _ = e.hom.app D (P.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op z) := he.symm
    _ = e.hom.app D (((moduleTwistSection L s n).app (structureSheaf X)).app D f) :=
      congrArg (fun x => e.hom.app D x) hz
    _ = (powerSection s n).app D f := hp
    _ = f • (powerSection s n).app D (1 : Γ(X,D)) := by
      have hm := (powerSection s n).app_smul (r := f) (x := (1 : Γ(X,D)))
      change (powerSection s n).app D (show Γ(X,D) from f * 1) = _ at hm
      exact (congrArg ((powerSection s n).app D) (mul_one f)).symm.trans hm

theorem LineBundle.noetherian_power_extension_ratio [NoetherianSpace X] (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (f : Γ((sectionOpen X s).toScheme,⊤)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : GlobalSections X (modulePow X L.sheaf n),
      restrictSection (sectionOpen X s).ι t = scalarEnd f ≫
        restrictSection (sectionOpen X s).ι (powerSection s n) := by
  obtain ⟨N, hN⟩ := L.noetherian_power_extension s ((sectionOpen X s).topIso.hom f)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨t, ht⟩ := hN n hn
  refine ⟨t, ?_⟩
  apply (openSectionEquiv (modulePow X L.sheaf n) (sectionOpen X s)).injective
  erw [openSectionEquiv_restrict, openSectionEquiv_scalar, openSectionEquiv_restrict]
  exact ht

end
end PiExponentSeshadri.Geometry

end OAI

end Source033_000

-- Source: OAI.NumberTheory.PiExponent.Ampleness.NoetherianAmpleProjectiveSections
section Source033_001


namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry

section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open scoped AlgebraicGeometry
open PiExponentSeshadri.Frames PiExponentSeshadri.Projective
variable {X : Scheme} {K ι : Type} [CommRing K] [Fintype ι]

theorem LineBundle.power_section_embedding_noetherian [NoetherianSpace X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (L : LineBundle X)
    (s : ι → GlobalSections X L.sheaf)
    (hc : (⨆ i, sectionOpen X (s i)) = ⊤)
    (haff : ∀ i, IsAffineOpen (sectionOpen X (s i))) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ t : σ → GlobalSections X (modulePow X L.sheaf n),
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  classical
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let U (i : ι) := sectionOpen X (s i)
  have hfinite (i : ι) : ∃ m : ℕ, ∃ b : Fin m → Γ((U i).toScheme, ⊤),
      Function.Surjective (eval₂Hom ((U i).ι.appTop.hom.comp k) b) := by
    let : IsAffine (U i).toScheme := haff i
    obtain ⟨m, b, hb⟩ := affine_coordinate_generators ((U i).ι ≫ p)
    refine ⟨m, b, ?_⟩
    simpa -congrConsts only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_assoc, k] using hb
  choose m b hb using hfinite
  choose N hN using fun i j => L.noetherian_power_extension_ratio (s i) (b i j)
  let n := max 1 (Finset.univ.sup (fun v : (i : ι) × Fin (m i) => N v.1 v.2))
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn' (i : ι) (j : Fin (m i)) : N i j ≤ n :=
    (Finset.le_sup (f := fun v : (i : ι) × Fin (m i) => N v.1 v.2)
      (Finset.mem_univ ⟨i, j⟩)).trans (le_max_right _ _)
  choose t ht using fun i j => hN i j n (hn' i j)
  let σ := ι ⊕ ((i : ι) × Fin (m i))
  let S : σ → GlobalSections X (modulePow X L.sheaf n) :=
    Sum.elim (fun i => powerSection (s i) n) (fun v => t v.1 v.2)
  have hU (i : ι) : SectionOpens.isoOpen (S (Sum.inl i)) = U i :=
    L.sectionOpen_power (s i) hn
  have hSn (i : ι) : IsIso (restrictSection (U i).ι (S (Sum.inl i))) :=
    isIso_restricted_section _ _ (hU i)
  let e (i : ι) : (modulePow X L.sheaf n).restrict (U i).ι ≅ O (U i).toScheme :=
    (asIso (restrictSection (U i).ι (S (Sum.inl i)))).symm
  have hnorm (i : ι) : coefficient (e i) (restrictSection (U i).ι (S (Sum.inl i))) = 1 :=
    coefficient_frame (e i)
  have hS : (⨆ v, SectionOpens.isoOpen (S v)) = ⊤ := by
    apply top_unique
    rw [← hc]
    apply iSup_le
    intro i
    exact (le_of_eq (hU i).symm).trans (le_iSup (fun v : σ => SectionOpens.isoOpen (S v)) (Sum.inl i))
  have hproper : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom k)) := by
    rw [toSpec_scalarMap]
    infer_instance
  have hgen (i : ι) : Function.Surjective
      (eval₂Hom ((U i).ι.appTop.hom.comp k)
        (fun v => coefficient (e i) (restrictSection (U i).ι (S v)))) := by
    have heq : (fun v => coefficient (e i) (restrictSection (U i).ι (S v))) ∘
        (fun j : Fin (m i) => Sum.inr (⟨i, j⟩ : (i : ι) × Fin (m i))) = b i := by
      funext j
      exact coefficient_ratio (e i) (S (Sum.inl i)) (S (Sum.inr ⟨i, j⟩)) (b i j)
        (hnorm i) (ht i j)
    intro r
    obtain ⟨q, hq⟩ := hb i r
    refine ⟨rename (fun j : Fin (m i) => Sum.inr (⟨i, j⟩ : (i : ι) × Fin (m i))) q, ?_⟩
    rw [eval₂Hom_rename, heq]
    exact hq
  have hclosed := framedSectionsMorphism_closed k S U hc e Sum.inl hnorm hU
    (fun i => haff i) hgen
  rw [framedSectionsMorphism_eq_sectionsMorphism k S hS U hc e Sum.inl hnorm] at hclosed
  exact ⟨n, hn, σ, inferInstance, S, hS, hclosed⟩

end

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open PiExponentSeshadri.Frames PiExponentSeshadri.Projective
variable {X : Scheme} {K : Type} [CommRing K]

theorem LineBundle.ample_projective_sections_noetherian [NoetherianSpace X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (L : LineBundle X) (hL : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ t : σ → GlobalSections X (modulePow X L.sheaf n),
      ∃ ht : (⨆ i, SectionOpens.isoOpen (t i)) = ⊤,
        IsClosedImmersion (sectionsMorphism
          (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht) := by
  obtain ⟨d, hd, l, s, hc, ha, -⟩ := L.ample_common_degree_cover hL
  obtain ⟨n, hn', σ, hσ, t, ht, he⟩ := (L.pow d).power_section_embedding_noetherian p s hc ha
  let e : modulePow X (L.pow d).sheaf n ≅ modulePow X L.sheaf (d * n) :=
    linePowerMul L d n
  let T : σ → GlobalSections X (modulePow X L.sheaf (d*n)) := fun i => t i ≫ e.hom
  have hT : (⨆ i, SectionOpens.isoOpen (T i)) = ⊤ := by
    exact (iSup_congr (fun i => SectionOpens.isoOpen_postcomp (t i) e)).trans ht
  refine ⟨d*n, Nat.mul_pos hd hn', σ, hσ, T, hT, ?_⟩
  have htransport := sectionsMorphism_transport
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) t ht e hT
  exact htransport.symm ▸ he

end PiExponentSeshadri.Geometry

end

end OAI

end Source033_001

-- Source: OAI.NumberTheory.PiExponent.Geometry.SheafificationUnitIso
section Source033_002


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {X : Scheme}

theorem sheafification_unit_isIso (M : X.Modules) :
    IsIso ((PiExponentSeshadri.TensorPure.adj X).unit.app M.val) := by
  exact (PiExponentSeshadri.TensorPure.adj X).isIso_unit_app_of_iso (Iso.refl M.val)

theorem sheafification_unit_isIso_of_iso (P : PresheafOfModules X.ringCatSheaf.obj)
    (M : X.Modules) (e : P ≅ M.val) :
    IsIso ((PiExponentSeshadri.TensorPure.adj X).unit.app P) :=
  (PiExponentSeshadri.TensorPure.adj X).isIso_unit_app_of_iso e

end
end PiExponentSeshadri.Geometry

end OAI

end Source033_002

-- Source: OAI.NumberTheory.PiExponent.Approximation.ModuleLinePowerLaws
section Source033_003


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open PiExponentSeshadri.TensorPure
variable {X : Scheme}

def lineTensorPresheafRestrictFrame (L : LineBundle X) (N : X.Modules)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    (modulePresheafRestrict U.ι).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val N.val) ≅
        (N.restrict U.ι).val := by
  let : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := U.toScheme.presheaf)
  let ep : (modulePresheafRestrict U.ι).obj L.sheaf.val ≅
      𝟙_ (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    (SheafOfModules.forget _).mapIso e
  exact modulePresheafTensorRestrict U L.sheaf.val N.val ≪≫
    tensorIso ep (Iso.refl _) ≪≫ λ_ _

lemma lineTensorPresheaf_unit_restrict_isIso (L : LineBundle X) (N : X.Modules)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    IsIso ((modulePresheafRestrict U.ι).map
      ((adj X).unit.app
        (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val N.val))) := by
  let P := PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val N.val
  let R : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules U.toScheme.ringCatSheaf.obj := modulePresheafRestrict U.ι
  have hη : IsIso ((adj U.toScheme).unit.app (R.obj P)) :=
    sheafification_unit_isIso_of_iso (R.obj P) (N.restrict U.ι)
      (lineTensorPresheafRestrictFrame L N U e)
  have hh : IsIso (R.map ((adj X).unit.app P) ≫
      ((moduleSheafificationRestrict U.ι).hom.app P).val) := by
    erw [sheafify_restrict_unit]
    exact hη
  let V : U.toScheme.Modules ⥤ PresheafOfModules U.toScheme.ringCatSheaf.obj :=
    SheafOfModules.forget U.toScheme.ringCatSheaf
  let hv : IsIso (C := PresheafOfModules U.toScheme.ringCatSheaf.obj)
      (((moduleSheafificationRestrict U.ι).hom.app P).val) :=
    (V.mapIso ((moduleSheafificationRestrict U.ι).app P)).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules U.toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hv).mp hh

lemma sheafification_tensor_left_line_unit_isIso (M : X.Modules) (L : LineBundle X)
    (N : X.Modules) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) (𝟙 M.val)
        ((adj X).unit.app
          (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val N.val)))) := by
  let P := PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val N.val
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (adj X).unit.app P
  let Q := (F ⋙ SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj P
  let g := PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) (𝟙 M.val) η
  apply PiExponent.NumericalAmpleness.isIso_of_locally_isIso
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
  refine ⟨U,hx,?_⟩
  let R : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules U.toScheme.ringCatSheaf.obj := modulePresheafRestrict U.ι
  let S : PresheafOfModules U.toScheme.ringCatSheaf.obj ⥤ U.toScheme.Modules :=
    PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)
  let : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := U.toScheme.presheaf)
  have : IsIso (R.map η) := lineTensorPresheaf_unit_restrict_isIso L N U e
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict U.ι) g).mpr
  change IsIso (S.map (R.map g))
  have heq := modulePresheafTensorRestrict_natural U (𝟙 M.val) η
  let : IsIso (S.map (modulePresheafTensorRestrict U M.val P).hom) :=
    (S.mapIso (modulePresheafTensorRestrict U M.val P)).isIso_hom
  let : IsIso (S.map (modulePresheafTensorRestrict U M.val Q).hom) :=
    (S.mapIso (modulePresheafTensorRestrict U M.val Q)).isIso_hom
  have hcomp : IsIso (S.map (R.map g ≫
      (modulePresheafTensorRestrict U M.val Q).hom)) := by
    erw [heq, S.map_comp]
    have ht : IsIso (S.map
      (PresheafOfModules.Monoidal.tensorHom (R := U.toScheme.presheaf)
        (R.map (𝟙 M.val)) (R.map η))) := by
      rw [R.map_id]
      change IsIso (S.map ((𝟙 (R.obj M.val)) ⊗ₘ (R.map η)))
      infer_instance
    exact (inferInstance : IsIso (C := U.toScheme.Modules)
      (S.map (modulePresheafTensorRestrict U M.val P).hom ≫ S.map
        (PresheafOfModules.Monoidal.tensorHom (R := U.toScheme.presheaf)
          (R.map (𝟙 M.val)) (R.map η))))
  erw [S.map_comp] at hcomp
  exact (isIso_comp_right_iff (C := U.toScheme.Modules) _ _).mp hcomp

def sheafificationTensorLeftLinePair (M : X.Modules) (L N : LineBundle X) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val
        (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val N.sheaf.val)) ≅
    moduleTensor X M (moduleTensor X L.sheaf N.sheaf) := by
  let P := PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.sheaf.val N.sheaf.val
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (adj X).unit.app P
  let ht : IsIso (F.map (PresheafOfModules.Monoidal.tensorHom
      (R := X.presheaf) (𝟙 M.val) η)) := sheafification_tensor_left_line_unit_isIso M L N.sheaf
  exact @asIso _ _ _ _ (F.map (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
    (𝟙 M.val) η)) ht

def moduleLineTensorAssoc (M : X.Modules) (L N : LineBundle X) :
    moduleTensor X (moduleTensor X M L.sheaf) N.sheaf ≅
      moduleTensor X M (moduleTensor X L.sheaf N.sheaf) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (sheafificationTensorRight (M.val ⊗ L.sheaf.val) N).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (α_ M.val L.sheaf.val N.sheaf.val) ≪≫
    sheafificationTensorLeftLinePair M L N

-- Explicit recursor for the local declaration rules.
noncomputable def moduleTwistPowerIso (L : LineBundle X) (M : X.Modules) : ∀ n : ℕ,
    (moduleTwistFunctor L n).obj M ≅ moduleTensor X M (modulePow X L.sheaf n) :=
  Nat.rec (moduleTensorRightUnit M).symm (fun n ih =>
    moduleTensorIso ih (Iso.refl L.sheaf) ≪≫
      moduleLineTensorAssoc M (L.pow n) L ≪≫
      moduleTensorIso (Iso.refl M) (moduleTensorComm (modulePow X L.sheaf n) L.sheaf))

def moduleTwistPowerMulIso (L : LineBundle X) (M : X.Modules) (d n : ℕ) :
    (moduleTwistFunctor (L.pow d) n).obj M ≅ (moduleTwistFunctor L (d*n)).obj M :=
  moduleTwistPowerIso (L.pow d) M n ≪≫
    moduleTensorIso (Iso.refl M) (linePowerMul L d n) ≪≫
      (moduleTwistPowerIso L M (d*n)).symm

end
end PiExponentSeshadri.Geometry

end OAI

end Source033_003

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CurveEuler
section Source033_004


namespace OAI

noncomputable section

namespace PiExponentSeshadri.Geometry

section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable (X : Scheme)

def restrictScalar (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom

lemma restrictScalar_naturality {U V : X.Opens} (i : U ⟶ V) (r : Γ(X, ⊤)) :
    X.presheaf.map i.op (restrictScalar X V r) = restrictScalar X U r := by
  change (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map i.op) r = _
  rw [← X.presheaf.map_comp]
  rfl

def sheafHomSMul {M N : X.Modules} (r : Γ(X, ⊤)) (f : M ⟶ N) : M ⟶ N where
  val := {
    app U := by
      letI : Module Γ(X, U.unop) (M.val.obj U) := (M.val.obj U).isModule
      letI : Module Γ(X, U.unop) (N.val.obj U) := (N.val.obj U).isModule
      let g : M.val.obj U →ₗ[Γ(X, U.unop)] N.val.obj U := (f.val.app U).hom
      exact ModuleCat.ofHom ((restrictScalar X U.unop r) • g)
    naturality {U V} g := by
      let : Module (X.presheaf.obj V) (N.presheaf.obj V) := (N.val.obj V).isModule
      ext m
      change restrictScalar X V.unop r • f.app V.unop (M.presheaf.map g m) =
        N.presheaf.map g (restrictScalar X U.unop r • f.app U.unop m)
      have hn := CategoryTheory.congr_fun (f.mapPresheaf.naturality g) m
      change f.app V.unop (M.presheaf.map g m) =
        N.presheaf.map g (f.app U.unop m) at hn
      rw [hn]
      calc
        _ = X.presheaf.map g (restrictScalar X U.unop r) •
            N.presheaf.map g (f.app U.unop m) := by
              exact congrArg (fun a : X.presheaf.obj V =>
                a • N.presheaf.map g (f.app U.unop m))
                (restrictScalar_naturality X g.unop r).symm
        _ = _ := (N.map_smul g.unop (restrictScalar X U.unop r) (f.app U.unop m)).symm }

instance sheafHomModule (M N : X.Modules) : Module Γ(X, ⊤) (M ⟶ N) where
  smul := sheafHomSMul X
  one_smul f := by
    ext U m
    change restrictScalar X U 1 • f.app U m = f.app U m
    simp -congrConsts
  mul_smul r s f := by
    ext U m
    change restrictScalar X U (r * s) • f.app U m =
      restrictScalar X U r • (restrictScalar X U s • f.app U m)
    simp -congrConsts [mul_smul]
  smul_zero r := by
    ext U m
    change restrictScalar X U r • (0 : Γ(N, U)) = 0
    exact smul_zero _
  smul_add r f g := by
    ext U m
    change restrictScalar X U r • (f.app U m + g.app U m) =
      restrictScalar X U r • f.app U m + restrictScalar X U r • g.app U m
    exact smul_add _ _ _
  zero_smul f := by
    ext U m
    change restrictScalar X U 0 • f.app U m = 0
    simp -congrConsts
  add_smul r s f := by
    ext U m
    change restrictScalar X U (r + s) • f.app U m =
      restrictScalar X U r • f.app U m + restrictScalar X U s • f.app U m
    simp -congrConsts [add_smul]

instance sheafLinear : Linear Γ(X, ⊤) X.Modules where
  smul_comp M N P r f g := by
    ext U m
    change g.app U (restrictScalar X U r • f.app U m) =
      restrictScalar X U r • g.app U (f.app U m)
    exact g.app_smul _ _
  comp_smul M N P f r g := by
    ext U m
    rfl

end

section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

variable {X : Scheme.{0}}

instance schemeHasExt : HasExt.{1} X.Modules := HasExt.standard X.Modules

def baseScalars (f : X ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

abbrev complexSectionModule (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    Module ℂ (GlobalSections X M) :=
  Module.compHom _ (baseScalars f)

abbrev cohomology (M : X.Modules) (n : ℕ) : Type 1 :=
  Abelian.Ext.{1} (C := X.Modules) (structureSheaf X) M n

def cohomologyDimension (f : X ⟶ Spec (CommRingCat.of ℂ))
    (M : X.Modules) (n : ℕ) : ℕ :=
  letI : Module ℂ (cohomology M n) :=
    Module.compHom (cohomology M n) (baseScalars f)
  Module.finrank ℂ (cohomology M n)

def eulerCharacteristic (f : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (M : X.Modules) : ℤ :=
  ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (cohomologyDimension f M n : ℤ)

end

open AlgebraicGeometry CategoryTheory TopologicalSpace Abelian Opposite
variable {X : Scheme}

def globalHomLinearEquiv (M : X.Modules) :
    GlobalSections X M ≃ₗ[Γ(X,⊤)] Γ(M,⊤) where
  toEquiv := FlasqueCohomology.globalHomEquiv X.ringCatSheaf M
  map_add' := by intro f g; rfl
  map_smul' := by
    intro r f
    change restrictScalar X ⊤ r • f.app ⊤ (1 : Γ(X,⊤)) = r • f.app ⊤ (1 : Γ(X,⊤))
    congr 1
    change (X.presheaf.map (𝟙 (op ⊤))) r = r
    rw [X.presheaf.map_id]
    rfl

def cohomologyZeroSections (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    let _ : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
    let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
    cohomology M 0 ≃ₗ[ℂ] Γ(M,⊤) := by
  dsimp only
  letI : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
  letI : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
  let e := (Ext.linearEquiv₀ (R := Γ(X,⊤)) (X := structureSheaf X) (Y := M)).trans
    (globalHomLinearEquiv M)
  exact { e.toAddEquiv with map_smul' := fun r x => e.map_smul (baseScalars f r) x }

lemma cohomologyDimension_zero (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    cohomologyDimension f M 0 =
      let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
      Module.finrank ℂ Γ(M,⊤) := by
  let : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
  let : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
  exact (cohomologyZeroSections f M).finrank_eq

theorem affine_eulerCharacteristic (f : X ⟶ Spec (CommRingCat.of ℂ))
    [IsAffine X] [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent] (d : ℕ) :
    eulerCharacteristic f d M =
      let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
      (Module.finrank ℂ Γ(M,⊤) : ℤ) := by
  unfold eulerCharacteristic
  rw [Finset.sum_eq_single 0]
  · simp -congrConsts only [pow_zero, one_mul, cohomologyDimension_zero]
  · intro n hn hn0
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have : Subsingleton (cohomology M (m+1)) :=
      ⟨fun x y => (AffineSchemeCohomology.affine_ext_zero X M m x).trans
        (AffineSchemeCohomology.affine_ext_zero X M m y).symm⟩
    simp -congrConsts [cohomologyDimension, Module.finrank_zero_of_subsingleton]
  · simp -congrConsts

end PiExponentSeshadri.Geometry

end

end OAI

end Source033_004

-- Source: OAI.NumberTheory.PiExponent.Approximation.SerrePowerDescent
section Source033_005


namespace OAI

namespace PiExponent.GeometrySupport.SerrePowerDescent
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open PiExponentSeshadri.Geometry

variable {X : Scheme.{0}}

theorem ext_zero_of_iso {M N : X.Modules} (e : M ≅ N) (q : ℕ)
    (h : ∀ x : Ext.{1} (structureSheaf X) M q, x = 0) :
    ∀ x : Ext.{1} (structureSheaf X) N q, x = 0 := by
  let E := (extFunctorObj (structureSheaf X) q).mapIso e
  intro x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso E.hom).surjective x
  exact (congrArg E.hom (h y)).trans E.hom.hom.map_zero

-- Explicit recursor for the local declaration rules.
noncomputable def moduleTwistLineIso {L N : LineBundle X} (e : L.sheaf ≅ N.sheaf) (M : X.Modules) :
    ∀ n : ℕ, (moduleTwistFunctor L n).obj M ≅ (moduleTwistFunctor N n).obj M :=
  Nat.rec (Iso.refl M) (fun _ ih => moduleTensorIso ih e)

theorem eventual_twist_ext_zero_of_lineIso {L N : LineBundle X}
    (e : L.sheaf ≅ N.sheaf) (M : X.Modules)
    (hN : ∃ B, ∀ n, B ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (structureSheaf X) ((moduleTwistFunctor N n).obj M) q, x = 0) :
    ∃ B, ∀ n, B ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (structureSheaf X) ((moduleTwistFunctor L n).obj M) q, x = 0 := by
  obtain ⟨B, hB⟩ := hN
  refine ⟨B, fun n hn q hq => ?_⟩
  exact ext_zero_of_iso (moduleTwistLineIso e M n).symm q (hB n hn q hq)

def residueTwistIso (L : LineBundle X) (M : X.Modules) (d n r : ℕ) :
    (moduleTwistFunctor (L.pow d) n).obj ((moduleTwistFunctor L r).obj M) ≅
      (moduleTwistFunctor L (d * n + r)).obj M :=
  moduleTwistPowerMulIso L ((moduleTwistFunctor L r).obj M) d n ≪≫
    eqToIso (by
      rw [Nat.add_comm (d * n) r, moduleTwistFunctor_add]
      rfl)

theorem eventual_twist_ext_zero_of_power (L : LineBundle X) (d : ℕ) (hd : 0 < d)
    (hpower : ∀ (A : X.Modules) [A.IsFinitePresentation],
      ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
        ∀ x : Ext.{1} (structureSheaf X) ((moduleTwistFunctor (L.pow d) n).obj A) q,
          x = 0)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (structureSheaf X) ((moduleTwistFunctor L n).obj M) q,
        x = 0 := by
  classical
  have hresidue (r : Fin d) : ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor (L.pow d) n).obj ((moduleTwistFunctor L r.val).obj M)) q,
        x = 0 := by
    let : ((moduleTwistFunctor L r.val).obj M).IsFinitePresentation :=
      FiniteGlobalPresentation.moduleTwist_isFinitePresentation L r.val M
    exact hpower ((moduleTwistFunctor L r.val).obj M)
  choose N hN using hresidue
  let B : ℕ := Finset.univ.sup N
  refine ⟨d * B, ?_⟩
  intro n hn q hq
  let r : Fin d := ⟨n % d, Nat.mod_lt n hd⟩
  have hNB : N r ≤ B := Finset.le_sup (Finset.mem_univ r)
  have hBn : B ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by
    simpa -congrConsts only [Nat.mul_comm] using hn)
  have he : d * (n / d) + r.val = n := Nat.div_add_mod n d
  let e := residueTwistIso L M d (n / d) r.val ≪≫
    eqToIso (congrArg (fun a => (moduleTwistFunctor L a).obj M) he)
  exact ext_zero_of_iso e q (hN r (n / d) (hNB.trans hBn) q hq)

end
end PiExponent.GeometrySupport.SerrePowerDescent

end OAI

end Source033_005

-- Source: OAI.NumberTheory.PiExponent.Approximation.FrameSubopensCoherence
section Source033_006


namespace OAI

namespace PiExponentSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X : Scheme} {M : X.Modules} {U V W : X.Opens}

lemma restrictOpenFrame_app (h : V ≤ U) (e : M.restrict U.ι ≅ O U.toScheme)
    (A : V.toScheme.Opens) (x : Γ(M.restrict V.ι,A)) :
    (restrictOpenFrame h e).hom.app A x =
      X.presheaf.map (homOfLE (show V.ι ''ᵁ A ≤ U.ι ''ᵁ (X.homOfLE h ''ᵁ A) from by
        simp -congrConsts [← Scheme.Hom.comp_image])).op
        (e.hom.app (X.homOfLE h ''ᵁ A)
          (M.presheaf.map (homOfLE
            (show U.ι ''ᵁ (X.homOfLE h ''ᵁ A) ≤ V.ι ''ᵁ A from by
              simp -congrConsts [← Scheme.Hom.comp_image])).op x)) := by
  simp -congrConsts only [restrictOpenFrame, Iso.trans_hom, Iso.symm_hom,
    Scheme.Modules.Hom.comp_app, Iso.app_inv, Iso.app_hom,
    Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app]
  change ((X.homOfLE h).appIso A).hom (e.hom.app (X.homOfLE h ''ᵁ A)
    ((M.presheaf.map _ ≫ M.presheaf.map _) x)) = _
  simp -congrConsts only [Scheme.Hom.appIso_hom', Scheme.homOfLE_appLE]
  erw [← Functor.map_comp]
  rfl

lemma restrictOpenFrame_trans (h : W ≤ V) (k : V ≤ U)
    (e : M.restrict U.ι ≅ O U.toScheme) :
    restrictOpenFrame h (restrictOpenFrame k e) = restrictOpenFrame (h.trans k) e := by
  apply Iso.ext
  ext A x
  have hh := restrictOpenFrame_app h (restrictOpenFrame k e) A x
  let y := M.presheaf.map (homOfLE
    (show V.ι ''ᵁ (X.homOfLE h ''ᵁ A) ≤ W.ι ''ᵁ A from by
      simp -congrConsts [← Scheme.Hom.comp_image])).op x
  have hk := restrictOpenFrame_app k e (X.homOfLE h ''ᵁ A) y
  have hhk := congrArg (X.presheaf.map (homOfLE
    (show W.ι ''ᵁ A ≤ V.ι ''ᵁ (X.homOfLE h ''ᵁ A) from by
      simp -congrConsts [← Scheme.Hom.comp_image])).op) hk
  have hc := restrictOpenFrame_app (h.trans k) e A x
  refine hh.trans (hhk.trans (Eq.trans ?_ hc.symm))
  change (X.presheaf.map _ ≫ X.presheaf.map _)
    (e.hom.app (X.homOfLE k ''ᵁ (X.homOfLE h ''ᵁ A))
      ((M.presheaf.map _ ≫ M.presheaf.map _) x)) =
    X.presheaf.map _ (e.hom.app (X.homOfLE (h.trans k) ''ᵁ A)
      (M.presheaf.map _ x))
  erw [← Functor.map_comp, ← Functor.map_comp]
  let B := X.homOfLE k ''ᵁ (X.homOfLE h ''ᵁ A)
  let C := X.homOfLE (h.trans k) ''ᵁ A
  have hA : C ≤ B := by
    simp -congrConsts only [B, C, ← Scheme.Hom.comp_image, Scheme.homOfLE_homOfLE]
    exact le_rfl
  have hB : U.ι ''ᵁ B ≤ W.ι ''ᵁ A := by
    simp -congrConsts [B, ← Scheme.Hom.comp_image]
  have hC : W.ι ''ᵁ A ≤ U.ι ''ᵁ C := by
    simp -congrConsts [C, ← Scheme.Hom.comp_image]
  have hn := CategoryTheory.congr_fun
    (e.hom.mapPresheaf.naturality (homOfLE hA).op)
    (M.presheaf.map (homOfLE hB).op x)
  change e.hom.app C ((M.restrict U.ι).presheaf.map (homOfLE hA).op
    (M.presheaf.map (homOfLE hB).op x)) =
    U.toScheme.presheaf.map (homOfLE hA).op
      (e.hom.app B (M.presheaf.map (homOfLE hB).op x)) at hn
  refine Eq.trans ?_ (Eq.trans (congrArg (X.presheaf.map (homOfLE hC).op) hn).symm ?_)
  · change X.presheaf.map _ (e.hom.app B (M.presheaf.map _ x)) =
      (X.presheaf.map _ ≫ X.presheaf.map _) (e.hom.app B (M.presheaf.map _ x))
    erw [← Functor.map_comp]
    rfl
  · apply congrArg (X.presheaf.map (homOfLE hC).op)
    apply congrArg (e.hom.app C)
    change (M.presheaf.map _ ≫ M.presheaf.map _) x = M.presheaf.map _ x
    erw [← Functor.map_comp]
    rfl
end
end PiExponentSeshadri.Frames

end OAI

end Source033_006

-- Source: OAI.NumberTheory.PiExponent.Polynomials.FrameCoefficientLaws
section Source033_007


namespace OAI

namespace PiExponentSeshadri.ProjectiveChartSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque RestrictionCohomology Frames
variable {X : Scheme} (U : X.Opens) (M : X.Modules)

lemma framedCoefficientsEquiv_smul
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (a : Γ(X,U)) (s : Γ(M,U)) :
    framedCoefficientsEquiv U M e (a • s) =
      a * framedCoefficientsEquiv U M e s := by
  have hs : (restrictionSectionsIso U M).inv (a • s) =
      U.topIso.inv a • (restrictionSectionsIso U M).inv s := by
    change M.presheaf.map (eqToHom U.ι_image_top).op (a • s) =
      (U.ι.appIso ⊤).inv (U.topIso.inv a) •
        M.presheaf.map (eqToHom U.ι_image_top).op s
    rw [M.map_smul, U.ι_appIso]
    rfl
  change U.topIso.hom (e.hom.app ⊤ ((restrictionSectionsIso U M).inv (a • s))) =
    a * U.topIso.hom (e.hom.app ⊤ ((restrictionSectionsIso U M).inv s))
  rw [hs, e.hom.app_smul]
  change U.topIso.hom (U.topIso.inv a * _) = _
  erw [map_mul]
  erw [Iso.inv_hom_id_apply]

lemma framedCoefficientsEquiv_change
    (e f : M.restrict U.ι ≅ structureSheaf U.toScheme) (s : Γ(M,U)) :
    framedCoefficientsEquiv U M f s =
      U.topIso.hom (frameChange e f : Γ(U.toScheme,⊤)) *
        framedCoefficientsEquiv U M e s := by
  let t := (restrictionSectionsIso U M).inv s
  have he : e.inv.app ⊤ (e.hom.app ⊤ t) = t := by
    exact congrArg (fun q => q.app ⊤ t) e.hom_inv_id
  have h := end_apply (e.inv ≫ f.hom) ⊤ (e.hom.app ⊤ t)
  change f.hom.app ⊤ (e.inv.app ⊤ (e.hom.app ⊤ t)) =
    (show Γ(U.toScheme,⊤) from e.hom.app ⊤ t) *
      (frameChange e f : Γ(U.toScheme,⊤)) at h
  rw [he, mul_comm] at h
  change U.topIso.hom (f.hom.app ⊤ t) =
    U.topIso.hom (frameChange e f : Γ(U.toScheme,⊤)) * U.topIso.hom (e.hom.app ⊤ t)
  rw [h, map_mul]

end
end PiExponentSeshadri.ProjectiveChartSections

end OAI

end Source033_007

-- Source: OAI.NumberTheory.PiExponent.Geometry.LineBundleFrameCocycle
section Source033_008


namespace OAI

namespace PiExponentSeshadri.LineBundleFrameCocycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentSeshadri.ProjectiveChartSections

variable {X : Scheme} {ι : Type} (M : X.Modules) (U : ι → X.Opens)
  (e : ∀ i, M.restrict (U i).ι ≅ structureSheaf (U i).toScheme)

abbrev frame (i : ι) (W : X.Opens) (hi : W ≤ U i) := restrictOpenFrame hi (e i)

abbrev coeff (i : ι) (W : X.Opens) (hi : W ≤ U i) :=
  framedCoefficientsEquiv W M (frame M U e i W hi)

lemma coeff_restrict {V W : X.Opens} (h : V ≤ W) (i : ι) (hi : W ≤ U i)
    (s : Γ(M,W)) :
    coeff M U e i V (h.trans hi) (M.presheaf.map (homOfLE h).op s) =
      X.presheaf.map (homOfLE h).op (coeff M U e i W hi s) := by
  change framedCoefficientsEquiv V M (restrictOpenFrame (h.trans hi) (e i)) _ = _
  rw [← restrictOpenFrame_trans h hi (e i)]
  exact framedCoefficientsEquiv_restrict M h _ s

def transition (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) : Γ(X,W)ˣ :=
  Units.map W.topIso.hom.hom.toMonoidHom
    (frameChange (frame M U e j W hj) (frame M U e i W hi))

lemma coeff_change (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j)
    (s : Γ(M,W)) :
    coeff M U e i W hi s = (transition M U e i j W hi hj : Γ(X,W)) *
      coeff M U e j W hj s := by
  exact framedCoefficientsEquiv_change W M (frame M U e j W hj) (frame M U e i W hi) s

def ofFrames : LineBundleGluing.Cocycle U where
  transition := transition M U e
  restriction i j {V W} h hi hj := by
    let s := (coeff M U e j W hj).symm 1
    have hj1 : coeff M U e j W hj s = (1 : Γ(X,W)) :=
      (coeff M U e j W hj).apply_symm_apply 1
    have hi1 : coeff M U e i W hi s = (transition M U e i j W hi hj : Γ(X,W)) := by
      rw [coeff_change M U e i j W hi hj, hj1, mul_one]
    have hjV : coeff M U e j V (h.trans hj) (M.presheaf.map (homOfLE h).op s) = 1 := by
      rw [coeff_restrict M U e h j hj, hj1]
      exact map_one (X.presheaf.map (homOfLE h).op).hom
    calc
      _ = X.presheaf.map (homOfLE h).op (coeff M U e i W hi s) := congrArg _ hi1.symm
      _ = coeff M U e i V (h.trans hi) (M.presheaf.map (homOfLE h).op s) :=
        (coeff_restrict M U e h i hi s).symm
      _ = _ := by rw [coeff_change M U e i j V (h.trans hi) (h.trans hj), hjV, mul_one]
  identity i W hi := by
    apply Units.ext
    change W.topIso.hom (endValue ((frame M U e i W hi).inv ≫
      (frame M U e i W hi).hom)) = 1
    simp -congrConsts
  cocycle i j k W hi hj hk := by
    apply Units.ext
    change W.topIso.hom (endValue ((frame M U e j W hj).inv ≫
      (frame M U e i W hi).hom)) *
      W.topIso.hom (endValue ((frame M U e k W hk).inv ≫
        (frame M U e j W hj).hom)) =
      W.topIso.hom (endValue ((frame M U e k W hk).inv ≫
        (frame M U e i W hi).hom))
    rw [← map_mul, mul_comm, ← endValue_comp]
    simp -congrConsts

def toSections (V : X.Opens) (s : Γ(M,V)) : LineBundleGluing.sections (ofFrames M U e) V :=
  ⟨fun p => coeff M U e p.1 p.2.val p.2.property.2
    (M.presheaf.map (homOfLE p.2.property.1).op s), by
    constructor
    · intro i W W' hW hi h
      change X.presheaf.map (homOfLE h).op
        (coeff M U e i W hi (M.presheaf.map (homOfLE hW).op s)) = _
      rw [← coeff_restrict]
      congr 1
      change (M.presheaf.map _ ≫ M.presheaf.map _) s = _
      rw [← Functor.map_comp]
      rfl
    · intro i j W hW hi hj
      exact coeff_change M U e i j W hi hj _⟩

lemma chartEquiv_toSections (i : ι) (V : X.Opens) (hi : V ≤ U i) (s : Γ(M,V)) :
    LineBundleGluing.chartEquiv (ofFrames M U e) i hi (toSections M U e V s) =
      coeff M U e i V hi s := by
  change coeff M U e i V hi (M.presheaf.map (homOfLE (le_refl V)).op s) = _
  simp -congrConsts

lemma toSections_bijective (i : ι) (V : X.Opens) (hi : V ≤ U i) :
    Function.Bijective (toSections M U e V) := by
  constructor
  · intro s t h
    apply (coeff M U e i V hi).injective
    simpa -congrConsts only [chartEquiv_toSections] using
      congrArg (LineBundleGluing.chartEquiv (ofFrames M U e) i hi) h
  · intro t
    refine ⟨(coeff M U e i V hi).symm
      (LineBundleGluing.chartEquiv (ofFrames M U e) i hi t), ?_⟩
    apply (LineBundleGluing.chartEquiv (ofFrames M U e) i hi).injective
    rw [chartEquiv_toSections, AddEquiv.apply_symm_apply]

def presheafHom : M.val ⟶ LineBundleGluing.presheaf (ofFrames M U e) where
  app V := ModuleCat.ofHom
    (X := M.val.obj V)
    (Y := (LineBundleGluing.presheaf (ofFrames M U e)).obj V)
    { toFun := toSections M U e V.unop
      map_add' := by
        intro s t
        apply Subtype.ext
        funext p
        change coeff M U e p.1 p.2.val p.2.property.2
          (M.presheaf.map (homOfLE p.2.property.1).op (s + t)) = _
        erw [map_add]
        exact map_add _ _ _
      map_smul' := by
        intro a s
        apply Subtype.ext
        funext p
        change coeff M U e p.1 p.2.val p.2.property.2
          (M.presheaf.map (homOfLE p.2.property.1).op (a • s)) =
          X.presheaf.map (homOfLE p.2.property.1).op a *
            coeff M U e p.1 p.2.val p.2.property.2
              (M.presheaf.map (homOfLE p.2.property.1).op s)
        erw [M.map_smul]
        exact framedCoefficientsEquiv_smul _ _ _ _ _ }
  naturality {V W} f := by
    ext s
    apply Subtype.ext
    funext p
    change coeff M U e p.1 p.2.val p.2.property.2
      (M.presheaf.map (homOfLE p.2.property.1).op (M.presheaf.map f s)) =
      coeff M U e p.1 p.2.val p.2.property.2 (M.presheaf.map _ s)
    congr 1
    change (M.presheaf.map _ ≫ M.presheaf.map _) s = _
    rw [← Functor.map_comp]
    rfl

lemma restrict_presheafHom_isIso (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map (presheafHom M U e)) := by
  let f := (modulePresheafRestrict (U i).ι).map (presheafHom M U e)
  have (V : (U i).toScheme.Opensᵒᵖ) : IsIso (f.app V) := by
    apply (ConcreteCategory.isIso_iff_bijective (f.app V)).mpr
    exact toSections_bijective M U e i ((U i).ι ''ᵁ V.unop) ((U i).ι_image_le V.unop)
  let a := PresheafOfModules.isoMk (fun V => asIso (f.app V))
    (fun {_ _} k => f.naturality k)
  change IsIso a.hom
  infer_instance

lemma sheafification_presheafHom_isIso (hcover : ⊤ ≤ ⨆ i, U i) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (presheafHom M U e)) := by
  apply SectionOpens.isIso_of_locally_isIso
  intro x
  have hx : x ∈ ⨆ i, U i := hcover (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨U i, hi, ?_⟩
  let := restrict_presheafHom_isIso M U e i
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict (U i).ι)
    (presheafHom M U e)).mpr
  change IsIso ((PresheafOfModules.sheafification (𝟙 (U i).toScheme.ringCatSheaf.obj)).map
    ((modulePresheafRestrict (U i).ι).map (presheafHom M U e)))
  infer_instance

def isoSheaf (hcover : ⊤ ≤ ⨆ i, U i) :
    M ≅ LineBundleGluing.sheaf (ofFrames M U e) := by
  letI := sheafification_presheafHom_isIso M U e hcover
  exact ((asIso (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).counit).app M).symm ≪≫
    @asIso _ _ _ _
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (presheafHom M U e))
      (sheafification_presheafHom_isIso M U e hcover)

end
end PiExponentSeshadri.LineBundleFrameCocycle

end OAI

end Source033_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.CoordinateFrameIdentification
section Source033_009


namespace OAI

namespace PiExponentSeshadri.LineBundleFrameCocycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme} {ι : Type} {U : ι → X.Opens}

lemma cocycle_ext {c d : LineBundleGluing.Cocycle U}
    (h : c.transition = d.transition) : c = d := by
  cases c
  cases d
  cases h
  rfl

def isoOfCoordinateCoefficients (M N : X.Modules)
    (e : ∀ i, M.restrict (U i).ι ≅ O (U i).toScheme)
    (f : ∀ i, N.restrict (U i).ι ≅ O (U i).toScheme)
    (s : ι → (O X ⟶ M)) (t : ι → (O X ⟶ N))
    (hnorm : ∀ i, coefficient (e i) (restrictSection (U i).ι (s i)) = 1)
    (hcoeff : ∀ i j, coefficient (f i) (restrictSection (U i).ι (t j)) =
      coefficient (e i) (restrictSection (U i).ι (s j)))
    (hcover : ⊤ ≤ ⨆ i, U i) : M ≅ N := by
  have hnorm' (i : ι) : coefficient (f i) (restrictSection (U i).ι (t i)) = 1 :=
    (hcoeff i i).trans (hnorm i)
  have hc : ofFrames M U e = ofFrames N U f := by
    apply cocycle_ext
    funext i j W hi hj
    apply Units.ext
    change W.topIso.hom
      (frameChange (restrictOpenFrame hj (e j)) (restrictOpenFrame hi (e i)) : Γ(W.toScheme,⊤)) =
      W.topIso.hom
        (frameChange (restrictOpenFrame hj (f j)) (restrictOpenFrame hi (f i)) : Γ(W.toScheme,⊤))
    rw [frameChange_restrictOpenFrame hj hi (e j) (e i) (s j) (hnorm j),
      frameChange_restrictOpenFrame hj hi (f j) (f i) (t j) (hnorm' j), hcoeff i j]
  exact isoSheaf M U e hcover ≪≫ eqToIso (congrArg LineBundleGluing.sheaf hc) ≪≫
    (isoSheaf N U f hcover).symm

end
end PiExponentSeshadri.LineBundleFrameCocycle

end OAI

end Source033_009

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateChartMap
section Source033_010


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K]
variable {M : X.Modules} (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ M))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)

def coordinateChartMap (i : σ) : (SectionOpens.isoOpen (s i)).toScheme ⟶
    (PiExponent.ProjectiveO1.coordinateOpen (R := K) i).toScheme :=
  (X.isoOfEq (sectionsMorphism_preimage k s hc i).symm).hom ≫
    (sectionsMorphism k s hc ∣_ PiExponent.ProjectiveO1.coordinateOpen i)

lemma coordinateChartMap_factor (i : σ) :
    coordinateChartMap k s hc i ≫ (PiExponent.ProjectiveO1.coordinateOpen (R := K) i).ι =
      (SectionOpens.isoOpen (s i)).ι ≫ sectionsMorphism k s hc := by
  simp -congrConsts only [coordinateChartMap, Category.assoc, morphismRestrict_ι,
    Scheme.isoOfEq_hom_ι_assoc]

lemma coordinateChartMap_ratio (i j : σ) :
    (coordinateChartMap k s hc i).appTop
      (PiExponent.ProjectiveO1.chartRatios (R := K) i j) =
    coefficient (sectionFrame (s i))
      (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)) := by
  let g := coordinateChartMap k s hc i
  let a := Proj.basicOpenIsoSpec (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide)
  have hg : (SectionOpens.isoOpen (s i)).ι ≫ sectionsMorphism k s hc =
      (g ≫ a.hom) ≫ Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide) := by
    simpa -congrConsts only [Proj.awayι, a, Category.assoc, Iso.hom_inv_id_assoc] using
      (coordinateChartMap_factor k s hc i).symm
  have h := sectionFrame_coordinate i k s hc (g ≫ a.hom) hg j
  rw [Scheme.Hom.comp_appTop, ← Category.assoc,
    PiExponent.ProjectiveO1.coordinateOpen_pullback] at h
  change _ = g.appTop ((PiExponent.ProjectiveO1.coordinateOpen (R := K) i).topIso.inv
    (Proj.awayToSection (PolyGrade K σ) (MvPolynomial.X i) (chartCoordinate (R := K) i j))) at h
  rw [PiExponent.ProjectiveO1.awayToSection_coordinate] at h
  exact h.symm

end
end PiExponentSeshadri.Projective

end OAI

end Source033_010

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinatePullback
section Source033_011


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K]
variable {M : X.Modules} (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ M))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)

def coordinatePullbackModule : X.Modules :=
  (Scheme.Modules.pullback (sectionsMorphism k s hc)).obj
    (PiExponent.ProjectiveO1.lineBundle (R := K) (σ := σ)).sheaf

def coordinatePullbackSection (i : σ) : O X ⟶ coordinatePullbackModule k s hc :=
  pullbackSection (sectionsMorphism k s hc) (PiExponent.ProjectiveO1.coordinateSection i)

def coordinatePullbackFrame (i : σ) :
    (coordinatePullbackModule k s hc).restrict (SectionOpens.isoOpen (s i)).ι ≅
      O (SectionOpens.isoOpen (s i)).toScheme :=
  restrictedPullbackFrame (sectionsMorphism k s hc)
    (PiExponent.ProjectiveO1.coordinateOpen i) (SectionOpens.isoOpen (s i))
    (coordinateChartMap k s hc i) (coordinateChartMap_factor k s hc i).symm
    (LineBundleGluing.openFrame PiExponent.ProjectiveO1.coordinateCocycle i
      (PiExponent.ProjectiveO1.coordinateOpen i) le_rfl)

lemma coordinatePullbackFrame_coefficient (i j : σ) :
    coefficient (coordinatePullbackFrame k s hc i)
      (restrictSection (SectionOpens.isoOpen (s i)).ι (coordinatePullbackSection k s hc j)) =
    coefficient (sectionFrame (s i))
      (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)) := by
  have h := restrictedPullbackFrame_coefficient (sectionsMorphism k s hc)
    (PiExponent.ProjectiveO1.coordinateOpen i) (SectionOpens.isoOpen (s i))
    (coordinateChartMap k s hc i) (coordinateChartMap_factor k s hc i).symm
    (LineBundleGluing.openFrame PiExponent.ProjectiveO1.coordinateCocycle i
      (PiExponent.ProjectiveO1.coordinateOpen i) le_rfl)
    (PiExponent.ProjectiveO1.coordinateSection j)
  change coefficient (coordinatePullbackFrame k s hc i)
      (restrictSection (SectionOpens.isoOpen (s i)).ι (coordinatePullbackSection k s hc j)) = _ at h
  rw [PiExponent.ProjectiveO1.coordinateSection_coefficient_eq] at h
  exact h.trans (coordinateChartMap_ratio k s hc i j)

attribute [local irreducible] coordinatePullbackModule coordinatePullbackFrame coordinatePullbackSection

def coordinatePullbackIso : M ≅ coordinatePullbackModule k s hc :=
  LineBundleFrameCocycle.isoOfCoordinateCoefficients M (coordinatePullbackModule k s hc)
    (fun i => sectionFrame (s i)) (coordinatePullbackFrame k s hc)
    s (coordinatePullbackSection k s hc) (fun i => sectionFrame_normalized (s i))
    (coordinatePullbackFrame_coefficient k s hc) (by rw [hc])

def coordinateLineBundlePullbackIso (L : LineBundle X)
    (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ L.sheaf))
    (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤) :
    L.sheaf ≅ ((PiExponent.ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback
      (sectionsMorphism k s hc)).sheaf := by
  simpa -congrConsts only [coordinatePullbackModule, LineBundle.pullback] using coordinatePullbackIso k s hc

end
end PiExponentSeshadri.Projective

end OAI

end Source033_011

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedImmersionSerreTransfer
section Source033_012


namespace OAI

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite
open PiExponentSeshadri.FlasqueCohomology

namespace PiExponent.ClosedImmersionSerreTransfer

universe u
private abbrev opPacked_Source033_012_schemeUnit (Z : Scheme.{u}) : Z.Modules :=
  SheafOfModules.unit Z.ringCatSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def structureMap : opPacked_Source033_012_schemeUnit Y ⟶
    (Scheme.Modules.pushforward f).obj (opPacked_Source033_012_schemeUnit X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

lemma globalHom_push (M : X.Modules) (g : opPacked_Source033_012_schemeUnit X ⟶ M) :
    globalHomEquiv Y.ringCatSheaf ((Scheme.Modules.pushforward f).obj M)
      (structureMap f ≫ (Scheme.Modules.pushforward f).map g) =
    globalHomEquiv X.ringCatSheaf M g := by
  change (g.val.app (op ⊤)) ((f.app ⊤) 1) = (g.val.app (op ⊤)) (1 : Γ(X,⊤))
  rw [map_one]
  rfl

lemma globalHom_push_bijective (M : X.Modules) :
    Function.Bijective (fun g : opPacked_Source033_012_schemeUnit X ⟶ M =>
      structureMap f ≫ (Scheme.Modules.pushforward f).map g) := by
  constructor
  · intro a b h
    apply (globalHomEquiv X.ringCatSheaf M).injective
    exact (globalHom_push f M a).symm.trans
      ((congrArg (globalHomEquiv Y.ringCatSheaf _) h).trans (globalHom_push f M b))
  · intro b
    obtain ⟨a, ha⟩ := (globalHomEquiv X.ringCatSheaf M).surjective
      (globalHomEquiv Y.ringCatSheaf ((Scheme.Modules.pushforward f).obj M) b)
    refine ⟨a, ?_⟩
    apply (globalHomEquiv Y.ringCatSheaf _).injective
    exact (globalHom_push f M a).trans ha

instance pushforward_flasque (M : X.Modules)
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)] :
    TopCat.Sheaf.IsFlasque
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M)) :=
  TopCat.Sheaf.IsFlasque.pushforward_isFlasque
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) f.base

local instance : HasExt.{u+1} X.Modules := HasExt.standard _
local instance : HasExt.{u+1} Y.Modules := HasExt.standard _

variable [PreservesFiniteColimits (Scheme.Modules.pushforward f)]

def cohomologyMap (M : X.Modules) (n : ℕ) :
    Ext.{u+1} (C := X.Modules) (opPacked_Source033_012_schemeUnit X) M n →+
      Ext.{u+1} (C := Y.Modules) (opPacked_Source033_012_schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n :=
  PiExponentSeshadri.ExtSectionComparison.mapFrom
    (Scheme.Modules.pushforward f) (structureMap f) M n

theorem cohomologyMap_bijective (M : X.Modules) (n : ℕ) :
    Function.Bijective (cohomologyMap f M n) := by
  let : EnoughInjectives X.Modules :=
    PiExponentSeshadri.ModuleGrothendieck.enoughInjectives X.ringCatSheaf
  apply PiExponentSeshadri.ExtSectionComparison.mapFrom_bijective
  · exact globalHom_push_bijective f
  · intro I hI q x
    let : Injective (C := SheafOfModules X.ringCatSheaf) I := hI
    let : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj I) :=
      PiExponentSeshadri.ModuleFlasque.injective_isFlasque X.ringCatSheaf I
    exact flasque_ext_zero Y.ringCatSheaf q ((Scheme.Modules.pushforward f).obj I) x

def cohomologyEquiv (M : X.Modules) (n : ℕ) :
    Ext.{u+1} (C := X.Modules) (opPacked_Source033_012_schemeUnit X) M n ≃+
      Ext.{u+1} (C := Y.Modules) (opPacked_Source033_012_schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n :=
  AddEquiv.ofBijective (cohomologyMap f M n) (cohomologyMap_bijective f M n)

theorem ext_zero_iff (M : X.Modules) (n : ℕ) :
    (∀ x : Ext.{u+1} (C := X.Modules) (opPacked_Source033_012_schemeUnit X) M n, x = 0) ↔
      (∀ x : Ext.{u+1} (C := Y.Modules) (opPacked_Source033_012_schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n, x = 0) := by
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := (cohomologyEquiv f M n).surjective x
    rw [h y, map_zero]
  · intro h x
    apply (cohomologyEquiv f M n).injective
    rw [map_zero]
    exact h _

def closedCohomologyEquiv {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsClosedImmersion f] (M : X.Modules) (n : ℕ) :
    Ext.{1} (C := X.Modules) (opPacked_Source033_012_schemeUnit X) M n ≃+
      Ext.{1} (C := Y.Modules) (opPacked_Source033_012_schemeUnit Y)
        ((Scheme.Modules.pushforward f).obj M) n :=
  cohomologyEquiv f M n

end PiExponent.ClosedImmersionSerreTransfer

end

end OAI

end Source033_012

-- Source: OAI.NumberTheory.PiExponent.Approximation.ProjectionFormula
section Source033_013


namespace OAI

namespace PiExponent.ProjectionFormula
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.TensorPure
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

def hom (M : X.Modules) (L : Y.Modules) :
    moduleTensor Y ((Scheme.Modules.pushforward f).obj M) L ⟶
      (Scheme.Modules.pushforward f).obj
        (moduleTensor X M ((Scheme.Modules.pullback f).obj L)) :=
  moduleTensorMap (𝟙 _) ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L) ≫
    PiExponentSeshadri.PushforwardTensor.hom f _ _

lemma hom_pure (M : X.Modules) (L : Y.Modules) (U : Y.Opens)
    (m : M.val.obj (op (f ⁻¹ᵁ U))) (s : L.val.obj (op U)) :
    (hom f M L).app U (pure ((Scheme.Modules.pushforward f).obj M) L U m s) =
      pure M ((Scheme.Modules.pullback f).obj L) (f ⁻¹ᵁ U) m
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s) := by
  have ht := map_pure (𝟙 ((Scheme.Modules.pushforward f).obj M))
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L) U m s
  have hp := PiExponentSeshadri.PushforwardTensor.hom_pure f M
    ((Scheme.Modules.pullback f).obj L) U m
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s)
  exact (congrArg (fun z => (PiExponentSeshadri.PushforwardTensor.hom f M
    ((Scheme.Modules.pullback f).obj L)).app U z) ht).trans hp

@[reassoc] lemma naturality {M N : X.Modules} {L K : Y.Modules}
    (a : M ⟶ N) (b : L ⟶ K) :
    moduleTensorMap ((Scheme.Modules.pushforward f).map a) b ≫ hom f N K =
      hom f M L ≫ (Scheme.Modules.pushforward f).map
        (moduleTensorMap a ((Scheme.Modules.pullback f).map b)) := by
  unfold hom
  rw [← Category.assoc, ← moduleTensorMap_comp]
  rw [Category.comp_id, ← (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality]
  have ht := moduleTensorMap_comp (𝟙 _) ((Scheme.Modules.pushforward f).map a)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L)
    ((Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map b))
  simp -congrConsts only [Category.id_comp] at ht
  rw [ht, Category.assoc, PiExponentSeshadri.PushforwardTensor.naturality]
  simp -congrConsts only [Category.assoc]

lemma pullback_unit_apply (U : Y.Opens) (a : Γ(Y,U)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (structureSheaf Y)).app U a) =
    (f.app U) a := by
  have hu := congrArg (fun q => q.app U a) (pullbackUnit_adjunction f)
  exact hu

lemma unit_compatibility (M : X.Modules) :
    hom f M (structureSheaf Y) ≫
      (Scheme.Modules.pushforward f).map
        (moduleTensorMap (𝟙 M) (pullbackUnitIso f).hom ≫ (moduleTensorRightUnit M).hom) =
      (moduleTensorRightUnit ((Scheme.Modules.pushforward f).obj M)).hom := by
  apply PiExponentSeshadri.TensorPure.hom_ext
  intro U m a
  change Γ(M, f ⁻¹ᵁ U) at m
  change Γ(Y,U) at a
  let b : ((Scheme.Modules.pullback f).obj (structureSheaf Y)).val.obj (op (f ⁻¹ᵁ U)) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (structureSheaf Y)).app U a
  have hp := hom_pure f M (structureSheaf Y) U m a
  have ht := map_pure (𝟙 M) (pullbackUnitIso f).hom (f ⁻¹ᵁ U) m b
  have hu := right_unit_pure M (f ⁻¹ᵁ U) m ((pullbackUnitIso f).hom.app (f ⁻¹ᵁ U) b)
  have hv := right_unit_pure ((Scheme.Modules.pushforward f).obj M) U m a
  have hs := congrArg (fun r : Γ(X, f ⁻¹ᵁ U) => r • m) (pullback_unit_apply f U a)
  exact (congrArg (fun z => (moduleTensorRightUnit M).hom.app (f ⁻¹ᵁ U)
    ((moduleTensorMap (𝟙 M) (pullbackUnitIso f).hom).app (f ⁻¹ᵁ U) z)) hp).trans
    ((congrArg (fun z => (moduleTensorRightUnit M).hom.app (f ⁻¹ᵁ U) z) ht).trans
      (hu.trans (hs.trans hv.symm)))

instance unit_isIso (M : X.Modules) : IsIso (hom f M (structureSheaf Y)) := by
  let e : moduleTensor X M ((Scheme.Modules.pullback f).obj (structureSheaf Y)) ≅ M :=
    moduleTensorIso (Iso.refl M) (pullbackUnitIso f) ≪≫ moduleTensorRightUnit M
  have hi : IsIso (hom f M (structureSheaf Y) ≫
      (Scheme.Modules.pushforward f).map
        (moduleTensorMap (𝟙 M) (pullbackUnitIso f).hom ≫ (moduleTensorRightUnit M).hom)) := by
    rw [unit_compatibility]
    infer_instance
  exact (isIso_comp_right_iff (C := Y.Modules) (hom f M (structureSheaf Y))
    ((Scheme.Modules.pushforward f).mapIso e).hom).mp hi

lemma framed_isIso (M : X.Modules) (L : Y.Modules) (e : L ≅ structureSheaf Y) :
    IsIso (hom f M L) := by
  have hn := naturality f (𝟙 M) e.hom
  have hi : IsIso (moduleTensorMap ((Scheme.Modules.pushforward f).map (𝟙 M)) e.hom ≫
      hom f M (structureSheaf Y)) := by
    infer_instance
  have hj : IsIso (hom f M L ≫ (Scheme.Modules.pushforward f).map
      (moduleTensorMap (𝟙 M) ((Scheme.Modules.pullback f).map e.hom))) := by
    rw [← hn]
    exact hi
  exact (isIso_comp_right_iff _ _).mp hj

lemma restrict_compatibility (U : Y.Opens) (M : X.Modules) (L : Y.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).map (hom f M L) ≫
      (PiExponentSeshadri.OpenBaseChange.iso f U
        (moduleTensor X M ((Scheme.Modules.pullback f).obj L))).hom ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map
        (moduleTensorRestrict (f ⁻¹ᵁ U) M ((Scheme.Modules.pullback f).obj L)).hom =
    (moduleTensorRestrict U ((Scheme.Modules.pushforward f).obj M) L).hom ≫
      moduleTensorMap (PiExponentSeshadri.OpenBaseChange.iso f U M).hom (𝟙 _) ≫
      hom (f ∣_ U) (M.restrict (f ⁻¹ᵁ U).ι) (L.restrict U.ι) ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map
        (moduleTensorMap (𝟙 _) ((PiExponentSeshadri.OpenBaseChange.leftSquare f U).hom.app L)) := by
  unfold hom
  rw [Functor.map_comp]
  simp -congrConsts only [Category.assoc]
  rw [PiExponentSeshadri.OpenBaseChange.tensor_square]
  rw [← Category.assoc, ← Category.assoc]
  erw [PiExponentSeshadri.TensorPure.restrict_map U (𝟙 ((Scheme.Modules.pushforward f).obj M))
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L)]
  simp -congrConsts only [Category.assoc]
  rw [← moduleTensorMap_comp_assoc]
  erw [(Scheme.Modules.restrictFunctor U.ι).map_id]
  rw [Category.id_comp, PiExponentSeshadri.OpenBaseChange.unit_compatibility]
  have ht := moduleTensorMap_comp
    (PiExponentSeshadri.OpenBaseChange.iso f U M).hom (𝟙 _)
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app (L.restrict U.ι))
    ((Scheme.Modules.pushforward (f ∣_ U)).map
      ((PiExponentSeshadri.OpenBaseChange.leftSquare f U).hom.app L))
  simp -congrConsts only [Category.comp_id] at ht
  rw [ht]
  simp -congrConsts only [Category.assoc]
  have hn := PiExponentSeshadri.PushforwardTensor.naturality (f ∣_ U)
    (𝟙 (M.restrict (f ⁻¹ᵁ U).ι))
    ((PiExponentSeshadri.OpenBaseChange.leftSquare f U).hom.app L)
  erw [(Scheme.Modules.pushforward (f ∣_ U)).map_id] at hn
  erw [hn]
  rw [← moduleTensorMap_comp_assoc, Category.comp_id, Category.id_comp]
  rfl

instance line_isIso (M : X.Modules) (L : LineBundle Y) : IsIso (hom f M L.sheaf) := by
  apply PiExponentSeshadri.SectionOpens.isIso_of_locally_isIso
  intro y
  obtain ⟨U, hy, ⟨e⟩⟩ := L.locallyRankOne y
  refine ⟨U, hy, ?_⟩
  let : IsIso (hom (f ∣_ U) (M.restrict (f ⁻¹ᵁ U).ι) (L.sheaf.restrict U.ι)) :=
    framed_isIso (f ∣_ U) _ _ e
  have hi : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (hom f M L.sheaf) ≫
      (PiExponentSeshadri.OpenBaseChange.iso f U
        (moduleTensor X M ((Scheme.Modules.pullback f).obj L.sheaf))).hom ≫
      (Scheme.Modules.pushforward (f ∣_ U)).map
        (moduleTensorRestrict (f ⁻¹ᵁ U) M ((Scheme.Modules.pullback f).obj L.sheaf)).hom) := by
    rw [restrict_compatibility]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp hi

def iso (M : X.Modules) (L : LineBundle Y) :
    moduleTensor Y ((Scheme.Modules.pushforward f).obj M) L.sheaf ≅
      (Scheme.Modules.pushforward f).obj (moduleTensor X M (L.pullback f).sheaf) :=
  @asIso Y.Modules _ _ _ (hom f M L.sheaf) (line_isIso f M L)

-- Explicit recursor for the local declaration rules.
noncomputable def twistIso (M : X.Modules) (L : LineBundle Y) : ∀ n : ℕ,
    (Scheme.Modules.pushforward f).obj ((moduleTwistFunctor (L.pullback f) n).obj M) ≅
      (moduleTwistFunctor L n).obj ((Scheme.Modules.pushforward f).obj M) :=
  Nat.rec (Iso.refl _) (fun n ih =>
    (iso f ((moduleTwistFunctor (L.pullback f) n).obj M) L).symm ≪≫
      moduleTensorIso ih (Iso.refl _))

end
end PiExponent.ProjectionFormula

end OAI

end Source033_013

-- Source: OAI.NumberTheory.PiExponent.Approximation.GlueGlobalGenerators
section Source033_014


namespace OAI

namespace PiExponent.GlueGlobalGenerators
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames

variable {X : Scheme.{u}} (M : X.Modules) {ι : Type u}
  (U : ι → X.Opens) (hcover : (⨆ i, U i) = ⊤)
  (σ : ∀ i, (M.restrict (U i).ι).GeneratingSections)
  (t : ∀ i, (σ i).I → GlobalSections X M)
  (ht : ∀ i j, restrictSection (U i).ι (t i j) =
    (M.restrict (U i).ι).unitHomEquiv.symm ((σ i).s j))

include hcover ht

theorem globalEvaluation_epi : Epi
    (M.freeHomEquiv.symm (fun ij : Σ i, (σ i).I => M.unitHomEquiv (t ij.1 ij.2))) := by
  let q := M.freeHomEquiv.symm (fun ij : Σ i, (σ i).I => M.unitHomEquiv (t ij.1 ij.2))
  have hq (i : ι) (j : (σ i).I) : SheafOfModules.ιFree ⟨i,j⟩ ≫ q = t i j := by
    erw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
    simp -congrConsts only [q, Equiv.apply_symm_apply]
    exact M.unitHomEquiv.symm_apply_apply (t i j)
  change Epi (C := X.Modules) q
  apply (Preadditive.epi_iff_cancel_zero (C := X.Modules) q).mpr
  intro N g hg
  have hz (i : ι) (j : (σ i).I) : t i j ≫ g = 0 := by
    erw [← hq i j, Category.assoc, hg, comp_zero]
  apply CoherentTwist.eq_zero_of_local
  intro x
  have hx : x ∈ ⨆ i, U i := by rw [hcover]; trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx
  refine ⟨U i,hxi,?_⟩
  apply (@cancel_epi _ _ _ _ _ (σ i).π (σ i).epi _ _).mp
  erw [comp_zero]
  apply (SheafOfModules.isColimitFreeCofan (σ i).I).hom_ext
  intro j
  change SheafOfModules.ιFree j.as ≫ ((σ i).π ≫
    (Scheme.Modules.restrictFunctor (U i).ι).map g) = SheafOfModules.ιFree j.as ≫ 0
  erw [comp_zero, ← Category.assoc,
    ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
  simp -congrConsts only [SheafOfModules.GeneratingSections.π, Equiv.apply_symm_apply]
  erw [← ht i j.as]
  let R : X.Modules ⥤ (U i).toScheme.Modules := Scheme.Modules.restrictFunctor (U i).ι
  let e : R.obj (O X) ≅ O (U i).toScheme := Scheme.Modules.restrictUnitIso (U i).ι
  change (e.inv ≫ R.map (t i j.as)) ≫ R.map g = 0
  erw [Category.assoc, ← Functor.map_comp, hz, Functor.map_zero, comp_zero]

def globalGenerators : M.GeneratingSections where
  I := Σ i, (σ i).I
  s ij := M.unitHomEquiv (t ij.1 ij.2)
  epi := globalEvaluation_epi M U hcover σ t ht

instance [Finite ι] [hσ : ∀ i, (σ i).IsFiniteType] :
    (globalGenerators M U hcover σ t ht).IsFiniteType where
  finite := by
    let (i : ι) : Finite (σ i).I := (hσ i).finite
    exact inferInstanceAs (Finite (Σ i, (σ i).I))

theorem exists_finite_global_generators [Finite ι] [∀ i, (σ i).IsFiniteType] :
    ∃ q : M.GeneratingSections, q.IsFiniteType :=
  ⟨globalGenerators M U hcover σ t ht, inferInstance⟩

end
end PiExponent.GlueGlobalGenerators

end OAI

end Source033_014

-- Source: OAI.NumberTheory.PiExponent.Ampleness.AmpleGlobalGeneration
section Source033_015


namespace OAI

namespace PiExponent.AmpleGlobalGeneration
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.CoherentAffineFinite
variable {X : Scheme.{0}}

theorem sectionMultiply_isIso_restrict (M : X.Modules) {L : X.Modules}
    (s : structureSheaf X ⟶ L) (U : X.Opens)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map s)] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (moduleSectionMultiplyRight M s)) := by
  let R := Scheme.Modules.restrictFunctor U.ι
  have h : IsIso (R.map (moduleTensorMap (𝟙 M) s)) := by
    apply (isIso_comp_right_iff _ (moduleTensorRestrict U M L).hom).mp
    rw [moduleTensorRestrict_natural]
    infer_instance
  change IsIso (R.map ((moduleTensorRightUnit M).inv ≫ moduleTensorMap (𝟙 M) s))
  rw [Functor.map_comp]
  infer_instance

theorem twistSection_isIso_restrict (L : LineBundle X)
    (s : structureSheaf X ⟶ L.sheaf) (M : X.Modules) (n : ℕ) :
    IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map
      ((moduleTwistSection L s n).app M)) := by
  have : IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map s) :=
    PiExponentSeshadri.SectionOpens.isIso_restrict_isoOpen s
  induction n with
  | zero => change IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map (𝟙 M)); infer_instance
  | succ n ih =>
    change IsIso ((Scheme.Modules.restrictFunctor (sectionOpen X s).ι).map
      (((moduleTwistSection L s n).app M) ≫
        moduleSectionMultiplyRight ((moduleTwistFunctor L n).obj M) s))
    rw [Functor.map_comp]
    have := sectionMultiply_isIso_restrict ((moduleTwistFunctor L n).obj M) s (sectionOpen X s)
    infer_instance

lemma openSectionEquiv_restrict_from_top (M : X.Modules) (U : X.Opens)
    (z : Γ(M,⊤)) :
    openSectionEquiv M U (restrictSection U.ι ((moduleSectionEquiv M).symm z)) =
      M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op z := by
  rw [openSectionEquiv_restrict]
  have h := section_value_natural ((moduleSectionEquiv M).symm z)
    (homOfLE (show U ≤ ⊤ from le_top))
  rw [← moduleSectionEquiv_apply, Equiv.apply_symm_apply] at h
  exact h.symm

lemma openSectionEquiv_postcomp {M N : X.Modules} (f : M ⟶ N) (U : X.Opens)
    (a : structureSheaf U.toScheme ⟶ M.restrict U.ι) :
    openSectionEquiv N U (a ≫ (Scheme.Modules.restrictFunctor U.ι).map f) =
      f.app U (openSectionEquiv M U a) := by
  change N.presheaf.map (eqToHom U.ι_image_top.symm).op
    (f.app (U.ι ''ᵁ ⊤) (a.app ⊤ (1 : Γ(U.toScheme,⊤)))) =
    f.app U (M.presheaf.map (eqToHom U.ι_image_top.symm).op
      (a.app ⊤ (1 : Γ(U.toScheme,⊤))))
  exact (congr($(f.mapPresheaf.naturality (eqToHom U.ι_image_top.symm).op)
    (a.app ⊤ (1 : Γ(U.toScheme,⊤))))).symm

theorem affine_local_generators (M : X.Modules) [M.IsFinitePresentation]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ σ : (M.restrict U.ι).GeneratingSections, σ.IsFiniteType := by
  have : IsAffine U.toScheme := hU
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  have := affine_sections_finite_of_localGenerators (M.restrict U.ι)
    ((locallyFinitelyGenerated_of_finitePresentation M).restrict U.ι)
  exact affine_exists_finite_generators (M.restrict U.ι)

theorem eventual_global_generators_of_section_cover [NoetherianSpace X]
    (L : LineBundle X) (M : X.Modules) [M.IsFinitePresentation]
    {ι : Type} [Finite ι] (s : ι → (structureSheaf X ⟶ L.sheaf))
    (hcover : (⨆ i, sectionOpen X (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (sectionOpen X (s i))) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : ((moduleTwistFunctor L n).obj M).GeneratingSections, G.IsFiniteType := by
  classical
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  let U (i : ι) := sectionOpen X (s i)
  choose σ hσ using fun i => affine_local_generators M (U i) (haffine i)
  let (i : ι) : (σ i).IsFiniteType := hσ i
  let (i : ι) : Finite (σ i).I := (hσ i).finite
  let a (i : ι) (j : (σ i).I) :=
    (M.restrict (U i).ι).unitHomEquiv.symm ((σ i).s j)
  let x (i : ι) (j : (σ i).I) : Γ(M,U i) := openSectionEquiv M (U i) (a i j)
  choose d hd using fun ij : Σ i, (σ i).I =>
    PiExponent.TwistGlobalExtension.global_twist_extension_native L (s ij.1) M (x ij.1 ij.2)
  let : Fintype (Σ i, (σ i).I) := Fintype.ofFinite _
  let N := Finset.univ.sup d
  refine ⟨N, fun n hn => ?_⟩
  let Q := (moduleTwistFunctor L n).obj M
  have hn' (ij : Σ i, (σ i).I) : d ij ≤ n :=
    (Finset.le_sup (f := d) (Finset.mem_univ ij)).trans hn
  choose z hz using fun ij : Σ i, (σ i).I => hd ij n (hn' ij)
  let f (i : ι) : M.restrict (U i).ι ⟶ Q.restrict (U i).ι :=
    (Scheme.Modules.restrictFunctor (U i).ι).map ((moduleTwistSection L (s i) n).app M)
  have hf (i : ι) : IsIso (f i) := twistSection_isIso_restrict L (s i) M n
  let τ (i : ι) : (Q.restrict (U i).ι).GeneratingSections :=
    SheafOfModules.GeneratingSections.equivOfIso
      (@asIso _ _ _ _ (f i) (hf i)) (σ i)
  let (i : ι) : (τ i).IsFiniteType := ⟨(hσ i).finite⟩
  let t (i : ι) (j : (τ i).I) : GlobalSections X Q :=
    (moduleSectionEquiv Q).symm (z ⟨i,j⟩)
  have ht (i : ι) (j : (τ i).I) : restrictSection (U i).ι (t i j) =
      (Q.restrict (U i).ι).unitHomEquiv.symm ((τ i).s j) := by
    apply (openSectionEquiv Q (U i)).injective
    change openSectionEquiv Q (U i)
      (restrictSection (U i).ι ((moduleSectionEquiv Q).symm (z ⟨i,j⟩))) =
      openSectionEquiv Q (U i) ((Q.restrict (U i).ι).unitHomEquiv.symm
        (SheafOfModules.sectionsMap (f i) ((σ i).s j)))
    erw [openSectionEquiv_restrict_from_top, ← SheafOfModules.unitHomEquiv_symm_comp]
    erw [openSectionEquiv_postcomp]
    exact hz ⟨i,j⟩
  exact PiExponent.GlueGlobalGenerators.exists_finite_global_generators Q U hcover τ t ht

theorem ample_power_eventual_global_generators [NoetherianSpace X]
    (L : LineBundle X) (hL : L.IsAmple) (M : X.Modules) [M.IsFinitePresentation] :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : ((moduleTwistFunctor (L.pow d) n).obj M).GeneratingSections, G.IsFiniteType := by
  obtain ⟨d, hd, l, s, hcover, haffine, _⟩ := L.ample_common_degree_cover hL
  exact ⟨d, hd, eventual_global_generators_of_section_cover (L.pow d) M s hcover haffine⟩

end
end PiExponent.AmpleGlobalGeneration

end OAI

end Source033_015

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.SerreDimensionShift
section Source034_000


namespace OAI

namespace PiExponent.GeometrySupport.SerreDimensionShift

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v u t
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem ext_eq_zero_of_shortExact (A : C) {S : ShortComplex C} (hS : S.ShortExact)
    (q : ℕ) (hmid : ∀ x : Ext.{w} A S.X₂ q, x = 0)
    (hleft : ∀ x : Ext.{w} A S.X₁ (q + 1), x = 0)
    (x : Ext.{w} A S.X₃ q) : x = 0 := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ A hS x rfl (hleft _)
  rw [hmid y, Ext.zero_comp] at hy
  exact hy.symm

theorem ext_eq_zero_of_biproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hzero : ∀ j, ∀ x : Ext.{w} A (B j) q, x = 0)
    (x : Ext.{w} A c.pt q) : x = 0 := by
  apply (Ext.addEquivBiproduct A hc q).injective
  ext j
  exact (hzero j _).trans ((map_zero (Ext.addEquivBiproduct A hc q)) ▸ rfl)

structure AcyclicPresentation {ι : Type t} (A : C) (F : ι → ℕ → C) (i : ι) where
  kernel : ι
  shift : ℕ
  middle : ℕ → C
  left : ∀ n, F kernel n ⟶ middle n
  right : ∀ n, middle n ⟶ F i (shift + n)
  comp_zero : ∀ n, left n ≫ right n = 0
  shortExact : ∀ n, (ShortComplex.mk (left n) (right n) (comp_zero n)).ShortExact
  acyclic : ∀ n q, 0 < q → ∀ x : Ext.{w} A (middle n) q, x = 0

theorem eventual_ext_zero_of_presentations {ι : Type t} (A : C) (F : ι → ℕ → C)
    (l : ℕ)
    (hbound : ∀ i n q, l ≤ q → ∀ x : Ext.{w} A (F i n) q, x = 0)
    (presentation : ∀ i, AcyclicPresentation A F i)
    (q : ℕ) (hq : 0 < q) (i : ι) :
    ∃ N, ∀ n, N ≤ n → ∀ x : Ext.{w} A (F i n) q, x = 0 := by
  have hstep : ∀ r q, 0 < q → l ≤ q + r → ∀ i,
      ∃ N, ∀ n, N ≤ n → ∀ x : Ext.{w} A (F i n) q, x = 0 := by
    intro r
    induction r with
    | zero =>
      intro q hq hl i
      exact ⟨0, fun n _ x => hbound i n q (by simpa -congrConsts using hl) x⟩
    | succ r ih =>
      intro q hq hl i
      let P := presentation i
      obtain ⟨N, hN⟩ := ih (q + 1) (by omega) (by omega) P.kernel
      refine ⟨P.shift + N, fun n hn => ?_⟩
      have hnshift : P.shift ≤ n := by omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnshift
      apply ext_eq_zero_of_shortExact A (P.shortExact t) q
      · exact P.acyclic t q hq
      · exact hN t (by omega)
  exact hstep l q hq (by omega) i

theorem eventual_all_positive_ext_zero_of_presentations {ι : Type t}
    (A : C) (F : ι → ℕ → C) (l : ℕ)
    (hbound : ∀ i n q, l ≤ q → ∀ x : Ext.{w} A (F i n) q, x = 0)
    (presentation : ∀ i, AcyclicPresentation A F i) (i : ι) :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q → ∀ x : Ext.{w} A (F i n) q, x = 0 := by
  classical
  have h : ∀ q : Fin l, ∃ N, ∀ n, N ≤ n →
      ∀ x : Ext.{w} A (F i n) (q.val + 1), x = 0 :=
    fun q => eventual_ext_zero_of_presentations A F l hbound presentation
      (q.val + 1) (by omega) i
  choose N hN using h
  refine ⟨Finset.univ.sup N, fun n hn q hq x => ?_⟩
  cases q with
  | zero => omega
  | succ q =>
    by_cases hl : l ≤ q + 1
    · exact hbound i n (q + 1) hl x
    · exact hN ⟨q, by omega⟩ n
        (le_trans (Finset.le_sup (f := N) (Finset.mem_univ _)) hn) x

end
end PiExponent.GeometrySupport.SerreDimensionShift

end OAI

end Source034_000

-- Source: OAI.NumberTheory.PiExponent.Approximation.TwistPresentations
section Source034_001


namespace OAI

namespace PiExponent.GeometrySupport.TwistPresentations
noncomputable section
universe w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry

private abbrev opPacked_Source034_001_schemeUnit (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

variable {X : Scheme.{0}}

def twistShiftIso (L : LineBundle X) (M : X.Modules) (n0 n : ℕ) :
    (moduleTwistFunctor L n).obj ((moduleTwistFunctor L n0).obj M) ≅
      (moduleTwistFunctor L (n0+n)).obj M :=
  eqToIso (by rw [moduleTwistFunctor_add]; rfl)

def twistFreeIsoBiproduct [HasFiniteBiproducts X.Modules]
    (L : LineBundle X) (n : ℕ) (I : Type) [Fintype I] :
    (moduleTwistFunctor L n).obj (SheafOfModules.free (R := X.ringCatSheaf) I) ≅
      ⨁ (fun _ : I => modulePow X L.sheaf n) :=
  (moduleTwistFunctor L n).mapIso
      (biproduct.isoCoproduct (fun _ : I => structureSheaf X)).symm ≪≫
    (moduleTwistFunctor L n).mapBiproduct (fun _ : I => structureSheaf X) ≪≫
    biproduct.mapIso (fun _ : I => moduleTwistUnitIso L n)

variable (L : LineBundle X) {M : X.Modules} {n0 : ℕ}
    (s : ((moduleTwistFunctor L n0).obj M).GeneratingSections)

abbrev presentationKernel : X.Modules := kernel (C := X.Modules) s.π

abbrev presentationMiddle (n : ℕ) : X.Modules :=
  (moduleTwistFunctor L n).obj (SheafOfModules.free s.I)

def presentationLeft (n : ℕ) :
    (moduleTwistFunctor L n).obj (presentationKernel L s) ⟶ presentationMiddle L s n :=
  (moduleTwistFunctor L n).map (kernel.ι (C := X.Modules) s.π)

def presentationRight (n : ℕ) :
    presentationMiddle L s n ⟶ (moduleTwistFunctor L (n0+n)).obj M :=
  (moduleTwistFunctor L n).map s.π ≫ (twistShiftIso L M n0 n).hom

theorem presentation_comp_zero (n : ℕ) :
    presentationLeft L s n ≫ presentationRight L s n = 0 := by
  unfold presentationLeft presentationRight
  erw [← Category.assoc, ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]

theorem presentation_shortExact (n : ℕ) :
    (ShortComplex.mk (presentationLeft L s n) (presentationRight L s n)
      (presentation_comp_zero L s n)).ShortExact := by
  have : Epi s.π := s.epi
  have hbase : (ShortComplex.kernelSequence (C := X.Modules) s.π).ShortExact := {
    exact := ShortComplex.kernelSequence_exact s.π
    mono_f := equalizer.ι_mono (C := X.Modules) (f := s.π)
    epi_g := s.epi }
  have : Functor.PreservesZeroMorphisms (C := X.Modules) (D := X.Modules)
      (moduleTwistFunctor L n) := inferInstance
  let T := (ShortComplex.kernelSequence (C := X.Modules) s.π).map (moduleTwistFunctor L n)
  let e : T ≅ ShortComplex.mk (presentationLeft L s n) (presentationRight L s n)
      (presentation_comp_zero L s n) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (twistShiftIso L M n0 n)
      (by
        simp -congrConsts only [presentationLeft]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
      (by
        simp -congrConsts only [presentationRight]
        exact Category.id_comp _)
  exact ShortComplex.shortExact_of_iso e (moduleTwistFunctor_shortExact L n _ hbase)

theorem presentationKernel_isFinitePresentation [IsLocallyNoetherian X]
    [M.IsFinitePresentation] [s.IsFiniteType] : (presentationKernel L s).IsFinitePresentation := by
  have := PiExponent.FiniteGlobalPresentation.moduleTwist_isFinitePresentation L n0 M
  let : ((moduleTwistFunctor L n0).obj M).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((moduleTwistFunctor L n0).obj M)).choose.isQuasicoherent
  exact PiExponent.FiniteGlobalPresentation.kernel_generators_isFinitePresentation _ s

theorem presentationMiddle_ext_zero [HasExt.{w} X.Modules]
    (L : LineBundle X) {M : X.Modules} {n0 : ℕ}
    (s : ((moduleTwistFunctor L n0).obj M).GeneratingSections) [hs : s.IsFiniteType]
    (A : X.Modules)
    (hpow : ∀ n q, 0 < q → ∀ x : Ext.{w} A (modulePow X L.sheaf n) q, x = 0)
    (n q : ℕ) (hq : 0 < q) (x : Ext.{w} A (presentationMiddle L s n) q) : x = 0 := by
  let : Finite s.I := hs.finite
  let : Fintype s.I := Fintype.ofFinite s.I
  let : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let e := twistFreeIsoBiproduct L n s.I
  let e' := (extFunctorObj A q).mapIso e
  apply (ConcreteCategory.bijective_of_isIso e'.hom).injective
  change e'.hom x = e'.hom 0
  rw [map_zero]
  exact SerreDimensionShift.ext_eq_zero_of_biproduct A
    (biproduct.isBilimit (fun _ : s.I => modulePow X L.sheaf n)) q
    (fun _ => hpow n q hq) (e'.hom x)

def coherentTwistFamily (L : LineBundle X)
    (M : {M : X.Modules // M.IsFinitePresentation}) (n : ℕ) : X.Modules :=
  (moduleTwistFunctor L n).obj M.val

def acyclicPresentationOfGenerators [IsLocallyNoetherian X] [HasExt.{w} X.Modules]
    (L : LineBundle X) (M : {M : X.Modules // M.IsFinitePresentation}) (n0 : ℕ)
    (s : ((moduleTwistFunctor L n0).obj M.val).GeneratingSections) [s.IsFiniteType]
    (hpow : ∀ n q, 0 < q →
      ∀ x : Ext.{w} (C := X.Modules) (opPacked_Source034_001_schemeUnit X) (modulePow X L.sheaf n) q, x = 0) :
    SerreDimensionShift.AcyclicPresentation.{w} (C := X.Modules) (opPacked_Source034_001_schemeUnit X)
      (coherentTwistFamily L) M := by
  have : M.val.IsFinitePresentation := M.property
  exact {
    kernel := ⟨presentationKernel L s, presentationKernel_isFinitePresentation L s⟩
    shift := n0
    middle := presentationMiddle L s
    left := presentationLeft L s
    right := presentationRight L s
    comp_zero := presentation_comp_zero L s
    shortExact := presentation_shortExact L s
    acyclic := presentationMiddle_ext_zero L s (opPacked_Source034_001_schemeUnit X) hpow }

end
end PiExponent.GeometrySupport.TwistPresentations

end OAI

end Source034_001

-- Source: OAI.NumberTheory.PiExponent.Cohomology.SerreVanishing
section Source034_002


namespace OAI

namespace PiExponent.SerreVanishing

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian

universe u

variable {X : Scheme.{u}} [IsNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

private abbrev opPacked_Source034_002_opPrivate034_002_schemeUnit (Y : Scheme.{u}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

theorem ext_eq_zero_of_affine_cover (l : ℕ) (hl : 0 < l)
    (U : Fin l → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤) (M : X.Modules) [M.IsQuasicoherent]
    (q : ℕ) (hq : l ≤ q)
    (x : Abelian.Ext.{u+1} (C := X.Modules) (opPacked_Source034_002_opPrivate034_002_schemeUnit X) M q) : x = 0 := by
  cases l with
  | zero => exact False.elim (Nat.not_lt_zero 0 hl)
  | succ l =>
      have he : l + (q - (l + 1)) + 1 = q := by omega
      revert x
      clear hq
      rw [← he]
      exact PiExponentSeshadri.FiniteCoverCohomology.cover_ext_zero
        l U hU hcover M _

end

end PiExponent.SerreVanishing

end OAI

end Source034_002

-- Source: OAI.NumberTheory.PiExponent.Approximation.SerreAssembly
section Source034_003


namespace OAI

namespace PiExponent.GeometrySupport.SerreAssembly

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open PiExponentSeshadri.Geometry
open TwistPresentations

private abbrev opPacked_Source034_003_opPrivate034_003_schemeUnit (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

variable {X : Scheme.{0}} [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]

local instance : HasExt.{1} X.Modules := HasExt.standard _

theorem eventual_twist_ext_zero_of_generation_and_standard_acyclicity
    (L : LineBundle X) (l : ℕ) (hl : 0 < l)
    (U : Fin l → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (hgenerate : ∀ M : {M : X.Modules // M.IsFinitePresentation},
      ∃ n0, ∃ s : ((moduleTwistFunctor L n0).obj M.val).GeneratingSections, s.IsFiniteType)
    (hpow : ∀ n q, 0 < q →
      ∀ x : Ext.{1} (C := X.Modules) (opPacked_Source034_003_opPrivate034_003_schemeUnit X) (modulePow X L.sheaf n) q, x = 0)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (C := X.Modules) (opPacked_Source034_003_opPrivate034_003_schemeUnit X)
        ((moduleTwistFunctor L n).obj M) q, x = 0 := by
  have hbound : ∀ i n q, l ≤ q →
      ∀ x : Ext.{1} (C := X.Modules) (opPacked_Source034_003_opPrivate034_003_schemeUnit X) (coherentTwistFamily L i n) q,
        x = 0 := by
    intro i n q hq x
    let : i.val.IsFinitePresentation := i.property
    have := PiExponent.FiniteGlobalPresentation.moduleTwist_isFinitePresentation L n i.val
    let : ((moduleTwistFunctor L n).obj i.val).IsQuasicoherent :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
        ((moduleTwistFunctor L n).obj i.val)).choose.isQuasicoherent
    exact PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover l hl U hU hcover
      ((moduleTwistFunctor L n).obj i.val) q hq x
  choose n0 s hs using hgenerate
  let presentation (i : {M : X.Modules // M.IsFinitePresentation}) :
      SerreDimensionShift.AcyclicPresentation.{1} (opPacked_Source034_003_opPrivate034_003_schemeUnit X)
        (coherentTwistFamily L) i := by
    let : (s i).IsFiniteType := hs i
    exact acyclicPresentationOfGenerators.{1} L i (n0 i) (s i) hpow
  exact SerreDimensionShift.eventual_all_positive_ext_zero_of_presentations
    (opPacked_Source034_003_opPrivate034_003_schemeUnit X) (coherentTwistFamily L) l hbound presentation
      ⟨M, inferInstance⟩

theorem eventual_twist_ext_zero_of_section_cover
    (L : LineBundle X) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf X ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hpow : ∀ n q, 0 < q →
      ∀ x : Ext.{1} (C := X.Modules) (opPacked_Source034_003_opPrivate034_003_schemeUnit X) (modulePow X L.sheaf n) q, x = 0)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (C := X.Modules) (opPacked_Source034_003_opPrivate034_003_schemeUnit X)
        ((moduleTwistFunctor L n).obj M) q, x = 0 := by
  apply eventual_twist_ext_zero_of_generation_and_standard_acyclicity
    L l hl (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) haffine hcover
    _ hpow M
  intro A
  let : A.val.IsFinitePresentation := A.property
  obtain ⟨N, hN⟩ := PiExponent.AmpleGlobalGeneration.eventual_global_generators_of_section_cover
    L A.val s hcover haffine
  obtain ⟨G, hG⟩ := hN N le_rfl
  exact ⟨N, G, hG⟩

end
end PiExponent.GeometrySupport.SerreAssembly

end OAI

end Source034_003

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSerreTransfer
section Source034_004


namespace OAI

namespace PiExponent.ClosedImmersionSerreTransfer
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f]
local instance : HasExt.{1} X.Modules := HasExt.standard _
local instance : HasExt.{1} Y.Modules := HasExt.standard _

theorem twist_ext_zero_iff (M : X.Modules) (L : LineBundle Y) (n q : ℕ) :
    (∀ x : Ext.{1} (structureSheaf X)
      ((moduleTwistFunctor (L.pullback f) n).obj M) q, x = 0) ↔
    (∀ x : Ext.{1} (structureSheaf Y)
      ((moduleTwistFunctor L n).obj ((Scheme.Modules.pushforward f).obj M)) q, x = 0) := by
  refine (ext_zero_iff f ((moduleTwistFunctor (L.pullback f) n).obj M) q).trans ?_
  let e := (extFunctorObj (structureSheaf Y) q).mapIso (ProjectionFormula.twistIso f M L n)
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective x
    exact (congrArg e.hom (h y)).trans e.hom.hom.map_zero
  · intro h x
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    exact (h _).trans e.hom.hom.map_zero.symm

theorem eventual_twist_ext_zero_of_ambient [IsLocallyNoetherian Y]
    (L : LineBundle Y)
    (hSerre : ∀ (N : Y.Modules) [N.IsFinitePresentation],
      ∃ N0, ∀ n, N0 ≤ n → ∀ q, 0 < q →
        ∀ x : Ext.{1} (structureSheaf Y) ((moduleTwistFunctor L n).obj N) q, x = 0)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N0, ∀ n, N0 ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor (L.pullback f) n).obj M) q, x = 0 := by
  obtain ⟨N0, hN0⟩ := hSerre ((Scheme.Modules.pushforward f).obj M)
  refine ⟨N0, fun n hn q hq => ?_⟩
  exact (twist_ext_zero_iff f M L n q).mpr (hN0 n hn q hq)

theorem eventual_twist_ext_zero_of_ambient_section_cover
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hpow : ∀ n q, 0 < q →
      ∀ x : Ext.{1} (structureSheaf Y) (modulePow Y L.sheaf n) q, x = 0)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N0, ∀ n, N0 ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor (L.pullback f) n).obj M) q, x = 0 := by
  apply eventual_twist_ext_zero_of_ambient f L _ M
  intro N hN
  exact PiExponent.GeometrySupport.SerreAssembly.eventual_twist_ext_zero_of_section_cover
    L l hl s hcover haffine hpow N

end
end PiExponent.ClosedImmersionSerreTransfer

end OAI

end Source034_004

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CechOne
section Source034_005


namespace OAI

namespace PiExponent.GeometrySupport.CechOne

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Abelian
open PiExponentSeshadri.ModuleFlasque

universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

theorem hom_glue {J : Type u} (U : J → Opens X) (V : Opens X)
    (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (M : SheafOfModules.{u} R) (f : ∀ i, freeOpen R (U i) ⟶ M)
    (hf : ∀ i j, freeOpenMap R (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)) ≫ f i =
      freeOpenMap R (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)) ≫ f j) :
    ∃ g : freeOpen R V ⟶ M, ∀ i, freeOpenMap R (homOfLE (hUV i)) ≫ g = f i := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := (SheafOfModules.toSheaf R).obj M
  let sf (i : J) := freeOpenEquiv R M (U i) (f i)
  have hc : TopCat.Presheaf.IsCompatible F.obj U sf := by
    intro i j
    change M.val.map (homOfLE inf_le_left).op (sf i) =
      M.val.map (homOfLE inf_le_right).op (sf j)
    rw [← freeOpenEquiv_naturality, ← freeOpenEquiv_naturality, hf i j]
  obtain ⟨s, hs, _⟩ := F.existsUnique_gluing' U V (fun i => homOfLE (hUV i)) hcover sf hc
  refine ⟨(freeOpenEquiv R M V).symm s, fun i => ?_⟩
  apply (freeOpenEquiv R M (U i)).injective
  rw [freeOpenEquiv_naturality]
  exact (congrArg (M.val.map (homOfLE (hUV i)).op)
    ((freeOpenEquiv R M V).apply_symm_apply s)).trans (hs i)

def restrictHom {M : SheafOfModules.{u} R} {U V : Opens X}
    (h : U ≤ V) (f : freeOpen R V ⟶ M) : freeOpen R U ⟶ M :=
  freeOpenMap R (homOfLE h) ≫ f

@[simp] theorem restrictHom_restrictHom {M : SheafOfModules.{u} R} {U V W : Opens X}
    (h : U ≤ V) (k : V ≤ W) (f : freeOpen R W ⟶ M) :
    restrictHom R h (restrictHom R k f) = restrictHom R (h.trans k) f := by
  change (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor R).map (homOfLE h) ≫
      (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor R).map (homOfLE k) ≫ f =
    (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor R).map (homOfLE (h.trans k)) ≫ f
  erw [← Category.assoc, ← Functor.map_comp]
  rfl

@[simp] theorem restrictHom_comp {M N : SheafOfModules.{u} R} {U V : Opens X}
    (h : U ≤ V) (f : freeOpen R V ⟶ M) (g : M ⟶ N) :
    restrictHom R h (f ≫ g) = restrictHom R h f ≫ g := by
  simp -congrConsts only [restrictHom, Category.assoc]

@[simp] theorem restrictHom_add {M : SheafOfModules.{u} R} {U V : Opens X}
    (h : U ≤ V) (f g : freeOpen R V ⟶ M) :
    restrictHom R h (f + g) = restrictHom R h f + restrictHom R h g := by
  simp -congrConsts only [restrictHom, Preadditive.comp_add]

@[simp] theorem restrictHom_sub {M : SheafOfModules.{u} R} {U V : Opens X}
    (h : U ≤ V) (f g : freeOpen R V ⟶ M) :
    restrictHom R h (f - g) = restrictHom R h f - restrictHom R h g := by
  simp -congrConsts only [restrictHom, Preadditive.comp_sub]

theorem hom_ext {J : Type u} (U : J → Opens X) (V : Opens X)
    (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (M : SheafOfModules.{u} R) (f g : freeOpen R V ⟶ M)
    (hfg : ∀ i, restrictHom R (hUV i) f = restrictHom R (hUV i) g) : f = g := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := (SheafOfModules.toSheaf R).obj M
  apply (freeOpenEquiv R M V).injective
  apply F.eq_of_locally_eq' U V (fun i => homOfLE (hUV i)) hcover
  intro i
  change M.val.map (homOfLE (hUV i)).op _ = M.val.map (homOfLE (hUV i)).op _
  rw [← freeOpenEquiv_naturality, ← freeOpenEquiv_naturality]
  exact congrArg (freeOpenEquiv R M (U i)) (hfg i)

theorem lift_of_ext_one_zero (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) (U : Opens X)
    (hzero : ∀ x : Ext.{u+1} (freeOpen R U) S.X₁ 1, x = 0)
    (s : freeOpen R U ⟶ S.X₃) : ∃ t : freeOpen R U ⟶ S.X₂, t ≫ S.g = s := by
  obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ (freeOpen R U) hS (Ext.mk₀ s)
    (n₁ := 1) rfl (hzero _)
  obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective _ _).surjective t
  refine ⟨t, ?_⟩
  apply (Ext.mk₀_bijective _ _).injective
  simpa -congrConsts only [Ext.mk₀_comp_mk₀] using ht

def IsCocycle {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)
    (c : ∀ i j, freeOpen R (U i ⊓ U j) ⟶ M) : Prop :=
  ∀ i j k,
    restrictHom R (show (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j from inf_le_left) (c i j) +
      restrictHom R (show (U i ⊓ U j) ⊓ U k ≤ U j ⊓ U k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k) =
    restrictHom R (show (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k)

def HasPrimitives {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R) : Prop :=
  ∀ c : ∀ i j, freeOpen R (U i ⊓ U j) ⟶ M, IsCocycle R U M c →
    ∃ b : ∀ i, freeOpen R (U i) ⟶ M, ∀ i j,
      c i j = restrictHom R inf_le_right (b j) - restrictHom R inf_le_left (b i)

theorem shortExact_lift_of_primitives {J : Type u} (U : J → Opens X) (V : Opens X)
    (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (hzero : ∀ i (x : Ext.{u+1} (freeOpen R (U i)) S.X₁ 1), x = 0)
    (hprimitive : HasPrimitives R U S.X₁) (f : freeOpen R V ⟶ S.X₃) :
    ∃ g : freeOpen R V ⟶ S.X₂, g ≫ S.g = f := by
  classical
  let : Mono S.f := hS.mono_f
  choose t ht using fun i =>
    lift_of_ext_one_zero R S hS (U i) (hzero i) (restrictHom R (hUV i) f)
  have hdiff (i j : J) :
      (restrictHom R inf_le_right (t j) - restrictHom R inf_le_left (t i)) ≫ S.g = 0 := by
    rw [Preadditive.sub_comp, ← restrictHom_comp, ← restrictHom_comp, ht j, ht i,
      restrictHom_restrictHom, restrictHom_restrictHom, sub_self]
  let c (i j : J) : freeOpen R (U i ⊓ U j) ⟶ S.X₁ :=
    hS.exact.lift _ (hdiff i j)
  have hc (i j : J) : c i j ≫ S.f =
      restrictHom R inf_le_right (t j) - restrictHom R inf_le_left (t i) :=
    hS.exact.lift_f _ (hdiff i j)
  have hcoc : IsCocycle R U S.X₁ c := by
    intro i j k
    apply (cancel_mono S.f).mp
    simp -congrConsts only [Preadditive.add_comp, ← restrictHom_comp, hc,
      restrictHom_sub, restrictHom_restrictHom]
    abel
  obtain ⟨b, hb⟩ := hprimitive c hcoc
  let t' (i : J) : freeOpen R (U i) ⟶ S.X₂ := t i - b i ≫ S.f
  have hcompat (i j : J) : restrictHom R inf_le_left (t' i) =
      restrictHom R inf_le_right (t' j) := by
    have hh := hc i j
    rw [hb i j, Preadditive.sub_comp] at hh
    change restrictHom R inf_le_left (t i - b i ≫ S.f) =
      restrictHom R inf_le_right (t j - b j ≫ S.f)
    simp -congrConsts only [restrictHom_sub, restrictHom_comp]
    apply sub_eq_sub_iff_add_eq_add.mpr
    have hh' := sub_eq_sub_iff_add_eq_add.mp hh
    simpa -congrConsts only [add_comm] using hh'
  obtain ⟨g, hg⟩ := hom_glue R U V hUV hcover S.X₂ t' hcompat
  refine ⟨g, ?_⟩
  apply hom_ext R U V hUV hcover S.X₃
  intro i
  rw [restrictHom_comp]
  change (freeOpenMap R (homOfLE (hUV i)) ≫ g) ≫ S.g = _
  rw [hg i]
  change (t i - b i ≫ S.f) ≫ S.g = _
  rw [Preadditive.sub_comp, Category.assoc, S.zero, comp_zero, sub_zero, ht i]

theorem ext_one_eq_zero_of_primitives {J : Type u} (U : J → Opens X) (V : Opens X)
    (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (M : SheafOfModules.{u} R)
    (hzero : ∀ i (x : Ext.{u+1} (freeOpen R (U i)) M 1), x = 0)
    (hprimitive : HasPrimitives R U M)
    (x : Ext.{u+1} (freeOpen R V) M 1) : x = 0 := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (freeOpen R V) hS x
    (Ext.eq_zero_of_injective _) rfl
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
  obtain ⟨g, rfl⟩ := shortExact_lift_of_primitives R U V hUV hcover S hS hzero hprimitive f
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Ext.comp_zero] at hy
  exact hy.symm

end
end PiExponent.GeometrySupport.CechOne

end OAI

end Source034_005

-- Source: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveMonomialCechHigher
section Source034_006


namespace OAI

namespace PiExponent.ProjectiveMonomialCechHigher

noncomputable section
open scoped BigOperators
open ProjectiveMonomialCech

variable {ι A K : Type*} [AddCommGroup A]

abbrev Cochain (ι A : Type*) (q : ℕ) := (Fin (q + 1) → ι) → A

def differential {q : ℕ} (c : Cochain ι A q) : Cochain ι A (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • c (t ∘ k.succAbove)

theorem differential_cons {q : ℕ} (c : Cochain ι A (q + 1))
    (p : ι) (t : Fin (q + 2) → ι) :
    differential c (Fin.cons p t) =
      c t - differential (fun s : Fin (q + 1) → ι => c (Fin.cons p s)) t := by
  rw [differential, Fin.sum_univ_succ]
  simp -congrConsts only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ,
    Fin.succAbove_zero, Fin.cons_comp_succ, Fin.cons_comp_succ_succAbove]
  change c t + (∑ k : Fin (q + 2), (-1 : ℤ) ^ (k.val + 1) •
    c (Fin.cons p (t ∘ k.succAbove))) =
    c t - differential (fun s : Fin (q + 1) → ι => c (Fin.cons p s)) t
  rw [differential, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ, mul_neg_one, neg_zsmul]

theorem differential_sub {q : ℕ} (c e : Cochain ι A q) :
    differential (c - e) = differential c - differential e := by
  funext t
  simp -congrConsts only [differential, Pi.sub_apply, zsmul_sub, Finset.sum_sub_distrib]

@[simp] theorem differential_zero {q : ℕ} :
    differential (0 : Cochain ι A q) = 0 := by
  funext t
  simp -congrConsts only [differential, Pi.zero_apply, zsmul_zero, Finset.sum_const_zero]

theorem differential_squared {q : ℕ} (c : Cochain ι A q) :
    differential (differential c) = 0 := by
  induction q with
  | zero =>
      funext t
      simp -congrConsts only [differential, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul,
        Fin.val_succ, Fin.sum_univ_zero, add_zero]
      have hsingleton (f : Fin 1 → ι) : f = fun _ => f 0 := by
        funext i
        exact congrArg f (Subsingleton.elim i 0)
      simp -congrConsts only [hsingleton, Function.comp_apply]
      simp -congrConsts [Fin.succAbove]
      abel
  | succ q ih =>
      funext t
      let p := t 0
      let u := Fin.tail t
      have ht : t = Fin.cons p u := (Fin.cons_self_tail t).symm
      rw [ht, differential_cons]
      have hfun : (fun s : Fin (q + 1 + 1) → ι => differential c (Fin.cons p s)) =
          c - differential (fun s : Fin (q + 1) → ι => c (Fin.cons p s)) := by
        funext s
        exact differential_cons c p s
      rw [hfun, differential_sub, ih]
      simp -congrConsts

variable [Fintype ι] [AddCommGroup K]

def Regular {d : ℤ} {q : ℕ} (c : Cochain ι (Laurent ι K d) q) : Prop :=
  ∀ t, RegularOn (Set.range t) (c t)

def insertionSupport {d : ℤ} {q : ℕ} (c : Cochain ι (Laurent ι K d) (q + 1))
    (t : Fin (q + 1) → ι) : Finset (Monomial ι d) := by
  classical
  exact Finset.univ.biUnion fun p : ι => (c (Fin.cons p t)).support

def contraction {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1)) : Cochain ι (Laurent ι K d) q := by
  classical
  exact fun t => Finsupp.onFinset (insertionSupport c t)
    (fun a => c (Fin.cons (pivot a) t) a)
    (fun a ha => Finset.mem_biUnion.mpr
      ⟨pivot a, Finset.mem_univ _, Finsupp.mem_support_iff.mpr ha⟩)

@[simp] theorem contraction_apply {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1))
    (t : Fin (q + 1) → ι) (a : Monomial ι d) :
    contraction pivot c t a = c (Fin.cons (pivot a) t) a := rfl

theorem contraction_support_subset {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1)) (t : Fin (q + 1) → ι) :
    (contraction pivot c t).support ⊆ insertionSupport c t := by
  classical
  exact Finsupp.support_onFinset_subset

theorem contraction_regular {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a))
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c) :
    Regular (contraction pivot c) := by
  intro t a ha k hk
  obtain ⟨j, hj⟩ := hc (Fin.cons (pivot a) t) a ha k hk
  cases j using Fin.cases with
  | zero =>
      simp -congrConsts only [Fin.cons_zero] at hj
      rw [← hj] at hk
      exact False.elim ((not_lt_of_ge (hpivot a)) hk)
  | succ j => exact ⟨j, by simpa -congrConsts only [Fin.cons_succ] using hj⟩

theorem differential_apply {d : ℤ} {q : ℕ} (c : Cochain ι (Laurent ι K d) q)
    (t : Fin (q + 2) → ι) (a : Monomial ι d) :
    differential c t a = differential (fun s => c s a) t := by
  simp -congrConsts only [differential, Finsupp.finsetSum_apply, Finsupp.smul_apply]

theorem differential_regular {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) q) (hc : Regular c) :
    Regular (differential c) := by
  intro t a ha k hk
  by_contra hnot
  apply ha
  rw [differential_apply]
  unfold differential
  apply Finset.sum_eq_zero
  intro i _
  have hz : c (t ∘ i.succAbove) a = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := hc (t ∘ i.succAbove) a hne k hk
    exact hnot ⟨i.succAbove j, hj⟩
  change (-1 : ℤ) ^ i.val • c (t ∘ i.succAbove) a = 0
  rw [hz, smul_zero]

theorem contraction_identity {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (c : Cochain ι (Laurent ι K d) (q + 1)) :
    contraction pivot (differential c) + differential (contraction pivot c) = c := by
  funext t
  ext a
  simp -congrConsts only [Pi.add_apply, Finsupp.add_apply, contraction_apply, differential_apply]
  have h := differential_cons (fun s => c s a) (pivot a) t
  rw [h]
  exact sub_add_cancel _ _

theorem exact_of_pivot {d : ℤ} {q : ℕ} (pivot : Monomial ι d → ι)
    (hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a))
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hcocycle : differential c = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q, Regular b ∧ differential b = c := by
  refine ⟨contraction pivot c, contraction_regular pivot hpivot c hc, ?_⟩
  have h := contraction_identity pivot c
  rw [hcocycle] at h
  have hz : contraction pivot (0 : Cochain ι (Laurent ι K d) (q + 2)) = 0 := by
    funext t
    ext a
    rfl
  rw [hz, zero_add] at h
  exact h

theorem nonnegative_twist_cech_exact_all_positive {d : ℤ} (hd : 0 ≤ d) {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hcocycle : differential c = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q, Regular b ∧ differential b = c := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
      refine ⟨fun t => isEmptyElim (t 0), ?_, ?_⟩
      · intro t
        exact isEmptyElim (t 0)
      · funext t
        exact isEmptyElim (t 0)
  | inr h =>
      let pivot : Monomial ι d → ι :=
        fun a => Classical.choose (exists_nonnegative_coordinate hd a)
      have hpivot : ∀ a : Monomial ι d, 0 ≤ a.val (pivot a) :=
        fun a => Classical.choose_spec (exists_nonnegative_coordinate hd a)
      exact exact_of_pivot pivot hpivot c hc hcocycle

end
end PiExponent.ProjectiveMonomialCechHigher

end OAI

end Source034_006

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CechHigher
section Source034_007


namespace OAI

namespace PiExponent.GeometrySupport.CechHigher

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Abelian
open PiExponentSeshadri.ModuleFlasque
open CechOne
open scoped BigOperators

universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)

def intersection {n : ℕ} (t : Fin n → J) : Opens X := ⨅ i, U (t i)

theorem intersectionLE {m n : ℕ} (t : Fin n → J) (f : Fin m → Fin n) :
    intersection U t ≤ intersection U (t ∘ f) :=
  le_iInf fun i => iInf_le (fun j => U (t j)) (f i)

theorem faceLE {q : ℕ} (t : Fin (q + 2) → J) (k : Fin (q + 2)) :
    intersection U t ≤ intersection U (t ∘ k.succAbove) :=
  intersectionLE U t k.succAbove

abbrev Cochain (q : ℕ) :=
  ∀ t : Fin (q + 1) → J, freeOpen R (intersection U t) ⟶ M

def differential {q : ℕ} (c : Cochain R U M q) : Cochain R U M (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    restrictHom R (faceLE U t k) (c (t ∘ k.succAbove))

def HasPrimitives (q : ℕ) : Prop :=
  ∀ c : Cochain R U M (q + 1), differential R U M c = 0 →
    ∃ b : Cochain R U M q, differential R U M b = c

@[simp] theorem restrictHom_refl {W : Opens X} (f : freeOpen R W ⟶ M) :
    restrictHom R le_rfl f = f := by
  change (PiExponentSeshadri.ModuleMayerVietoris.freeOpenFunctor R).map (𝟙 W) ≫ f = f
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp f

@[simp] theorem restrictHom_sum {W V : Opens X} (h : W ≤ V)
    {T : Type*} (s : Finset T) (f : T → (freeOpen R V ⟶ M)) :
    restrictHom R h (∑ i ∈ s, f i) = ∑ i ∈ s, restrictHom R h (f i) := by
  simp -congrConsts only [restrictHom, Preadditive.comp_sum]

@[simp] theorem restrictHom_zsmul {W V : Opens X} (h : W ≤ V)
    (z : ℤ) (f : freeOpen R V ⟶ M) :
    restrictHom R h (z • f) = z • restrictHom R h f := by
  simp -congrConsts only [restrictHom, Preadditive.comp_zsmul]

def evaluate {L : Type*} (W : Opens X) (f : L → J)
    (hf : ∀ l, W ≤ U (f l)) {q : ℕ} (c : Cochain R U M q) :
    ProjectiveMonomialCechHigher.Cochain L (freeOpen R W ⟶ M) q :=
  fun t => restrictHom R (le_iInf fun i => hf (t i)) (c (f ∘ t))

theorem evaluate_differential {L : Type*} (W : Opens X) (f : L → J)
    (hf : ∀ l, W ≤ U (f l)) {q : ℕ} (c : Cochain R U M q) :
    evaluate R U M W f hf (differential R U M c) =
      ProjectiveMonomialCechHigher.differential (evaluate R U M W f hf c) := by
  funext t
  simp -congrConsts only [evaluate, differential, ProjectiveMonomialCechHigher.differential]
  erw [restrictHom_sum]
  apply Finset.sum_congr rfl
  intro k _
  erw [restrictHom_zsmul, restrictHom_restrictHom]
  rfl

theorem differential_squared {q : ℕ} (c : Cochain R U M q) :
    differential R U M (differential R U M c) = 0 := by
  funext t
  let W := intersection U t
  have hf : ∀ i, W ≤ U (t i) := fun i => iInf_le (fun j => U (t j)) i
  have h := congrFun (ProjectiveMonomialCechHigher.differential_squared
    (evaluate R U M W t hf c)) id
  rw [← evaluate_differential, ← evaluate_differential] at h
  change restrictHom R le_rfl (differential R U M (differential R U M c) t) = 0 at h
  simpa -congrConsts only [restrictHom_refl, Pi.zero_apply] using h

def map {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ}
    (c : Cochain R U M q) : Cochain R U N q := fun t => c t ≫ g

theorem map_differential {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ}
    (c : Cochain R U M q) :
    map R U M g (differential R U M c) = differential R U N (map R U M g c) := by
  funext t
  simp -congrConsts only [map, differential, Preadditive.sum_comp, Preadditive.zsmul_comp,
    restrictHom_comp]

@[simp] theorem differential_zero {q : ℕ} :
    differential R U M (0 : Cochain R U M q) = 0 := by
  funext t
  simp -congrConsts only [differential, Pi.zero_apply, restrictHom, comp_zero, smul_zero,
    Finset.sum_const_zero]

theorem differential_sub {q : ℕ} (c e : Cochain R U M q) :
    differential R U M (c - e) = differential R U M c - differential R U M e := by
  funext t
  simp -congrConsts only [differential, Pi.sub_apply, restrictHom_sub, smul_sub, Finset.sum_sub_distrib]

@[simp] theorem map_zero {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ} :
    map R U M g (0 : Cochain R U M q) = 0 := by
  funext t
  exact zero_comp

theorem map_sub {N : SheafOfModules.{u} R} (g : M ⟶ N) {q : ℕ}
    (c e : Cochain R U M q) :
    map R U M g (c - e) = map R U M g c - map R U M g e := by
  funext t
  exact Preadditive.sub_comp _ _ _

theorem map_injective {N : SheafOfModules.{u} R} (g : M ⟶ N) [Mono g] {q : ℕ} :
    Function.Injective (map R U M g (q := q)) := by
  intro c e h
  funext t
  exact (cancel_mono g).mp (congrFun h t)

theorem lift_cochain (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (q : ℕ)
    (hzero : ∀ (t : Fin (q + 1) → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (c : Cochain R U S.X₃ q) :
    ∃ b : Cochain R U S.X₂ q, map R U S.X₂ S.g b = c := by
  classical
  choose b hb using fun t =>
    lift_of_ext_one_zero R S hS (intersection U t) (hzero t) (c t)
  exact ⟨b, funext hb⟩

theorem lift_kernel_cochain (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) {q : ℕ} (c : Cochain R U S.X₂ q)
    (hc : map R U S.X₂ S.g c = 0) :
    ∃ b : Cochain R U S.X₁ q, map R U S.X₁ S.f b = c := by
  let : Mono S.f := hS.mono_f
  have hz (t : Fin (q + 1) → J) : c t ≫ S.g = 0 := congrFun hc t
  exact ⟨fun t => hS.exact.lift (c t) (hz t),
    funext (fun t => hS.exact.lift_f (c t) (hz t))⟩

theorem connecting_cocycle (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) {q : ℕ}
    (hzero : ∀ (t : Fin (q + 1) → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (c : Cochain R U S.X₃ q) (hc : differential R U S.X₃ c = 0) :
    ∃ (b : Cochain R U S.X₂ q) (a : Cochain R U S.X₁ (q + 1)),
      map R U S.X₂ S.g b = c ∧
      map R U S.X₁ S.f a = differential R U S.X₂ b ∧
      differential R U S.X₁ a = 0 := by
  let : Mono S.f := hS.mono_f
  obtain ⟨b, hb⟩ := lift_cochain R U S hS q hzero c
  have hdb : map R U S.X₂ S.g (differential R U S.X₂ b) = 0 := by
    rw [map_differential, hb, hc]
  obtain ⟨a, ha⟩ := lift_kernel_cochain R U S hS _ hdb
  refine ⟨b, a, hb, ha, ?_⟩
  apply map_injective R U S.X₁ S.f
  rw [map_differential, ha, differential_squared, map_zero]

theorem primitives_of_shortExact (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) (q : ℕ)
    (hzero : ∀ (t : Fin (q + 2) → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (hkernel : HasPrimitives R U S.X₁ (q + 1))
    (hmiddle : HasPrimitives R U S.X₂ q) : HasPrimitives R U S.X₃ q := by
  intro c hc
  obtain ⟨b, a, hb, ha, hclosed⟩ := connecting_cocycle R U S hS hzero c hc
  obtain ⟨e, he⟩ := hkernel a hclosed
  have hcorrected : differential R U S.X₂ (b - map R U S.X₁ S.f e) = 0 := by
    rw [differential_sub, ← map_differential, he, ha, sub_self]
  obtain ⟨v, hv⟩ := hmiddle _ hcorrected
  refine ⟨map R U S.X₂ S.g v, ?_⟩
  rw [← map_differential, hv, map_sub, hb]
  have hz : map R U S.X₂ S.g (map R U S.X₁ S.f e) = 0 := by
    funext t
    change (e t ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, comp_zero]
  rw [hz, sub_zero]

theorem insertLE (p : J) (hp : ∀ i, U i ≤ U p) {q : ℕ} (t : Fin (q + 1) → J) :
    intersection U t ≤ intersection U (Fin.cons p t) := by
  apply le_iInf
  intro i
  cases i using Fin.cases with
  | zero => exact (iInf_le (fun j => U (t j)) 0).trans (hp (t 0))
  | succ i => exact iInf_le (fun j => U (t j)) i

def contraction (p : J) (hp : ∀ i, U i ≤ U p) {q : ℕ}
    (c : Cochain R U M (q + 1)) : Cochain R U M q :=
  fun t => restrictHom R (insertLE U p hp t) (c (Fin.cons p t))

theorem restrict_cochain_congr {q : ℕ} (c : Cochain R U M q)
    {t t' : Fin (q + 1) → J} (ht : t = t') {W : Opens X}
    (h : W ≤ intersection U t) (h' : W ≤ intersection U t') :
    restrictHom R h (c t) = restrictHom R h' (c t') := by
  subst t'
  rfl

theorem contraction_differential (p : J) (hp : ∀ i, U i ≤ U p) {q : ℕ}
    (c : Cochain R U M (q + 1)) :
    contraction R U M p hp (differential R U M c) =
      c - differential R U M (contraction R U M p hp c) := by
  funext t
  simp -congrConsts only [contraction, differential, Pi.sub_apply]
  rw [Fin.sum_univ_succ]
  erw [restrictHom_add, restrictHom_sum]
  simp -congrConsts only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, Fin.succAbove_zero]
  erw [restrictHom_restrictHom, restrictHom_refl]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  erw [restrictHom_zsmul, restrictHom_restrictHom]
  rw [pow_succ, mul_neg_one, neg_zsmul]
  exact congrArg (fun f : freeOpen R (intersection U t) ⟶ M => -((-1 : ℤ) ^ k.val • f))
    ((restrict_cochain_congr R U M c (Fin.cons_comp_succ_succAbove p t k)
      ((insertLE U p hp t).trans (faceLE U (Fin.cons p t) k.succ))
      ((faceLE U t k).trans (insertLE U p hp (t ∘ k.succAbove)))).trans
        (restrictHom_restrictHom R (faceLE U t k) (insertLE U p hp (t ∘ k.succAbove))
          (c (Fin.cons p (t ∘ k.succAbove)))).symm)

theorem hasPrimitives_of_containing_member (p : J) (hp : ∀ i, U i ≤ U p)
    (q : ℕ) : HasPrimitives R U M q := by
  intro c hc
  refine ⟨contraction R U M p hp c, ?_⟩
  have h := contraction_differential R U M p hp c
  rw [hc] at h
  have hz : contraction R U M p hp (0 : Cochain R U M (q + 2)) = 0 := by
    funext t
    exact comp_zero
  rw [hz] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem hasPrimitives_on_chart (p : J) (q : ℕ) :
    HasPrimitives R (fun i => U i ⊓ U p) M q := by
  apply hasPrimitives_of_containing_member R (fun i => U i ⊓ U p) M p
  intro i
  exact le_inf inf_le_right inf_le_right

def sectionZero (c : Cochain R U M 0) (i : J) : freeOpen R (U i) ⟶ M :=
  restrictHom R (le_iInf fun _ => le_rfl) (c (fun _ => i))

private theorem opPacked_Source034_007_scalar_differential_zero_degree {B I : Type*} [AddCommGroup B]
    (c : ProjectiveMonomialCechHigher.Cochain I B 0) (i j : I) :
    ProjectiveMonomialCechHigher.differential c (Fin.cons i (fun _ => j)) =
      c (fun _ => j) - c (fun _ => i) := by
  have hsingleton (f : Fin 1 → I) : f = fun _ => f 0 := by
    funext k
    exact congrArg f (Subsingleton.elim k 0)
  simp -congrConsts only [ProjectiveMonomialCechHigher.differential]
  simp -congrConsts only [hsingleton, Function.comp_apply]
  simp -congrConsts [Fin.succAbove, sub_eq_add_neg]

theorem sectionZero_compatible (c : Cochain R U M 0)
    (hc : differential R U M c = 0) (i j : J) :
    restrictHom R inf_le_left (sectionZero R U M c i) =
      restrictHom R inf_le_right (sectionZero R U M c j) := by
  let W := U i ⊓ U j
  let f : Fin 2 → J := Fin.cons i (fun _ => j)
  have hf : ∀ l, W ≤ U (f l) := by
    intro l
    cases l using Fin.cases with
    | zero => exact inf_le_left
    | succ l => exact inf_le_right
  have h := evaluate_differential R U M W f hf c
  rw [hc] at h
  have h' := congrFun h (Fin.cons 0 (fun _ => 1))
  have hz : evaluate R U M W f hf (0 : Cochain R U M 1)
      (Fin.cons 0 (fun _ => 1)) = 0 := comp_zero
  rw [hz, opPacked_Source034_007_scalar_differential_zero_degree] at h'
  have he := (sub_eq_zero.mp h'.symm).symm
  have h0 : f ∘ (fun _ : Fin 1 => (0 : Fin 2)) = (fun _ => i) := by
    funext k
    rfl
  have h1 : f ∘ (fun _ : Fin 1 => (1 : Fin 2)) = (fun _ => j) := by
    funext k
    rfl
  calc
    restrictHom R inf_le_left (sectionZero R U M c i) =
        evaluate R U M W f hf c (fun _ => 0) := by
      simp -congrConsts only [sectionZero, evaluate]
      erw [restrictHom_restrictHom]
      exact (restrict_cochain_congr R U M c h0 _ _).symm
    _ = evaluate R U M W f hf c (fun _ => 1) := he
    _ = restrictHom R inf_le_right (sectionZero R U M c j) := by
      simp -congrConsts only [sectionZero, evaluate]
      erw [restrictHom_restrictHom]
      exact restrict_cochain_congr R U M c h1 _ _

theorem glue_zero_cocycle (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (c : Cochain R U M 0)
    (hc : differential R U M c = 0) :
    ∃ g : freeOpen R V ⟶ M,
      ∀ i, restrictHom R (hUV i) g = sectionZero R U M c i := by
  exact hom_glue R U V hUV hcover M (sectionZero R U M c)
    (sectionZero_compatible R U M c hc)

def augmentation (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (f : freeOpen R V ⟶ M) : Cochain R U M 0 :=
  fun t => restrictHom R ((iInf_le (fun j => U (t j)) 0).trans (hUV (t 0))) f

@[simp] theorem augmentation_closed (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (f : freeOpen R V ⟶ M) : differential R U M (augmentation R U M V hUV f) = 0 := by
  funext t
  simp -congrConsts only [differential, augmentation, Pi.zero_apply]
  calc
    _ = ∑ k : Fin 2, (-1 : ℤ) ^ k.val •
        restrictHom R ((iInf_le (fun j => U (t j)) 0).trans (hUV (t 0))) f := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun g : freeOpen R (intersection U t) ⟶ M => (-1 : ℤ) ^ k.val • g)
        (restrictHom_restrictHom R _ _ f)
    _ = 0 := by rw [Fin.sum_univ_two]; simp -congrConsts

@[simp] theorem sectionZero_augmentation (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (f : freeOpen R V ⟶ M) (i : J) :
    sectionZero R U M (augmentation R U M V hUV f) i = restrictHom R (hUV i) f := by
  simp -congrConsts only [sectionZero, augmentation]
  exact restrictHom_restrictHom R _ _ f

theorem shortExact_global_lift (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i)
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (hzero : ∀ (t : Fin 1 → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) S.X₁ 1), x = 0)
    (hprimitive : HasPrimitives R U S.X₁ 0) (f : freeOpen R V ⟶ S.X₃) :
    ∃ g : freeOpen R V ⟶ S.X₂, g ≫ S.g = f := by
  let c := augmentation R U S.X₃ V hUV f
  obtain ⟨b, a, hb, ha, hclosed⟩ := connecting_cocycle R U S hS hzero c
    (augmentation_closed R U S.X₃ V hUV f)
  obtain ⟨e, he⟩ := hprimitive a hclosed
  have hcorrected : differential R U S.X₂ (b - map R U S.X₁ S.f e) = 0 := by
    rw [differential_sub, ← map_differential, he, ha, sub_self]
  obtain ⟨g, hg⟩ := glue_zero_cocycle R U S.X₂ V hUV hcover _ hcorrected
  refine ⟨g, ?_⟩
  apply hom_ext R U V hUV hcover S.X₃
  intro i
  rw [restrictHom_comp, hg i]
  change (restrictHom R _ (b (fun _ => i) - e (fun _ => i) ≫ S.f)) ≫ S.g = _
  erw [restrictHom_sub, Preadditive.sub_comp, ← restrictHom_comp,
    ← restrictHom_comp, Category.assoc, S.zero, comp_zero]
  simp -congrConsts only [restrictHom, comp_zero, sub_zero]
  have hi := congrFun hb (fun _ => i)
  change b (fun _ => i) ≫ S.g = c (fun _ => i) at hi
  rw [hi]
  exact sectionZero_augmentation R U S.X₃ V hUV f i

theorem ext_one_eq_zero (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i)
    (hzero : ∀ (t : Fin 1 → J)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) M 1), x = 0)
    (hprimitive : HasPrimitives R U M 0)
    (x : Ext.{u+1} (freeOpen R V) M 1) : x = 0 := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (freeOpen R V) hS x
    (Ext.eq_zero_of_injective _) rfl
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
  obtain ⟨g, rfl⟩ := shortExact_global_lift R U V hUV hcover S hS hzero hprimitive f
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Ext.comp_zero] at hy
  exact hy.symm

theorem ext_succ_eq_zero_of_injective_cech
    (V : Opens X) (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (hinjective : ∀ (I : SheafOfModules.{u} R) [Injective I] (q : ℕ),
      HasPrimitives R U I q)
    (n : ℕ)
    (hlocal : ∀ (q : ℕ) (t : Fin (q + 1) → J) (k : ℕ)
      (x : Ext.{u+1} (freeOpen R (intersection U t)) M (k + 1)), x = 0)
    (hprimitive : HasPrimitives R U M n)
    (x : Ext.{u+1} (freeOpen R V) M (n + 1)) : x = 0 := by
  induction n generalizing M with
  | zero =>
      exact ext_one_eq_zero R U M V hUV hcover (fun t x => hlocal 0 t 0 x) hprimitive x
  | succ n ih =>
      let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
      have hlocal' : ∀ (q : ℕ) (t : Fin (q + 1) → J) (k : ℕ)
          (y : Ext.{u+1} (freeOpen R (intersection U t)) S.X₃ (k + 1)), y = 0 := by
        intro q t k y
        obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃
          (freeOpen R (intersection U t)) hS y (n₁ := k + 2) rfl (hlocal q t (k + 1) _)
        rw [Ext.eq_zero_of_injective z, Ext.zero_comp] at hz
        exact hz.symm
      have hprimitive' : HasPrimitives R U S.X₃ n :=
        primitives_of_shortExact R U S hS n
          (fun t y => hlocal (n + 1) t 0 y) hprimitive (hinjective S.X₂ n)
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (freeOpen R V) hS x
        (Ext.eq_zero_of_injective _) (n₀ := n + 1) rfl
      rw [ih S.X₃ hlocal' hprimitive' y, Ext.zero_comp] at hy
      exact hy.symm

private abbrev opPacked_Source034_007_schemeFreeOpen (Y : Scheme.{u}) (V : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf V

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

theorem affine_ext_succ_eq_zero_of_injective_cech
    (Y : Scheme.{u}) [IsNoetherian Y] (A : Y.Modules) [A.IsQuasicoherent]
    (W : J → Y.Opens) (V : Y.Opens) (hWV : ∀ i, W i ≤ V)
    (hcover : V ≤ ⨆ i, W i)
    (haffine : ∀ (q : ℕ) (t : Fin (q + 1) → J), IsAffineOpen (intersection W t))
    (hinjective : ∀ (I : Y.Modules) [Injective I] (q : ℕ),
      HasPrimitives Y.ringCatSheaf W I q)
    (n : ℕ) (hprimitive : HasPrimitives Y.ringCatSheaf W A n)
    (x : Ext.{u+1} (C := Y.Modules) (opPacked_Source034_007_schemeFreeOpen Y V) A (n + 1)) : x = 0 := by
  exact ext_succ_eq_zero_of_injective_cech Y.ringCatSheaf W A V hWV hcover
    hinjective n (fun q t k y =>
      PiExponentSeshadri.FiniteCoverCohomology.affine_open_ext_zero
        (intersection W t) (haffine q t) A k y) hprimitive x

end
end PiExponent.GeometrySupport.CechHigher

end OAI

end Source034_007

-- Source: OAI.NumberTheory.PiExponent.Cohomology.FreeCechResolution
section Source034_008


namespace OAI

namespace PiExponent.GeometrySupport.FreeCechResolution

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology TopologicalSpace

universe u

def tupleSimplex (V : Type u) : SimplicialObject (Type u) where
  obj n := ToType n.unop → V
  map f := ↾fun t => t ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

def tupleAugmented (V : Type u) : SimplicialObject.Augmented (Type u) :=
  (tupleSimplex V).augmentOfIsTerminal Types.isTerminalPUnit

def tupleExtraDegeneracy {V : Type u} (p : V) :
    (tupleAugmented V).ExtraDegeneracy where
  s' := ↾fun _ _ => p
  s n := ↾fun t => Fin.cons p t
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    ext t
    funext i
    fin_cases i
    rfl
  s_comp_δ₀ n := by
    ext t
    funext i
    rfl
  s_comp_δ n i := by
    ext t
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · change (Fin.cons p t : Fin (n + 3) → V) (i.succ.succAbove j.succ) = t (i.succAbove j)
      simp -congrConsts only [Fin.succ_succAbove_succ]
      rfl
  s_comp_σ n i := by
    ext t
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · change (Fin.cons p t : Fin (n + 2) → V) (i.succ.predAbove j.succ) = t (i.predAbove j)
      simp -congrConsts only [Fin.succ_predAbove_succ]
      rfl

def freeTupleComplex (R : RingCat.{u}) (V : Type u) : ChainComplex (ModuleCat R) ℕ :=
  AlternatingFaceMapComplex.obj (tupleSimplex V ⋙ ModuleCat.free R)

theorem freeTupleComplex_exact (R : RingCat.{u}) (V : Type u) (q : ℕ) :
    (freeTupleComplex R V).ExactAt (q + 1) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    let : IsEmpty (Fin (q + 2) → V) := ⟨fun t => isEmptyElim (t 0)⟩
    change ((freeTupleComplex R V).sc (q + 1)).Exact
    apply ShortComplex.exact_of_isZero_X₂
    have hz : Subsingleton (((Fin (q + 2) → V) →₀ R)) := inferInstance
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R ((Fin (q + 2) → V) →₀ R))
  | inr h =>
    let p : V := Classical.choice h
    let e := ((tupleExtraDegeneracy p).map (ModuleCat.free R)).homotopyEquiv
    apply (exactAt_iff_of_quasiIsoAt e.hom (q + 1)).2
    exact HomologicalComplex.exactAt_single_obj (ComplexShape.down ℕ) 0 _
      (q + 1) (by omega)

def coverVertices {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X) :
    (Opens X)ᵒᵖ ⥤ Type u where
  obj W := {i : ι // W.unop ≤ U i}
  map f := ↾fun i => ⟨i.val, (leOfHom f.unop).trans i.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def tuplePresheaf {C : Type u} [Category.{u} C] (V : Cᵒᵖ ⥤ Type u) :
    SimplicialObject (Cᵒᵖ ⥤ Type u) where
  obj n :=
    { obj W := ToType n.unop → V.obj W
      map f := ↾fun t i => V.map f (t i)
      map_id W := by ext t i; simp -congrConsts
      map_comp f g := by ext t i; simp -congrConsts }
  map f := { app W := ↾fun t => t ∘ f.unop.toOrderHom }
  map_id _ := rfl
  map_comp _ _ := rfl

def freePresheafComplex {C : Type u} [Category.{u} C] (R : Cᵒᵖ ⥤ RingCat.{u})
    (V : Cᵒᵖ ⥤ Type u) : ChainComplex (PresheafOfModules.{u} R) ℕ :=
  AlternatingFaceMapComplex.obj (tuplePresheaf V ⋙ PresheafOfModules.free R)

theorem exact_of_objectwise {C : Type u} [Category.{u} C]
    (R : Cᵒᵖ ⥤ RingCat.{u}) (S : ShortComplex (PresheafOfModules.{u} R))
    (hS : ∀ W, (S.map (PresheafOfModules.evaluation R W)).Exact) : S.Exact := by
  simp -congrConsts only [ShortComplex.exact_iff_isZero_homology] at hS ⊢
  rw [IsZero.iff_id_eq_zero]
  ext1 W
  apply (IsZero.of_iso (hS W)
    (S.mapHomologyIso (PresheafOfModules.evaluation R W)).symm).eq_of_src

theorem evaluation_freePresheafComplex {C : Type u} [Category.{u} C]
    (R : Cᵒᵖ ⥤ RingCat.{u}) (V : Cᵒᵖ ⥤ Type u) (W : Cᵒᵖ) :
    ((PresheafOfModules.evaluation R W).mapHomologicalComplex _).obj
      (freePresheafComplex R V) = freeTupleComplex (R.obj W) (V.obj W) := by
  change ((alternatingFaceMapComplex _ ⋙
    (PresheafOfModules.evaluation R W).mapHomologicalComplex _).obj
      (tuplePresheaf V ⋙ PresheafOfModules.free R)) = _
  rw [map_alternatingFaceMapComplex]
  rfl

theorem freePresheafComplex_exact {C : Type u} [Category.{u} C]
    (R : Cᵒᵖ ⥤ RingCat.{u}) (V : Cᵒᵖ ⥤ Type u) (q : ℕ) :
    (freePresheafComplex R V).ExactAt (q + 1) := by
  change ((freePresheafComplex R V).sc (q + 1)).Exact
  apply exact_of_objectwise R
  intro W
  have h := freeTupleComplex_exact (R.obj W) (V.obj W) q
  rw [← evaluation_freePresheafComplex R V W] at h
  exact h

def freeSheafComplex {X : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (V : (Opens X)ᵒᵖ ⥤ Type u) : ChainComplex (SheafOfModules.{u} R) ℕ :=
  ((PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex _).obj
    (freePresheafComplex R.obj V)

theorem freeSheafComplex_exact {X : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (V : (Opens X)ᵒᵖ ⥤ Type u) (q : ℕ) :
    (freeSheafComplex R V).ExactAt (q + 1) := by
  change (((freePresheafComplex R.obj V).sc (q + 1)).map
    (PresheafOfModules.sheafification (𝟙 R.obj))).Exact
  exact (freePresheafComplex_exact R.obj V q).map _

end
end PiExponent.GeometrySupport.FreeCechResolution

end OAI

end Source034_008

-- Source: OAI.NumberTheory.PiExponent.Cohomology.FreeCechSections
section Source034_009


namespace OAI

namespace PiExponent.GeometrySupport.FreeCechSections

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechHigher FreeCechResolution
open scoped Simplicial BigOperators

universe u
variable {X : TopCat.{u}} {J : Type u} (U : J → Opens X)

def canonicalTuple {q : ℕ} (t : Fin (q + 1) → J) :
    ((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)).obj (op (intersection U t)) :=
  fun i => ⟨t i, iInf_le (fun j => U (t j)) i⟩

def tupleNatEquiv (F : (Opens X)ᵒᵖ ⥤ Type u) (q : ℕ) :
    (((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)) ⟶ F) ≃
      (∀ t : Fin (q + 1) → J, F.obj (op (intersection U t))) where
  toFun a t := a.app _ (canonicalTuple U t)
  invFun s :=
    { app W := ↾fun v =>
        F.map (homOfLE (le_iInf fun i => (v i).property)).op (s (fun i => (v i).val))
      naturality W V f := by
        ext v
        let t : Fin (q + 1) → J := fun i => (v i).val
        let h : W.unop ≤ intersection U t := le_iInf fun i => (v i).property
        exact F.map_comp_apply (homOfLE h).op f (s t) }
  left_inv a := by
    ext W v
    let t : Fin (q + 1) → J := fun i => (v i).val
    let h : W.unop ≤ intersection U t := le_iInf fun i => (v i).property
    have he : (((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)).map
        (homOfLE h).op) (canonicalTuple U t) = v := by
      funext i
      apply Subtype.ext
      rfl
    have hn := NatTrans.naturality_apply a (homOfLE h).op (canonicalTuple U t)
    rw [he] at hn
    exact hn.symm
  right_inv s := by
    funext t
    change F.map (𝟙 (op (intersection U t))) (s t) = s t
    rw [CategoryTheory.Functor.map_id]
    rfl

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (M : SheafOfModules.{u} R)

def freeTerm (q : ℕ) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj ((tuplePresheaf (coverVertices U)).obj (op ⦋q⦌)))

def sectionValuesEquiv (q : ℕ) : (freeTerm U R q ⟶ M) ≃
    (∀ t : Fin (q + 1) → J, M.val.obj (op (intersection U t))) :=
  ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).trans
    PresheafOfModules.freeHomEquiv).trans (tupleNatEquiv U _ q)

def sectionsEquiv (q : ℕ) : (freeTerm U R q ⟶ M) ≃ Cochain R U M q :=
  (sectionValuesEquiv U R M q).trans
    (Equiv.piCongrRight fun t => (freeOpenEquiv R M (intersection U t)).symm)

def tupleEmbedding {q : ℕ} (t : Fin (q + 1) → J) :
    yoneda.obj (intersection U t) ⟶ (tuplePresheaf (coverVertices U)).obj (op ⦋q⦌) :=
  yonedaEquiv.symm (canonicalTuple U t)

def generator {q : ℕ} (t : Fin (q + 1) → J) :
    freeOpen R (intersection U t) ⟶ freeTerm U R q :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((PresheafOfModules.free R.obj).map (tupleEmbedding U t))

theorem sectionsEquiv_apply (q : ℕ) (f : freeTerm U R q ⟶ M) (t : Fin (q + 1) → J) :
    sectionsEquiv U R M q f t = generator U R t ≫ f := by
  apply (freeOpenEquiv R M (intersection U t)).injective
  simp -congrConsts only [sectionsEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.apply_symm_apply]
  let g := (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)) f
  change (PresheafOfModules.freeHomEquiv g).app _ (canonicalTuple U t) =
    PresheafOfModules.freeYonedaEquiv
      ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)) (generator U R t ≫ f))
  symm
  have hs := congrArg PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_left
      ((PresheafOfModules.free R.obj).map (tupleEmbedding U t)) f)
  have hf := congrArg yonedaEquiv
    ((PresheafOfModules.freeAdjunction R.obj).homEquiv_naturality_left
      (tupleEmbedding U t) g)
  exact hs.trans (hf.trans (yonedaEquiv_comp (tupleEmbedding U t)
    (PresheafOfModules.freeHomEquiv g)))

theorem tupleEmbedding_face {q : ℕ} (t : Fin (q + 2) → J) (k : Fin (q + 2)) :
    tupleEmbedding U t ≫ (tuplePresheaf (coverVertices U)).δ k =
      yoneda.map (homOfLE (faceLE U t k)) ≫ tupleEmbedding U (t ∘ k.succAbove) := by
  simp -congrConsts only [tupleEmbedding]
  ext W v
  funext i
  apply Subtype.ext
  rfl

def freeFace (q : ℕ) (k : Fin (q + 2)) : freeTerm U R (q + 1) ⟶ freeTerm U R q :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((PresheafOfModules.free R.obj).map ((tuplePresheaf (coverVertices U)).δ k))

theorem generator_face {q : ℕ} (t : Fin (q + 2) → J) (k : Fin (q + 2)) :
    generator U R t ≫ freeFace U R q k =
      freeOpenMap R (homOfLE (faceLE U t k)) ≫ generator U R (t ∘ k.succAbove) := by
  simp -congrConsts only [generator, freeFace]
  let F : ((Opens X)ᵒᵖ ⥤ Type u) ⥤ SheafOfModules.{u} R :=
    PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (𝟙 R.obj)
  change F.map (tupleEmbedding U t) ≫ F.map ((tuplePresheaf (coverVertices U)).δ k) =
    F.map (yoneda.map (homOfLE (faceLE U t k))) ≫ F.map (tupleEmbedding U (t ∘ k.succAbove))
  exact (F.map_comp _ _).symm.trans
    ((congrArg (fun f => F.map f) (tupleEmbedding_face U t k)).trans (F.map_comp _ _))

def boundary (q : ℕ) : freeTerm U R (q + 1) ⟶ freeTerm U R q :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((freePresheafComplex R.obj (coverVertices U)).d (q + 1) q)

theorem boundary_eq_sum (q : ℕ) :
    boundary U R q = ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • freeFace U R q k := by
  let : (PresheafOfModules.sheafification (𝟙 R.obj)).Additive :=
    CategoryTheory.Functor.additive_of_preserves_binary_products _
  dsimp only [boundary, freePresheafComplex, freeTerm]
  rw [AlternatingFaceMapComplex.obj_d_eq]
  rw [CategoryTheory.Functor.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [CategoryTheory.Functor.map_zsmul]
  rfl

theorem boundary_squared (q : ℕ) : boundary U R (q + 1) ≫ boundary U R q = 0 := by
  unfold boundary
  erw [← CategoryTheory.Functor.map_comp, HomologicalComplex.d_comp_d,
    CategoryTheory.Functor.map_zero]
  rfl

def termShortComplex (q : ℕ) : ShortComplex (SheafOfModules.{u} R) :=
  ShortComplex.mk (boundary U R (q + 1)) (boundary U R q) (boundary_squared U R q)

theorem sectionsEquiv_boundary (q : ℕ) (f : freeTerm U R q ⟶ M) :
    sectionsEquiv U R M (q + 1) (boundary U R q ≫ f) =
      differential R U M (sectionsEquiv U R M q f) := by
  funext t
  rw [sectionsEquiv_apply, ← Category.assoc, boundary_eq_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp -congrConsts only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, generator_face,
    Category.assoc, CechHigher.differential, sectionsEquiv_apply, CechOne.restrictHom]

theorem hasPrimitives_of_exact [Injective M] (q : ℕ)
    (hexact : (termShortComplex U R q).Exact) : HasPrimitives R U M q := by
  intro c hc
  let f := (sectionsEquiv U R M (q + 1)).symm c
  have hf : boundary U R (q + 1) ≫ f = 0 := by
    apply (sectionsEquiv U R M (q + 2)).injective
    rw [sectionsEquiv_boundary]
    have he : sectionsEquiv U R M (q + 1) f = c :=
      (sectionsEquiv U R M (q + 1)).apply_symm_apply c
    rw [he, hc]
    funext t
    rw [sectionsEquiv_apply, comp_zero]
    rfl
  let g : freeTerm U R q ⟶ M := hexact.descToInjective f hf
  refine ⟨sectionsEquiv U R M q g, ?_⟩
  rw [← sectionsEquiv_boundary]
  exact (congrArg (fun f : freeTerm U R (q + 1) ⟶ M => sectionsEquiv U R M (q + 1) f)
    (hexact.comp_descToInjective f hf)).trans
      ((sectionsEquiv U R M (q + 1)).apply_symm_apply c)

theorem injective_hasPrimitives [Injective M] (q : ℕ) : HasPrimitives R U M q := by
  apply hasPrimitives_of_exact U R M q
  have h := freeSheafComplex_exact R (coverVertices U) q
  exact (HomologicalComplex.exactAt_iff'
    (K := freeSheafComplex R (coverVertices U)) (i := q + 2) (j := q + 1) (k := q)
    (by simp -congrConsts) (by simp -congrConsts)).mp h

theorem ext_succ_eq_zero (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (n : ℕ)
    (hlocal : ∀ (q : ℕ) (t : Fin (q + 1) → J) (k : ℕ)
      (x : CategoryTheory.Abelian.Ext.{u+1}
        (freeOpen R (intersection U t)) M (k + 1)), x = 0)
    (hprimitive : HasPrimitives R U M n)
    (x : CategoryTheory.Abelian.Ext.{u+1} (freeOpen R V) M (n + 1)) : x = 0 := by
  exact ext_succ_eq_zero_of_injective_cech R U M V hUV hcover
    (fun I _ q => injective_hasPrimitives U R I q) n hlocal hprimitive x

private abbrev opPacked_Source034_009_opPrivate034_009_schemeFreeOpen (Y : AlgebraicGeometry.Scheme.{u}) (V : Y.Opens) : Y.Modules :=
  freeOpen Y.ringCatSheaf V

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

theorem affine_ext_succ_eq_zero
    (Y : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsNoetherian Y]
    (A : Y.Modules) [A.IsQuasicoherent]
    (W : J → Y.Opens) (V : Y.Opens) (hWV : ∀ i, W i ≤ V)
    (hcover : V ≤ ⨆ i, W i)
    (haffine : ∀ (q : ℕ) (t : Fin (q + 1) → J),
      AlgebraicGeometry.IsAffineOpen (intersection W t))
    (n : ℕ) (hprimitive : HasPrimitives Y.ringCatSheaf W A n)
    (x : CategoryTheory.Abelian.Ext.{u+1} (C := Y.Modules)
      (opPacked_Source034_009_opPrivate034_009_schemeFreeOpen Y V) A (n + 1)) : x = 0 := by
  exact affine_ext_succ_eq_zero_of_injective_cech Y A W V hWV hcover haffine
    (fun I hI q => @injective_hasPrimitives _ _ W Y.ringCatSheaf I hI q) n hprimitive x

end
end PiExponent.GeometrySupport.FreeCechSections

end OAI

end Source034_009

-- Source: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveTwistCech
section Source034_010


namespace OAI

namespace PiExponent.ProjectiveTwistCech

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open PiExponent.ProjectiveMonomialCech

universe u
variable {X : Scheme.{u}} {ι K : Type u} [Fintype ι] [AddCommGroup K]

private abbrev opPacked_Source034_010_opPrivate034_010_schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V

structure LaurentCechPresentation (U : ι → X.Opens) (M : X.Modules) (d : ℤ) where
  coefficient : ∀ q (t : Fin (q + 1) → ι),
    (opPacked_Source034_010_opPrivate034_010_schemeFreeOpen (GeometrySupport.CechHigher.intersection U t) ⟶ M) →+
      Laurent ι K d
  injective : ∀ q t, Function.Injective (coefficient q t)
  regular : ∀ q t b, RegularOn (Set.range t) (coefficient q t b)
  surjective : ∀ q t p, RegularOn (Set.range t) p → ∃ b, coefficient q t b = p
  restriction : ∀ q (t : Fin (q + 2) → ι) (k : Fin (q + 2)) b,
    coefficient (q + 1) t
      (GeometrySupport.CechOne.restrictHom X.ringCatSheaf
        (GeometrySupport.CechHigher.faceLE U t k) b) =
      coefficient q (t ∘ k.succAbove) b

namespace LaurentCechPresentation

variable {U : ι → X.Opens} {M : X.Modules} {d : ℤ}
    (P : LaurentCechPresentation (K := K) U M d)

def toLaurent {q : ℕ} (c : GeometrySupport.CechHigher.Cochain X.ringCatSheaf U M q) :
    ProjectiveMonomialCechHigher.Cochain ι (Laurent ι K d) q :=
  fun t => P.coefficient q t (c t)

theorem toLaurent_differential {q : ℕ}
    (c : GeometrySupport.CechHigher.Cochain X.ringCatSheaf U M q) :
    P.toLaurent (GeometrySupport.CechHigher.differential X.ringCatSheaf U M c) =
      ProjectiveMonomialCechHigher.differential (P.toLaurent c) := by
  funext t
  simp -congrConsts only [toLaurent, GeometrySupport.CechHigher.differential,
    ProjectiveMonomialCechHigher.differential]
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  erw [map_zsmul, P.restriction]

include P in

theorem hasPrimitives (hd : 0 ≤ d) (q : ℕ) :
    GeometrySupport.CechHigher.HasPrimitives X.ringCatSheaf U M q := by
  intro c hc
  have hregular : ProjectiveMonomialCechHigher.Regular (P.toLaurent c) :=
    fun t => P.regular _ t _
  have hclosed : ProjectiveMonomialCechHigher.differential (P.toLaurent c) = 0 := by
    rw [← P.toLaurent_differential, hc]
    funext t
    exact map_zero _
  obtain ⟨B, hB, hCB⟩ :=
    ProjectiveMonomialCechHigher.nonnegative_twist_cech_exact_all_positive hd
      (P.toLaurent c) hregular hclosed
  choose b hb using fun t => P.surjective q t (B t) (hB t)
  refine ⟨b, ?_⟩
  funext t
  apply P.injective (q + 1) t
  have hcochain : P.toLaurent b = B := funext hb
  have h := congrFun (P.toLaurent_differential b) t
  rw [hcochain, hCB] at h
  exact h

end LaurentCechPresentation

end
end PiExponent.ProjectiveTwistCech

end OAI

end Source034_010

-- Source: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveTwistAcyclicity
section Source035_000


namespace OAI

namespace PiExponent.ProjectiveTwistAcyclicity

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Abelian
open PiExponentSeshadri.ModuleFlasque
open PiExponent.GeometrySupport.CechOne
open PiExponent.ProjectiveMonomialCech

universe u
variable {X : Scheme.{u}} {ι K : Type u} [Fintype ι] [AddCommGroup K]

private abbrev opPacked_Source035_000_schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V

private abbrev opPacked_Source035_000_schemeUnit : X.Modules := SheafOfModules.unit X.ringCatSheaf

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

structure LaurentChartPresentation (U : ι → X.Opens) (M : X.Modules) (d : ℤ) where
  vertex : ∀ i, (opPacked_Source035_000_schemeFreeOpen (U i) ⟶ M) →+ Laurent ι K d
  vertex_regular : ∀ i b, RegularOn {i} (vertex i b)
  vertex_surjective : ∀ i p, RegularOn {i} p → ∃ b, vertex i b = p
  pair : ∀ i j, (opPacked_Source035_000_schemeFreeOpen (U i ⊓ U j) ⟶ M) →+ Laurent ι K d
  pair_injective : ∀ i j, Function.Injective (pair i j)
  pair_regular : ∀ i j c, RegularOn {i, j} (pair i j c)
  pair_left : ∀ i j b, pair i j (restrictHom X.ringCatSheaf inf_le_left b) = vertex i b
  pair_right : ∀ i j b, pair i j (restrictHom X.ringCatSheaf inf_le_right b) = vertex j b
  triple : ∀ i j k, (opPacked_Source035_000_schemeFreeOpen ((U i ⊓ U j) ⊓ U k) ⟶ M) →+ Laurent ι K d
  triple_first : ∀ i j k c, triple i j k
      (restrictHom X.ringCatSheaf inf_le_left c) = pair i j c
  triple_second : ∀ i j k c, triple i j k
      (restrictHom X.ringCatSheaf
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right) c) = pair j k c
  triple_outer : ∀ i j k c, triple i j k
      (restrictHom X.ringCatSheaf
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right) c) = pair i k c

theorem hasPrimitives_of_laurent_charts {U : ι → X.Opens} {M : X.Modules} {d : ℤ}
    (hd : 0 ≤ d) (P : LaurentChartPresentation (K := K) U M d) :
    HasPrimitives X.ringCatSheaf U M := by
  intro c hc
  let C (i j : ι) : Laurent ι K d := P.pair i j (c i j)
  have hregular : ∀ i j, RegularOn {i, j} (C i j) := fun i j => P.pair_regular i j _
  have hcoc : ∀ i j k, C i j + C j k = C i k := by
    intro i j k
    have h := congrArg (P.triple i j k) (hc i j k)
    erw [map_add] at h
    simpa -congrConsts only [P.triple_first, P.triple_second, P.triple_outer] using h
  obtain ⟨B, hB, hCB⟩ := nonnegative_twist_cech_exact hd C hregular hcoc
  choose b hb using fun i => P.vertex_surjective i (B i) (hB i)
  refine ⟨b, fun i j => ?_⟩
  apply P.pair_injective i j
  erw [map_sub, P.pair_right, P.pair_left, hb j, hb i]
  exact hCB i j

theorem ext_one_eq_zero_of_laurent_charts [IsNoetherian X]
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (d : ℤ) (hd : 0 ≤ d)
    (P : LaurentChartPresentation (K := K) U M d)
    (x : Ext.{u+1} (C := X.Modules) (opPacked_Source035_000_schemeUnit (X := X)) M 1) : x = 0 := by
  let e : opPacked_Source035_000_schemeFreeOpen (X := X) ⊤ ≅ opPacked_Source035_000_schemeUnit (X := X) :=
    PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf
  have hz : ∀ z : Ext.{u+1} (C := X.Modules) (opPacked_Source035_000_schemeFreeOpen ⊤) M 1, z = 0 := by
    apply ext_one_eq_zero_of_primitives X.ringCatSheaf U ⊤ (fun _ => le_top)
      (by rw [hcover]) M
    · intro i z
      exact PiExponentSeshadri.FiniteCoverCohomology.affine_open_ext_zero (U i) (hU i) M 0 z
    · exact hasPrimitives_of_laurent_charts hd P
  have h := congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add 1))
    (hz ((Ext.mk₀ e.hom).comp x (zero_add 1)))
  simpa -congrConsts only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h

theorem ext_succ_eq_zero_of_laurent_cech_charts [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (d : ℤ) (hd : 0 ≤ d)
    (P : ProjectiveTwistCech.LaurentCechPresentation (K := K) U M d)
    (q : ℕ) (x : Ext.{u+1} (C := X.Modules) (opPacked_Source035_000_schemeUnit (X := X)) M (q + 1)) : x = 0 := by
  let e : opPacked_Source035_000_schemeFreeOpen (X := X) ⊤ ≅ opPacked_Source035_000_schemeUnit (X := X) :=
    PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf
  have hz : ∀ z : Ext.{u+1} (C := X.Modules) (opPacked_Source035_000_schemeFreeOpen ⊤) M (q + 1), z = 0 := by
    apply GeometrySupport.CechHigher.affine_ext_succ_eq_zero_of_injective_cech
      X M U ⊤ (fun _ => le_top) (by rw [hcover])
    · intro n t
      exact IsAffineOpen.iInf (fun i => hU (t i))
    · intro I hI n
      exact @GeometrySupport.FreeCechSections.injective_hasPrimitives _ _ U X.ringCatSheaf I hI n
    · exact P.hasPrimitives hd q
  have h := congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add (q + 1)))
    (hz ((Ext.mk₀ e.hom).comp x (zero_add (q + 1))))
  simpa -congrConsts only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h

end
end PiExponent.ProjectiveTwistAcyclicity

end OAI

end Source035_000

-- Source: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveLaurentTransitions
section Source035_001


namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveLaurentTransitions
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
variable {ι R : Type*} [Fintype ι] [CommRing R]

def standardExponent (i : ι) (d : ℤ) : ι → ℤ := fun k => if k = i then d else 0

omit [Fintype ι] in
@[simp] theorem standardExponent_self (i : ι) (d : ℤ) : standardExponent i d i = d := by
  simp -congrConsts [standardExponent]

omit [Fintype ι] in
@[simp] theorem standardExponent_other (i k : ι) (d : ℤ) (hk : k ≠ i) :
    standardExponent i d k = 0 := by simp -congrConsts [standardExponent, hk]

def zeroDegreeExponent (i : ι) : ({j : ι // j ≠ i} → ℤ) →+ (ι → ℤ) where
  toFun b := (fullEncode i 0 b).val
  map_zero' := by
    funext k
    by_cases hk : k = i
    · subst k; simp -congrConsts
    · exact fullEncode_other i 0 0 ⟨k, hk⟩
  map_add' a b := by
    funext k
    by_cases hk : k = i
    · subst k; simp -congrConsts [fullEncode_self, Finset.sum_add_distrib, add_comm]
    · change (fullEncode i 0 (a + b)).val (⟨k, hk⟩ : {j : ι // j ≠ i}) = _
      rw [fullEncode_other i 0 (a + b) ⟨k, hk⟩]
      change a ⟨k, hk⟩ + b ⟨k, hk⟩ = (fullEncode i 0 a).val k + (fullEncode i 0 b).val k
      rw [show (fullEncode i 0 a).val k = a ⟨k, hk⟩ from fullEncode_other i 0 a ⟨k, hk⟩,
        show (fullEncode i 0 b).val k = b ⟨k, hk⟩ from fullEncode_other i 0 b ⟨k, hk⟩]

theorem zeroDegreeExponent_injective (i : ι) : Function.Injective (zeroDegreeExponent i) := by
  intro a b h
  funext j
  have hj := congrFun h j.val
  simpa -congrConsts only [zeroDegreeExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fullEncode_other] using hj

theorem fullEncode_eq_standard_add (i : ι) (d : ℤ)
    (b : {j : ι // j ≠ i} → ℤ) :
    (fullEncode i d b).val = standardExponent i d + zeroDegreeExponent i b := by
  funext k
  by_cases hk : k = i
  · subst k
    simp -congrConsts [zeroDegreeExponent, sub_eq_add_neg]
  · simp -congrConsts only [Pi.add_apply, standardExponent_other i k d hk, zero_add]
    exact (fullEncode_other i d b ⟨k, hk⟩).trans (fullEncode_other i 0 b ⟨k, hk⟩).symm

theorem zeroDegreeExponent_coordinate (i : ι) (j : {j : ι // j ≠ i}) :
    zeroDegreeExponent i (natExponentHom i (Finsupp.single j 1)) =
      standardExponent j.val 1 - standardExponent i 1 := by
  classical
  funext k
  by_cases hk : k = i
  · subst k
    simp -congrConsts [zeroDegreeExponent, fullEncode_self, natExponentHom, standardExponent,
      Ne.symm j.property, Finsupp.single_apply]
  · change (fullEncode i 0 _).val k = _
    rw [show (fullEncode i 0 _).val k =
      natExponentHom i (Finsupp.single j 1) ⟨k, hk⟩ from fullEncode_other i 0 _ ⟨k, hk⟩]
    simp -congrConsts [natExponentHom, standardExponent, hk, Finsupp.single_apply, Subtype.ext_iff, eq_comm]

abbrev FullGroupAlgebra := AddMonoidAlgebra R (ι → ℤ)

def chartToFull (i : ι) : chartGroupAlgebra (R := R) i →+* FullGroupAlgebra (ι := ι) (R := R) :=
  AddMonoidAlgebra.mapDomainRingHom R (zeroDegreeExponent i)

theorem chartToFull_injective (i : ι) : Function.Injective (chartToFull (R := R) i) :=
  AddMonoidAlgebra.mapDomain_injective (zeroDegreeExponent_injective i)

def laurentToFull (d : ℤ) : Laurent ι R d →+ FullGroupAlgebra (ι := ι) (R := R) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    (Finsupp.mapDomain.addMonoidHom (fun a : Monomial ι d => a.val))

theorem laurentToFull_injective (d : ℤ) : Function.Injective (laurentToFull (ι := ι) (R := R) d) :=
  AddMonoidAlgebra.coeffAddEquiv.symm.injective.comp
    (Finsupp.mapDomain_injective Subtype.val_injective)

@[simp] theorem laurentToFull_single (d : ℤ) (a : Monomial ι d) (r : R) :
    laurentToFull d (Finsupp.single a r) = AddMonoidAlgebra.single a.val r := by
  simp -congrConsts [laurentToFull]

theorem laurentToFull_groupAlgebraToLaurent (i : ι) (d : ℤ)
    (p : chartGroupAlgebra (R := R) i) :
    laurentToFull d (groupAlgebraToLaurent i d p) =
      AddMonoidAlgebra.single (standardExponent i d) 1 * chartToFull i p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp -congrConsts
  | add p q hp hq => simp -congrConsts only [map_add, hp, hq, mul_add]
  | single a r =>
      change laurentToFull d (Finsupp.domCongr (fullExponentEquiv i d) (Finsupp.single a r)) = _
      simp -congrConsts [chartToFull, laurentToFull_single,
        fullExponentEquiv, AddMonoidAlgebra.single_mul_single]
      exact congrArg (fun exponent => AddMonoidAlgebra.single exponent r)
        (fullEncode_eq_standard_add i d a)

def overlapToFull (i : ι) (s : Finset {j : ι // j ≠ i}) :
    Localization.Away (chartProduct (R := R) i s) →+* FullGroupAlgebra (ι := ι) (R := R) :=
  (chartToFull i).comp (overlapToGroupAlgebra i s)

theorem overlapToFull_injective (i : ι) (s : Finset {j : ι // j ≠ i}) :
    Function.Injective (overlapToFull (R := R) i s) :=
  (chartToFull_injective i).comp (overlapToGroupAlgebra_injective i s)

@[simp] theorem laurentToFull_overlapLaurent (i : ι) (d : ℤ)
    (s : Finset {j : ι // j ≠ i}) (z : Localization.Away (chartProduct (R := R) i s)) :
    laurentToFull d (overlapLaurent i d s z) =
      AddMonoidAlgebra.single (standardExponent i d) 1 * overlapToFull i s z :=
  laurentToFull_groupAlgebraToLaurent i d _

@[simp] theorem overlapToFull_X (i : ι) (s : Finset {j : ι // j ≠ i})
    (k : {j : ι // j ≠ i}) :
    overlapToFull (R := R) i s (algebraMap _ _ (MvPolynomial.X (R := R) k)) =
      AddMonoidAlgebra.single (standardExponent k.val 1 - standardExponent i 1) 1 := by
  simp -congrConsts [overlapToFull, chartToFull, zeroDegreeExponent_coordinate]

@[simp] theorem overlapToFull_C (i : ι) (s : Finset {j : ι // j ≠ i}) (r : R) :
    overlapToFull (R := R) i s (algebraMap _ _ (MvPolynomial.C (σ := {j : ι // j ≠ i}) r)) =
      AddMonoidAlgebra.single 0 r := by
  simp -congrConsts only [overlapToFull, RingHom.comp_apply, overlapToGroupAlgebra_base]
  change AddMonoidAlgebra.mapDomain (zeroDegreeExponent i)
    (AddMonoidAlgebra.mapDomain (natExponentHom i) (AddMonoidAlgebra.single 0 r)) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
  simp -congrConsts only [map_zero]

theorem overlapToFull_natural_of_generators (i j : ι)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hC : ∀ r : R, overlapToFull j t
      (f (algebraMap _ _ (MvPolynomial.C (σ := {k : ι // k ≠ i}) r))) =
        AddMonoidAlgebra.single 0 r)
    (hX : ∀ k : {k : ι // k ≠ i}, overlapToFull j t
      (f (algebraMap _ _ (MvPolynomial.X (R := R) k))) =
        AddMonoidAlgebra.single (standardExponent k.val 1 - standardExponent i 1) 1) :
    (overlapToFull j t).comp f = overlapToFull i s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartProduct (R := R) i s))
  apply MvPolynomial.ringHom_ext
  · intro r
    simpa -congrConsts only [RingHom.comp_apply, overlapToFull_C] using hC r
  · intro k
    simpa -congrConsts only [RingHom.comp_apply, overlapToFull_X] using hX k

theorem overlapLaurent_change_pivot (i j : ι) (d : ℤ)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hf : (overlapToFull j t).comp f = overlapToFull i s)
    (u : Localization.Away (chartProduct (R := R) j t))
    (hu : overlapToFull j t u =
      AddMonoidAlgebra.single (standardExponent i d - standardExponent j d) 1)
    (z : Localization.Away (chartProduct (R := R) i s)) :
    overlapLaurent j d t (u * f z) = overlapLaurent i d s z := by
  apply laurentToFull_injective d
  rw [laurentToFull_overlapLaurent, laurentToFull_overlapLaurent, map_mul, hu, ← mul_assoc,
    AddMonoidAlgebra.single_mul_single]
  have he : standardExponent j d + (standardExponent i d - standardExponent j d) =
      standardExponent i d := by abel
  rw [he, one_mul]
  have hz := RingHom.congr_fun hf z
  change overlapToFull j t (f z) = overlapToFull i s z at hz
  rw [hz]

theorem overlapLaurent_change_pivot_pow (i j : ι) (n : ℕ)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hf : (overlapToFull j t).comp f = overlapToFull i s)
    (u : Localization.Away (chartProduct (R := R) j t))
    (hu : overlapToFull j t u =
      AddMonoidAlgebra.single (standardExponent i 1 - standardExponent j 1) 1)
    (z : Localization.Away (chartProduct (R := R) i s)) :
    overlapLaurent j (n : ℤ) t (u ^ n * f z) = overlapLaurent i (n : ℤ) s z := by
  apply overlapLaurent_change_pivot i j (n : ℤ) s t f hf (u ^ n) _ z
  rw [map_pow, hu, AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  funext k
  simp -congrConsts [standardExponent, mul_sub]

def fullMonomialUnit (a : ι → ℤ) : (FullGroupAlgebra (ι := ι) (R := R))ˣ where
  val := AddMonoidAlgebra.single a 1
  inv := AddMonoidAlgebra.single (-a) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single]; simp -congrConsts only [add_neg_cancel, one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single]; simp -congrConsts only [neg_add_cancel, one_mul]; rfl

def fullMonomialUnits : Multiplicative (ι → ℤ) →* (FullGroupAlgebra (ι := ι) (R := R))ˣ where
  toFun a := fullMonomialUnit a.toAdd
  map_one' := by apply Units.ext; rfl
  map_mul' a b := by
    apply Units.ext
    change AddMonoidAlgebra.single (a.toAdd + b.toAdd) 1 =
      AddMonoidAlgebra.single a.toAdd 1 * AddMonoidAlgebra.single b.toAdd 1
    rw [AddMonoidAlgebra.single_mul_single, one_mul]

omit [Fintype ι] in

theorem fullMonomialUnit_zpow (a : ι → ℤ) (d : ℤ) :
    fullMonomialUnit (R := R) (d • a) = (fullMonomialUnit a) ^ d := by
  have h := map_zpow (fullMonomialUnits (ι := ι) (R := R)) (Multiplicative.ofAdd a) d
  exact h

theorem map_coordinate_unit_zpow (j : ι) (t : Finset {k : ι // k ≠ j})
    (u : (Localization.Away (chartProduct (R := R) j t))ˣ) (a : ι → ℤ)
    (hu : overlapToFull j t (u : Localization.Away (chartProduct (R := R) j t)) =
      AddMonoidAlgebra.single a 1) (d : ℤ) :
    overlapToFull j t (↑(u ^ d) : Localization.Away (chartProduct (R := R) j t)) =
      AddMonoidAlgebra.single (d • a) 1 := by
  have h : Units.map (overlapToFull j t).toMonoidHom u = fullMonomialUnit a :=
    Units.ext hu
  calc
    _ = ↑((Units.map (overlapToFull j t).toMonoidHom u) ^ d) := by
      exact congrArg
        (fun v : (FullGroupAlgebra (ι := ι) (R := R))ˣ =>
          (v : FullGroupAlgebra (ι := ι) (R := R)))
        (map_zpow (Units.map (overlapToFull j t).toMonoidHom) u d)
    _ = ↑((fullMonomialUnit (R := R) a) ^ d) := by rw [h]
    _ = _ := by rw [← fullMonomialUnit_zpow]; rfl

theorem overlapLaurent_change_pivot_zpow (i j : ι) (d : ℤ)
    (s : Finset {k : ι // k ≠ i}) (t : Finset {k : ι // k ≠ j})
    (f : Localization.Away (chartProduct (R := R) i s) →+*
      Localization.Away (chartProduct (R := R) j t))
    (hf : (overlapToFull j t).comp f = overlapToFull i s)
    (u : (Localization.Away (chartProduct (R := R) j t))ˣ)
    (hu : overlapToFull j t (u : Localization.Away (chartProduct (R := R) j t)) =
      AddMonoidAlgebra.single (standardExponent i 1 - standardExponent j 1) 1)
    (z : Localization.Away (chartProduct (R := R) i s)) :
    overlapLaurent j d t ((↑(u ^ d) : Localization.Away (chartProduct (R := R) j t)) * f z) = overlapLaurent i d s z := by
  apply overlapLaurent_change_pivot i j d s t f hf
    (↑(u ^ d) : Localization.Away (chartProduct (R := R) j t)) _ z
  rw [map_coordinate_unit_zpow j t u _ hu d]
  congr 1
  funext k
  simp -congrConsts [standardExponent, mul_sub]

theorem overlapToFull_ratio (i j k : ι) (t : Finset {l : ι // l ≠ j})
    (x y yinv : Localization.Away (chartProduct (R := R) j t))
    (hx : overlapToFull j t x =
      AddMonoidAlgebra.single (standardExponent k 1 - standardExponent j 1) 1)
    (hy : overlapToFull j t y =
      AddMonoidAlgebra.single (standardExponent i 1 - standardExponent j 1) 1)
    (hinv : y * yinv = 1) :
    overlapToFull j t (x * yinv) =
      AddMonoidAlgebra.single (standardExponent k 1 - standardExponent i 1) 1 := by
  have hcancel := congrArg (overlapToFull j t) hinv
  rw [map_mul, hy, map_one] at hcancel
  have hunit : IsUnit (AddMonoidAlgebra.single
      (standardExponent i 1 - standardExponent j 1) (1 : R)) :=
    (fullMonomialUnit (R := R) (standardExponent i 1 - standardExponent j 1)).isUnit
  have hi : overlapToFull j t yinv = AddMonoidAlgebra.single
      (standardExponent j 1 - standardExponent i 1) 1 := by
    apply hunit.mul_left_cancel
    rw [hcancel, AddMonoidAlgebra.single_mul_single]
    have he : standardExponent i 1 - standardExponent j 1 +
        (standardExponent j 1 - standardExponent i 1) = 0 := by abel
    rw [he, one_mul]
    rfl
  rw [map_mul, hx, hi, AddMonoidAlgebra.single_mul_single]
  have he : standardExponent k 1 - standardExponent j 1 +
      (standardExponent j 1 - standardExponent i 1) =
      standardExponent k 1 - standardExponent i 1 := by abel
  rw [he, one_mul]

end
end PiExponent.GeometrySupport.ProjectiveLaurentTransitions

end OAI

end Source035_001

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateFiniteValues
section Source035_002


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.ProjectiveChartSections
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)

lemma coordinateFiniteRingEquiv_restrict_apply (i : σ) (a : Finset (ChartVariables i))
    (x : Γ(X,SectionOpens.isoOpen (s i))) :
    coordinateFiniteRingEquiv M s k hc f hf i a
      (X.presheaf.map (homOfLE (show coordinateFiniteOpen M s i a ≤
        SectionOpens.isoOpen (s i) from inf_le_left)).op x) =
      algebraMap _ _ (coordinateSectionRingEquiv M k s hc f hf i x) := by
  have h := coordinateFiniteRingEquiv_restrict M k s hc f hf i a
    (coordinateSectionRingEquiv M k s hc f hf i x)
  simpa -congrConsts only [RingEquiv.symm_apply_apply] using h

lemma coordinateFiniteRingEquiv_coordinate (i : σ) (a : Finset (ChartVariables i)) (j : σ) :
    coordinateFiniteRingEquiv M s k hc f hf i a
      (X.presheaf.map (homOfLE (show coordinateFiniteOpen M s i a ≤
        SectionOpens.isoOpen (s i) from inf_le_left)).op
        ((SectionOpens.isoOpen (s i)).topIso.hom
          (coefficient (sectionFrame (s i))
            (restrictSection (SectionOpens.isoOpen (s i)).ι (s j))))) =
      algebraMap _ _ (chartToPoly (R := K) i (chartCoordinate i j)) := by
  rw [coordinateFiniteRingEquiv_restrict_apply, coordinateSectionRingEquiv_coordinate]

lemma coordinateFiniteRingEquiv_constant (i : σ) (a : Finset (ChartVariables i)) (r : K) :
    coordinateFiniteRingEquiv M s k hc f hf i a
      (X.presheaf.map (homOfLE (show coordinateFiniteOpen M s i a ≤ ⊤ from le_top)).op (k r)) =
      algebraMap _ _ (MvPolynomial.C (σ := ChartVariables i) r) := by
  have h := coordinateFiniteRingEquiv_restrict_apply M s k hc f hf i a
    (X.presheaf.map (homOfLE (show SectionOpens.isoOpen (s i) ≤ ⊤ from le_top)).op (k r))
  rw [coordinateSectionRingEquiv_constant] at h
  convert h using 1
  change _ = coordinateFiniteRingEquiv M s k hc f hf i a
    ((X.presheaf.map _ ≫ X.presheaf.map _) (k r))
  rw [← Functor.map_comp]
  rfl

lemma coordinateFiniteRingEquiv_symm_constant (i : σ) (a : Finset (ChartVariables i)) (r : K) :
    (coordinateFiniteRingEquiv M s k hc f hf i a).symm
      (algebraMap _ _ (MvPolynomial.C (σ := ChartVariables i) r)) =
    X.presheaf.map (homOfLE (show coordinateFiniteOpen M s i a ≤ ⊤ from le_top)).op (k r) := by
  apply (coordinateFiniteRingEquiv M s k hc f hf i a).injective
  rw [RingEquiv.apply_symm_apply, coordinateFiniteRingEquiv_constant]

lemma coordinateFiniteRingEquiv_symm_X (i : σ) (a : Finset (ChartVariables i))
    (j : ChartVariables i) :
    (coordinateFiniteRingEquiv M s k hc f hf i a).symm
      (algebraMap _ _ (MvPolynomial.X (R := K) j)) =
      X.presheaf.map (homOfLE (show coordinateFiniteOpen M s i a ≤
        SectionOpens.isoOpen (s i) from inf_le_left)).op
        ((SectionOpens.isoOpen (s i)).topIso.hom
          (coefficient (sectionFrame (s i))
            (restrictSection (SectionOpens.isoOpen (s i)).ι (s j.val)))) := by
  apply (coordinateFiniteRingEquiv M s k hc f hf i a).injective
  rw [RingEquiv.apply_symm_apply, coordinateFiniteRingEquiv_coordinate,
    chartToPoly_coordinate, dif_neg j.property]

def coordinateFiniteTransition (i j : σ) (a : Finset (ChartVariables i))
    (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a) :
    Localization.Away (chartProduct (R := K) i a) →+*
      Localization.Away (chartProduct (R := K) j b) :=
  (coordinateFiniteRingEquiv M s k hc f hf j b).toRingHom.comp
    ((X.presheaf.map (homOfLE h).op).hom.comp
      (coordinateFiniteRingEquiv M s k hc f hf i a).symm.toRingHom)

lemma coordinateFiniteTransition_constant (i j : σ) (a : Finset (ChartVariables i))
    (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a) (r : K) :
    coordinateFiniteTransition M s k hc f hf i j a b h
      (algebraMap _ _ (MvPolynomial.C (σ := ChartVariables i) r)) =
      algebraMap _ _ (MvPolynomial.C (σ := ChartVariables j) r) := by
  change coordinateFiniteRingEquiv M s k hc f hf j b
    (X.presheaf.map (homOfLE h).op
      ((coordinateFiniteRingEquiv M s k hc f hf i a).symm _)) = _
  rw [coordinateFiniteRingEquiv_symm_constant]
  change coordinateFiniteRingEquiv M s k hc f hf j b
    ((X.presheaf.map _ ≫ X.presheaf.map _) (k r)) = _
  rw [← Functor.map_comp]
  exact coordinateFiniteRingEquiv_constant M s k hc f hf j b r

lemma coordinateFiniteTransition_same_pivot (i : σ) (a b : Finset (ChartVariables i))
    (h : coordinateFiniteOpen M s i b ≤ coordinateFiniteOpen M s i a)
    (p : MvPolynomial (ChartVariables i) K) :
    coordinateFiniteTransition M s k hc f hf i i a b h (algebraMap _ _ p) =
      algebraMap _ _ p := by
  have he : (coordinateFiniteRingEquiv M s k hc f hf i a).symm (algebraMap _ _ p) =
      X.presheaf.map (homOfLE (show coordinateFiniteOpen M s i a ≤
        SectionOpens.isoOpen (s i) from inf_le_left)).op
        ((coordinateSectionRingEquiv M k s hc f hf i).symm p) := by
    apply (coordinateFiniteRingEquiv M s k hc f hf i a).injective
    rw [RingEquiv.apply_symm_apply, coordinateFiniteRingEquiv_restrict]
  change coordinateFiniteRingEquiv M s k hc f hf i b
    (X.presheaf.map (homOfLE h).op
      ((coordinateFiniteRingEquiv M s k hc f hf i a).symm _)) = _
  rw [he]
  change coordinateFiniteRingEquiv M s k hc f hf i b
    ((X.presheaf.map _ ≫ X.presheaf.map _) _) = _
  rw [← Functor.map_comp]
  exact coordinateFiniteRingEquiv_restrict M k s hc f hf i b p

end
end PiExponentSeshadri.Projective

end OAI

end Source035_002

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateRatios
section Source035_003


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry Frames ModuleFlasque RestrictionCohomology
open PiExponentSeshadri.ProjectiveChartSections
variable {X : Scheme} {M : X.Modules}

def coordinateRatioOn (si sk : O X ⟶ M) {W : X.Opens}
    (hi : W ≤ SectionOpens.isoOpen si) : Γ(X,W) :=
  X.presheaf.map (homOfLE hi).op
    ((SectionOpens.isoOpen si).topIso.hom
      (coefficient (sectionFrame si)
        (restrictSection (SectionOpens.isoOpen si).ι sk)))

lemma coordinateRatioOn_eq_coefficient (si sk : O X ⟶ M) {W : X.Opens}
    (hi : W ≤ SectionOpens.isoOpen si) :
    coordinateRatioOn si sk hi = W.topIso.hom
      (coefficient (restrictOpenFrame hi (sectionFrame si)) (restrictSection W.ι sk)) := by
  rw [restrictOpenFrame_coefficient_global, topIso_hom_restrict]
  rfl

@[simp] lemma coordinateRatioOn_self (si : O X ⟶ M) {W : X.Opens}
    (hi : W ≤ SectionOpens.isoOpen si) : coordinateRatioOn si si hi = 1 := by
  simp -congrConsts only [coordinateRatioOn, sectionFrame_normalized, map_one]

lemma coordinateRatioOn_change (si sj sk : O X ⟶ M) {W : X.Opens}
    (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj) :
    coordinateRatioOn sj sk hj = coordinateRatioOn sj si hj * coordinateRatioOn si sk hi := by
  rw [coordinateRatioOn_eq_coefficient sj sk hj,
    coefficient_change (restrictOpenFrame hi (sectionFrame si)),
    frameChange_restrictOpenFrame hi hj _ _ si (sectionFrame_normalized si),
    map_mul, topIso_hom_restrict, ← coordinateRatioOn_eq_coefficient]
  rfl

lemma coordinateRatioOn_reciprocal (si sj : O X ⟶ M) {W : X.Opens}
    (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj) :
    coordinateRatioOn sj si hj * coordinateRatioOn si sj hi = 1 := by
  rw [← coordinateRatioOn_change si sj sj hi hj, coordinateRatioOn_self]

lemma coordinateRatioOn_restrict (si sk : O X ⟶ M) {U W : X.Opens}
    (hi : U ≤ SectionOpens.isoOpen si) (h : W ≤ U) :
    X.presheaf.map (homOfLE h).op (coordinateRatioOn si sk hi) =
      coordinateRatioOn si sk (h.trans hi) := by
  unfold coordinateRatioOn
  change (X.presheaf.map (homOfLE hi).op ≫ X.presheaf.map (homOfLE h).op) _ = _
  rw [← Functor.map_comp]
  rfl

lemma framedHomCoefficientsEquiv_change (W : X.Opens) (N : X.Modules)
    (e f : N.restrict W.ι ≅ structureSheaf W.toScheme)
    (b : freeOpen X.ringCatSheaf W ⟶ N) :
    framedHomCoefficientsEquiv W N f b =
      W.topIso.hom (frameChange e f : Γ(W.toScheme,⊤)) *
        framedHomCoefficientsEquiv W N e b := by
  let x := (restrictionSectionsIso W N).inv (freeOpenEquiv X.ringCatSheaf N W b)
  change W.topIso.hom (f.hom.app ⊤ x) =
    W.topIso.hom (frameChange e f : Γ(W.toScheme,⊤)) * W.topIso.hom (e.hom.app ⊤ x)
  erw [← map_mul]
  apply congrArg W.topIso.hom
  have hx : e.inv.app ⊤ (e.hom.app ⊤ x) = x :=
    congrArg (fun g => g.app ⊤ x) e.hom_inv_id
  have hc := end_apply (e.inv ≫ f.hom) ⊤ (e.hom.app ⊤ x)
  change f.hom.app ⊤ (e.inv.app ⊤ (e.hom.app ⊤ x)) =
    (show Γ(W.toScheme,⊤) from e.hom.app ⊤ x) *
      (frameChange e f : Γ(W.toScheme,⊤)) at hc
  rw [hx, mul_comm] at hc
  exact hc

lemma coordinatePowerFrame_hom_change (si sj : O X ⟶ M) (n : ℕ) {W : X.Opens}
    (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj)
    (b : freeOpen X.ringCatSheaf W ⟶ modulePow X M n) :
    framedHomCoefficientsEquiv W (modulePow X M n)
      (restrictOpenFrame hj (coordinatePowerFrame sj n)) b =
    coordinateRatioOn sj si hj ^ n *
      framedHomCoefficientsEquiv W (modulePow X M n)
        (restrictOpenFrame hi (coordinatePowerFrame si n)) b := by
  erw [framedHomCoefficientsEquiv_change W _
    (restrictOpenFrame hi (coordinatePowerFrame si n)),
    coordinatePowerFrame_frameChange, map_pow, topIso_hom_restrict]
  rfl

lemma framedHomCoefficientsEquiv_eq_of_normalized (W : X.Opens) (N : X.Modules)
    (e f : N.restrict W.ι ≅ structureSheaf W.toScheme)
    (t : O W.toScheme ⟶ N.restrict W.ι)
    (he : coefficient e t = 1) (hf : coefficient f t = 1)
    (b : freeOpen X.ringCatSheaf W ⟶ N) :
    framedHomCoefficientsEquiv W N f b = framedHomCoefficientsEquiv W N e b := by
  have hc := coefficient_change e f t
  rw [he, hf, mul_one] at hc
  rw [framedHomCoefficientsEquiv_change W N e f, ← hc, map_one, one_mul]

lemma coordinatePowerFrame_hom_restrict (si : O X ⟶ M) (n : ℕ) {U W : X.Opens}
    (hi : U ≤ SectionOpens.isoOpen si) (h : W ≤ U)
    (b : freeOpen X.ringCatSheaf U ⟶ modulePow X M n) :
    framedHomCoefficientsEquiv W (modulePow X M n)
      (restrictOpenFrame (h.trans hi) (coordinatePowerFrame si n))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
    X.presheaf.map (homOfLE h).op
      (framedHomCoefficientsEquiv U (modulePow X M n)
        (restrictOpenFrame hi (coordinatePowerFrame si n)) b) := by
  have he : coefficient
      (restrictOpenFrame h (restrictOpenFrame hi (coordinatePowerFrame si n)))
      (restrictSection W.ι (powerSection si n)) = 1 := by
    erw [restrictOpenFrame_coefficient_global, restrictOpenFrame_coefficient_global,
      coordinatePowerFrame_normalized, map_one, map_one]
  have hf : coefficient
      (restrictOpenFrame (h.trans hi) (coordinatePowerFrame si n))
      (restrictSection W.ι (powerSection si n)) = 1 := by
    erw [restrictOpenFrame_coefficient_global, coordinatePowerFrame_normalized, map_one]
  erw [framedHomCoefficientsEquiv_eq_of_normalized W (modulePow X M n)
    (restrictOpenFrame h (restrictOpenFrame hi (coordinatePowerFrame si n)))
    (restrictOpenFrame (h.trans hi) (coordinatePowerFrame si n))
    (restrictSection W.ι (powerSection si n)) he hf]
  exact framedHomCoefficientsEquiv_restrict (modulePow X M n) h _ b

lemma coordinatePowerFrame_hom_change_restrict (si sj : O X ⟶ M) (n : ℕ)
    {U W : X.Opens} (hi : U ≤ SectionOpens.isoOpen si)
    (hj : W ≤ SectionOpens.isoOpen sj) (h : W ≤ U)
    (b : freeOpen X.ringCatSheaf U ⟶ modulePow X M n) :
    framedHomCoefficientsEquiv W (modulePow X M n)
      (restrictOpenFrame hj (coordinatePowerFrame sj n))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
    coordinateRatioOn sj si hj ^ n * X.presheaf.map (homOfLE h).op
      (framedHomCoefficientsEquiv U (modulePow X M n)
        (restrictOpenFrame hi (coordinatePowerFrame si n)) b) := by
  erw [coordinatePowerFrame_hom_change si sj n (h.trans hi) hj,
    coordinatePowerFrame_hom_restrict]

end
end PiExponentSeshadri.Projective

end OAI

end Source035_003

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateTransitions
section Source035_004


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.ProjectiveChartSections
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveLaurentTransitions
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)

lemma coordinateFiniteRingEquiv_ratio (i : σ) (a : Finset (ChartVariables i)) (j : σ) :
    coordinateFiniteRingEquiv M s k hc f hf i a
      (coordinateRatioOn (s i) (s j)
        (show coordinateFiniteOpen M s i a ≤ SectionOpens.isoOpen (s i) from inf_le_left)) =
      algebraMap _ _ (chartToPoly (R := K) i (chartCoordinate i j)) :=
  coordinateFiniteRingEquiv_coordinate M s k hc f hf i a j

lemma coordinateFiniteTransition_X (i j : σ) (a : Finset (ChartVariables i))
    (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
    (l : ChartVariables i) :
    coordinateFiniteTransition M s k hc f hf i j a b h
      (algebraMap _ _ (MvPolynomial.X (R := K) l)) =
      coordinateFiniteRingEquiv M s k hc f hf j b
        (coordinateRatioOn (s i) (s l.val) (h.trans inf_le_left)) := by
  change coordinateFiniteRingEquiv M s k hc f hf j b
    (X.presheaf.map (homOfLE h).op
      ((coordinateFiniteRingEquiv M s k hc f hf i a).symm _)) = _
  rw [coordinateFiniteRingEquiv_symm_X]
  change coordinateFiniteRingEquiv M s k hc f hf j b
    (X.presheaf.map (homOfLE h).op (coordinateRatioOn (s i) (s l.val) inf_le_left)) = _
  erw [coordinateRatioOn_restrict]

variable [Fintype σ]

lemma coordinateFiniteRingEquiv_ratio_full (i : σ) (a : Finset (ChartVariables i)) (j : σ) :
    overlapToFull i a (coordinateFiniteRingEquiv M s k hc f hf i a
      (coordinateRatioOn (s i) (s j)
        (show coordinateFiniteOpen M s i a ≤ SectionOpens.isoOpen (s i) from inf_le_left))) =
      AddMonoidAlgebra.single (standardExponent j 1 - standardExponent i 1) 1 := by
  classical
  rw [coordinateFiniteRingEquiv_ratio, chartToPoly_coordinate]
  by_cases hji : j = i
  · subst j
    simp -congrConsts only [dite_true, map_one, sub_self]
    rfl
  · rw [dif_neg hji, overlapToFull_X]

lemma coordinateFiniteTransition_X_full (i j : σ) (a : Finset (ChartVariables i))
    (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
    (l : ChartVariables i) :
    overlapToFull j b (coordinateFiniteTransition M s k hc f hf i j a b h
      (algebraMap _ _ (MvPolynomial.X (R := K) l))) =
      AddMonoidAlgebra.single (standardExponent l.val 1 - standardExponent i 1) 1 := by
  let r := coordinateFiniteRingEquiv M s k hc f hf j b
  let hi : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s i) := h.trans inf_le_left
  let hj : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s j) := inf_le_left
  have hinv : r (coordinateRatioOn (s j) (s i) hj) *
      r (coordinateRatioOn (s i) (s j) hi) = 1 := by
    rw [← map_mul, coordinateRatioOn_reciprocal, map_one]
  calc
    _ = overlapToFull j b
        (r (coordinateRatioOn (s j) (s l.val) hj) *
          r (coordinateRatioOn (s i) (s j) hi)) := by
      rw [coordinateFiniteTransition_X,
        coordinateRatioOn_change (s j) (s i) (s l.val) hj hi, map_mul, mul_comm]
    _ = _ := overlapToFull_ratio i j l.val b _ _ _
      (coordinateFiniteRingEquiv_ratio_full M s k hc f hf j b l.val)
      (coordinateFiniteRingEquiv_ratio_full M s k hc f hf j b i) hinv

lemma coordinateFiniteTransition_full (i j : σ) (a : Finset (ChartVariables i))
    (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a) :
    (overlapToFull j b).comp (coordinateFiniteTransition M s k hc f hf i j a b h) =
      overlapToFull i a := by
  apply overlapToFull_natural_of_generators
  · intro r
    rw [coordinateFiniteTransition_constant, overlapToFull_C]
  · intro l
    exact coordinateFiniteTransition_X_full M s k hc f hf i j a b h l

end
end PiExponentSeshadri.Projective

end OAI

end Source035_004

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateOverlapNaturality
section Source035_005


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque
open PiExponentSeshadri.ProjectiveChartSections
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveLaurentTransitions
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)

lemma coordinatePowerOverlap_restrict (n : ℕ) (i j : σ)
    (a : Finset (ChartVariables i)) (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
    (z : freeOpen X.ringCatSheaf (coordinateFiniteOpen M s i a) ⟶ modulePow X M n) :
    coordinatePowerOverlap M s k hc f hf n j b
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z) =
      coordinatePowerOverlap M s k hc f hf n i a z := by
  let ci := framedHomCoefficientsEquiv (coordinateFiniteOpen M s i a) (modulePow X M n)
    (restrictOpenFrame inf_le_left (coordinatePowerFrame (s i) n)) z
  let ri := coordinateFiniteRingEquiv M s k hc f hf i a
  let rj := coordinateFiniteRingEquiv M s k hc f hf j b
  let u := coordinateRatioOn (s j) (s i)
    (show coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s j) from inf_le_left)
  have ht : coordinateFiniteTransition M s k hc f hf i j a b h (ri ci) =
      rj (X.presheaf.map (homOfLE h).op ci) := by
    simp -congrConsts only [coordinateFiniteTransition, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ri, RingEquiv.symm_apply_apply, rj]
  change overlapLaurent j (n : ℤ) b
    (rj (framedHomCoefficientsEquiv (coordinateFiniteOpen M s j b) (modulePow X M n)
      (restrictOpenFrame inf_le_left (coordinatePowerFrame (s j) n))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z))) =
    overlapLaurent i (n : ℤ) a (ri ci)
  have hcoef : framedHomCoefficientsEquiv (coordinateFiniteOpen M s j b) (modulePow X M n)
      (restrictOpenFrame inf_le_left (coordinatePowerFrame (s j) n))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z) =
      u ^ n * X.presheaf.map (homOfLE h).op ci :=
    coordinatePowerFrame_hom_change_restrict (s i) (s j) n
      (U := coordinateFiniteOpen M s i a) (W := coordinateFiniteOpen M s j b)
      inf_le_left inf_le_left h z
  rw [hcoef, map_mul, map_pow]
  change overlapLaurent j (n : ℤ) b
    ((rj u) ^ n * rj (X.presheaf.map (homOfLE h).op ci)) = _
  rw [← ht]
  exact overlapLaurent_change_pivot_pow i j n a b
    (coordinateFiniteTransition M s k hc f hf i j a b h)
    (coordinateFiniteTransition_full M s k hc f hf i j a b h) (rj u)
    (coordinateFiniteRingEquiv_ratio_full M s k hc f hf j b i) (ri ci)

end
end PiExponentSeshadri.Projective

end OAI

end Source035_005

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveTupleCharts
section Source035_006


namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveTupleCharts

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Projective PiExponentSeshadri.Geometry

universe u
variable {σ : Type u} [Fintype σ]

def tupleVariables {q : ℕ} (t : Fin (q + 1) → σ) (p : Fin (q + 1)) :
    Finset {j : σ // j ≠ t p} := by
  classical
  exact Finset.univ.filter (fun j => j.val ∈ Set.range t)

@[simp] theorem mem_tupleVariables {q : ℕ} (t : Fin (q + 1) → σ)
    (p : Fin (q + 1)) (j : {j : σ // j ≠ t p}) :
    j ∈ tupleVariables t p ↔ j.val ∈ Set.range t := by
  classical
  simp -congrConsts [tupleVariables]

theorem tupleVariables_support {q : ℕ} (t : Fin (q + 1) → σ) (p : Fin (q + 1)) :
    ({t p} : Set σ) ∪ Subtype.val '' (tupleVariables t p : Set {j : σ // j ≠ t p}) =
      Set.range t := by
  classical
  ext j
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact h ▸ Set.mem_range_self p
    · exact (mem_tupleVariables t p a).mp ha
  · intro hj
    by_cases hp : j = t p
    · exact Or.inl hp
    · exact Or.inr ⟨⟨j, hp⟩, (mem_tupleVariables t p _).mpr hj, rfl⟩

theorem tupleVariables_support_subtuple {q r : ℕ} (t : Fin (q + 1) → σ)
    (g : Fin (r + 1) → Fin (q + 1)) (p : Fin (r + 1)) (j : Fin (q + 1)) :
    ({(t ∘ g) p} : Set σ) ∪ Subtype.val ''
        (tupleVariables (t ∘ g) p : Set {k : σ // k ≠ (t ∘ g) p}) ⊆
      ({t j} : Set σ) ∪ Subtype.val ''
        (tupleVariables t j : Set {k : σ // k ≠ t j}) := by
  rw [tupleVariables_support, tupleVariables_support]
  rintro x ⟨i, rfl⟩
  exact Set.mem_range_self (g i)

theorem tupleVariables_inf {α : Type*} [CompleteLattice α]
    (U : σ → α) {q : ℕ} (t : Fin (q + 1) → σ) (p : Fin (q + 1)) :
    U (t p) ⊓ (tupleVariables t p).inf (fun j => U j.val) = ⨅ i, U (t i) := by
  classical
  apply le_antisymm
  · apply le_iInf
    intro i
    by_cases h : t i = t p
    · rw [h]
      exact inf_le_left
    · exact inf_le_right.trans (Finset.inf_le
        ((mem_tupleVariables t p ⟨t i, h⟩).mpr (Set.mem_range_self i)))
  · apply le_inf (iInf_le _ p)
    apply Finset.le_inf
    intro j hj
    obtain ⟨i, hi⟩ := (mem_tupleVariables t p j).mp hj
    exact hi ▸ iInf_le (fun i => U (t i)) i

theorem coordinateFiniteOpen_tuple {X : Scheme} {σ : Type} [Fintype σ]
    (M : X.Modules) (s : σ → (structureSheaf X ⟶ M)) {q : ℕ}
    (t : Fin (q + 1) → σ) (p : Fin (q + 1)) :
    coordinateFiniteOpen M s (t p) (tupleVariables t p) =
      CechHigher.intersection (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) t := by
  change PiExponentSeshadri.SectionOpens.isoOpen (s (t p)) ⊓
    (tupleVariables t p).inf (fun j => PiExponentSeshadri.SectionOpens.isoOpen (s j.val)) = _
  exact tupleVariables_inf (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) t p

open PiExponentSeshadri.ModuleFlasque
open PiExponent.ProjectiveMonomialCech
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev opPacked_Source035_006_opPrivate035_006_schemeFreeOpen (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

def freeOpenHomCongr {X : Scheme} (M : X.Modules) {U V : X.Opens} (h : U = V) :
    (opPacked_Source035_006_opPrivate035_006_schemeFreeOpen X V ⟶ M) ≃+ (opPacked_Source035_006_opPrivate035_006_schemeFreeOpen X U ⟶ M) where
  toFun b := freeOpenMap X.ringCatSheaf (eqToHom h) ≫ b
  invFun b := freeOpenMap X.ringCatSheaf (eqToHom h.symm) ≫ b
  left_inv b := by
    subst h
    simp -congrConsts [freeOpenMap]
    erw [Category.id_comp, Category.id_comp]
  right_inv b := by
    subst h
    simp -congrConsts [freeOpenMap]
    erw [Category.id_comp, Category.id_comp]
  map_add' b c := Preadditive.comp_add (C := X.Modules) _ _ _ _ b c

theorem freeOpenHomCongr_restrict {X : Scheme} (M : X.Modules)
    {U U' V V' : X.Opens} (hU : U' = U) (hV : V' = V) (h : V ≤ U)
    (b : opPacked_Source035_006_opPrivate035_006_schemeFreeOpen X U ⟶ M) :
    freeOpenHomCongr M hV (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
      freeOpenMap X.ringCatSheaf (homOfLE (hV.le.trans (h.trans hU.ge))) ≫
        freeOpenHomCongr M hU b := by
  subst hU
  subst hV
  simp -congrConsts [freeOpenHomCongr, freeOpenMap]
  erw [Category.id_comp]

variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (structureSheaf X ⟶ M))
variable (k : K →+* Γ(X,⊤)) (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)

attribute [local irreducible] coordinatePowerOverlap modulePow

include hf in
omit [Fintype σ] in

theorem coordinateOpen_isAffine (i : σ) :
    IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
  erw [sectionOpen_eq_coordinate_preimage M k s hc f hf i]
  exact (Proj.isAffineOpen_basicOpen (PolyGrade K σ) (MvPolynomial.X i)
    (poly_X_mem i) (by decide)).preimage f.hom

def coordinateTupleCoefficient (n q : ℕ) (t : Fin (q + 1) → σ) :
    (opPacked_Source035_006_opPrivate035_006_schemeFreeOpen X
      (CechHigher.intersection (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) t) ⟶
        modulePow X M n) →+ Laurent σ K n :=
  (coordinatePowerOverlap M s k hc f hf n (t 0) (tupleVariables t 0)).comp
    (freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)).toAddMonoidHom

theorem coordinateTupleCoefficient_injective (n q : ℕ) (t : Fin (q + 1) → σ) :
    Function.Injective (coordinateTupleCoefficient M s k hc f hf n q t) :=
  (coordinatePowerOverlap_injective M s k hc f hf n (t 0) (tupleVariables t 0)).comp
    (freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)).injective

theorem coordinateTupleCoefficient_regular (n q : ℕ) (t : Fin (q + 1) → σ)
    (b : opPacked_Source035_006_opPrivate035_006_schemeFreeOpen X
      (CechHigher.intersection (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) t) ⟶
        modulePow X M n) :
    RegularOn (Set.range t) (coordinateTupleCoefficient M s k hc f hf n q t b) := by
  have h := coordinatePowerOverlap_regular M s k hc f hf n (t 0) (tupleVariables t 0)
    (freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0) b)
  unfold coordinateTupleCoefficient
  change RegularOn (Set.range t) ((coordinatePowerOverlap M s k hc f hf n (t 0)
    (tupleVariables t 0)) ((freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)) b))
  simpa -congrConsts only [tupleVariables_support] using h

theorem coordinateTupleCoefficient_surjective_regular (n q : ℕ)
    (t : Fin (q + 1) → σ) (p : Laurent σ K n) (hp : RegularOn (Set.range t) p) :
    ∃ b, coordinateTupleCoefficient M s k hc f hf n q t b = p := by
  obtain ⟨b, hb⟩ := coordinatePowerOverlap_surjective_regular M s k hc f hf n (t 0)
    (tupleVariables t 0) p (by simpa -congrConsts only [tupleVariables_support] using hp)
  refine ⟨(freeOpenHomCongr (modulePow X M n)
    (coordinateFiniteOpen_tuple M s t 0)).symm b, ?_⟩
  change (coordinatePowerOverlap M s k hc f hf n (t 0) (tupleVariables t 0))
    ((freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0))
      ((freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)).symm b)) = p
  rw [AddEquiv.apply_symm_apply]
  exact hb

end
end PiExponent.GeometrySupport.ProjectiveTupleCharts

end OAI

end Source035_006

-- Source: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveCoordinateAcyclicity
section Source035_007


namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveCoordinateAcyclicity
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Projective PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
open ProjectiveTupleCharts
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (structureSheaf X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,PiExponentSeshadri.SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
attribute [local irreducible] coordinatePowerOverlap modulePow

private abbrev opPacked_Source035_007_opPrivate035_007_schemeUnit : X.Modules := SheafOfModules.unit X.ringCatSheaf

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

theorem coordinateTupleCoefficient_restrict (n q r : ℕ) (t : Fin (q + 1) → σ)
    (g : Fin (r + 1) → Fin (q + 1))
    (b : freeOpen X.ringCatSheaf
      (CechHigher.intersection (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) (t ∘ g)) ⟶
        modulePow X M n) :
    coordinateTupleCoefficient M s k hc f hf n q t
      (CechOne.restrictHom X.ringCatSheaf
        (CechHigher.intersectionLE (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) t g) b) =
      coordinateTupleCoefficient M s k hc f hf n r (t ∘ g) b := by
  change coordinatePowerOverlap M s k hc f hf n (t 0) (tupleVariables t 0)
    (freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)
      (freeOpenMap X.ringCatSheaf (homOfLE
        (CechHigher.intersectionLE (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) t g)) ≫ b)) =
    coordinatePowerOverlap M s k hc f hf n ((t ∘ g) 0) (tupleVariables (t ∘ g) 0)
      (freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s (t ∘ g) 0) b)
  erw [freeOpenHomCongr_restrict]
  exact coordinatePowerOverlap_restrict M s k hc f hf n ((t ∘ g) 0) (t 0)
    (tupleVariables (t ∘ g) 0) (tupleVariables t 0) _ _

def coordinateLaurentCechPresentation (n : ℕ) :
    ProjectiveTwistCech.LaurentCechPresentation (K := K)
      (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) (modulePow X M n) n where
  coefficient := coordinateTupleCoefficient M s k hc f hf n
  injective := coordinateTupleCoefficient_injective M s k hc f hf n
  regular := coordinateTupleCoefficient_regular M s k hc f hf n
  surjective := coordinateTupleCoefficient_surjective_regular M s k hc f hf n
  restriction q t j b :=
    coordinateTupleCoefficient_restrict M s k hc f hf n (q + 1) q t j.succAbove b

def coordinateLineBundle : LineBundle X where
  sheaf := M
  locallyRankOne x := by
    have hx : x ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
      rw [hc]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨PiExponentSeshadri.SectionOpens.isoOpen (s i), hi, ⟨sectionFrame (s i)⟩⟩

include hc in
omit [Fintype σ] in

theorem coordinatePower_isQuasicoherent (n : ℕ) :
    (modulePow X M n).IsQuasicoherent :=
  LineBundleCoherent.modulePow_isQuasicoherent (coordinateLineBundle M s hc) n

include hf in

theorem coordinatePower_ext_succ_eq_zero [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (n q : ℕ)
    (x : Ext.{1} (C := X.Modules) (opPacked_Source035_007_opPrivate035_007_schemeUnit (X := X)) (modulePow X M n) (q + 1)) : x = 0 := by
  let : (modulePow X M n).IsQuasicoherent := coordinatePower_isQuasicoherent M s hc n
  exact ProjectiveTwistAcyclicity.ext_succ_eq_zero_of_laurent_cech_charts
    (coordinateOpen_isAffine M s k hc f hf) hc (modulePow X M n) n (Int.natCast_nonneg n)
    (coordinateLaurentCechPresentation M s k hc f hf n) q x

include hf in
theorem coordinatePower_ext_eq_zero [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (n q : ℕ) (hq : 0 < q)
    (x : Ext.{1} (C := X.Modules) (opPacked_Source035_007_opPrivate035_007_schemeUnit (X := X)) (modulePow X M n) q) : x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  exact coordinatePower_ext_succ_eq_zero M s k hc f hf n r x

theorem coordinateBundle_serre [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (L : LineBundle X) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf X ⟶ L.sheaf)) (k : K →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade K (Fin l))) (hf : sectionsMorphism k s hc = f.hom)
    (A : X.Modules) [A.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (C := X.Modules) (opPacked_Source035_007_opPrivate035_007_schemeUnit (X := X))
        ((moduleTwistFunctor L n).obj A) q, x = 0 := by
  apply SerreAssembly.eventual_twist_ext_zero_of_section_cover L l hl s hc
    (coordinateOpen_isAffine L.sheaf s k hc f hf) _ A
  intro n q hq x
  exact coordinatePower_ext_eq_zero L.sheaf s k hc f hf n q hq x

end
end PiExponent.GeometrySupport.ProjectiveCoordinateAcyclicity

end OAI

end Source035_007

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSpaceBasics
section Source035_008


namespace OAI

namespace PiExponent.ProjectiveO1
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
variable (R σ : Type) [CommRing R]

instance projectiveSpace_noetherian [IsNoetherianRing R] [Finite σ] :
    IsNoetherian (projectiveSpace R σ) := by
  let : IsLocallyNoetherian (projectiveSpace R σ) :=
    LocallyOfFiniteType.isLocallyNoetherian (polynomialProjectiveProjection R σ)
  let : CompactSpace (projectiveSpace R σ) :=
    QuasiCompact.compactSpace_of_compactSpace (polynomialProjectiveProjection R σ)
  exact {}

instance projectiveSpace_separated [Finite σ] : (projectiveSpace R σ).IsSeparated := by
  constructor
  have h : IsSeparated (polynomialProjectiveProjection R σ ≫
      terminal.from (Spec (CommRingCat.of R))) := inferInstance
  simpa -congrConsts only [terminal.comp_from] using h

instance projectiveSpace_diagonal_affine [Finite σ] :
    IsAffineHom (pullback.diagonal (terminal.from (projectiveSpace R σ))) := by
  infer_instance

theorem scalars_eq_baseScalars :
    scalars (R := ℂ) (σ := σ) = baseScalars (polynomialProjectiveProjection ℂ σ) := rfl

end
end PiExponent.ProjectiveO1

end OAI

end Source035_008

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSpaceSerre
section Source035_009


namespace OAI

namespace PiExponent.ProjectiveO1
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open PiExponentSeshadri.Geometry

attribute [local irreducible] lineBundle coordinateSection scalars

private abbrev opPacked_Source035_009_opPrivate035_009_schemeUnit (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

variable (R σ : Type) [CommRing R] [IsNoetherianRing R] [Fintype σ]

theorem standardPower_ext_eq_zero (n q : ℕ) (hq : 0 < q)
    (x : Ext.{1} (C := (projectiveSpace R σ).Modules) (opPacked_Source035_009_opPrivate035_009_schemeUnit (projectiveSpace R σ))
      (modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n) q) :
    x = 0 := by
  exact PiExponent.GeometrySupport.ProjectiveCoordinateAcyclicity.coordinatePower_ext_eq_zero
    (X := projectiveSpace R σ) (K := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf
    (coordinateSection (R := R) (σ := σ)) (scalars (R := R) (σ := σ))
    (coordinateSection_cover (R := R) (σ := σ)) (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n q hq x

theorem serre_vanishing [Nonempty σ]
    (M : (projectiveSpace R σ).Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : Ext.{1} (C := (projectiveSpace R σ).Modules) (opPacked_Source035_009_opPrivate035_009_schemeUnit (projectiveSpace R σ))
        ((moduleTwistFunctor (lineBundle (R := R) (σ := σ)) n).obj M) q, x = 0 := by
  let e := Fintype.equivFin σ
  let s : Fin (Fintype.card σ) →
      (structureSheaf (projectiveSpace R σ) ⟶ (lineBundle (R := R) (σ := σ)).sheaf) :=
    fun i => coordinateSection (e.symm i)
  have hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤ := by
    change (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen
      (coordinateSection (R := R) (e.symm i))) = ⊤
    exact (Equiv.iSup_comp
      (g := fun j : σ => PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection (R := R) j))
      e.symm).trans (coordinateSection_cover (R := R) (σ := σ))
  apply PiExponent.GeometrySupport.SerreAssembly.eventual_twist_ext_zero_of_section_cover
    (lineBundle (R := R) (σ := σ)) (Fintype.card σ) Fintype.card_pos s hcover
    (fun i => coordinateSection_isAffineOpen (e.symm i)) _ M
  intro n q hq x
  exact standardPower_ext_eq_zero R σ n q hq x

end
end PiExponent.ProjectiveO1

end OAI

end Source035_009

-- Source: OAI.NumberTheory.PiExponent.Cohomology.NoetherianAmpleSerreVanishing
section Source035_010


namespace OAI

namespace PiExponent.GeometrySupport.NoetherianAmpleSerreVanishing
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem ample_serre_vanishing
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : CategoryTheory.Abelian.Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor L n).obj M) q, x = 0 := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  cases isEmpty_or_nonempty X with
  | inl hX =>
      let : IsEmpty X := hX
      refine ⟨0, fun n _ q hq => ?_⟩
      let : ((moduleTwistFunctor L n).obj M).IsFinitePresentation :=
        FiniteGlobalPresentation.moduleTwist_isFinitePresentation L n M
      let : ((moduleTwistFunctor L n).obj M).IsQuasicoherent :=
        (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
          ((moduleTwistFunctor L n).obj M)).choose.isQuasicoherent
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
      exact PiExponentSeshadri.AffineSchemeCohomology.affine_ext_zero X
        ((moduleTwistFunctor L n).obj M) r
  | inr hX =>
      obtain ⟨d, hd, σ, hσ, s, hs, hclosed⟩ := L.ample_projective_sections_noetherian p hL
      let : Fintype σ := hσ
      let : Nonempty σ := by
        obtain ⟨x⟩ := hX
        have hx : x ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
          rw [hs]
          trivial
        obtain ⟨i, _⟩ := Opens.mem_iSup.mp hx
        exact ⟨i⟩
      let k : R →+* Γ(X, ⊤) :=
        p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
      let f : X ⟶ ProjectiveO1.projectiveSpace R σ := sectionsMorphism k s hs
      let : IsClosedImmersion f := hclosed
      let e := coordinateLineBundlePullbackIso (L.pow d) k s hs
      apply SerrePowerDescent.eventual_twist_ext_zero_of_power L d hd _ M
      intro A hA
      apply SerrePowerDescent.eventual_twist_ext_zero_of_lineIso e A
      apply ClosedImmersionSerreTransfer.eventual_twist_ext_zero_of_ambient f
        (ProjectiveO1.lineBundle (R := R) (σ := σ)) _ A
      intro N hN
      exact ProjectiveO1.serre_vanishing R σ N

theorem ample_serre_tensor_vanishing
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L)
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : cohomology (moduleTensor X M (modulePow X L.sheaf n)) q, x = 0 := by
  obtain ⟨N, hN⟩ := ample_serre_vanishing p L hL M
  refine ⟨N, fun n hn q hq => ?_⟩
  exact SerrePowerDescent.ext_zero_of_iso (moduleTwistPowerIso L M n) q (hN n hn q hq)

theorem ample_power_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L) :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q →
      ∀ x : cohomology (modulePow X L.sheaf n) q, x = 0 := by
  let : (structureSheaf X).IsFinitePresentation :=
    LineBundleCoherent.structureSheaf_isFinitePresentation
  obtain ⟨N, hN⟩ := ample_serre_vanishing p L hL (structureSheaf X)
  refine ⟨N, fun n hn q hq => ?_⟩
  exact SerrePowerDescent.ext_zero_of_iso (moduleTwistUnitIso L n) q (hN n hn q hq)

end
end PiExponent.GeometrySupport.NoetherianAmpleSerreVanishing

end OAI

end Source035_010

-- Source: OAI.NumberTheory.PiExponent.Approximation.SerreSectionLifting
section Source035_011


namespace OAI

namespace PiExponent.GeometrySupport.SerreSectionLifting
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem globalSections_surjective_of_h1_zero
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hzero : ∀ x : cohomology S.X₁ 1, x = 0) :
    Function.Surjective (fun s : GlobalSections X S.X₂ => s ≫ S.g) := by
  intro s
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ (structureSheaf X) hS
    (Ext.mk₀ s) (n₁ := 1) rfl (hzero _)
  refine ⟨Ext.homEquiv₀ a, ?_⟩
  apply (Ext.mk₀_bijective (structureSheaf X) S.X₃).injective
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact ha

theorem eventual_twist_globalSections_surjective
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (L : LineBundle X) (hL : LineBundle.IsAmple X L)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) [S.X₁.IsFinitePresentation] :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (fun s : GlobalSections X ((moduleTwistFunctor L n).obj S.X₂) =>
        s ≫ (moduleTwistFunctor L n).map S.g) := by
  obtain ⟨N, hN⟩ := NoetherianAmpleSerreVanishing.ample_serre_vanishing p L hL S.X₁
  refine ⟨N, fun n hn => ?_⟩
  exact globalSections_surjective_of_h1_zero (S.map (moduleTwistFunctor L n))
    (moduleTwistFunctor_shortExact L n S hS) (hN n hn 1 (by decide))

end
end PiExponent.GeometrySupport.SerreSectionLifting

end OAI

end Source035_011

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CechLinear
section Source035_012


namespace OAI

namespace PiExponent.GeometrySupport.CechLinear

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.Geometry
open scoped BigOperators AlgebraicGeometry

universe v
variable {X : Scheme.{0}} {J : Type} (U : J → X.Opens)
  {K : Type v} [Field K]

private abbrev opPacked_Source035_012_opPrivate035_012_schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V

@[instance_reducible] private def opPacked_Source035_012_freeOpenHomAddCommGroup (V : X.Opens) (M : X.Modules) :
    AddCommGroup (freeOpen X.ringCatSheaf V ⟶ M) :=
  inferInstanceAs (AddCommGroup (opPacked_Source035_012_opPrivate035_012_schemeFreeOpen V ⟶ M))

@[instance_reducible] private def opPacked_Source035_012_higherCochainAddCommGroup (M : X.Modules) (q : ℕ) :
    AddCommGroup (CechHigher.Cochain X.ringCatSheaf U M q) :=
  inferInstanceAs (AddCommGroup (∀ t : Fin (q + 1) → J,
    opPacked_Source035_012_opPrivate035_012_schemeFreeOpen (CechHigher.intersection U t) ⟶ M))

attribute [local instance] opPacked_Source035_012_freeOpenHomAddCommGroup opPacked_Source035_012_higherCochainAddCommGroup

@[instance_reducible] private def opPacked_Source035_012_freeOpenHomModule (V : X.Opens) (M : X.Modules) :
    Module Γ(X, ⊤) (freeOpen X.ringCatSheaf V ⟶ M) :=
  sheafHomModule X (opPacked_Source035_012_opPrivate035_012_schemeFreeOpen V) M

attribute [local instance] opPacked_Source035_012_freeOpenHomModule

def Cochain (_ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) : Type :=
  CechHigher.Cochain X.ringCatSheaf U M q

instance cochainAddCommGroup (ρ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) :
    AddCommGroup (Cochain U ρ M q) :=
  inferInstanceAs (AddCommGroup (CechHigher.Cochain X.ringCatSheaf U M q))

instance cochainGlobalModule (ρ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) :
    Module Γ(X, ⊤) (Cochain U ρ M q) :=
  letI (t : Fin (q + 1) → J) :
      Module Γ(X, ⊤) (freeOpen X.ringCatSheaf (CechHigher.intersection U t) ⟶ M) :=
    sheafHomModule X _ M
  inferInstanceAs (Module Γ(X, ⊤) (CechHigher.Cochain X.ringCatSheaf U M q))

instance cochainModule (ρ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) :
    Module K (Cochain U ρ M q) :=
  Module.compHom _ ρ

variable (ρ : K →+* Γ(X, ⊤)) (M : X.Modules)

def differentialLinear (q : ℕ) : Cochain U ρ M q →ₗ[K] Cochain U ρ M (q + 1) where
  toFun := CechHigher.differential X.ringCatSheaf U M
  map_add' c e := by
    let D : Cochain U ρ M q → Cochain U ρ M (q + 1) :=
      CechHigher.differential X.ringCatSheaf U M
    have hsub (c e : Cochain U ρ M q) : D (c - e) = D c - D e :=
      CechHigher.differential_sub X.ringCatSheaf U M c e
    have hzero : D 0 = 0 := CechHigher.differential_zero X.ringCatSheaf U M
    have hn : D (-e) = -D e := by
      simpa -congrConsts only [zero_sub, hzero] using hsub 0 e
    change D (c + e) = D c + D e
    simpa -congrConsts only [sub_neg_eq_add, hn] using hsub c (-e)
  map_smul' r c := by
    let (A B : SheafOfModules.{0} X.ringCatSheaf) : Module Γ(X, ⊤) (A ⟶ B) := sheafHomModule X A B
    let : Linear Γ(X, ⊤) (SheafOfModules.{0} X.ringCatSheaf) := sheafLinear X
    funext t
    change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      CechOne.restrictHom X.ringCatSheaf (CechHigher.faceLE U t k)
        (ρ r • c (t ∘ k.succAbove))) =
      ρ r • (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        CechOne.restrictHom X.ringCatSheaf (CechHigher.faceLE U t k)
          (c (t ∘ k.succAbove)))
    simp -congrConsts only [CechOne.restrictHom, Finset.smul_sum, smul_comm (ρ r)]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun f : opPacked_Source035_012_opPrivate035_012_schemeFreeOpen (CechHigher.intersection U t) ⟶ M =>
      (-1 : ℤ) ^ k.val • f)
      (Linear.comp_smul (C := X.Modules) _ _ _
        (freeOpenMap X.ringCatSheaf (homOfLE (CechHigher.faceLE U t k))) (ρ r)
        (c (t ∘ k.succAbove)))

@[simp] theorem differentialLinear_apply (q : ℕ) (c : Cochain U ρ M q) :
    differentialLinear U ρ M q c = CechHigher.differential X.ringCatSheaf U M c := rfl

def cycles (q : ℕ) : Submodule K (Cochain U ρ M q) :=
  (differentialLinear U ρ M q).ker

@[simp] theorem mem_cycles (q : ℕ) (c : Cochain U ρ M q) :
    c ∈ cycles U ρ M q ↔ CechHigher.differential X.ringCatSheaf U M c = 0 := Iff.rfl

def boundaryToCycles (q : ℕ) : Cochain U ρ M q →ₗ[K] cycles U ρ M (q + 1) :=
  (differentialLinear U ρ M q).codRestrict (cycles U ρ M (q + 1))
    (fun c => CechHigher.differential_squared X.ringCatSheaf U M c)

@[simp] theorem boundaryToCycles_val (q : ℕ) (c : Cochain U ρ M q) :
    (boundaryToCycles U ρ M q c).val =
      CechHigher.differential X.ringCatSheaf U M c := rfl

variable {M} {N P : X.Modules}

def mapLinear (g : M ⟶ N) (q : ℕ) : Cochain U ρ M q →ₗ[K] Cochain U ρ N q where
  toFun := CechHigher.map X.ringCatSheaf U M g
  map_add' c e := by
    funext t
    change (c t + e t) ≫ g = c t ≫ g + e t ≫ g
    exact Preadditive.add_comp (C := SheafOfModules.{0} X.ringCatSheaf) _ _ _ (c t) (e t) g
  map_smul' r c := by
    let (A B : SheafOfModules.{0} X.ringCatSheaf) : Module Γ(X, ⊤) (A ⟶ B) := sheafHomModule X A B
    let : Linear Γ(X, ⊤) (SheafOfModules.{0} X.ringCatSheaf) := sheafLinear X
    funext t
    exact Linear.smul_comp (C := SheafOfModules.{0} X.ringCatSheaf) _ _ _ (ρ r) (c t) g

@[simp] theorem mapLinear_apply (g : M ⟶ N) (q : ℕ) (c : Cochain U ρ M q) :
    mapLinear U ρ g q c = CechHigher.map X.ringCatSheaf U M g c := rfl

@[simp] theorem mapLinear_comp (g : M ⟶ N) (h : N ⟶ P) (q : ℕ) :
    mapLinear U ρ (g ≫ h) q = (mapLinear U ρ h q).comp (mapLinear U ρ g q) := by
  apply LinearMap.ext
  intro c
  funext t
  exact (Category.assoc (c t) g h).symm

@[simp] theorem mapLinear_zero (q : ℕ) :
    mapLinear U ρ (0 : M ⟶ N) q = 0 := by
  apply LinearMap.ext
  intro c
  funext t
  exact comp_zero (C := SheafOfModules.{0} X.ringCatSheaf)

theorem mapLinear_differential (g : M ⟶ N) (q : ℕ) (c : Cochain U ρ M q) :
    mapLinear U ρ g (q + 1) (differentialLinear U ρ M q c) =
      differentialLinear U ρ N q (mapLinear U ρ g q c) :=
  CechHigher.map_differential X.ringCatSheaf U M g c

def mapCycles (g : M ⟶ N) (q : ℕ) : cycles U ρ M q →ₗ[K] cycles U ρ N q :=
  ((mapLinear U ρ g q).comp (cycles U ρ M q).subtype).codRestrict
    (cycles U ρ N q) (fun c => by
      change CechHigher.differential X.ringCatSheaf U N
        (CechHigher.map X.ringCatSheaf U M g c.val) = 0
      have hc : CechHigher.differential X.ringCatSheaf U M c.val = 0 := c.property
      exact (CechHigher.map_differential X.ringCatSheaf U M g c.val).symm.trans
        ((congrArg (fun c : Cochain U ρ M (q + 1) => CechHigher.map X.ringCatSheaf U M g c) hc).trans
          (CechHigher.map_zero X.ringCatSheaf U M g)))

@[simp] theorem mapCycles_val (g : M ⟶ N) (q : ℕ) (c : cycles U ρ M q) :
    (mapCycles U ρ g q c).val = mapLinear U ρ g q c.val := rfl

theorem mapCycles_boundary (g : M ⟶ N) (q : ℕ) (c : Cochain U ρ M q) :
    mapCycles U ρ g (q + 1) (boundaryToCycles U ρ M q c) =
      boundaryToCycles U ρ N q (mapLinear U ρ g q c) := by
  apply Subtype.ext
  exact mapLinear_differential U ρ g q c

variable (M)

theorem boundaryToCycles_surjective [hM : Injective M] (q : ℕ) :
    Function.Surjective (boundaryToCycles U ρ M q) := by
  intro c
  obtain ⟨b, hb⟩ := @FreeCechSections.injective_hasPrimitives _ J U X.ringCatSheaf M hM q
    c.val c.property
  exact ⟨b, Subtype.ext hb⟩

def primitive [Injective M] (q : ℕ) :
    cycles U ρ M (q + 1) →ₗ[K] Cochain U ρ M q :=
  Classical.choose ((boundaryToCycles U ρ M q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundaryToCycles_surjective U ρ M q)))

@[simp] theorem boundaryToCycles_primitive [Injective M] (q : ℕ)
    (c : cycles U ρ M (q + 1)) :
    boundaryToCycles U ρ M q (primitive U ρ M q c) = c := by
  exact LinearMap.congr_fun (Classical.choose_spec
    ((boundaryToCycles U ρ M q).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (boundaryToCycles_surjective U ρ M q)))) c

@[simp] theorem primitive_spec [Injective M] (q : ℕ)
    (c : cycles U ρ M (q + 1)) :
    CechHigher.differential X.ringCatSheaf U M (primitive U ρ M q c) = c.val :=
  congrArg Subtype.val (boundaryToCycles_primitive U ρ M q c)

end
end PiExponent.GeometrySupport.CechLinear

end OAI

end Source035_012

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CechZero
section Source036_000


namespace OAI

noncomputable section

namespace PiExponent.GeometrySupport.CechZero
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.Geometry
open scoped AlgebraicGeometry
open CechOne CechHigher

universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)

theorem sectionZero_restrict (c : CechHigher.Cochain R U M 0) (t : Fin 1 → J) :
    restrictHom R (iInf_le (fun j => U (t j)) 0) (sectionZero R U M c (t 0)) = c t := by
  simp -congrConsts only [sectionZero]
  erw [restrictHom_restrictHom]
  have ht : (fun _ : Fin 1 => t 0) = t := by
    funext k
    exact congrArg t (Subsingleton.elim 0 k)
  exact (restrict_cochain_congr R U M c ht
    ((iInf_le (fun j => U (t j)) 0).trans (le_iInf fun _ => le_rfl)) (le_refl _)).trans
    (restrictHom_refl R M (c t))

theorem sectionZero_injective : Function.Injective (sectionZero R U M) := by
  intro c d h
  funext t
  rw [← sectionZero_restrict R U M c t, ← sectionZero_restrict R U M d t, h]

theorem augmentation_injective (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) :
    Function.Injective (augmentation R U M V hUV) := by
  intro f g h
  apply hom_ext R U V hUV hcover M f g
  intro i
  have hi := congrArg (fun c => sectionZero R U M c i) h
  simpa -congrConsts only [sectionZero_augmentation] using hi

theorem augmentation_exists (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (c : CechHigher.Cochain R U M 0)
    (hc : differential R U M c = 0) :
    ∃ f : freeOpen R V ⟶ M, augmentation R U M V hUV f = c := by
  obtain ⟨f, hf⟩ := glue_zero_cocycle R U M V hUV hcover c hc
  refine ⟨f, sectionZero_injective R U M ?_⟩
  funext i
  rw [sectionZero_augmentation]
  exact hf i

theorem augmentation_comp (V : Opens X) (hUV : ∀ i, U i ≤ V)
    {N : SheafOfModules.{u} R} (f : freeOpen R V ⟶ M) (g : M ⟶ N) :
    augmentation R U N V hUV (f ≫ g) =
      CechHigher.map R U M g (augmentation R U M V hUV f) := by
  funext t
  exact restrictHom_comp R _ f g

end

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.Geometry
open scoped AlgebraicGeometry

variable {X : Scheme.{0}} {J : Type} (U : J → X.Opens)
  {K : Type*} [Field K] (ρ : K →+* Γ(X,⊤)) (M : X.Modules)

private abbrev opPacked_Source036_000_schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V

def augmentationLinear (V : X.Opens) (hUV : ∀ i, U i ≤ V) :
    letI : Module Γ(X,⊤) (opPacked_Source036_000_schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
    letI := Module.compHom (opPacked_Source036_000_schemeFreeOpen V ⟶ M) ρ
    (opPacked_Source036_000_schemeFreeOpen V ⟶ M) →ₗ[K] CechLinear.cycles U ρ M 0 := by
  letI : Module Γ(X,⊤) (opPacked_Source036_000_schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
  letI := Module.compHom (opPacked_Source036_000_schemeFreeOpen V ⟶ M) ρ
  refine {
    toFun := fun f => ⟨CechHigher.augmentation X.ringCatSheaf U M V hUV f,
      CechHigher.augmentation_closed X.ringCatSheaf U M V hUV f⟩
    map_add' := ?_
    map_smul' := ?_ }
  · intro f g
    apply Subtype.ext
    funext t
    exact CechOne.restrictHom_add X.ringCatSheaf _ f g
  · intro r f
    apply Subtype.ext
    funext t
    exact Linear.comp_smul (C := X.Modules) _ _ _
      (freeOpenMap X.ringCatSheaf
        (homOfLE ((iInf_le (fun j => U (t j)) 0).trans (hUV (t 0))))) (ρ r) f

@[simp] theorem augmentationLinear_val (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (f : opPacked_Source036_000_schemeFreeOpen V ⟶ M) :
    (augmentationLinear U ρ M V hUV f).val =
      CechHigher.augmentation X.ringCatSheaf U M V hUV f := rfl

def sectionsEquiv (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) :
    letI : Module Γ(X,⊤) (opPacked_Source036_000_schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
    letI := Module.compHom (opPacked_Source036_000_schemeFreeOpen V ⟶ M) ρ
    (opPacked_Source036_000_schemeFreeOpen V ⟶ M) ≃ₗ[K] CechLinear.cycles U ρ M 0 := by
  letI : Module Γ(X,⊤) (opPacked_Source036_000_schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
  letI := Module.compHom (opPacked_Source036_000_schemeFreeOpen V ⟶ M) ρ
  apply LinearEquiv.ofBijective (augmentationLinear U ρ M V hUV)
  constructor
  · intro f g h
    exact augmentation_injective X.ringCatSheaf U M V hUV hcover (congrArg Subtype.val h)
  · intro c
    obtain ⟨f, hf⟩ := augmentation_exists X.ringCatSheaf U M V hUV hcover c.val c.property
    exact ⟨f, Subtype.ext hf⟩

@[simp] theorem sectionsEquiv_val (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (f : opPacked_Source036_000_schemeFreeOpen V ⟶ M) :
    (sectionsEquiv U ρ M V hUV hcover f).val =
      CechHigher.augmentation X.ringCatSheaf U M V hUV f := rfl

theorem sectionsEquiv_symm_restrict (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (c : CechLinear.cycles U ρ M 0) (i : J) :
    CechOne.restrictHom X.ringCatSheaf (hUV i)
        ((sectionsEquiv U ρ M V hUV hcover).symm c) =
      CechHigher.sectionZero X.ringCatSheaf U M c.val i := by
  have h := congrArg
    (fun d : CechLinear.cycles U ρ M 0 => CechHigher.sectionZero X.ringCatSheaf U M d.val i)
    ((sectionsEquiv U ρ M V hUV hcover).apply_symm_apply c)
  simp -congrConsts only [sectionsEquiv_val] at h
  exact (CechHigher.sectionZero_augmentation X.ringCatSheaf U M V hUV
    ((sectionsEquiv U ρ M V hUV hcover).symm c) i).symm.trans h

theorem sectionsEquiv_comp (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) {N : X.Modules}
    (f : opPacked_Source036_000_schemeFreeOpen V ⟶ M) (g : M ⟶ N) :
    sectionsEquiv U ρ N V hUV hcover (f ≫ g) =
      CechLinear.mapCycles U ρ g 0 (sectionsEquiv U ρ M V hUV hcover f) := by
  apply Subtype.ext
  exact augmentation_comp X.ringCatSheaf U M V hUV f g

theorem sectionsEquiv_symm_mapCycles (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) {N : X.Modules} (g : M ⟶ N)
    (c : CechLinear.cycles U ρ M 0) :
    (sectionsEquiv U ρ N V hUV hcover).symm (CechLinear.mapCycles U ρ g 0 c) =
      (sectionsEquiv U ρ M V hUV hcover).symm c ≫ g := by
  apply (sectionsEquiv U ρ N V hUV hcover).injective
  rw [LinearEquiv.apply_symm_apply, sectionsEquiv_comp, LinearEquiv.apply_symm_apply]

end PiExponent.GeometrySupport.CechZero

end

end OAI

end Source036_000

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CechOneConverse
section Source036_001


namespace OAI

noncomputable section

namespace PiExponent.GeometrySupport.CechOneConverse
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechOne CechHigher

universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)

theorem hasPrimitives_of_ext_one_zero (V : Opens X)
    (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (hzero : ∀ x : Ext.{u+1} (freeOpen R V) M 1, x = 0) :
    CechHigher.HasPrimitives R U M 0 := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  let : Mono S.f := hS.mono_f
  intro c hc
  have hcI : differential R U S.X₂ (CechHigher.map R U M S.f c) = 0 := by
    rw [← map_differential, hc, CechHigher.map_zero]
  obtain ⟨b, hb⟩ := FreeCechSections.injective_hasPrimitives U R S.X₂ 0
    (CechHigher.map R U M S.f c) hcI
  have hcomp : CechHigher.map R U S.X₂ S.g (CechHigher.map R U M S.f c) = 0 := by
    funext t
    change (c t ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, comp_zero]
  have hclosed : differential R U S.X₃ (CechHigher.map R U S.X₂ S.g b) = 0 := by
    rw [← map_differential, hb, hcomp]
  obtain ⟨g, hg⟩ := CechZero.augmentation_exists R U S.X₃ V hUV hcover _ hclosed
  obtain ⟨t, ht⟩ := CechOne.lift_of_ext_one_zero R S hS V hzero g
  have hkernel : CechHigher.map R U S.X₂ S.g
      (b - augmentation R U S.X₂ V hUV t) = 0 := by
    rw [CechHigher.map_sub, ← CechZero.augmentation_comp, ht, hg, sub_self]
  obtain ⟨a, ha⟩ := lift_kernel_cochain R U S hS _ hkernel
  refine ⟨a, ?_⟩
  apply map_injective R U M S.f
  rw [map_differential, ha, differential_sub, augmentation_closed, sub_zero, hb]

end

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.Geometry
universe u
variable {Y : Scheme.{u}} {J : Type u} (U : J → Y.Opens) (M : Y.Modules)
local instance : HasExt.{u+1} Y.Modules := HasExt.standard _

private abbrev opPacked_Source036_001_schemeUnit : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

private abbrev opPacked_Source036_001_opPrivate036_001_schemeFreeOpen (V : Y.Opens) : Y.Modules := freeOpen Y.ringCatSheaf V

theorem hasPrimitives_of_cohomology_one_zero
    (hcover : (⨆ i, U i) = ⊤)
    (hzero : ∀ x : Ext.{u+1} (C := Y.Modules) opPacked_Source036_001_schemeUnit M 1, x = 0) :
    CechHigher.HasPrimitives Y.ringCatSheaf U M 0 := by
  let e : opPacked_Source036_001_opPrivate036_001_schemeFreeOpen ⊤ ≅ opPacked_Source036_001_schemeUnit :=
    PiExponentSeshadri.FreeOpenUnit.freeTopIso Y.ringCatSheaf
  apply hasPrimitives_of_ext_one_zero Y.ringCatSheaf U M ⊤ (fun _ => le_top)
    (by rw [hcover])
  change ∀ x : Ext.{u+1} (C := Y.Modules) (opPacked_Source036_001_opPrivate036_001_schemeFreeOpen ⊤) M 1, x = 0
  intro x
  have h := congrArg (fun z => (Ext.mk₀ e.hom).comp z (zero_add 1))
    (hzero ((Ext.mk₀ e.inv).comp x (zero_add 1)))
  simpa -congrConsts only [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] using h

end PiExponent.GeometrySupport.CechOneConverse

end

end OAI

end Source036_001

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CechH1Transfer
section Source036_002


namespace OAI

namespace PiExponent.GeometrySupport.CechH1Transfer
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open PiExponentSeshadri.ModuleFlasque
open CechOne CechHigher

universe u
variable {X Y : Scheme.{u}} {J : Type u}

private abbrev opPacked_Source036_002_opPrivate036_002_schemeFreeOpen (Z : Scheme.{u}) (U : Z.Opens) : Z.Modules :=
  freeOpen Z.ringCatSheaf U

private abbrev opPacked_Source036_002_opPrivate036_002_schemeUnit (Z : Scheme.{u}) : Z.Modules :=
  SheafOfModules.unit Z.ringCatSheaf

@[instance_reducible] private def opPacked_Source036_002_freeOpenHomAddCommGroup
    (Z : Scheme.{u}) (U : Z.Opens) (M : Z.Modules) :
    AddCommGroup (freeOpen Z.ringCatSheaf U ⟶ M) :=
  inferInstanceAs (AddCommGroup (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen Z U ⟶ M))

@[instance_reducible] private def opPacked_Source036_002_higherCochainAddCommGroup
    (Z : Scheme.{u}) (U : J → Z.Opens) (M : Z.Modules) (q : ℕ) :
    AddCommGroup (CechHigher.Cochain Z.ringCatSheaf U M q) :=
  inferInstanceAs (AddCommGroup (∀ t : Fin (q + 1) → J,
    opPacked_Source036_002_opPrivate036_002_schemeFreeOpen Z (intersection U t) ⟶ M))

attribute [local instance] opPacked_Source036_002_freeOpenHomAddCommGroup opPacked_Source036_002_higherCochainAddCommGroup
  PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

structure SectionComparison (U : J → X.Opens) (V : J → Y.Opens)
    (M : X.Modules) (N : Y.Modules) where
  vertex : ∀ t : Fin 1 → J,
    (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen X (intersection U t) ⟶ M) ≃+
      (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen Y (intersection V t) ⟶ N)
  pair : ∀ t : Fin 2 → J,
    (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen X (intersection U t) ⟶ M) →+
      (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen Y (intersection V t) ⟶ N)
  triple : ∀ t : Fin 3 → J,
    (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen X (intersection U t) ⟶ M) →+
      (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen Y (intersection V t) ⟶ N)
  pair_injective : ∀ t, Function.Injective (pair t)
  pair_restrict : ∀ (t : Fin 2 → J) (k : Fin 2) b,
    pair t (restrictHom X.ringCatSheaf (faceLE U t k) b) =
      restrictHom Y.ringCatSheaf (faceLE V t k) (vertex (t ∘ k.succAbove) b)
  triple_restrict : ∀ (t : Fin 3 → J) (k : Fin 3) b,
    triple t (restrictHom X.ringCatSheaf (faceLE U t k) b) =
      restrictHom Y.ringCatSheaf (faceLE V t k) (pair (t ∘ k.succAbove) b)

namespace SectionComparison
variable {U : J → X.Opens} {V : J → Y.Opens} {M : X.Modules} {N : Y.Modules}
    (P : SectionComparison U V M N)

def cochainZero : CechHigher.Cochain X.ringCatSheaf U M 0 ≃+
    CechHigher.Cochain Y.ringCatSheaf V N 0 where
  toFun b t := P.vertex t (b t)
  invFun b t := (P.vertex t).symm (b t)
  left_inv b := by funext t; exact (P.vertex t).symm_apply_apply _
  right_inv b := by funext t; exact (P.vertex t).apply_symm_apply _
  map_add' b c := by funext t; exact map_add (P.vertex t) _ _

def cochainOne : CechHigher.Cochain X.ringCatSheaf U M 1 →+
    CechHigher.Cochain Y.ringCatSheaf V N 1 where
  toFun b t := P.pair t (b t)
  map_zero' := by funext t; exact map_zero (P.pair t)
  map_add' b c := by funext t; exact map_add (P.pair t) _ _

def cochainTwo : CechHigher.Cochain X.ringCatSheaf U M 2 →+
    CechHigher.Cochain Y.ringCatSheaf V N 2 where
  toFun b t := P.triple t (b t)
  map_zero' := by funext t; exact map_zero (P.triple t)
  map_add' b c := by funext t; exact map_add (P.triple t) _ _

theorem cochainOne_injective : Function.Injective P.cochainOne := by
  intro a b h
  funext t
  exact P.pair_injective t (congrFun h t)

theorem map_differential_zero (b : CechHigher.Cochain X.ringCatSheaf U M 0) :
    P.cochainOne (differential X.ringCatSheaf U M b) =
      differential Y.ringCatSheaf V N (P.cochainZero b) := by
  funext t
  change P.pair t (∑ k : Fin 2, (-1 : ℤ) ^ k.val •
    restrictHom X.ringCatSheaf (faceLE U t k) (b (t ∘ k.succAbove))) = _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  erw [map_zsmul, P.pair_restrict]
  rfl

theorem map_differential_one (b : CechHigher.Cochain X.ringCatSheaf U M 1) :
    P.cochainTwo (differential X.ringCatSheaf U M b) =
      differential Y.ringCatSheaf V N (P.cochainOne b) := by
  funext t
  change P.triple t (∑ k : Fin 3, (-1 : ℤ) ^ k.val •
    restrictHom X.ringCatSheaf (faceLE U t k) (b (t ∘ k.succAbove))) = _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  erw [map_zsmul, P.triple_restrict]
  rfl

include P

theorem hasPrimitives (h : CechHigher.HasPrimitives Y.ringCatSheaf V N 0) :
    CechHigher.HasPrimitives X.ringCatSheaf U M 0 := by
  intro c hc
  have hclosed : differential Y.ringCatSheaf V N (P.cochainOne c) = 0 := by
    rw [← P.map_differential_one, hc]
    exact P.cochainTwo.map_zero
  obtain ⟨b, hb⟩ := h (P.cochainOne c) hclosed
  refine ⟨P.cochainZero.symm b, ?_⟩
  apply P.cochainOne_injective
  rw [P.map_differential_zero, AddEquiv.apply_symm_apply, hb]

theorem cohomology_one_zero [IsNoetherian X] [M.IsQuasicoherent]
    (hU : ∀ i, IsAffineOpen (U i)) (hcoverU : (⨆ i, U i) = ⊤)
    (hcoverV : (⨆ i, V i) = ⊤)
    (hN : ∀ z : Ext.{u+1} (C := Y.Modules) (opPacked_Source036_002_opPrivate036_002_schemeUnit Y) N 1, z = 0)
    (x : Ext.{u+1} (C := X.Modules) (opPacked_Source036_002_opPrivate036_002_schemeUnit X) M 1) : x = 0 := by
  have hprimitive := P.hasPrimitives
    (CechOneConverse.hasPrimitives_of_cohomology_one_zero V N hcoverV hN)
  have hz : ∀ z : Ext.{u+1} (C := X.Modules) (opPacked_Source036_002_opPrivate036_002_schemeFreeOpen X ⊤) M 1, z = 0 := by
    apply CechHigher.ext_one_eq_zero X.ringCatSheaf U M ⊤ (fun _ => le_top)
      (by rw [hcoverU]) _ hprimitive
    intro t z
    have he : intersection U t = U (t 0) := by
      apply le_antisymm (iInf_le _ 0)
      apply le_iInf
      intro i
      exact le_of_eq (congrArg (fun j => U (t j)) (Subsingleton.elim 0 i))
    have ha : IsAffineOpen (intersection U t) := he.symm ▸ hU (t 0)
    exact PiExponentSeshadri.FiniteCoverCohomology.affine_open_ext_zero
      (intersection U t) ha M 0 z
  let e : opPacked_Source036_002_opPrivate036_002_schemeFreeOpen X ⊤ ≅ opPacked_Source036_002_opPrivate036_002_schemeUnit X :=
    PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf
  have h := congrArg (fun z => (Ext.mk₀ e.inv).comp z (zero_add 1))
    (hz ((Ext.mk₀ e.hom).comp x (zero_add 1)))
  simpa -congrConsts only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h

end SectionComparison
end
end PiExponent.GeometrySupport.CechH1Transfer

end OAI

end Source036_002

-- Source: OAI.NumberTheory.PiExponent.Ampleness.BlowupJetSurjectivity
section Source036_003


namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport

variable {X B : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

def jetQuotient (I : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward I.subschemeι).obj (PiExponentSeshadri.IdealModule.unit I.subscheme)

def twistedIdeal (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ) : X.Modules :=
  (moduleTwistFunctor A n).obj (PiExponentSeshadri.IdealModule.closedModule (I ^ n))

def jetRestriction (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (s : GlobalSections X (modulePow X A.sheaf n)) :
    GlobalSections X ((moduleTwistFunctor A n).obj (jetQuotient (I ^ n))) :=
  s ≫ (moduleTwistUnitIso A n).inv ≫
    (moduleTwistFunctor A n).map (PiExponentSeshadri.IdealModule.structureMap (I ^ n).subschemeι)

theorem jetRestriction_surjective_of_h1_zero
    (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (hzero : ∀ x : cohomology (twistedIdeal I A n) 1, x = 0) :
    Function.Surjective (jetRestriction I A n) := by
  let S := ShortComplex.mk (PiExponentSeshadri.IdealModule.inclusion (I ^ n).subschemeι)
    (PiExponentSeshadri.IdealModule.structureMap (I ^ n).subschemeι) (kernel.condition _)
  have hS : S.ShortExact := PiExponentSeshadri.IdealModule.closedSequence_exact (I ^ n).subschemeι
  have hsurj := SerreSectionLifting.globalSections_surjective_of_h1_zero
    (S.map (moduleTwistFunctor A n)) (moduleTwistFunctor_shortExact A n S hS) hzero
  intro s
  obtain ⟨t, ht⟩ := hsurj s
  refine ⟨t ≫ (moduleTwistUnitIso A n).hom, ?_⟩
  change t ≫ (moduleTwistFunctor A n).map
    (PiExponentSeshadri.IdealModule.structureMap (I ^ n).subschemeι) = s at ht
  change (t ≫ (moduleTwistUnitIso A n).hom) ≫ (moduleTwistUnitIso A n).inv ≫ _ = s
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ht

theorem eventual_jetRestriction_surjective_of_ample_comparison
    [IsNoetherian X]
    (f : B ⟶ X) (p : B ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (F : LineBundle B) (hF : LineBundle.IsAmple B F)
    {J : Type} (U : J → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤)
    (hcomparison : ∃ N, ∀ n, N ≤ n → Nonempty
      (CechH1Transfer.SectionComparison U (fun i => f ⁻¹ᵁ U i)
        (twistedIdeal I A n) (modulePow B F.sheaf n))) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  obtain ⟨N₁, hN₁⟩ := NoetherianAmpleSerreVanishing.ample_power_cohomology_zero p F hF
  obtain ⟨N₂, hN₂⟩ := hcomparison
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  apply jetRestriction_surjective_of_h1_zero I A n
  let : (PiExponentSeshadri.IdealModule.closedModule (I ^ n)).IsFinitePresentation :=
    CompactJetIdeal.closedModule_isFinitePresentation (I ^ n)
  let : (twistedIdeal I A n).IsFinitePresentation :=
    FiniteGlobalPresentation.moduleTwist_isFinitePresentation A n _
  let : (twistedIdeal I A n).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (twistedIdeal I A n)).choose.isQuasicoherent
  obtain ⟨P⟩ := hN₂ n ((le_max_right _ _).trans hn)
  apply P.cohomology_one_zero hU hcover _ (hN₁ n ((le_max_left _ _).trans hn) 1 (by decide))
  exact f.iSup_preimage_eq_top hcover

end
end PiExponent.BlowupJetSurjectivity

end OAI

end Source036_003

-- Source: OAI.NumberTheory.PiExponent.Jets.AffineJetSupport
section Source036_004


namespace OAI

noncomputable section
namespace PiExponent.AffineJetSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.BlowupJetSurjectivity
variable {X Y : Scheme}

private theorem opPacked_Source036_004_map_bijective_of_eq {T : Type*} [Category T] [Quiver.IsThin T]
    (F : Tᵒᵖ ⥤ AddCommGrpCat) {U V : T}
    (h : U = V) (i : U ⟶ V) : Function.Bijective (F.map i.op) := by
  subst V
  have hi : i = 𝟙 U := Subsingleton.elim _ _
  subst i
  rw [op_id]
  erw [F.map_id]
  exact Function.bijective_id

theorem restriction_surjective_of_iso {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (h : Function.Surjective (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)) :
    Function.Surjective (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  intro s
  obtain ⟨t, ht⟩ := h (e.hom.app U s)
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).surjective t
  refine ⟨r, (ConcreteCategory.bijective_of_isIso (e.hom.app U)).injective ?_⟩
  have hn := CategoryTheory.congr_fun
    (e.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) r
  change e.hom.app U (M.presheaf.map _ r) = N.presheaf.map _ (e.hom.app ⊤ r) at hn
  rw [hn, hr, ht]

theorem pushforward_restriction_bijective (f : Y ⟶ X) (M : Y.Modules) (U : X.Opens)
    (hU : f ⁻¹ᵁ U = ⊤) :
    Function.Bijective (((Scheme.Modules.pushforward f).obj M).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) := by
  rw [Scheme.Modules.pushforward_obj_presheaf_map]
  have he : f ⁻¹ᵁ U = f ⁻¹ᵁ (⊤ : X.Opens) := by simp -congrConsts [hU]
  exact opPacked_Source036_004_map_bijective_of_eq M.presheaf he _

theorem subscheme_preimage_eq_top (I : X.IdealSheafData) (U : X.Opens)
    (hs : (I.support : Set X) ⊆ U) : I.subschemeι ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro x hx
  apply hs
  rw [← I.range_subschemeι]
  exact ⟨x, rfl⟩

theorem twistedQuotient_restriction_surjective (I : X.IdealSheafData)
    (A : LineBundle X) (n : ℕ) (U : X.Opens)
    (hs : (I.support : Set X) ⊆ U) :
    Function.Surjective (((moduleTwistFunctor A n).obj (jetQuotient I)).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) := by
  apply restriction_surjective_of_iso
    (ProjectionFormula.twistIso I.subschemeι (PiExponentSeshadri.IdealModule.unit I.subscheme) A n).symm U
  exact (pushforward_restriction_bijective I.subschemeι _ U
    (subscheme_preimage_eq_top I U hs)).surjective

def restrictionSectionsIso (M : X.Modules) (U : X.Opens) :
    Γ(M.restrict U.ι, ⊤) ≅ Γ(M,U) :=
  M.restrictAppIso U.ι ⊤ ≪≫ M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op

def sectionsIso {M N : X.Modules} (e : M ≅ N) (U : X.Opens) : Γ(M,U) ≅ Γ(N,U) :=
  ((Scheme.Modules.toPresheaf X).mapIso e).app (op U)

def localQuotientEquiv (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) :
    Γ((moduleTwistFunctor A n).obj (jetQuotient I), U.1) ≃
      (Γ(X,U.1) ⧸ I.ideal U) :=
  (restrictionSectionsIso ((moduleTwistFunctor A n).obj (jetQuotient I)) U.1).symm.addCommGroupIsoToAddEquiv.toEquiv |>.trans
    ((sectionsIso ((moduleTwistRestrictFrame A U.1 e n).app (jetQuotient I)) ⊤).addCommGroupIsoToAddEquiv.toEquiv.trans
      ((restrictionSectionsIso (jetQuotient I) U.1).addCommGroupIsoToAddEquiv.toEquiv.trans
        (I.subschemeObjIso U).commRingCatIsoToRingEquiv.toEquiv))

def globalQuotientValue (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : GlobalSections X ((moduleTwistFunctor A n).obj (jetQuotient I))) :
    Γ(X,U.1) ⧸ I.ideal U :=
  localQuotientEquiv I A n U e
    (((moduleTwistFunctor A n).obj (jetQuotient I)).presheaf.map
      (homOfLE (le_top : U.1 ≤ ⊤)).op
      (moduleSectionEquiv ((moduleTwistFunctor A n).obj (jetQuotient I)) s))

theorem globalQuotientValue_surjective (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (hs : (I.support : Set X) ⊆ U.1) :
    Function.Surjective (globalQuotientValue I A n U e) :=
  (localQuotientEquiv I A n U e).surjective.comp
    ((twistedQuotient_restriction_surjective I A n U.1 hs).comp
      (moduleSectionEquiv ((moduleTwistFunctor A n).obj (jetQuotient I))).surjective)

end PiExponent.AffineJetSupport
end

end OAI

end Source036_004

-- Source: OAI.NumberTheory.PiExponent.Jets.AffineJetQuotient
section Source036_005


namespace OAI

noncomputable section
namespace PiExponent.AffineJetQuotient
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.BlowupJetSurjectivity PiExponent.AffineJetSupport
variable {X : Scheme}

@[reassoc] theorem restrictionSectionsIso_natural {M N : X.Modules}
    (f : M ⟶ N) (U : X.Opens) :
    ((Scheme.Modules.restrictFunctor U.ι).map f).app ⊤ ≫
        (restrictionSectionsIso N U).hom =
      (restrictionSectionsIso M U).hom ≫ f.app U := by
  change f.app (U.ι ''ᵁ ⊤) ≫ N.presheaf.map (eqToHom U.ι_image_top.symm).op =
    M.presheaf.map (eqToHom U.ι_image_top.symm).op ≫ f.app U
  exact (f.mapPresheaf.naturality (eqToHom U.ι_image_top.symm).op).symm

def untwistSectionsIso (A : LineBundle X) (U : X.Opens)
    (e : A.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) (n : ℕ) (M : X.Modules) :
    Γ((moduleTwistFunctor A n).obj M,U) ≅ Γ(M,U) :=
  (restrictionSectionsIso ((moduleTwistFunctor A n).obj M) U).symm ≪≫
    sectionsIso ((moduleTwistRestrictFrame A U e n).app M) ⊤ ≪≫
    restrictionSectionsIso M U

@[reassoc] theorem untwistSectionsIso_natural (A : LineBundle X) (U : X.Opens)
    (e : A.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) (n : ℕ)
    {M N : X.Modules} (f : M ⟶ N) :
    ((moduleTwistFunctor A n).map f).app U ≫ (untwistSectionsIso A U e n N).hom =
      (untwistSectionsIso A U e n M).hom ≫ f.app U := by
  have hn := congrArg (fun g => g.app ⊤)
    ((moduleTwistRestrictFrame A U e n).hom.naturality f)
  simp -congrConsts only [Scheme.Modules.Hom.comp_app] at hn
  change ((Scheme.Modules.restrictFunctor U.ι).map ((moduleTwistFunctor A n).map f)).app ⊤ ≫
      ((moduleTwistRestrictFrame A U e n).app N).hom.app ⊤ =
    ((moduleTwistRestrictFrame A U e n).app M).hom.app ⊤ ≫
      ((Scheme.Modules.restrictFunctor U.ι).map f).app ⊤ at hn
  apply (cancel_epi (restrictionSectionsIso ((moduleTwistFunctor A n).obj M) U).hom).mp
  simp -congrConsts only [untwistSectionsIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← restrictionSectionsIso_natural_assoc]
  simp -congrConsts only [Iso.hom_inv_id_assoc]
  change _ ≫ ((moduleTwistRestrictFrame A U e n).app N).hom.app ⊤ ≫ _ = _
  rw [← Category.assoc, hn, Category.assoc, restrictionSectionsIso_natural]
  rfl

theorem localQuotientEquiv_apply (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (U : X.affineOpens) (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : Γ((moduleTwistFunctor A n).obj (jetQuotient I),U.1)) :
    localQuotientEquiv I A n U e s =
      (I.subschemeObjIso U).hom ((untwistSectionsIso A U.1 e n (jetQuotient I)).hom s) := rfl

def globalSectionCoefficient (A : LineBundle X) (n : ℕ) (U : X.affineOpens)
    (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : GlobalSections X (modulePow X A.sheaf n)) : Γ(X,U.1) :=
  (untwistSectionsIso A U.1 e n (structureSheaf X)).hom
    ((s ≫ (moduleTwistUnitIso A n).inv).app U.1 (1 : Γ(X,U.1)))

theorem globalQuotientValue_jetRestriction (I : X.IdealSheafData)
    (A : LineBundle X) (n : ℕ) (U : X.affineOpens)
    (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : GlobalSections X (modulePow X A.sheaf n)) :
    globalQuotientValue (I^n) A n U e (jetRestriction I A n s) =
      Ideal.Quotient.mk ((I^n).ideal U) (globalSectionCoefficient A n U e s) := by
  unfold globalQuotientValue
  erw [moduleSectionEquiv_apply, section_value_natural, localQuotientEquiv_apply]
  let q := PiExponentSeshadri.IdealModule.structureMap (I^n).subschemeι
  let t := s ≫ (moduleTwistUnitIso A n).inv
  change ((I^n).subschemeObjIso U).hom
    ((untwistSectionsIso A U.1 e n (jetQuotient (I^n))).hom
      (((moduleTwistFunctor A n).map q).app U.1 (t.app U.1 (1 : Γ(X,U.1))))) = _
  have hn := CategoryTheory.congr_fun (untwistSectionsIso_natural A U.1 e n q)
    (t.app U.1 (1 : Γ(X,U.1)))
  change (untwistSectionsIso A U.1 e n (jetQuotient (I^n))).hom
      (((moduleTwistFunctor A n).map q).app U.1 (t.app U.1 (1 : Γ(X,U.1)))) =
    q.app U.1 ((untwistSectionsIso A U.1 e n (structureSheaf X)).hom (t.app U.1 (1 : Γ(X,U.1)))) at hn
  rw [hn]
  change ((I^n).subschemeObjIso U).hom
    ((I^n).subschemeι.app U.1 (globalSectionCoefficient A n U e s)) = _
  rw [Scheme.IdealSheafData.subschemeι_app]
  exact ((I^n).subschemeObjIso U).inv_hom_id_apply _

theorem coefficient_quotient_surjective_of_jetRestriction
    (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ) (U : X.affineOpens)
    (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (hs : ((I^n).support : Set X) ⊆ U.1)
    (hjet : Function.Surjective (jetRestriction I A n)) :
    Function.Surjective (fun s : GlobalSections X (modulePow X A.sheaf n) =>
      Ideal.Quotient.mk ((I^n).ideal U) (globalSectionCoefficient A n U e s)) := by
  intro q
  obtain ⟨t, ht⟩ := globalQuotientValue_surjective (I^n) A n U e hs q
  obtain ⟨s, rfl⟩ := hjet t
  exact ⟨s, (globalQuotientValue_jetRestriction I A n U e s).symm.trans ht⟩

end PiExponent.AffineJetQuotient
end

end OAI

end Source036_005

-- Source: OAI.NumberTheory.PiExponent.Jets.AffineJetPolynomial
section Source036_006


namespace OAI

noncomputable section
namespace PiExponent.AffineJetPolynomial
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.BlowupJetSurjectivity PiExponent.AffineJetSupport PiExponent.AffineJetQuotient
open PiExponent.ExceptionalAffineChart
open PiExponentSeshadri.IdealPullback
variable {X : Scheme} {R : Type} [CommRing R]

theorem map_ideal_functionsOnOpenEquiv (I : X.IdealSheafData)
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (J : Ideal R) (hJ : I.comap j = specIdeal J) :
    (I.ideal (chartOpen j)).map (functionsOnOpenEquiv j).toRingHom = J := by
  let : IsAffine j.opensRange.toScheme := isAffineOpen_opensRange j
  change (I.ideal (chartOpen j)).map
    ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp
      (j.isoOpensRange.hom.appTop.hom.comp (chartOpen j).1.topIso.inv.hom)) = J
  dsimp +instances only [chartOpen]
  rw [← Ideal.map_map, ← Ideal.map_map]
  erw [← comap_ι_top I (chartOpen j)]
  erw [← comap_top (I.comap j.opensRange.ι) j.isoOpensRange.hom]
  rw [← Scheme.IdealSheafData.comap_comp]
  change ((I.comap (j.isoOpensRange.hom ≫ j.opensRange.ι)).ideal
    ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom = J
  rw [j.isoOpensRange_hom_ι, hJ, specIdeal_top, Ideal.map_map]
  have he : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom = RingHom.id _ := by
    apply RingHom.ext
    intro r
    exact (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id_apply r
  rw [he, Ideal.map_id]

def polynomialCoefficient (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (A : LineBundle X) (n : ℕ)
    (e : A.sheaf.restrict (chartOpen j).1.ι ≅ structureSheaf (chartOpen j).1.toScheme)
    (s : GlobalSections X (modulePow X A.sheaf n)) : R :=
  functionsOnOpenEquiv j (globalSectionCoefficient A n (chartOpen j) e s)

theorem polynomialQuotient_surjective_of_jetRestriction
    (I : X.IdealSheafData) (A : LineBundle X) (n : ℕ)
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (e : A.sheaf.restrict (chartOpen j).1.ι ≅ structureSheaf (chartOpen j).1.toScheme)
    (J : Ideal R) (hJ : I.comap j = specIdeal J)
    (hs : ((I^n).support : Set X) ⊆ j.opensRange)
    (hjet : Function.Surjective (jetRestriction I A n)) :
    Function.Surjective (fun s : GlobalSections X (modulePow X A.sheaf n) =>
      Ideal.Quotient.mk (J^n) (polynomialCoefficient j A n e s)) := by
  have hpow : (I^n).comap j = specIdeal (J^n) := by
    rw [comap_pow, hJ, specIdeal_pow]
  have hmap := map_ideal_functionsOnOpenEquiv (I^n) j (J^n) hpow
  have hsource := coefficient_quotient_surjective_of_jetRestriction I A n (chartOpen j) e hs hjet
  intro q
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨s, hs⟩ := hsource (Ideal.Quotient.mk ((I^n).ideal (chartOpen j))
    ((functionsOnOpenEquiv j).symm P))
  refine ⟨s, Ideal.Quotient.eq.mpr ?_⟩
  have hs' := (Ideal.Quotient.eq (R := Γ(X,(chartOpen j).1))
    (I := (I^n).ideal (chartOpen j))).mp hs
  have hm := Ideal.mem_map_of_mem (functionsOnOpenEquiv j).toRingHom hs'
  erw [hmap] at hm
  let c : Γ(X,j.opensRange) := globalSectionCoefficient A n (chartOpen j) e s
  change (functionsOnOpenEquiv j) (c - (functionsOnOpenEquiv j).symm P) ∈ J^n at hm
  rw [(functionsOnOpenEquiv j).map_sub] at hm
  simpa -congrConsts only [RingEquiv.apply_symm_apply, polynomialCoefficient, c] using hm

end PiExponent.AffineJetPolynomial
end

end OAI

end Source036_006

-- Source: OAI.NumberTheory.PiExponent.Jets.AffineJetCoefficientInterface
section Source036_007


namespace OAI

noncomputable section
namespace PiExponent.AffineJetCoefficientInterface
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.ExceptionalAffineChart
variable {X : Scheme} {R : Type} [CommRing R]
variable (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
variable (A : LineBundle X)

def Frame : Type := A.sheaf.restrict (chartOpen j).1.ι ≅ structureSheaf (chartOpen j).1.toScheme

def Sections (n : ℕ) : Type := GlobalSections X (modulePow X A.sheaf n)

def coefficient (n : ℕ) (e : Frame j A) : Sections A n → R :=
  AffineJetPolynomial.polynomialCoefficient j A n e

theorem coefficient_eq (n : ℕ) (e : Frame j A) (s : Sections A n) :
    coefficient j A n e s = AffineJetPolynomial.polynomialCoefficient j A n e s := rfl

end PiExponent.AffineJetCoefficientInterface
end

end OAI

end Source036_007

-- Source: OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixFrame
section Source036_008


namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open AdmissibleBlowupGeometry AlgebraicGeometry CategoryTheory PiExponentSeshadri.Geometry
attribute [local irreducible] WeightedCompactification.lineBundle
  WeightedCompactification.affineChartMap
  AffineJetCoefficientInterface.Frame

theorem frame_exists_of_actual {X : Scheme} {R : Type} [CommRing R]
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (A : LineBundle X)
    (h : Nonempty (A.sheaf.restrict j.opensRange.ι ≅
      structureSheaf j.opensRange.toScheme)) :
    Nonempty (AffineJetCoefficientInterface.Frame j A) := by
  unfold AffineJetCoefficientInterface.Frame
  exact h

theorem monomialFrame_exists {R ι σ : Type} [CommRing R]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    Nonempty (AffineJetCoefficientInterface.Frame
      (WeightedCompactification.affineChartMap (R := R) a z hz coordinate hcoordinate)
      (WeightedCompactification.lineBundle (R := R) a)) := by
  exact frame_exists_of_actual
    (X := Proj (WeightedCompactification.imageGrade (R := R) a))
    (R := MvPolynomial ι R)
    (WeightedCompactification.affineChartMap (R := R) a z hz coordinate hcoordinate)
    (WeightedCompactification.lineBundle (R := R) a)
    (WeightedAffineFrame.affineFrame_nonempty (R := R) a z hz coordinate hcoordinate)

theorem actualFrame_exists {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D) :
    Nonempty (AffineJetCoefficientInterface.Frame (affineChart d) (hyperplane d)) := by
  exact monomialFrame_exists (R := ℂ)
    (exponents d) (constantIndex d)
    ((scale d).exponents_constant d.curveDegreeWeights_pos)
    (coordinateIndex d) ((scale d).exponents_coordinate d.curveDegreeWeights_pos)
end PiExponent.AdmissibleMatrixInterpolation

end

end OAI

end Source036_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.Comparison
section Source036_009


namespace OAI

namespace PiExponent

open Filter Topology

theorem determinant_bounds_inconsistent
    (nu theta x b ear ean err collision d : ℝ)
    (hnu : 1 < nu) (hb0 : 0 ≤ b) (hb : b ≤ theta)
    (hgap : ear + ean + err < nu * (x - theta) - (1 - theta))
    (hcollision : 1 + ear + ean + err < collision)
    (hlower : -(1 - b) - ear ≤ d)
    (hupper : d ≤ ean + err + max (-collision) (-nu * (x - b))) : False := by
  have hfirst : ean + err - collision < -(1 - b) - ear := by linarith
  have hmono :
      nu * (x - theta) - (1 - theta) ≤ nu * (x - b) - (1 - b) := by
    nlinarith
  have hsecond : ean + err - nu * (x - b) < -(1 - b) - ear := by linarith
  rcases le_total (-collision) (-nu * (x - b)) with h | h
  · rw [max_eq_right h] at hupper
    linarith
  · rw [max_eq_left h] at hupper
    linarith

theorem asymptotic_determinant_bounds_inconsistent
    (nu theta x ear ean collisionLimit : ℝ)
    (b d err collision : ℕ → ℝ)
    (hnu : 1 < nu)
    (hgap : ear + ean < nu * (x - theta) - (1 - theta))
    (hcollision : 1 + ear + ean < collisionLimit)
    (herr : Tendsto err atTop (𝓝 0))
    (hcol : Tendsto collision atTop (𝓝 collisionLimit))
    (hb0 : ∀ᶠ n in atTop, 0 ≤ b n)
    (hb : ∀ᶠ n in atTop, b n ≤ theta)
    (hlower : ∀ᶠ n in atTop, -(1 - b n) - ear ≤ d n)
    (hupper : ∀ᶠ n in atTop,
      d n ≤ ean + err n + max (-collision n) (-nu * (x - b n))) : False := by
  have hsum : Tendsto (fun n => ear + ean + err n) atTop (𝓝 (ear + ean + 0)) :=
    tendsto_const_nhds.add herr
  have hsmall : ∀ᶠ n in atTop,
      ear + ean + err n < nu * (x - theta) - (1 - theta) :=
    hsum.eventually (Iio_mem_nhds (by simpa -congrConsts using hgap))
  have hdiff : Tendsto (fun n => collision n - (1 + ear + ean + err n))
      atTop (𝓝 (collisionLimit - (1 + ear + ean + 0))) :=
    hcol.sub (tendsto_const_nhds.add herr)
  have hlarge : ∀ᶠ n in atTop, 0 < collision n - (1 + ear + ean + err n) :=
    hdiff.eventually (Ioi_mem_nhds (by linarith))
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hsmall, hlarge, hb0, hb, hlower, hupper] with n hs hc h0 ht hl hu
    exact determinant_bounds_inconsistent nu theta x (b n) ear ean (err n)
      (collision n) (d n) hnu h0 ht hs (by linarith) hl hu
  exact hfalse.exists.elim fun _ h => h

end PiExponent

end OAI

end Source036_009

-- Source: OAI.NumberTheory.PiExponent.Approximation.MatrixCounting
section Source036_010


namespace OAI

open scoped BigOperators
open Filter Topology

namespace PiExponent.MatrixCounting

noncomputable def rowCount {m : ℕ} (K : ℕ) (v0 θ : ℚ)
    (q : Fin m → ℕ) (H : ℝ) : ℝ :=
  Fintype.card (InterpolationMatrix.Row K (v0 : ℝ) (θ : ℝ) (MatrixArithmetic.logWeights q) H)

noncomputable def lowIndexCount {m : ℕ} (A : ℚ) (q : Fin m → ℕ) (H : ℝ) : ℝ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights q) ((A : ℝ) * H)).card

noncomputable def rationalLogWeights {m : ℕ} (q : Fin m → ℕ) (i : Fin m) : ℚ :=
  (⌈Real.log (q i)⌉₊ : ℚ)

@[simp] theorem rationalLogWeights_cast {m : ℕ} (q : Fin m → ℕ) (i : Fin m) :
    (rationalLogWeights q i : ℝ) = MatrixArithmetic.logWeights q i := by
  simp -congrConsts [rationalLogWeights, MatrixArithmetic.logWeights]

theorem rationalLogWeights_pos {m : ℕ} (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (i : Fin m) : 0 < rationalLogWeights q i := by
  have h := MatrixArithmetic.ceil_log_weight_pos (hq i)
  unfold rationalLogWeights
  exact_mod_cast h

theorem tendsto_rowCount_normalized {m : ℕ} (K : ℕ) (v0 θ : ℚ)
    (q : Fin m → ℕ) (hv0 : 0 < v0) (hθ : 0 < θ) (hq : ∀ i, 2 ≤ q i) :
    Tendsto (fun H : ℝ => rowCount K v0 θ q H / H ^ (m + 1)) atTop
      (𝓝 ((K : ℝ) * (θ : ℝ) ^ m /
        (((m + 1).factorial : ℝ) * (v0 : ℝ) * ∏ i, MatrixArithmetic.logWeights q i))) := by
  let V : Fin (m + 1) → ℚ := Fin.cases v0 (fun i => rationalLogWeights q i / θ)
  have hV : ∀ i, 0 < V i := by
    intro i
    exact Fin.cases hv0 (fun j => div_pos (rationalLogWeights_pos q hq j) hθ) i
  have hcast : (fun i => (V i : ℝ)) =
      InterpolationMatrix.rowWeights (v0 : ℝ) (θ : ℝ) (MatrixArithmetic.logWeights q) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp -congrConsts [V, InterpolationMatrix.rowWeights]
    · simp -congrConsts [V, InterpolationMatrix.rowWeights]
  have hp : ∏ i, (V i : ℝ) =
      (v0 : ℝ) * (∏ i, MatrixArithmetic.logWeights q i) / (θ : ℝ) ^ m := by
    rw [Fin.prod_univ_succ]
    simp -congrConsts [V, Finset.prod_div_distrib, mul_div_assoc]
  have ht := (tendsto_card_strictWeightedSimplex_rational V hV).const_mul (K : ℝ)
  have hθ0 : (θ : ℝ) ≠ 0 := by exact_mod_cast hθ.ne'
  have he : (K : ℝ) * (1 / (((m + 1).factorial : ℝ) * ∏ i, (V i : ℝ))) =
      (K : ℝ) * (θ : ℝ) ^ m /
        (((m + 1).factorial : ℝ) * (v0 : ℝ) * ∏ i, MatrixArithmetic.logWeights q i) := by
    rw [hp]
    field_simp
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun H => by
    simp -congrConsts only [rowCount, InterpolationMatrix.row_card, Nat.cast_mul]
    rw [← hcast]
    ring)

theorem tendsto_lowIndexCount_normalized {m : ℕ} (A : ℚ)
    (q : Fin m → ℕ) (hA : 0 < A) (hq : ∀ i, 2 ≤ q i) :
    Tendsto (fun H : ℝ => lowIndexCount A q H / H ^ m) atTop
      (𝓝 ((A : ℝ) ^ m / ((m.factorial : ℝ) * ∏ i, MatrixArithmetic.logWeights q i))) := by
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have ht : Tendsto (fun H : ℝ => (A : ℝ) * H) atTop atTop :=
    Tendsto.const_mul_atTop hAR tendsto_id
  have h := ((tendsto_card_realWeightedSimplex_rational (rationalLogWeights q)
    (rationalLogWeights_pos q hq)).comp ht).mul_const ((A : ℝ) ^ m)
  simp -congrConsts only [rationalLogWeights_cast] at h
  have he : 1 / ((m.factorial : ℝ) * ∏ i, MatrixArithmetic.logWeights q i) * (A : ℝ) ^ m =
      (A : ℝ) ^ m / ((m.factorial : ℝ) * ∏ i, MatrixArithmetic.logWeights q i) := by ring
  rw [he] at h
  have hweights : (fun i => (rationalLogWeights q i : ℝ)) = MatrixArithmetic.logWeights q := by
    funext i
    exact rationalLogWeights_cast q i
  apply h.congr'
  exact Eventually.of_forall (fun H => by
    simp -congrConsts only [Function.comp_apply, lowIndexCount, mul_pow]
    field_simp)

theorem tendsto_row_lowIndex_ratio {m : ℕ} (K : ℕ) (v0 θ A : ℚ)
    (q : Fin m → ℕ) (hv0 : 0 < v0) (hθ : 0 < θ) (hA : 0 < A)
    (hq : ∀ i, 2 ≤ q i) :
    Tendsto (fun H : ℝ => rowCount K v0 θ q H / (H * lowIndexCount A q H)) atTop
      (𝓝 ((K : ℝ) * (θ : ℝ) ^ m / (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m))) := by
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hvR : (0 : ℝ) < v0 := by exact_mod_cast hv0
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hP : 0 < ∏ i, MatrixArithmetic.logWeights q i :=
    Finset.prod_pos (fun i _ => MatrixArithmetic.ceil_log_weight_pos (hq i))
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hd : (A : ℝ) ^ m / ((m.factorial : ℝ) * ∏ i, MatrixArithmetic.logWeights q i) ≠ 0 :=
    (div_pos (pow_pos hAR m) (mul_pos hfac hP)).ne'
  have h := (tendsto_rowCount_normalized K v0 θ q hv0 hθ hq).div
    (tendsto_lowIndexCount_normalized A q hA hq) hd
  have he :
      ((K : ℝ) * (θ : ℝ) ^ m /
        (((m + 1).factorial : ℝ) * (v0 : ℝ) * ∏ i, MatrixArithmetic.logWeights q i)) /
        ((A : ℝ) ^ m / ((m.factorial : ℝ) * ∏ i, MatrixArithmetic.logWeights q i)) =
      (K : ℝ) * (θ : ℝ) ^ m / (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m) := by
    simp -congrConsts only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  change (rowCount K v0 θ q H / H ^ (m + 1)) / (lowIndexCount A q H / H ^ m) =
    rowCount K v0 θ q H / (H * lowIndexCount A q H)
  by_cases hn : lowIndexCount A q H = 0
  · simp -congrConsts [hn]
  · simp -congrConsts only [pow_succ]
    field_simp [hH.ne', hn]

theorem tendsto_collisionRatio {m : ℕ} (K : ℕ) (v0 θ A : ℚ)
    (q : Fin m → ℕ) (hv0 : 0 < v0) (hθ : 0 < θ) (hA : 0 < A)
    (hq : ∀ i, 2 ≤ q i) (c η : ℝ) :
    Tendsto (fun H : ℝ => c * η ^ 2 * rowCount K v0 θ q H /
      (H * lowIndexCount A q H)) atTop
      (𝓝 (c * η ^ 2 * (K : ℝ) * (θ : ℝ) ^ m /
        (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m))) := by
  have ht := (tendsto_row_lowIndex_ratio K v0 θ A q hv0 hθ hA hq).const_mul (c * η ^ 2)
  have he : (c * η ^ 2) *
      ((K : ℝ) * (θ : ℝ) ^ m / (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m)) =
      c * η ^ 2 * (K : ℝ) * (θ : ℝ) ^ m /
        (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m) := by ring
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun H => by
    change (c * η ^ 2) * (rowCount K v0 θ q H / (H * lowIndexCount A q H)) = _
    ring)

end PiExponent.MatrixCounting

end OAI

end Source036_010

-- Source: OAI.NumberTheory.PiExponent.Statement
section Source036_011


namespace OAI

namespace PiExponent

def GoodRationalApproximations (x ν : ℝ) : Set ℚ :=
  {r | 2 ≤ r.den ∧ 0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}

def ApproximationExponents (x : ℝ) : Set ℝ :=
  {ν | 0 < ν ∧ (GoodRationalApproximations x ν).Infinite}

noncomputable def irrationalityExponent (x : ℝ) : ℝ := sSup (ApproximationExponents x)

def EventualLowerBound (x : ℝ) : Prop :=
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
    ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / (q : ℝ)|

def PiEventualLowerBound : Prop := EventualLowerBound Real.pi

def IntegerEventualLowerBound (x : ℝ) : Prop :=
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
    ∀ (p q : ℤ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / (q : ℝ)|

end PiExponent

end OAI

end Source036_011

-- Source: OAI.NumberTheory.PiExponent.Approximation.DeterminantContradiction
section Source036_012


namespace OAI

open Filter
open scoped Topology

namespace PiExponent.DeterminantContradiction

noncomputable def collisionConstant : ℝ := Real.log 2 / 4

theorem collisionConstant_pos : 0 < collisionConstant := by
  unfold collisionConstant
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

abbrev FixedData (nu : ℝ) := AdmissibleParameters nu Arithmetic.lcmConstant collisionConstant

noncomputable def finiteNumerators {nu : ℝ} (d : FixedData nu) : Fin d.m → ℤ :=
  fun i => d.p i.val

noncomputable def finiteDenominators {nu : ℝ} (d : FixedData nu) : Fin d.m → ℕ :=
  fun i => d.q i.val

theorem finiteDenominators_two_le {nu : ℝ} (d : FixedData nu) (i : Fin d.m) :
    2 ≤ finiteDenominators d i := (d.approximations i.val).1

theorem logWeights_eq {nu : ℝ} (d : FixedData nu) (i : Fin d.m) :
    MatrixArithmetic.logWeights (finiteDenominators d) i = d.x (i.val + 1) :=
  (d.x_log i.val).symm

abbrev Row {nu : ℝ} (d : FixedData nu) (H : ℝ) :=
  InterpolationMatrix.Row d.K d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H

abbrev Column {nu : ℝ} (d : FixedData nu) (H : ℝ) :=
  InterpolationMatrix.Column d.w0 (MatrixArithmetic.logWeights (finiteDenominators d)) H

noncomputable def actualMatrix {nu : ℝ} (d : FixedData nu) (H : ℝ) :
    Matrix (Row d H) (Column d H) ℂ :=
  InterpolationMatrix.truncatedLogMatrix d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)

noncomputable def actualMinor {nu : ℝ} (d : FixedData nu) (H : ℝ)
    (selection : Row d H → Column d H) : Matrix (Row d H) (Row d H) ℂ :=
  MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.base.theta d.F0 H
    (finiteNumerators d) (finiteDenominators d) selection

noncomputable def actualMean {nu : ℝ} (d : FixedData nu) (H : ℝ) : ℝ :=
  MatrixArithmetic.meanRowWeight d.K d.v0 d.base.theta (finiteDenominators d) H

noncomputable def actualRowCount {nu : ℝ} (d : FixedData nu) (H : ℝ) : ℕ :=
  Fintype.card (Row d H)

noncomputable def lowIndexCount {nu : ℝ} (d : FixedData nu) (H : ℝ) : ℕ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights (finiteDenominators d))
    ((d.base.A : ℝ) * H)).card

noncomputable def collisionRate {nu : ℝ} (d : FixedData nu) (H : ℝ) : ℝ :=
  collisionConstant * d.base.eta ^ 2 * (actualRowCount d H : ℝ) /
    (H * (lowIndexCount d H : ℝ))

noncomputable def collisionLimit {nu : ℝ} (d : FixedData nu) : ℝ :=
  collisionConstant *
    (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m))

theorem actual_minor_arithmetic_lower_bound {nu : ℝ} (d : FixedData nu)
    (H : ℝ) (hH : 0 < H) (selection : Row d H → Column d H)
    (hdet : (actualMinor d H selection).det ≠ 0) :
    -(1 - actualMean d H) - d.arithmeticError ≤
      Real.log ‖(actualMinor d H selection).det‖ /
        ((actualRowCount d H : ℝ) * H) := by
  have hh := MatrixArithmetic.selectedMinor_arithmetic_lower_bound
    (finiteNumerators d) (finiteDenominators d) (finiteDenominators_two_le d)
    (Nat.zero_lt_of_lt d.K_pos) d.w0_pos d.v0_pos d.base.theta_pos d.F0_pos.le hH
    d.wstar_pos (fun i => by rw [logWeights_eq]; exact d.wstar_lower i) selection hdet
  simpa -congrConsts only [actualMinor, actualMean, actualRowCount,
    AdmissibleParameters.arithmeticError, logWeights_eq] using hh

theorem actualMean_bounds {nu : ℝ} (d : FixedData nu) (H : ℝ) (hH : 0 < H) :
    0 ≤ actualMean d H ∧ actualMean d H ≤ (d.base.theta : ℝ) := by
  exact ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
    MatrixArithmetic.meanRowWeight_le_theta (finiteDenominators d)
      (finiteDenominators_two_le d) (Nat.zero_lt_of_lt d.K_pos)
      d.v0_pos d.base.theta_pos hH⟩

def GlobalInterpolationStatement : Prop :=
  ∀ nu : ℝ, 2 < nu → ∀ d : FixedData nu,
    ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin

def AnalyticAggregateStatement : Prop :=
  ∀ nu : ℝ, 2 < nu → ∀ d : FixedData nu,
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ H : ℝ in atTop, ∀ selection : Row d H → Column d H,
        (actualMinor d H selection).det ≠ 0 →
        Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
          d.analyticError + error H +
            max (-collisionRate d H)
              (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H))

theorem tendsto_collisionRate {nu : ℝ} (d : FixedData nu) :
    Tendsto (collisionRate d) atTop (𝓝 (collisionLimit d)) := by
  have hv : 0 < d.v0 := by exact_mod_cast d.v0_pos
  have ht : 0 < d.base.theta := by exact_mod_cast d.base.theta_pos
  have hA : 0 < d.base.A := by exact_mod_cast d.base.A_pos
  have hh := MatrixCounting.tendsto_collisionRatio d.K d.v0 d.base.theta d.base.A
    (finiteDenominators d) hv ht hA (finiteDenominators_two_le d)
    collisionConstant d.base.eta
  have he : collisionConstant * d.base.eta ^ 2 * (d.K : ℝ) *
      (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m) =
        collisionLimit d := by
    unfold collisionLimit
    ring
  rw [he] at hh
  exact hh

theorem no_fixed_data_of_interpolation_and_analytic_aggregate
    (hgeometry : GlobalInterpolationStatement) (hanalytic : AnalyticAggregateStatement)
    (nu : ℝ) (hnu : 2 < nu) (d : FixedData nu) : False := by
  classical
  obtain ⟨error, herror, hupper⟩ := hanalytic nu hnu d
  have hsum : Tendsto (fun H : ℝ => d.arithmeticError + d.analyticError + error H)
      atTop (𝓝 (d.arithmeticError + d.analyticError + 0)) :=
    tendsto_const_nhds.add herror
  have hsmall : ∀ᶠ H : ℝ in atTop,
      d.arithmeticError + d.analyticError + error H <
        nu * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
          (1 - d.base.theta) :=
    hsum.eventually (Iio_mem_nhds (by simpa -congrConsts using d.error_sum_lt_gap))
  have hdiff : Tendsto (fun H : ℝ =>
      collisionRate d H - (1 + d.arithmeticError + d.analyticError + error H))
      atTop (𝓝 (collisionLimit d - (1 + d.arithmeticError + d.analyticError + 0))) :=
    (tendsto_collisionRate d).sub (tendsto_const_nhds.add herror)
  have hlarge : ∀ᶠ H : ℝ in atTop,
      0 < collisionRate d H - (1 + d.arithmeticError + d.analyticError + error H) := by
    apply hdiff.eventually (Ioi_mem_nhds ?_)
    have hh := d.collision_exceeds_error_sum
    change 1 + d.arithmeticError + d.analyticError < collisionLimit d at hh
    linarith
  have hcontradiction : ∀ᶠ H : ℝ in atTop,
      Function.Surjective (actualMatrix d H).mulVecLin → False := by
    filter_upwards [hsmall, hlarge, hupper,
      eventually_gt_atTop (0 : ℝ)] with H hsmall hlarge hupper hH
    intro hsurj
    obtain ⟨selection, _hselection, hdet⟩ :=
      InterpolationMatrix.exists_full_row_minor_of_surjective (actualMatrix d H) hsurj
    have hdet' : (actualMinor d H selection).det ≠ 0 := hdet
    have hlower := actual_minor_arithmetic_lower_bound d H hH selection hdet'
    have hb := actualMean_bounds d H hH
    exact determinant_bounds_inconsistent nu d.base.theta
      ((d.base.A : ℝ) * (1 - d.base.eta)) (actualMean d H)
      d.arithmeticError d.analyticError (error H) (collisionRate d H)
      (Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H))
      (by linarith) hb.1 hb.2 hsmall (by linarith) hlower (hupper selection hdet')
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hcontradiction
  obtain ⟨H, hLH, hsurj⟩ := hgeometry nu hnu d L
  exact hL H hLH hsurj

theorem piEventualLowerBound_of_interpolation_and_analytic_aggregate
    (hgeometry : GlobalInterpolationStatement) (hanalytic : AnalyticAggregateStatement) :
    PiEventualLowerBound := by
  intro nu hnu
  by_contra h
  push Not at h
  have hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) := by
    intro Q
    obtain ⟨p, q, hq, herr⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, (le_max_left _ _).trans hq, herr.le⟩
  obtain ⟨d⟩ := exists_admissible_parameters nu Arithmetic.lcmConstant collisionConstant
    hnu Arithmetic.lcmConstant_pos collisionConstant_pos hbad
  exact no_fixed_data_of_interpolation_and_analytic_aggregate hgeometry hanalytic nu hnu d

end PiExponent.DeterminantContradiction

end OAI

end Source036_012

-- Source: OAI.NumberTheory.PiExponent.Jets.AuxiliaryJetMap
section Source036_013


namespace OAI

open scoped BigOperators
open Filter Topology

namespace PiExponent

noncomputable def literalJetSubstitution {m : ℕ} (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j : ℕ) :
    PiExponentApprox.FramePolynomial m →ₐ[ℂ] MvPolynomial (Fin m) (Polynomial ℂ) :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C (1 + Polynomial.X))
    (fun i => MvPolynomial.C (Polynomial.C ((j : ℂ) * r i) + G i) + MvPolynomial.X i))

noncomputable def literalJetEvaluation {m : ℕ} (K : ℕ)
    (V : Fin (m + 1) → ℝ) (H : ℝ) (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) :
    PiExponentApprox.FramePolynomial m →ₗ[ℂ]
      ((Fin K × ↥(strictWeightedSimplex V H)) → ℂ) :=
  LinearMap.pi (fun ρ => (Polynomial.lcoeff ℂ (ρ.2.val 0)).comp
    (((MvPolynomial.lcoeff (Polynomial ℂ)
      (InterpolationMatrix.exponentVector (fun i => ρ.2.val i.succ))).restrictScalars ℂ).comp
        (literalJetSubstitution r G ρ.1.val).toLinearMap))

@[simp] theorem literalJetEvaluation_apply {m : ℕ} (K : ℕ)
    (V : Fin (m + 1) → ℝ) (H : ℝ) (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (p : PiExponentApprox.FramePolynomial m)
    (ρ : Fin K × ↥(strictWeightedSimplex V H)) :
    literalJetEvaluation K V H r G p ρ =
      ((literalJetSubstitution r G ρ.1.val p).coeff
        (InterpolationMatrix.exponentVector (fun i => ρ.2.val i.succ))).coeff (ρ.2.val 0) := rfl

theorem literalJetSubstitution_monomial {m : ℕ} (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j : ℕ) (e : Fin (m + 1) → ℕ) (z : ℂ) :
    literalJetSubstitution r G j
      (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) z) =
      MvPolynomial.C (Polynomial.C z) *
        InterpolationMatrix.monomialImage r G j (e 0) (fun i => e i.succ) := by
  classical
  rw [literalJetSubstitution, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp -congrConsts only [InterpolationMatrix.exponentVector_apply, Fin.cases_zero, Fin.cases_succ,
    InterpolationMatrix.monomialImage, ← map_pow]
  rfl

theorem literalJetSubstitution_polynomialOfCoefficients {m : ℕ}
    (S : Finset (Fin (m + 1) → ℕ)) (x : S → ℂ)
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) (j : ℕ) :
    literalJetSubstitution r G j (polynomialOfCoefficients S x) =
      InterpolationMatrix.sectionImage r G (fun c : S => c.val 0)
        (fun c i => c.val i.succ) x j := by
  classical
  change literalJetSubstitution r G j
    (∑ exponent : S, MvPolynomial.monomial
      (InterpolationMatrix.exponentVector exponent.val) (x exponent)) = _
  simp -congrConsts only [map_sum, literalJetSubstitution_monomial, InterpolationMatrix.sectionImage]

theorem eventually_exists_literalJet_auxiliaryPolynomial {m : ℕ}
    (W V : Fin (m + 1) → ℚ) (hW : ∀ i, 0 < W i) (hV : ∀ i, 0 < V i)
    (K : ℕ) {a : ℝ} (ha : 0 < a)
    (hvol : (K : ℝ) * a ^ (m + 1) * (∏ i, (W i : ℝ)) / (∏ i, (V i : ℝ)) < 1)
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) :
    ∀ᶠ N : ℝ in atTop, ∃ p : PiExponentApprox.FramePolynomial m, p ≠ 0 ∧
      PiExponentApprox.HasWeightedDegreeLE (fun i => (W i : ℝ)) N p ∧
      ∀ ρ : Fin K × ↥(strictWeightedSimplex (fun i => (V i : ℝ)) (a * N)),
        ((literalJetSubstitution r G ρ.1.val p).coeff
          (InterpolationMatrix.exponentVector (fun i => ρ.2.val i.succ))).coeff (ρ.2.val 0) = 0 := by
  filter_upwards [eventually_exists_auxiliaryPolynomial W V hW hV K ha hvol] with N hN
  obtain ⟨p, hp, hw, he⟩ := hN (literalJetEvaluation K (fun i => (V i : ℝ)) (a * N) r G)
  refine ⟨p, hp, hw, ?_⟩
  intro ρ
  have h := congrFun he ρ
  simpa -congrConsts only [literalJetEvaluation_apply, Pi.zero_apply] using h

end PiExponent

end OAI

end Source036_013

-- Source: OAI.NumberTheory.PiExponent.Polynomials.NestedPolynomialSwap
section Source036_014


namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

def nestedPolynomialSwap (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fin m) (Polynomial R) ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
  (MvPolynomial.mapAlgEquiv (Fin m) (MvPolynomial.uniqueAlgEquiv R Unit).symm).trans
    ((MvPolynomial.commAlgEquiv R (Fin m) Unit).trans
      ((MvPolynomial.uniqueAlgEquiv (MvPolynomial (Fin m) R) Unit).restrictScalars R))

theorem coeff_commAlgEquiv {R σ τ : Type*} [CommRing R]
    (p : MvPolynomial σ (MvPolynomial τ R)) (b : σ →₀ ℕ) (c : τ →₀ ℕ) :
    ((MvPolynomial.commAlgEquiv R σ τ p).coeff c).coeff b = (p.coeff b).coeff c := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp -congrConsts only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial d a =>
    induction a using MvPolynomial.induction_on' with
    | add a e ha he =>
      simpa -congrConsts only [map_add, MvPolynomial.coeff_add]
        using congrArg₂ (· + ·) ha he
    | monomial e r =>
      have hs : MvPolynomial.commAlgEquiv R σ τ
          (MvPolynomial.monomial d (MvPolynomial.monomial e r)) =
          MvPolynomial.monomial e (MvPolynomial.monomial d r) :=
        AddMonoidAlgebra.commAlgEquiv_single_single (R := R) d e r
      rw [hs]
      simp -congrConsts only [MvPolynomial.coeff_monomial]
      split_ifs <;> simp_all -congrConsts

theorem coeff_nestedPolynomialSwap {R : Type*} [CommRing R] {m : ℕ}
    (p : MvPolynomial (Fin m) (Polynomial R)) (s : ℕ) (b : Fin m →₀ ℕ) :
    ((nestedPolynomialSwap R m p).coeff s).coeff b = (p.coeff b).coeff s := by
  change ((MvPolynomial.uniqueAlgEquiv (MvPolynomial (Fin m) R) Unit
    (MvPolynomial.commAlgEquiv R (Fin m) Unit
      (MvPolynomial.mapAlgEquiv (Fin m) (MvPolynomial.uniqueAlgEquiv R Unit).symm p))).coeff s).coeff b = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, coeff_commAlgEquiv]
  rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.coeff_map]
  change (((MvPolynomial.uniqueAlgEquiv R Unit).symm (p.coeff b)).coeff
    (Finsupp.single () s)) = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  simp -congrConsts

end PiExponent.FormalMatrixBridge

end

end OAI

end Source036_014

-- Source: OAI.NumberTheory.PiExponent.Approximation.FormalMatrixBridge
section Source036_015


namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

open MvPowerSeries
open scoped BigOperators

def flatten (m : ℕ) :
    MvPolynomial (Fin m) (Polynomial ℂ) →ₐ[ℂ] MvPowerSeries (Fin (m+1)) ℂ :=
  (MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp
    ((MvPolynomial.finSuccEquiv ℂ m).symm.toAlgHom.comp
      (nestedPolynomialSwap ℂ m).toAlgHom)

@[simp] theorem coeff_flatten {m : ℕ}
    (p : MvPolynomial (Fin m) (Polynomial ℂ)) (d : Fin (m+1) →₀ ℕ) :
    coeff d (flatten m p) = (p.coeff d.tail).coeff (d 0) := by
  change ((MvPolynomial.finSuccEquiv ℂ m).symm (nestedPolynomialSwap ℂ m p)).coeff d = _
  rw [← Finsupp.cons_tail d, ← MvPolynomial.finSuccEquiv_coeff_coeff,
    AlgEquiv.apply_symm_apply]
  exact coeff_nestedPolynomialSwap p (d 0) d.tail

@[simp] theorem flatten_C {m : ℕ} (p : Polynomial ℂ) :
    flatten m (MvPolynomial.C p) = FormalLogJet.liftSeries m (p : PowerSeries ℂ) := by
  classical
  ext d
  rw [coeff_flatten, FormalLogJet.coeff_liftSeries]
  simp -congrConsts only [MvPolynomial.coeff_C, Polynomial.coeff_coe]
  split_ifs <;> simp_all -congrConsts

@[simp] theorem flatten_X {m : ℕ} (i : Fin m) :
    flatten m (MvPolynomial.X i) = X i.succ := by
  classical
  ext d
  rw [coeff_flatten, MvPolynomial.coeff_X, coeff_X]
  have hd : d = Finsupp.single i.succ 1 ↔
      d.tail = Finsupp.single i 1 ∧ d 0 = 0 := by
    conv_lhs => rw [← Finsupp.cons_tail d]
    exact Finsupp.cons_eq_single_succ_iff i
  simp -congrConsts only [hd]
  by_cases ht : Finsupp.single i 1 = d.tail
  · rw [if_pos ht]
    have ht' : d.tail = Finsupp.single i 1 := ht.symm
    simp -congrConsts only [ht', true_and, Polynomial.coeff_one]
  · rw [if_neg ht, Polynomial.coeff_zero]
    have ht' : ¬ d.tail = Finsupp.single i 1 := Ne.symm ht
    simp -congrConsts only [ht', false_and, ite_false]

theorem flatten_literalJetSubstitution {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (p : PiExponentApprox.FramePolynomial m) :
    flatten m (literalJetSubstitution r
      (fun i => InterpolationMatrix.truncatedLog (T i)) j p) =
      FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T p := by
  have hh : (flatten m).comp
      (literalJetSubstitution r (fun i => InterpolationMatrix.truncatedLog (T i)) j) =
        FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp -congrConsts [literalJetSubstitution, FormalLogTruncation.truncatedFormalJet]
    | succ i =>
      simp -congrConsts [literalJetSubstitution, FormalLogTruncation.truncatedFormalJet,
        InterpolationMatrix.truncatedLog, add_assoc, add_left_comm, add_comm]
  exact DFunLike.congr_fun hh p

theorem coeff_truncatedFormalJet {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (p : PiExponentApprox.FramePolynomial m) (d : Fin (m+1) →₀ ℕ) :
    coeff d (FormalLogTruncation.truncatedFormalJet
      (fun i => (j : ℂ) * r i) T p) =
      ((literalJetSubstitution r (fun i => InterpolationMatrix.truncatedLog (T i)) j p).coeff
        d.tail).coeff (d 0) := by
  rw [← flatten_literalJetSubstitution, coeff_flatten]

@[simp] theorem exponentVector_tail {m : ℕ} (a : Fin (m+1) → ℕ) :
    (InterpolationMatrix.exponentVector a).tail =
      InterpolationMatrix.exponentVector (fun i => a i.succ) := by
  ext i
  simp -congrConsts [Finsupp.tail_apply]

theorem entry_eq_coeff_truncatedFormalJet {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (b e : Fin (m+1) → ℕ) :
    InterpolationMatrix.entry r (fun i => InterpolationMatrix.truncatedLog (T i))
      j (b 0) (fun i => b i.succ) (e 0) (fun i => e i.succ) =
      coeff (InterpolationMatrix.exponentVector b)
        (FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T
          (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) 1)) := by
  rw [coeff_truncatedFormalJet, literalJetSubstitution_monomial]
  simp -congrConsts [InterpolationMatrix.entry]

theorem truncatedLogMatrix_mulVec_eq_coeff {m : ℕ}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℝ)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (x : InterpolationMatrix.Column w0 w H → ℂ)
    (ρ : InterpolationMatrix.Row K v0 θ w H) :
    (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w H r T).mulVecLin x ρ =
      coeff (InterpolationMatrix.exponentVector ρ.2.val)
        (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T
          (polynomialOfCoefficients
            (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) H) x)) := by
  rw [coeff_truncatedFormalJet, literalJetSubstitution_polynomialOfCoefficients]
  simpa -congrConsts only [exponentVector_tail, InterpolationMatrix.exponentVector_apply,
    InterpolationMatrix.linearEvaluation, InterpolationMatrix.truncatedLogMatrix] using
    InterpolationMatrix.linearEvaluation_eq_coeff K w0 v0 θ w H r
      (fun i => InterpolationMatrix.truncatedLog (T i)) x ρ

end PiExponent.FormalMatrixBridge

end

end OAI

end Source036_015

-- Source: OAI.NumberTheory.PiExponent.Approximation.FormalMatrixSurjectivity
section Source036_016


namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

open MvPowerSeries

theorem truncatedLogMatrix_surjective_of_rational_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (P : α → PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin K =>
      JetGeometry.rationalCoefficientPacket V H
        (FormalLogTruncation.truncatedFormalJet (fun i => (j.val : ℂ) * r i) T (P a)))) :
    Function.Surjective
      (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w (H : ℝ) r T).mulVecLin := by
  classical
  have hrow' : (fun i => (V i : ℝ)) = InterpolationMatrix.rowWeights v0 θ w := funext hrow
  have hW : ∀ i, 0 < InterpolationMatrix.columnWeights w0 w i := by
    intro i
    exact Fin.cases hw0 hw i
  intro y
  let e := rationalJetIndexEquiv V hV H
  let z : Fin K → JetGeometry.RationalCoefficientPacket (R := ℂ) V H :=
    fun j d => y (j, ⟨(e d).val, by
      simpa -congrConsts only [← hrow'] using (e d).property⟩)
  obtain ⟨a, ha⟩ := hpacket z
  let x : InterpolationMatrix.Column w0 w (H : ℝ) → ℂ :=
    fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)
  refine ⟨x, ?_⟩
  funext ρ
  rw [truncatedLogMatrix_mulVec_eq_coeff]
  change coeff (InterpolationMatrix.exponentVector ρ.2.val)
    (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T
      (polynomialOfCoefficients
        (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) (H : ℝ))
        (fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)))) = y ρ
  rw [polynomialOfCoefficients_of_weighted _ hW _ (P a) (hdegree a)]
  let b : ↥(strictWeightedSimplex (fun i => (V i : ℝ)) (H : ℝ)) :=
    ⟨ρ.2.val, by simpa -congrConsts only [hrow'] using ρ.2.property⟩
  have hh := congrFun (congrFun ha ρ.1) (e.symm b)
  change coeff (e.symm b).val
    (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T (P a)) =
      z ρ.1 (e.symm b) at hh
  simpa -congrConsts only [e, rationalJetIndexEquiv_symm_val, b, z, Equiv.apply_symm_apply] using hh

theorem truncatedLogMatrix_surjective_of_formalLog_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (hT : ∀ i, V i.succ ≤ (T i : ℚ) * V 0)
    (P : α → PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin K =>
      JetGeometry.rationalCoefficientPacket V H
        (FormalLogJet.formalJet (fun i => (j.val : ℂ) * r i) (P a)))) :
    Function.Surjective
      (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w (H : ℝ) r T).mulVecLin := by
  apply truncatedLogMatrix_surjective_of_rational_packets
    K w0 v0 θ w H hw0 hw V hV hrow r T P hdegree
  exact (FormalLogTruncation.formalLog_packets_surjective_iff_truncated
    V (fun i => (hV i).le) H T hT (fun j : Fin K => fun i => (j.val : ℂ) * r i) P).mp hpacket

end PiExponent.FormalMatrixBridge

end

end OAI

end Source036_016

-- Source: OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixInterpolation
section Source037_000


namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open Filter
open DeterminantContradiction AdmissibleBlowupGeometry
variable {ν : ℝ} (d : FixedData ν)

theorem degreeWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.curveDegreeWeights i : ℝ) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp -congrConsts only [AdmissibleParameters.curveDegreeWeights_succ,
      d.cast_rationalWeight, InterpolationMatrix.columnWeights, Fin.cases_succ,
      logWeights_eq]

theorem jetWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.curveJetWeights i : ℝ) =
      InterpolationMatrix.rowWeights d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp -congrConsts only [AdmissibleParameters.curveJetWeights_succ, Rat.cast_div,
      d.cast_rationalWeight, InterpolationMatrix.rowWeights, Fin.cases_succ,
      logWeights_eq]

theorem actual_truncation_weight_bound (i : Fin d.m) :
    d.curveJetWeights i.succ ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℚ) *
        d.curveJetWeights 0 := by
  have hw : 0 < MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact zero_lt_one.trans_le (d.x_one_le _)
  have hF : 1 / (d.base.theta : ℝ) < d.F0 :=
    (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) d.base.theta_pos).trans d.F0_large
  have hceil := Nat.le_ceil
    (d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i / (d.v0 : ℝ))
  have hbound : MatrixArithmetic.logWeights (finiteDenominators d) i / (d.base.theta : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.v0 : ℝ) := by
    calc
      _ = (1 / (d.base.theta : ℝ)) *
          MatrixArithmetic.logWeights (finiteDenominators d) i := by ring
      _ ≤ d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i :=
        mul_le_mul_of_nonneg_right hF.le hw.le
      _ ≤ _ := (div_le_iff₀ d.v0_pos).mp hceil
  have hcast : (d.curveJetWeights i.succ : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.curveJetWeights 0 : ℝ) := by
    simpa -congrConsts only [AdmissibleParameters.curveJetWeights_zero,
      AdmissibleParameters.curveJetWeights_succ, Rat.cast_div,
      d.cast_rationalWeight, logWeights_eq] using hbound
  exact_mod_cast hcast

theorem matrix_degree_of_supportBound (H : ℝ) (P : PiExponentApprox.FramePolynomial d.m)
    (hP : WeightedSliceDegree.SupportBound (fun i => (d.curveDegreeWeights i : ℝ)) H P) :
    PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d))) H P := by
  intro a ha
  have h := hP a ha
  have hw : (fun i => (d.curveDegreeWeights i : ℝ)) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) :=
    funext (degreeWeights_eq_matrix d)
  rw [hw] at h
  simpa -congrConsts only [PiExponentApprox.monomialWeight, Finsupp.weight_eq_sum, nsmul_eq_mul] using h

theorem actualMatrix_surjective_of_formalPackets {α : Type*} (H : ℚ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.curveDegreeWeights i : ℝ)) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights H
        (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (actualMatrix d (H : ℝ)).mulVecLin := by
  apply FormalMatrixBridge.truncatedLogMatrix_surjective_of_formalLog_packets
    d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    d.w0_pos (fun i => ?_) d.curveJetWeights d.curveJetWeights_pos
    (jetWeights_eq_matrix d)
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)
    (actual_truncation_weight_bound d) P
    (fun a => matrix_degree_of_supportBound d _ _ (hdegree a)) hpacket
  rw [logWeights_eq]
  exact zero_lt_one.trans_le (d.x_one_le _)

def WeightedPolynomials (n : ℕ) :=
  {P : PiExponentApprox.FramePolynomial d.m //
    WeightedSliceDegree.SupportBound (fun i => (d.curveDegreeWeights i : ℝ))
      ((n : ℝ) * (scale d).radius) P}

def packetMap (n : ℕ) (P : WeightedPolynomials d n) :=
  fun j : Fin d.K => JetGeometry.rationalCoefficientPacket d.curveJetWeights
    ((n : ℚ) * (scale d).radius) (FormalLogJet.formalJet (d.curveCenters j) P.val)

theorem packetMap_surjective_of_family {α : Type*} (n : ℕ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.curveDegreeWeights i : ℝ)) ((n : ℝ) * (scale d).radius) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights
        ((n : ℚ) * (scale d).radius) (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (packetMap d n) := by
  intro y
  obtain ⟨a,ha⟩ := hpacket y
  exact ⟨⟨P a,hdegree a⟩,ha⟩

theorem actualMatrix_surjective_of_packetMap (n : ℕ)
    (hpacket : Function.Surjective (packetMap d n)) :
    Function.Surjective (actualMatrix d ((n : ℝ) * (scale d).radius)).mulVecLin := by
  have h := actualMatrix_surjective_of_formalPackets d
    ((n : ℚ) * (scale d).radius) (fun P : WeightedPolynomials d n => P.val)
    (fun P => by simpa -congrConsts only [Rat.cast_mul, Rat.cast_natCast] using P.property) hpacket
  have hc : (((n : ℚ) * (scale d).radius : ℚ) : ℝ) =
      (n : ℝ) * (scale d).radius := by push_cast; rfl
  exact hc ▸ h

theorem cofinal_actualMatrix_of_eventual_packets
    (hpacket : ∀ᶠ n : ℕ in atTop, Function.Surjective (packetMap d n))
    (L : ℝ) : ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hpacket
  let n := max N (Nat.ceil (L / ((scale d).radius : ℝ)))
  have hR : (0 : ℝ) < (scale d).radius := by exact_mod_cast (scale d).radius_pos
  have hL : L ≤ (n : ℝ) * (scale d).radius := by
    apply (div_le_iff₀ hR).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N
      (Nat.ceil (L / ((scale d).radius : ℝ)))))
  exact ⟨(n : ℝ) * (scale d).radius, hL,
    actualMatrix_surjective_of_packetMap d n (hN n (le_max_left _ _))⟩

theorem globalInterpolation_of_eventual_packets
    (hpacket : ∀ ν : ℝ, 2 < ν → ∀ d : FixedData ν,
      ∀ᶠ n : ℕ in atTop, Function.Surjective (packetMap d n)) :
    GlobalInterpolationStatement := by
  intro ν hν d L
  exact cofinal_actualMatrix_of_eventual_packets d (hpacket ν hν d) L

end PiExponent.AdmissibleMatrixInterpolation

end

end OAI

end Source037_000

-- Source: OAI.NumberTheory.PiExponent.Approximation.WeightedFrameDegree
section Source037_001


namespace OAI

noncomputable section
namespace PiExponent.WeightedFrameDegree
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Frames
open PiExponent.WeightedSliceDegree
variable {K ι : Type} [Field K]

theorem supportBound_unit_mul (ρ : ι → ℝ) (B : ℝ)
    (u p : MvPolynomial ι K) (hu : IsUnit u) (hp : SupportBound ρ B p) :
    SupportBound ρ B (u * p) := by
  obtain ⟨c, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  simpa -congrConsts only [zero_add] using (supportBound_C ρ c).mul hp

theorem coefficient_supportBound (ρ : ι → ℝ) (B : ℝ)
    {M : (Spec (CommRingCat.of (MvPolynomial ι K))).Modules}
    (E F : M ≅ O (Spec (CommRingCat.of (MvPolynomial ι K))))
    (s : O (Spec (CommRingCat.of (MvPolynomial ι K))) ⟶ M)
    (h : SupportBound ρ B
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom (coefficient E s))) :
    SupportBound ρ B
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom (coefficient F s)) := by
  rw [coefficient_change E F, map_mul]
  apply supportBound_unit_mul ρ B _ _ ?_ h
  exact (frameChange E F).isUnit.map
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom.hom

end PiExponent.WeightedFrameDegree
end

end OAI

end Source037_001

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.WeightedChartRingEvaluation
section Source037_002


namespace OAI

namespace PiExponent.WeightedChartRingEvaluation
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponentSeshadri.Frames PiExponentSeshadri
open PiExponent.WeightedCompactification
attribute [local instance] MvPolynomial.gradedAlgebra

section Generic
variable {X : Scheme} {K σ A : Type} [CommRing K] [CommRing A]
variable (M : X.Modules) (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ M))
  (hc : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
  (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)
  (i : σ) (v : PolyChart (R := K) i →+* A)
  (g : Spec (CommRingCat.of A) ⟶ (SectionOpens.isoOpen (s i)).toScheme)
  (hg : g ≫ (coordinateSectionChartIso M k s hc f hf i).hom =
    Spec.map (CommRingCat.ofHom v))

include hg

theorem chart_pullback (q : MvPolynomial (ChartVariables i) K) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (g.appTop ((SectionOpens.isoOpen (s i)).topIso.inv
        ((coordinateSectionRingEquiv M k s hc f hf i).symm q))) = v (polyToChart i q) := by
  let U := SectionOpens.isoOpen (s i)
  let e := coordinateSectionChartIso M k s hc f hf i
  have hcancel (x : Γ(U.toScheme, ⊤)) : U.topIso.inv (U.topIso.hom x) = x :=
    CategoryTheory.congr_fun U.topIso.hom_inv_id x
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    (g.appTop (U.topIso.inv (U.topIso.hom
      (e.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv
        (polyToChart i q)))))) = _
  rw [hcancel]
  change (e.hom.appTop ≫ g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv (polyToChart i q)) = _
  rw [← Scheme.Hom.comp_appTop_assoc, hg, Scheme.ΓSpecIso_naturality]
  change v ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv (polyToChart i q))) = _
  exact congrArg v (CategoryTheory.congr_fun
    (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv_hom_id _)
end Generic

variable {R ι σ : Type} [CommRing R]

theorem evalAway_polyToChart (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (q : MvPolynomial (ChartVariables z) R) :
    evalAway (affineMonomialMap (R := R) a) (X z)
      (by simp -congrConsts [affineMonomialMap, hz])
      (polyToChart z q) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) q := by
  have ha : monomial (a z) (1 : R) = (1 : MvPolynomial ι R) := by simp -congrConsts [hz]
  have he :
      (evalAway (affineMonomialMap (R := R) a) (X z)
        (by simp -congrConsts [affineMonomialMap, hz])).comp (polyToChart z) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp -congrConsts only [RingHom.comp_apply, polyToChart, eval₂Hom_C]
      exact evalAway_constants z C (fun j => monomial (a j) (1 : R)) ha r
    · intro j
      simp -congrConsts only [RingHom.comp_apply, polyToChart, eval₂Hom_X']
      exact evalAway_coordinate z C (fun j => monomial (a j) (1 : R)) ha j.val
  exact RingHom.congr_fun he q

abbrev ambientOpen (z : σ) : (ProjectiveO1.projectiveSpace R σ).Opens :=
  SectionOpens.isoOpen (ProjectiveO1.coordinateSection (R := R) z)

def ambientRingEquiv (z : σ) :
    Γ(ProjectiveO1.projectiveSpace R σ, ambientOpen (R := R) z) ≃+*
      MvPolynomial (ChartVariables z) R :=
  coordinateSectionRingEquiv (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
    ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
    (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z

def chartFactor (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (_coordinate : ι → σ) (_hcoordinate : ∀ i, a (_coordinate i) = Finsupp.single i 1) :
    Spec (CommRingCat.of (MvPolynomial ι R)) ⟶ (ambientOpen (R := R) z).toScheme :=
  Spec.map (CommRingCat.ofHom
    (evalAway (𝒜 := PolyGrade R σ) (affineMonomialMap (R := R) a) (X z)
      (by simp -congrConsts [affineMonomialMap, hz]))) ≫
    (coordinateSectionChartIso (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
      ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
      (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z).inv

theorem chartFactor_comp (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    affineChartMap (R := R) a z hz coordinate hcoordinate ≫ projectiveMonomialMap a =
      chartFactor a z hz coordinate hcoordinate ≫ (ambientOpen (R := R) z).ι := by
  have he := coordinateSectionChartIso_hom_away
    (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
    ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
    (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z
  rw [ProjectiveO1.coordinate_sectionsMorphism_identity, Category.comp_id] at he
  rw [affineChartMap_comp_projectiveMonomialMap]
  unfold chartFactor fromUnitCoordinate
  rw [← he]
  simp -congrConsts only [Category.assoc, Iso.inv_hom_id_assoc]

theorem ambient_chart_pullback (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (g : Spec (CommRingCat.of (MvPolynomial ι R)) ⟶ (ambientOpen (R := R) z).toScheme)
    (hg : g ≫ (ambientOpen (R := R) z).ι =
      affineChartMap a z hz coordinate hcoordinate ≫ projectiveMonomialMap a)
    (q : MvPolynomial (ChartVariables z) R) :
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι R))).hom
      (g.appTop ((ambientOpen (R := R) z).topIso.inv ((ambientRingEquiv z).symm q))) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) q := by
  let v : PolyChart (R := R) z →+* MvPolynomial ι R := evalAway (affineMonomialMap (R := R) a) (X z)
    (show IsUnit (affineMonomialMap (R := R) a (X z)) from by
      simp -congrConsts [affineMonomialMap, hz])
  have hfactor : g ≫
      (coordinateSectionChartIso (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
        ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
        (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z).hom =
      Spec.map (CommRingCat.ofHom v) := by
    apply (cancel_mono (Proj.awayι (PolyGrade R σ) (X z) (poly_X_mem z) (by decide))).mp
    rw [Category.assoc, coordinateSectionChartIso_hom_away,
      ProjectiveO1.coordinate_sectionsMorphism_identity, Category.comp_id, hg,
      affineChartMap_comp_projectiveMonomialMap]
    rfl
  exact (chart_pullback (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
    ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
    (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z v g hfactor q).trans
      (evalAway_polyToChart a z hz q)

theorem chartFactor_pullback (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (q : MvPolynomial (ChartVariables z) R) :
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι R))).hom
      ((chartFactor a z hz coordinate hcoordinate).appTop
        ((ambientOpen (R := R) z).topIso.inv ((ambientRingEquiv z).symm q))) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) q :=
  ambient_chart_pullback a z hz coordinate hcoordinate
    (chartFactor a z hz coordinate hcoordinate) (chartFactor_comp a z hz coordinate hcoordinate).symm q

end
end PiExponent.WeightedChartRingEvaluation

end OAI

end Source037_002

-- Source: OAI.NumberTheory.PiExponent.Approximation.CompositePullbackFrame
section Source037_003


namespace OAI

noncomputable section
namespace PiExponent.CompositePullbackFrame
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y Z : Scheme.{0}}

private theorem opPacked_Source037_003_mapIso_trans_inv_comp {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {U : D} (e : A ≅ B) (u : F.obj B ≅ U)
    (s : A ⟶ T) :
    (F.mapIso e ≪≫ u).inv ≫ F.map s = u.inv ≫ F.map (e.inv ≫ s) := by
  simp -congrConsts only [Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]

private theorem opPacked_Source037_003_map_comp_iso_inv {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B T : C} {U : D} (u : U ⟶ F.obj A)
    (s : A ⟶ B) (e : B ≅ T) :
    (u ≫ F.map (s ≫ e.hom)) ≫ (F.mapIso e).inv = u ≫ F.map s := by
  simp -congrConsts only [Functor.mapIso_inv, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, Category.comp_id]

theorem exists_frame (f : X ⟶ Y) (φ : Z ⟶ X) [IsOpenImmersion φ]
    (V : Y.Opens) (g : Z ⟶ V.toScheme) (h : φ ≫ f = g ≫ V.ι)
    {M : Y.Modules} (e : M.restrict V.ι ≅ O V.toScheme) :
    ∃ E : ((Scheme.Modules.pullback f).obj M).restrict φ ≅ O Z,
      ∀ s : O Y ⟶ M,
        coefficient E (restrictSection φ (pullbackSection f s)) =
          g.appTop (coefficient e (restrictSection V.ι s)) := by
  let F := Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor φ
  let G := Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.pullback g
  let v : F ≅ G :=
    Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
      (Scheme.Modules.restrictFunctorIsoPullback φ) ≪≫
    Scheme.Modules.pullbackComp φ f ≪≫
    Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp g V.ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm
      (Scheme.Modules.pullback g)
  let uF : F.obj (O Y) ≅ O Z :=
    (Scheme.Modules.restrictFunctor φ).mapIso (pullbackUnitIso f) ≪≫
      Scheme.Modules.restrictUnitIso φ
  let uG : G.obj (O Y) ≅ O Z :=
    (Scheme.Modules.pullback g).mapIso (Scheme.Modules.restrictUnitIso V.ι) ≪≫
      pullbackUnitIso g
  obtain ⟨E, hE⟩ := PullbackFrameCoefficient.exists_frame_natIso_all F G v uF uG
    (pullbackFrame g e)
  refine ⟨E, fun s => ?_⟩
  have hs : coefficient E (restrictSection φ (pullbackSection f s)) =
      coefficient (pullbackFrame g e) (pullbackSection g (restrictSection V.ι s)) := by
    simp -congrConsts only [restrictSection, pullbackSection]
    exact (congrArg (coefficient E)
      (opPacked_Source037_003_mapIso_trans_inv_comp (Scheme.Modules.restrictFunctor φ)
        (pullbackUnitIso f) (Scheme.Modules.restrictUnitIso φ)
        ((Scheme.Modules.pullback f).map s)).symm).trans
      ((hE s).trans (congrArg (coefficient (pullbackFrame g e))
        (opPacked_Source037_003_mapIso_trans_inv_comp (Scheme.Modules.pullback g)
          (Scheme.Modules.restrictUnitIso V.ι) (pullbackUnitIso g)
          ((Scheme.Modules.restrictFunctor V.ι).map s))))
  rw [hs, coefficient_pullback]

theorem exists_power_frame (L : LineBundle Y) (f : X ⟶ Y)
    (φ : Z ⟶ X) [IsOpenImmersion φ] (V : Y.Opens)
    (g : Z ⟶ V.toScheme) (h : φ ≫ f = g ≫ V.ι) (n : ℕ)
    (e : (modulePow Y L.sheaf n).restrict V.ι ≅ O V.toScheme) :
    ∃ E : (modulePow X (L.pullback f).sheaf n).restrict φ ≅ O Z,
      ∀ s : O Y ⟶ modulePow Y L.sheaf n,
        coefficient E (restrictSection φ (pullbackPowerSection L f n s)) =
          g.appTop (coefficient e (restrictSection V.ι s)) := by
  obtain ⟨E, hE⟩ := exists_frame f φ V g h e
  refine ⟨(Scheme.Modules.restrictFunctor φ).mapIso
    (PiExponentSeshadri.PullbackTensor.powIso f L n).symm ≪≫ E, fun s => ?_⟩
  erw [coefficient_transport]
  have hs : restrictSection φ (pullbackPowerSection L f n s) ≫
      ((Scheme.Modules.restrictFunctor φ).mapIso (PiExponentSeshadri.PullbackTensor.powIso f L n).symm).hom =
      restrictSection φ (pullbackSection f s) := by
    simp -congrConsts only [restrictSection, pullbackPowerSection, Functor.mapIso_hom, Iso.symm_hom]
    exact opPacked_Source037_003_map_comp_iso_inv (Scheme.Modules.restrictFunctor φ)
      (Scheme.Modules.restrictUnitIso φ).inv (pullbackSection f s)
      (PiExponentSeshadri.PullbackTensor.powIso f L n)
  exact (congrArg (coefficient E) hs).trans (hE s)

end PiExponent.CompositePullbackFrame
end

end OAI

end Source037_003

-- Source: OAI.NumberTheory.PiExponent.Polynomials.ShiftedFreeGrading
section Source037_004


namespace OAI

namespace PiExponent.ShiftedFreeGrading
noncomputable section
open scoped BigOperators
open DirectSum
variable {A J σA : Type*} [AddCommGroup A] [Fintype J]
  [SetLike σA A] [AddSubgroupClass σA A]
  (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜] (w : J → ℤ)

def piece (d : ℤ) : AddSubgroup (J → A) where
  carrier := {f | ∀ j, f j ∈ 𝒜 (d - w j)}
  zero_mem' := fun _j => zero_mem _
  add_mem' := fun hf hg j => add_mem (hf j) (hg j)
  neg_mem' := fun hf j => neg_mem (hf j)

def component (f : J → A) (d : ℤ) : piece 𝒜 w d :=
  ⟨fun j => (DirectSum.decompose 𝒜 (f j) (d - w j) : A),
    fun j => (DirectSum.decompose 𝒜 (f j) (d - w j)).property⟩

def support (f : J → A) : Finset ℤ := by
  classical
  exact Finset.univ.biUnion fun j =>
    (DirectSum.decompose 𝒜 (f j)).support.image (fun d => d + w j)

theorem component_eq_zero_of_not_mem (f : J → A) (d : ℤ)
    (hd : d ∉ support 𝒜 w f) : component 𝒜 w f d = 0 := by
  classical
  apply Subtype.ext
  funext j
  change (DirectSum.decompose 𝒜 (f j) (d - w j) : A) = 0
  have hh : d - w j ∉ (DirectSum.decompose 𝒜 (f j)).support := by
    intro h
    apply hd
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨d - w j, h, sub_add_cancel _ _⟩⟩
  rw [DFinsupp.notMem_support_iff.mp hh]
  rfl

def decompositionMap : (J → A) →+ ⨁ d, piece 𝒜 w d where
  toFun f := DFinsupp.mk' (component 𝒜 w f)
    (Trunc.mk ⟨(support 𝒜 w f).val, fun d => by
      classical
      by_cases hd : d ∈ support 𝒜 w f
      · exact Or.inl hd
      · exact Or.inr (component_eq_zero_of_not_mem 𝒜 w f d hd)⟩)
  map_zero' := by
    ext d j
    change (DirectSum.decompose 𝒜 (0 : A) (d - w j) : A) = 0
    rw [DirectSum.decompose_zero]
    rfl
  map_add' f g := by
    ext d j
    change (DirectSum.decompose 𝒜 (f j + g j) (d - w j) : A) =
      (DirectSum.decompose 𝒜 (f j) (d - w j) : A) +
      (DirectSum.decompose 𝒜 (g j) (d - w j) : A)
    rw [DirectSum.decompose_add]
    rfl

@[simp] theorem decompositionMap_apply (f : J → A) (d : ℤ) (j : J) :
    (decompositionMap 𝒜 w f d : J → A) j =
      (DirectSum.decompose 𝒜 (f j) (d - w j) : A) := rfl

theorem decompositionMap_injective : Function.Injective (decompositionMap 𝒜 w) := by
  intro f g h
  funext j
  apply (DirectSum.decompose 𝒜).injective
  ext d
  have hh := congrArg (fun z : ⨁ d, piece 𝒜 w d => (z (d + w j) : J → A) j) h
  change (DirectSum.decompose 𝒜 (f j) (d + w j - w j) : A) =
    (DirectSum.decompose 𝒜 (g j) (d + w j - w j) : A) at hh
  rw [show d + w j - w j = d by omega] at hh
  exact hh

theorem decompositionMap_homogeneous (d : ℤ) (f : piece 𝒜 w d) :
    decompositionMap 𝒜 w f.val = DirectSum.of (fun d => piece 𝒜 w d) d f := by
  classical
  ext e j
  by_cases he : d = e
  · subst e
    rw [DirectSum.of_eq_same]
    exact DirectSum.decompose_of_mem_same 𝒜 (f.property j)
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)]
    change (DirectSum.decompose 𝒜 (f.val j) (e - w j) : A) = 0
    exact DirectSum.decompose_of_mem_ne 𝒜 (f.property j) (by omega)

instance decomposition : DirectSum.Decomposition (piece 𝒜 w) := by
  classical
  have hr : (decompositionMap 𝒜 w).comp (DirectSum.coeAddMonoidHom (piece 𝒜 w)) =
      AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro d f
    simp -congrConsts only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.id_apply, decompositionMap_homogeneous]
  apply DirectSum.Decomposition.ofAddHom (piece 𝒜 w) (decompositionMap 𝒜 w) ?_ hr
  apply AddMonoidHom.ext
  intro f
  apply decompositionMap_injective 𝒜 w
  exact DFunLike.congr_fun hr (decompositionMap 𝒜 w f)

@[simp] theorem decompose_apply (f : J → A) (d : ℤ) (j : J) :
    (DirectSum.decompose (piece 𝒜 w) f d : J → A) j =
      (DirectSum.decompose 𝒜 (f j) (d - w j) : A) := rfl

end
end PiExponent.ShiftedFreeGrading

end OAI

end Source037_004

-- Source: OAI.NumberTheory.PiExponent.Polynomials.GradedSerre
section Source037_005


namespace OAI

namespace PiExponent.GradedSerre

noncomputable section
open scoped BigOperators

variable {R M ι σ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [DecidableEq ι] [SetLike σ M] [AddSubmonoidClass σ M]
  (𝓜 : ι → σ) [DirectSum.Decomposition 𝓜]

theorem span_homogeneous_eq (K : Submodule R M) (hK : K.IsHomogeneous 𝓜) :
    Submodule.span R {x : M | x ∈ K ∧ ∃ d, x ∈ 𝓜 d} = K := by
  classical
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x hx => hx.1)
  · intro x hx
    rw [← DirectSum.sum_support_decompose 𝓜 x]
    apply Submodule.sum_mem
    intro d hd
    exact Submodule.subset_span ⟨hK d hx, d, (DirectSum.decompose 𝓜 x d).property⟩

theorem exists_finite_homogeneous_generators (K : Submodule R M)
    (hK : K.IsHomogeneous 𝓜) (hfg : K.FG) :
    ∃ (s : Finset M) (degree : s → ι),
      (∀ j : s, j.val ∈ K ∧ j.val ∈ 𝓜 (degree j)) ∧
      Submodule.span R (s : Set M) = K := by
  classical
  have hspan := span_homogeneous_eq 𝓜 K hK
  have hfg' : (Submodule.span R {x : M | x ∈ K ∧ ∃ d, x ∈ 𝓜 d}).FG := by
    rwa [hspan]
  obtain ⟨s, hs, hspan'⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg'
  have hdegree : ∀ j : s, ∃ d, j.val ∈ K ∧ j.val ∈ 𝓜 d := by
    intro j
    obtain ⟨hj, d, hd⟩ := hs j.property
    exact ⟨d, hj, hd⟩
  choose degree hdegree using hdegree
  exact ⟨s, degree, hdegree, hspan'.symm.trans hspan⟩

theorem exists_homogeneous_free_cover [Module.Finite R M] :
    ∃ (s : Finset M) (degree : s → ι),
      (∀ j : s, j.val ∈ 𝓜 (degree j)) ∧
      Function.Surjective (Fintype.linearCombination R (fun j : s => j.val)) := by
  classical
  have htop : (⊤ : Submodule R M).IsHomogeneous 𝓜 := fun _ _ _ => trivial
  obtain ⟨s, d, hs, hspan⟩ := exists_finite_homogeneous_generators 𝓜 ⊤ htop
    Module.Finite.fg_top
  refine ⟨s, d, fun j => (hs j).2, ?_⟩
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  have hr : Set.range (fun j : s => j.val) = (s : Set M) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact j.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hr]
  exact hspan

theorem kernel_homogeneous
    {N τ : Type*} [AddCommMonoid N] [Module R N]
    [SetLike τ N] [AddSubmonoidClass τ N]
    (𝓝 : ι → τ) [DirectSum.Decomposition 𝓝]
    (f : M →ₗ[R] N)
    (hf : ∀ d x, f (DirectSum.decompose 𝓜 x d : M) =
      (DirectSum.decompose 𝓝 (f x) d : N)) :
    f.ker.IsHomogeneous 𝓜 := by
  intro d x hx
  change f (DirectSum.decompose 𝓜 x d : M) = 0
  rw [hf, LinearMap.mem_ker.mp hx, DirectSum.decompose_zero]
  rfl

theorem exists_finite_homogeneous_relations [IsNoetherianRing R] [Module.Finite R M]
    {N τ : Type*} [AddCommMonoid N] [Module R N]
    [SetLike τ N] [AddSubmonoidClass τ N]
    (𝓝 : ι → τ) [DirectSum.Decomposition 𝓝]
    (f : M →ₗ[R] N)
    (hf : ∀ d x, f (DirectSum.decompose 𝓜 x d : M) =
      (DirectSum.decompose 𝓝 (f x) d : N)) :
    ∃ (s : Finset M) (degree : s → ι),
      (∀ j : s, f j.val = 0 ∧ j.val ∈ 𝓜 (degree j)) ∧
      Submodule.span R (s : Set M) = f.ker := by
  obtain ⟨s, d, hs, hspan⟩ := exists_finite_homogeneous_generators 𝓜 f.ker
    (kernel_homogeneous 𝓜 𝓝 f hf) (IsNoetherian.noetherian f.ker)
  exact ⟨s, d, fun j => ⟨LinearMap.mem_ker.mp (hs j).1, (hs j).2⟩, hspan⟩

section IntegerGrading
variable {A P σA σP : Type*} [Ring A] [AddCommGroup P] [Module A P]
  [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σP P] [AddSubgroupClass σP P]
  (𝒜 : ℤ → σA) (𝓟 : ℤ → σP)
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition 𝓟]
  [SetLike.GradedSMul 𝒜 𝓟]

theorem decompose_smul_homogeneous {m : P} {w : ℤ} (hm : m ∈ 𝓟 w)
    (a : A) (d : ℤ) :
    (DirectSum.decompose 𝓟 (a • m) d : P) =
      (DirectSum.decompose 𝒜 a (d - w) : A) • m := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp -congrConsts
  | homogeneous a =>
      rename_i k
      have ham : (a : A) • m ∈ 𝓟 (k + w) :=
        SetLike.GradedSMul.smul_mem a.property hm
      by_cases h : k + w = d
      · have hk : k = d - w := by omega
        rw [← h, DirectSum.decompose_of_mem_same 𝓟 ham]
        rw [show k + w - w = k by omega, DirectSum.decompose_of_mem_same 𝒜 a.property]
      · rw [DirectSum.decompose_of_mem_ne 𝓟 ham h,
          DirectSum.decompose_of_mem_ne 𝒜 a.property (by omega), zero_smul]
  | add a b ha hb =>
      simp -congrConsts only [add_smul, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
      rw [ha, hb]

theorem free_cover_degree_compatible {J : Type*} [Fintype J]
    (w : J → ℤ) (v : J → P) (hv : ∀ j, v j ∈ 𝓟 (w j))
    (d : ℤ) (a : J → A) :
    Fintype.linearCombination A v
        (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w) a d : J → A) =
      (DirectSum.decompose 𝓟 (Fintype.linearCombination A v a) d : P) := by
  classical
  simp -congrConsts only [Fintype.linearCombination_apply, DirectSum.decompose_sum,
    DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ShiftedFreeGrading.decompose_apply]
  exact (decompose_smul_homogeneous 𝒜 𝓟 (hv j) (a j) d).symm

theorem exists_graded_free_map (K : Submodule A P) (hK : K.IsHomogeneous 𝓟)
    (hfg : K.FG) :
    ∃ (n : ℕ) (w : Fin n → ℤ) (f : (Fin n → A) →ₗ[A] P),
      LinearMap.range f = K ∧
      ∀ d x, f (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w) x d : Fin n → A) =
        (DirectSum.decompose 𝓟 (f x) d : P) := by
  classical
  obtain ⟨s, degree, hs, hspan⟩ := exists_finite_homogeneous_generators 𝓟 K hK hfg
  let e : s ≃ Fin s.card := s.equivFin
  let v : Fin s.card → P := fun j => (e.symm j).val
  let w : Fin s.card → ℤ := fun j => degree (e.symm j)
  refine ⟨s.card, w, Fintype.linearCombination A v, ?_, ?_⟩
  · rw [Fintype.range_linearCombination]
    have hv : Set.range v = (s : Set P) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact (e.symm j).property
      · intro hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        simp -congrConsts only [v, Equiv.symm_apply_apply]
    rw [hv]
    exact hspan
  · exact free_cover_degree_compatible 𝒜 𝓟 w v (fun j => (hs (e.symm j)).2)

instance shiftedFreeGradedSMul [SetLike.GradedMonoid 𝒜] {J : Type*} [Fintype J]
    (w : J → ℤ) : SetLike.GradedSMul 𝒜 (ShiftedFreeGrading.piece 𝒜 w) where
  smul_mem := by
    intro i d a f ha hf j
    change a * f j ∈ 𝒜 (i + d - w j)
    have h : a * f j ∈ 𝒜 (i + (d - w j)) :=
      SetLike.GradedMul.mul_mem ha (hf j)
    convert h using 1
    congr 1
    omega

theorem exists_graded_free_presentation [SetLike.GradedMonoid 𝒜]
    [IsNoetherianRing A] [Module.Finite A P] :
    ∃ (n₀ n₁ : ℕ) (w₀ : Fin n₀ → ℤ) (w₁ : Fin n₁ → ℤ)
      (f₀ : (Fin n₀ → A) →ₗ[A] P)
      (f₁ : (Fin n₁ → A) →ₗ[A] (Fin n₀ → A)),
      Function.Surjective f₀ ∧ LinearMap.range f₁ = f₀.ker ∧
      (∀ d x, f₀ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) x d : Fin n₀ → A) =
        (DirectSum.decompose 𝓟 (f₀ x) d : P)) ∧
      (∀ d x, f₁ (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₁) x d : Fin n₁ → A) =
        (DirectSum.decompose (ShiftedFreeGrading.piece 𝒜 w₀) (f₁ x) d : Fin n₀ → A)) := by
  classical
  have htop : (⊤ : Submodule A P).IsHomogeneous 𝓟 := fun _ _ _ => trivial
  obtain ⟨n₀, w₀, f₀, hf₀, hg₀⟩ := exists_graded_free_map 𝒜 𝓟 ⊤ htop Module.Finite.fg_top
  have hker := kernel_homogeneous (ShiftedFreeGrading.piece 𝒜 w₀) 𝓟 f₀ hg₀
  obtain ⟨n₁, w₁, f₁, hf₁, hg₁⟩ := exists_graded_free_map 𝒜
    (ShiftedFreeGrading.piece 𝒜 w₀) f₀.ker hker (IsNoetherian.noetherian f₀.ker)
  exact ⟨n₀, n₁, w₀, w₁, f₀, f₁, LinearMap.range_eq_top.mp hf₀, hf₁, hg₀, hg₁⟩

end IntegerGrading

section FreeTwistCech
open ProjectiveMonomialCech ProjectiveMonomialCechHigher
variable {J C B : Type*} [Fintype J] [Fintype C] [AddCommGroup B]

theorem eventually_free_twist_cech_exact (w : J → ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ,
      ∀ c : (j : J) → Cochain C (Laurent C B ((n : ℤ) - w j)) (q + 1),
      (∀ j, Regular (c j)) → (∀ j, differential (c j) = 0) →
      ∃ b : (j : J) → Cochain C (Laurent C B ((n : ℤ) - w j)) q,
        (∀ j, Regular (b j)) ∧ (∀ j, differential (b j) = c j) := by
  classical
  let N : ℕ := ∑ j, (w j).toNat
  have hN (j : J) : w j ≤ (N : ℤ) := by
    calc
      w j ≤ ((w j).toNat : ℤ) := by omega
      _ ≤ (N : ℤ) := by
        exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le ((w i).toNat))
          (Finset.mem_univ j))
  refine ⟨N, ?_⟩
  intro n hn q c hc hz
  have hnonneg (j : J) : 0 ≤ (n : ℤ) - w j := by
    have hj := hN j
    have hn' : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  choose b hb hdb using fun j =>
    nonnegative_twist_cech_exact_all_positive (hnonneg j) (c j) (hc j) (hz j)
  exact ⟨b, hb, hdb⟩

theorem compatible_vertices_are_polynomial [Nonempty C] {d : ℤ} (hd : 0 ≤ d)
    (c : C → Laurent C B d) (hc : ∀ j, RegularOn {j} (c j))
    (heq : ∀ i j, c i = c j) :
    ∃ f : Laurent C B d, RegularOn ∅ f ∧ ∀ j, c j = f := by
  classical
  let p : C := Classical.choice inferInstance
  refine ⟨c p, ?_, fun j => heq j p⟩
  intro a ha k hk
  obtain ⟨j, hj⟩ := exists_nonnegative_coordinate hd a
  have hcoeff : c j a ≠ 0 := by rw [heq j p]; exact ha
  have hkj := hc j a hcoeff k hk
  have hkj' : k = j := hkj
  exact False.elim ((not_lt_of_ge hj) (hkj' ▸ hk))

end FreeTwistCech

end
end PiExponent.GradedSerre

end OAI

end Source037_005

-- Source: OAI.NumberTheory.PiExponent.Cohomology.GradedH0
section Source037_006


namespace OAI

namespace PiExponent.GradedH0
noncomputable section
open scoped BigOperators
open ProjectiveMonomialCech
variable {ι R : Type*} [Fintype ι] [CommRing R]

def PolynomialExponent (n : ℕ) := {b : ι →₀ ℕ // b.degree = n}

def NonnegativeMonomialSet (d : ℤ) : Set (Monomial ι d) :=
  {a | ∀ j, 0 ≤ a.val j}

def encode (n : ℕ) (b : PolynomialExponent (ι := ι) n) : Monomial ι (n : ℤ) :=
  ⟨fun j => (b.val j : ℤ), by
    rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum, b.property]⟩

@[simp] theorem encode_apply (n : ℕ) (b : PolynomialExponent (ι := ι) n) (j : ι) :
    (encode n b).val j = (b.val j : ℤ) := rfl

theorem encode_nonnegative (n : ℕ) (b : PolynomialExponent (ι := ι) n) :
    encode n b ∈ NonnegativeMonomialSet (n : ℤ) := fun _j => Int.natCast_nonneg _

def decode (n : ℕ) (a : NonnegativeMonomialSet (ι := ι) (n : ℤ)) :
    PolynomialExponent (ι := ι) n := by
  let b : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (a.val.val j).toNat)
  refine ⟨b, ?_⟩
  apply Int.natCast_inj.mp
  calc
    (b.degree : ℤ) = ∑ j, ((a.val.val j).toNat : ℤ) := by
      rw [Finsupp.degree_eq_sum, Nat.cast_sum]
      rfl
    _ = ∑ j, a.val.val j := by
      apply Finset.sum_congr rfl
      intro j _
      exact Int.toNat_of_nonneg (a.property j)
    _ = (n : ℤ) := a.val.property

@[simp] theorem decode_apply (n : ℕ) (a : NonnegativeMonomialSet (ι := ι) (n : ℤ))
    (j : ι) : (decode n a).val j = (a.val.val j).toNat := rfl

def exponentEquiv (n : ℕ) :
    PolynomialExponent (ι := ι) n ≃ NonnegativeMonomialSet (ι := ι) (n : ℤ) where
  toFun b := ⟨encode n b, encode_nonnegative n b⟩
  invFun := decode n
  left_inv b := by
    apply Subtype.ext
    ext j
    simp -congrConsts
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp -congrConsts only [encode_apply, decode_apply]
    exact Int.toNat_of_nonneg (a.property j)

def homogeneousPolynomialEquiv (n : ℕ) :
    MvPolynomial.homogeneousSubmodule ι R n ≃ₗ[R]
      Finsupp.supported R R (NonnegativeMonomialSet (ι := ι) (n : ℤ)) :=
  (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported ι R n)).trans <|
    (AddMonoidAlgebra.supportedEquivFinsupp {b : ι →₀ ℕ | b.degree = n}).trans <|
      (Finsupp.domLCongr (exponentEquiv n)).trans
        (Finsupp.supportedEquivFinsupp (NonnegativeMonomialSet (ι := ι) (n : ℤ))).symm

theorem integer_grading_eq_homogeneous (n : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule R (1 : ι → ℤ) (n : ℤ) =
      MvPolynomial.homogeneousSubmodule ι R n := by
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  have hweight (b : ι →₀ ℕ) : Finsupp.weight (1 : ι → ℤ) b = (b.degree : ℤ) := by
    simp -congrConsts [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, Nat.cast_sum]
  congr 1
  ext b
  simp -congrConsts only [Set.mem_ofPred_eq, hweight, Int.natCast_inj]

def integerHomogeneousPolynomialEquiv (d : ℤ) (hd : 0 ≤ d) :
    MvPolynomial.weightedHomogeneousSubmodule R (1 : ι → ℤ) d ≃ₗ[R]
      Finsupp.supported R R (NonnegativeMonomialSet (ι := ι) d) := by
  cases d with
  | ofNat n =>
      exact (LinearEquiv.ofEq _ _ (integer_grading_eq_homogeneous n)).trans
        (homogeneousPolynomialEquiv n)
  | negSucc n => omega

def polynomialLaurent (n : ℕ) :
    MvPolynomial.homogeneousSubmodule ι R n →ₗ[R] Laurent ι R (n : ℤ) :=
  (Finsupp.supported R R (NonnegativeMonomialSet (ι := ι) (n : ℤ))).subtype.comp
    (homogeneousPolynomialEquiv n).toLinearMap

theorem mem_supported_iff_regular (d : ℤ) (p : Laurent ι R d) :
    p ∈ Finsupp.supported R R (NonnegativeMonomialSet d) ↔ RegularOn ∅ p := by
  classical
  rw [Finsupp.mem_supported]
  constructor
  · intro hp a ha j hj
    exact False.elim ((not_lt_of_ge (hp (Finsupp.mem_support_iff.mpr ha) j)) hj)
  · intro hp a ha j
    by_contra hneg
    exact hp a (Finsupp.mem_support_iff.mp ha) j (lt_of_not_ge hneg)

theorem polynomialLaurent_injective (n : ℕ) :
    Function.Injective (polynomialLaurent (ι := ι) (R := R) n) :=
  Subtype.val_injective.comp (homogeneousPolynomialEquiv n).injective

theorem polynomialLaurent_regular (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule ι R n) :
    RegularOn ∅ (polynomialLaurent n p) :=
  (mem_supported_iff_regular _ _).mp (homogeneousPolynomialEquiv n p).property

theorem existsUnique_polynomial_of_regular (n : ℕ) (f : Laurent ι R (n : ℤ))
    (hf : RegularOn ∅ f) :
    ∃! p : MvPolynomial.homogeneousSubmodule ι R n, polynomialLaurent n p = f := by
  let a : Finsupp.supported R R (NonnegativeMonomialSet (ι := ι) (n : ℤ)) :=
    ⟨f, (mem_supported_iff_regular _ _).mpr hf⟩
  refine ⟨(homogeneousPolynomialEquiv n).symm a, ?_, ?_⟩
  · change ((homogeneousPolynomialEquiv n) ((homogeneousPolynomialEquiv n).symm a)).val = f
    rw [LinearEquiv.apply_symm_apply]
  · intro p hp
    apply polynomialLaurent_injective n
    rw [hp]
    change f = ((homogeneousPolynomialEquiv n) ((homogeneousPolynomialEquiv n).symm a)).val
    rw [LinearEquiv.apply_symm_apply]

theorem existsUnique_polynomial_of_compatible_vertices [Nonempty ι] (n : ℕ)
    (c : ι → Laurent ι R (n : ℤ)) (hc : ∀ j, RegularOn {j} (c j))
    (heq : ∀ i j, c i = c j) :
    ∃! p : MvPolynomial.homogeneousSubmodule ι R n,
      ∀ j, polynomialLaurent n p = c j := by
  obtain ⟨f, hf, hcf⟩ := GradedSerre.compatible_vertices_are_polynomial
    (Int.natCast_nonneg n) c hc heq
  obtain ⟨p, hp, huniq⟩ := existsUnique_polynomial_of_regular n f hf
  refine ⟨p, fun j => hp.trans (hcf j).symm, ?_⟩
  intro q hq
  exact huniq q ((hq (Classical.choice inferInstance)).trans (hcf _))

theorem zeroth_cocycle_vertices_eq {d : ℤ}
    (c : ProjectiveMonomialCechHigher.Cochain ι (Laurent ι R d) 0)
    (hc : ProjectiveMonomialCechHigher.differential c = 0) (i j : ι) :
    c (fun _ => i) = c (fun _ => j) := by
  have h := congrFun hc (![i, j] : Fin 2 → ι)
  simp -congrConsts only [ProjectiveMonomialCechHigher.differential, Fin.sum_univ_succ,
    Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, Fin.sum_univ_zero,
    add_zero, Nat.zero_add, pow_one, neg_one_zsmul, Pi.zero_apply] at h
  have hi : (![i, j] : Fin 2 → ι) ∘ (0 : Fin 2).succAbove = (fun _ => j) := by
    funext k
    fin_cases k
    rfl
  have hj : (![i, j] : Fin 2 → ι) ∘ (Fin.succ (0 : Fin 1)).succAbove = (fun _ => i) := by
    funext k
    fin_cases k
    rfl
  rw [hi, hj] at h
  exact (eq_of_sub_eq_zero (by simpa -congrConsts only [sub_eq_add_neg] using h)).symm

theorem zeroth_cocycle_unique_homogeneous_polynomial [Nonempty ι] (n : ℕ)
    (c : ProjectiveMonomialCechHigher.Cochain ι (Laurent ι R (n : ℤ)) 0)
    (hreg : ProjectiveMonomialCechHigher.Regular c)
    (hc : ProjectiveMonomialCechHigher.differential c = 0) :
    ∃! p : MvPolynomial.homogeneousSubmodule ι R n,
      ∀ t, polynomialLaurent n p = c t := by
  have hreg' (j : ι) : RegularOn {j} (c (fun _ => j)) := by
    have h := hreg (fun _ => j)
    simpa -congrConsts only [Set.range_const] using h
  obtain ⟨p, hp, hu⟩ := existsUnique_polynomial_of_compatible_vertices n
    (fun j => c (fun _ => j)) hreg' (zeroth_cocycle_vertices_eq c hc)
  refine ⟨p, ?_, ?_⟩
  · intro t
    have ht : t = fun _ => t 0 := by
      funext i
      exact congrArg t (show i = 0 by omega)
    rw [ht]
    exact hp (t 0)
  · intro q hq
    exact hu q (fun j => hq (fun _ => j))

end
end PiExponent.GradedH0

end OAI

end Source037_006

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveGlobalPolynomialAlgebra
section Source037_007


namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveGlobalPolynomialAlgebra
noncomputable section
open scoped BigOperators
open MvPolynomial
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponentSeshadri.Projective


variable {σ K : Type*} [Fintype σ] [CommRing K]

def chartExponent (i : σ) (b : σ →₀ ℕ) : ChartExponent i :=
  Finsupp.equivFunOnFinite.symm (fun j => b j.val)

@[simp] theorem chartExponent_apply (i : σ) (b : σ →₀ ℕ) (j : ChartVariables i) :
    chartExponent i b j = b j.val := rfl

theorem dehomogenize_monomial (i : σ) (b : σ →₀ ℕ) (r : K) :
    dehomogenize i (MvPolynomial.monomial b r) =
      MvPolynomial.monomial (chartExponent i b) r := by
  classical
  rw [dehomogenize, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype, Finsupp.prod_fintype]
  · rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp -congrConsts
    apply Finset.prod_congr rfl
    intro j _
    simp -congrConsts [j.property]
  · intro j
    simp -congrConsts
  · intro j
    simp -congrConsts

theorem encode_chartExponent (i : σ) (n : ℕ) (b : σ →₀ ℕ) (hb : b.degree = n) :
    ProjectiveLaurentVertex.encode i (n : ℤ) (chartExponent i b) =
      GradedH0.encode n ⟨b, hb⟩ := by
  classical
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    rw [ProjectiveLaurentVertex.encode_self]
    erw [GradedH0.encode_apply]
    have hs : (b i : ℤ) + ∑ j : ChartVariables i, (b j.val : ℤ) = n := by
      rw [← Fintype.sum_eq_add_sum_subtype_ne (fun j => (b j : ℤ)) i,
        ← Nat.cast_sum, ← Finsupp.degree_eq_sum, hb]
    simpa -congrConsts only [chartExponent_apply] using (eq_sub_iff_add_eq.mpr hs).symm
  · change (ProjectiveLaurentVertex.encode i (n : ℤ) (chartExponent i b)).val
      (⟨j, hj⟩ : ChartVariables i) = _
    exact ProjectiveLaurentVertex.encode_other i (n : ℤ) (chartExponent i b) ⟨j, hj⟩

theorem polynomialLaurent_monomial (n : ℕ) (b : σ →₀ ℕ) (hb : b.degree = n) (r : K) :
    GradedH0.polynomialLaurent n ⟨MvPolynomial.monomial b r,
      MvPolynomial.isHomogeneous_monomial r hb⟩ =
      Finsupp.single (GradedH0.encode n ⟨b, hb⟩) r := by
  classical
  simp -congrConsts [GradedH0.polynomialLaurent, GradedH0.homogeneousPolynomialEquiv,
    MvPolynomial.monomial, GradedH0.exponentEquiv,
    AddMonoidAlgebra.supportedEquivFinsupp]
  have hs : (Finsupp.supportedEquivFinsupp (R := K) {b : σ →₀ ℕ | b.degree = n})
      ⟨Finsupp.single b r, Finsupp.single_mem_supported K r hb⟩ =
      Finsupp.single ⟨b, hb⟩ r := by
    apply (Finsupp.supportedEquivFinsupp (R := K) {b : σ →₀ ℕ | b.degree = n}).symm.injective
    apply Subtype.ext
    simp -congrConsts
  change (Finsupp.domLCongr (GradedH0.exponentEquiv n)
    ((Finsupp.supportedEquivFinsupp (R := K) {b : σ →₀ ℕ | b.degree = n})
      ⟨Finsupp.single b r, Finsupp.single_mem_supported K r hb⟩)).extendDomain = _
  rw [hs]
  change (Finsupp.domLCongr (GradedH0.exponentEquiv n)
    (Finsupp.single (⟨b, hb⟩ : GradedH0.PolynomialExponent (ι := σ) n) r)).extendDomain = _
  erw [Finsupp.domLCongr_single, Finsupp.extendDomain_single]
  rfl

theorem vertexLaurent_dehomogenize (i : σ) (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ K n) :
    vertexLaurent i (n : ℤ) (dehomogenize i p.val) = GradedH0.polynomialLaurent n p := by
  rcases p with ⟨p, hp⟩
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    change vertexLaurent i (n : ℤ) (dehomogenize i 0) = GradedH0.polynomialLaurent n 0
    simp -congrConsts only [map_zero]
  | add p q hp hq ihp ihq =>
    change vertexLaurent i (n : ℤ) (dehomogenize i (p + q)) =
      GradedH0.polynomialLaurent n (⟨p, hp⟩ + ⟨q, hq⟩)
    rw [map_add, map_add, map_add, ihp, ihq]
  | monomial b r hb =>
    have hd : b.degree = n := by
      simpa -congrConsts only [Finsupp.degree_eq_weight_one, Pi.one_def] using hb
    rw [dehomogenize_monomial, vertexLaurent_monomial,
      polynomialLaurent_monomial n b hd r, encode_chartExponent i n b hd]

end
end PiExponent.GeometrySupport.ProjectiveGlobalPolynomialAlgebra

end OAI

end Source037_007

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveRepresentedCoefficient
section Source037_008


namespace OAI

namespace PiExponentSeshadri.ProjectiveChartSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque RestrictionCohomology
open PiExponentSeshadri.FlasqueCohomology FreeOpenUnit Frames


variable {X : Scheme} (U : X.Opens) (M : X.Modules)

theorem freeOpenEquiv_freeTop_comp (b : structureSheaf X ⟶ M) :
    freeOpenEquiv X.ringCatSheaf M ⊤ ((freeTopIso X.ringCatSheaf).hom ≫ b) =
      globalHomEquiv X.ringCatSheaf M b := by
  erw [freeOpenEquiv_comp]
  change b.val.app (op ⊤)
    (freeOpenEquiv X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) ⊤
      ((freeOpenEquiv X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) ⊤).symm
        (globalHomEquiv X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) (𝟙 _)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem framedHomCoefficientsEquiv_globalSection
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) (b : structureSheaf X ⟶ M) :
    framedHomCoefficientsEquiv U M e
      (freeOpenMap X.ringCatSheaf (homOfLE (show U ≤ ⊤ from le_top)) ≫
        (freeTopIso X.ringCatSheaf).hom ≫ b) =
      U.topIso.hom (coefficient e (restrictSection U.ι b)) := by
  change U.topIso.hom (e.hom.app ⊤ ((restrictionSectionsIso U M).inv
    (freeOpenEquiv X.ringCatSheaf M U
      (freeOpenMap X.ringCatSheaf (homOfLE (show U ≤ ⊤ from le_top)) ≫
        (freeTopIso X.ringCatSheaf).hom ≫ b)))) = _
  erw [freeOpenEquiv_naturality X.ringCatSheaf M
    (homOfLE (show U ≤ ⊤ from le_top)) ((freeTopIso X.ringCatSheaf).hom ≫ b),
    freeOpenEquiv_freeTop_comp]
  apply congrArg U.topIso.hom
  change e.hom.app ⊤
      (M.presheaf.map (eqToHom U.ι_image_top).op
        (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (b.app ⊤ (1 : Γ(X, ⊤))))) =
    e.hom.app ⊤ (b.app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤))))
  apply congrArg (e.hom.app ⊤)
  rw [show (U.ι.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤)) =
    (1 : Γ(X, U.ι ''ᵁ ⊤)) from map_one _]
  change (M.presheaf.map _ ≫ M.presheaf.map _) (b.app ⊤ (1 : Γ(X, ⊤))) = _
  rw [← Functor.map_comp]
  rw [show (homOfLE (show U ≤ ⊤ from le_top)).op ≫ (eqToHom U.ι_image_top).op =
    (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op from Subsingleton.elim _ _]
  have hb := CategoryTheory.congr_fun (b.mapPresheaf.naturality
    (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤))
  change b.app (U.ι ''ᵁ ⊤)
      (X.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op 1) =
    M.presheaf.map (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op (b.app ⊤ (1 : Γ(X, ⊤))) at hb
  simpa -congrConsts only [map_one] using hb.symm

end
end PiExponentSeshadri.ProjectiveChartSections

end OAI

end Source037_008

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveVertexCompatibility
section Source037_009


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveTupleCharts

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)

lemma coordinatePowerOverlap_restrictVertex (n : ℕ) (i : σ)
    (a : Finset (ChartVariables i))
    (b : freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s i)) ⟶ modulePow X M n) :
    coordinatePowerOverlap M s k hc f hf n i a
      (freeOpenMap X.ringCatSheaf (homOfLE (show coordinateFiniteOpen M s i a ≤
        SectionOpens.isoOpen (s i) from inf_le_left)) ≫ b) =
      coordinatePowerVertex M k s hc f hf n i b := by
  change overlapLaurent i (n : ℤ) a
    (coordinateFiniteRingEquiv M s k hc f hf i a
      (framedHomCoefficientsEquiv _ (modulePow X M n)
        (restrictOpenFrame inf_le_left (coordinatePowerFrame (s i) n))
        (freeOpenMap X.ringCatSheaf (homOfLE _) ≫ b))) =
    vertexLaurent i (n : ℤ) (coordinateSectionRingEquiv M k s hc f hf i
      (framedHomCoefficientsEquiv _ (modulePow X M n) (coordinatePowerFrame (s i) n) b))
  erw [framedHomCoefficientsEquiv_restrict]
  erw [coordinateFiniteRingEquiv_restrict_apply M s k hc f hf i a]
  exact overlapLaurent_base i (n : ℤ) a _

lemma coordinateTupleCoefficient_restrictVertex (n q : ℕ) (t : Fin (q+1) → σ)
    (b : freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s (t 0))) ⟶ modulePow X M n) :
    coordinateTupleCoefficient M s k hc f hf n q t
      (freeOpenMap X.ringCatSheaf (homOfLE
        (iInf_le (fun j => SectionOpens.isoOpen (s (t j))) 0)) ≫ b) =
      coordinatePowerVertex M k s hc f hf n (t 0) b := by
  change coordinatePowerOverlap M s k hc f hf n (t 0) (tupleVariables t 0)
    (freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)
      (freeOpenMap X.ringCatSheaf (homOfLE _) ≫ b)) = _
  have h : freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)
      (freeOpenMap X.ringCatSheaf (homOfLE
        (iInf_le (fun j => SectionOpens.isoOpen (s (t j))) 0)) ≫ b) =
      freeOpenMap X.ringCatSheaf (homOfLE (show coordinateFiniteOpen M s (t 0)
        (tupleVariables t 0) ≤ SectionOpens.isoOpen (s (t 0)) from inf_le_left)) ≫ b := by
    change freeOpenMap X.ringCatSheaf _ ≫ (freeOpenMap X.ringCatSheaf _ ≫ b) = _
    simp -congrConsts only [freeOpenMap]
    erw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  rw [h]
  exact coordinatePowerOverlap_restrictVertex M s k hc f hf n (t 0) (tupleVariables t 0) b

end
end PiExponentSeshadri.Projective

end OAI

end Source037_009

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveGlobalPolynomials
section Source037_010


namespace OAI

namespace PiExponent.ProjectiveGlobalPolynomials
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
open GeometrySupport ProjectiveTwistCech ProjectiveMonomialCech

variable {X : Scheme.{0}} {σ R : Type} [CommRing R] [Fintype σ]
variable {U : σ → X.Opens} {M : X.Modules} {n : ℕ}

private abbrev opPacked_Source037_010_schemeFreeOpen (X : Scheme.{0}) (V : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf V

def globalCochain (U : σ → X.Opens) (M : X.Modules)
    (b : structureSheaf X ⟶ M) : CechHigher.Cochain X.ringCatSheaf U M 0 :=
  CechHigher.augmentation X.ringCatSheaf U M ⊤ (fun _ => le_top)
    ((PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom ≫ b)

def globalLaurent (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ProjectiveMonomialCechHigher.Cochain σ (Laurent σ R (n : ℤ)) 0 :=
  P.toLaurent (globalCochain U M b)

lemma globalLaurent_closed (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ProjectiveMonomialCechHigher.differential (globalLaurent P b) = 0 := by
  rw [globalLaurent, ← P.toLaurent_differential]
  rw [globalCochain]
  erw [CechHigher.augmentation_closed]
  funext t
  exact map_zero _

theorem existsUnique_polynomial [Nonempty σ] (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ t, GradedH0.polynomialLaurent n p = globalLaurent P b t := by
  exact GradedH0.zeroth_cocycle_unique_homogeneous_polynomial n (globalLaurent P b)
    (fun t => P.regular 0 t _) (globalLaurent_closed P b)

lemma globalLaurent_injective (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (hcover : (⨆ i, U i) = ⊤) : Function.Injective (globalLaurent P) := by
  intro b c h
  apply (cancel_epi (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom).mp
  apply CechZero.augmentation_injective X.ringCatSheaf U M ⊤ (fun _ => le_top)
    (by rw [hcover])
  funext t
  apply P.injective 0 t
  exact congrFun h t

theorem existsUnique_section (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (hcover : (⨆ i, U i) = ⊤) (p : MvPolynomial.homogeneousSubmodule σ R n) :
    ∃! b : structureSheaf X ⟶ M,
      ∀ t, globalLaurent P b t = GradedH0.polynomialLaurent n p := by
  have hreg (t : Fin 1 → σ) :
      RegularOn (Set.range t) (GradedH0.polynomialLaurent n p) := by
    intro a ha i hi
    exact False.elim (GradedH0.polynomialLaurent_regular n p a ha i hi)
  choose c hc using fun t => P.surjective 0 t (GradedH0.polynomialLaurent n p) (hreg t)
  have hcoeff : P.toLaurent c = fun _ => GradedH0.polynomialLaurent n p := funext hc
  have hconst : ProjectiveMonomialCechHigher.differential
      (fun _ : Fin 1 → σ => GradedH0.polynomialLaurent n p) = 0 := by
    funext t
    change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • GradedH0.polynomialLaurent n p) = 0
    rw [Fin.sum_univ_two]
    simp -congrConsts
  have hclosed : CechHigher.differential X.ringCatSheaf U M c =
      fun t => (0 : opPacked_Source037_010_schemeFreeOpen X (CechHigher.intersection U t) ⟶ M) := by
    funext t
    apply P.injective 1 t
    have h := congrFun (P.toLaurent_differential c) t
    rw [hcoeff, hconst] at h
    exact h.trans (P.coefficient 1 t).map_zero.symm
  obtain ⟨b, hb⟩ := CechZero.augmentation_exists X.ringCatSheaf U M ⊤ (fun _ => le_top)
    (by rw [hcover]) c hclosed
  let s : structureSheaf X ⟶ M :=
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).inv ≫ b
  have hs : globalLaurent P s = fun _ => GradedH0.polynomialLaurent n p := by
    unfold globalLaurent globalCochain s
    erw [Iso.hom_inv_id_assoc, hb]
    exact hcoeff
  refine ⟨s, fun t => congrFun hs t, ?_⟩
  intro z hz
  apply globalLaurent_injective P hcover
  exact (funext hz).trans hs.symm

def representedRestriction (V : X.Opens) (N : X.Modules) (b : structureSheaf X ⟶ N) :
    freeOpen X.ringCatSheaf V ⟶ N :=
  freeOpenMap X.ringCatSheaf (homOfLE (show V ≤ ⊤ from le_top)) ≫
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom ≫ b

omit [Fintype σ] in
lemma globalCochain_restrict (U : σ → X.Opens) (N : X.Modules)
    (b : structureSheaf X ⟶ N) (t : Fin 1 → σ) :
    globalCochain U N b t = freeOpenMap X.ringCatSheaf
      (homOfLE (iInf_le (fun j => U (t j)) 0)) ≫ representedRestriction (U (t 0)) N b := by
  change freeOpenMap X.ringCatSheaf _ ≫ _ = freeOpenMap X.ringCatSheaf _ ≫
    (freeOpenMap X.ringCatSheaf _ ≫ _)
  simp -congrConsts only [freeOpenMap]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

open PiExponentSeshadri.Projective PiExponentSeshadri.Frames PiExponentSeshadri.ProjectiveChartSections
open GeometrySupport.ProjectiveCoordinateAcyclicity GeometrySupport.ProjectiveTupleCharts
open GeometrySupport.ProjectiveLaurentVertex GeometrySupport.ProjectiveGlobalPolynomialAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra
variable (L : X.Modules) (s : σ → (structureSheaf X ⟶ L)) (k : R →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade R σ)) (hf : sectionsMorphism k s hc = f.hom)

def coordinateChartPolynomial (n : ℕ) (i : σ)
    (b : structureSheaf X ⟶ modulePow X L n) : MvPolynomial (ChartVariables i) R :=
  framedHomRingEquiv (PiExponentSeshadri.SectionOpens.isoOpen (s i)) (modulePow X L n)
    (coordinatePowerFrame (s i) n) (coordinateSectionRingEquiv L k s hc f hf i)
    (representedRestriction (PiExponentSeshadri.SectionOpens.isoOpen (s i)) _ b)

omit [Fintype σ] in

lemma coordinateChartPolynomial_coefficient (n : ℕ) (i : σ)
    (b : structureSheaf X ⟶ modulePow X L n) :
    coordinateChartPolynomial L s k hc f hf n i b =
      coordinateSectionRingEquiv L k s hc f hf i
        ((PiExponentSeshadri.SectionOpens.isoOpen (s i)).topIso.hom
          (coefficient (coordinatePowerFrame (s i) n)
            (restrictSection (PiExponentSeshadri.SectionOpens.isoOpen (s i)).ι b))) := by
  change coordinateSectionRingEquiv L k s hc f hf i
    (framedHomCoefficientsEquiv _ _ (coordinatePowerFrame (s i) n)
      (freeOpenMap X.ringCatSheaf (homOfLE le_top) ≫
        (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom ≫ b)) = _
  rw [framedHomCoefficientsEquiv_globalSection]

lemma coordinate_globalLaurent_vertex (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) (t : Fin 1 → σ) :
    globalLaurent (coordinateLaurentCechPresentation L s k hc f hf n) b t =
      vertexLaurent (t 0) (n : ℤ) (coordinateChartPolynomial L s k hc f hf n (t 0) b) := by
  change coordinateTupleCoefficient L s k hc f hf n 0 t
    (globalCochain (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) _ b t) = _
  rw [globalCochain_restrict]
  exact coordinateTupleCoefficient_restrictVertex L s k hc f hf n 0 t _

theorem coordinate_existsUnique_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = coordinateChartPolynomial L s k hc f hf n i b := by
  obtain ⟨p, hp, hu⟩ := existsUnique_polynomial
    (coordinateLaurentCechPresentation L s k hc f hf n) b
  refine ⟨p, ?_, ?_⟩
  · intro i
    apply vertexLaurent_injective i (n : ℤ)
    rw [vertexLaurent_dehomogenize]
    exact (hp (fun _ => i)).trans (coordinate_globalLaurent_vertex L s k hc f hf n b _)
  · intro q hq
    apply hu q
    intro t
    calc
      GradedH0.polynomialLaurent n q = vertexLaurent (t 0) (n : ℤ)
          (dehomogenize (t 0) q.val) := (vertexLaurent_dehomogenize (t 0) n q).symm
      _ = vertexLaurent (t 0) (n : ℤ)
          (coordinateChartPolynomial L s k hc f hf n (t 0) b) := congrArg _ (hq (t 0))
      _ = _ := (coordinate_globalLaurent_vertex L s k hc f hf n b t).symm

theorem coordinate_existsUnique_section (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ R n) :
    ∃! b : structureSheaf X ⟶ modulePow X L n,
      ∀ i, dehomogenize i p.val = coordinateChartPolynomial L s k hc f hf n i b := by
  obtain ⟨b, hb, hu⟩ := existsUnique_section
    (coordinateLaurentCechPresentation L s k hc f hf n) hc p
  refine ⟨b, ?_, ?_⟩
  · intro i
    apply vertexLaurent_injective i (n : ℤ)
    rw [vertexLaurent_dehomogenize]
    exact (hb (fun _ => i)).symm.trans (coordinate_globalLaurent_vertex L s k hc f hf n b _)
  · intro z hz
    apply hu z
    intro t
    calc
      globalLaurent (coordinateLaurentCechPresentation L s k hc f hf n) z t =
          vertexLaurent (t 0) (n : ℤ) (coordinateChartPolynomial L s k hc f hf n (t 0) z) :=
        coordinate_globalLaurent_vertex L s k hc f hf n z t
      _ = vertexLaurent (t 0) (n : ℤ) (dehomogenize (t 0) p.val) := congrArg _ (hz (t 0)).symm
      _ = _ := vertexLaurent_dehomogenize (t 0) n p


end
end PiExponent.ProjectiveGlobalPolynomials

namespace PiExponent.ProjectiveO1
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveGlobalPolynomials
attribute [local irreducible] lineBundle coordinateSection scalars sectionsMorphism
variable {R σ : Type} [CommRing R] [Fintype σ]

def globalSectionChartPolynomial (n : ℕ) (i : σ)
    (b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n) :
    MvPolynomial (ChartVariables i) R :=
  coordinateChartPolynomial (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n i b

theorem globalSection_homogeneous_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = globalSectionChartPolynomial n i b := by
  exact coordinate_existsUnique_polynomial (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n b

theorem homogeneousPolynomial_globalSection (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ R n) :
    ∃! b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n,
      ∀ i, dehomogenize i p.val = globalSectionChartPolynomial n i b := by
  exact coordinate_existsUnique_section (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n p

end
end PiExponent.ProjectiveO1

end OAI

end Source037_010

-- Source: OAI.NumberTheory.PiExponent.Polynomials.GlobalPolynomialCoefficientLaw
section Source037_011


namespace OAI

noncomputable section
namespace PiExponent.GlobalPolynomialCoefficientLaw
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra

def CoefficientLaw {Y : Scheme} {M : Y.Modules} {A : Type} [CommRing A]
    (V : Y.Opens) (e : M.restrict V.ι ≅ structureSheaf V.toScheme)
    (E : Γ(Y,V) ≃+* A) (P : (structureSheaf Y ⟶ M) → A) : Prop :=
  ∀ s, P s = E (V.topIso.hom (coefficient e (restrictSection V.ι s)))

theorem coordinate_law {Y : Scheme} {R σ : Type} [CommRing R]
    (M : Y.Modules) (s : σ → (structureSheaf Y ⟶ M)) (k : R →+* Γ(Y,⊤))
    (hc : (⨆i,PiExponentSeshadri.SectionOpens.isoOpen (s i))=⊤)
    (f : Y ≅ Proj (PolyGrade R σ)) (hf : sectionsMorphism k s hc=f.hom)
    (n : ℕ) (z : σ) :
    CoefficientLaw (PiExponentSeshadri.SectionOpens.isoOpen (s z))
      (coordinatePowerFrame (s z) n) (coordinateSectionRingEquiv M k s hc f hf z)
      (ProjectiveGlobalPolynomials.coordinateChartPolynomial M s k hc f hf n z) :=
  fun b => ProjectiveGlobalPolynomials.coordinateChartPolynomial_coefficient M s k hc f hf n z b

theorem exists_power_frame_of_law {X Y : Scheme.{0}} {A B : Type}
    [CommRing A] [CommRing B] (L : LineBundle Y) (f : X ⟶ Y)
    (φ : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion φ]
    (V : Y.Opens) (g : Spec (CommRingCat.of A) ⟶ V.toScheme)
    (hg : φ ≫ f = g ≫ V.ι) (n : ℕ)
    (e : (modulePow Y L.sheaf n).restrict V.ι ≅ structureSheaf V.toScheme)
    (E : Γ(Y,V) ≃+* B) (P : (structureSheaf Y ⟶ modulePow Y L.sheaf n) → B)
    (hP : CoefficientLaw V e E P) (ev : B →+* A)
    (hev : ∀ q, (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (g.appTop (V.topIso.inv (E.symm q))) = ev q) :
    ∃ F : (modulePow X (L.pullback f).sheaf n).restrict φ ≅ O (Spec (CommRingCat.of A)),
      ∀ s, (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        (coefficient F (restrictSection φ (pullbackPowerSection L f n s))) = ev (P s) := by
  obtain ⟨F, hF⟩ := CompositePullbackFrame.exists_power_frame L f φ V g hg n e
  refine ⟨F, fun s => ?_⟩
  erw [hF s]
  have hcoef : V.topIso.inv (E.symm (P s)) = coefficient e (restrictSection V.ι s) := by
    rw [hP s, RingEquiv.symm_apply_apply]
    exact V.topIso.hom_inv_id_apply _
  rw [← hcoef]
  exact hev (P s)

end PiExponent.GlobalPolynomialCoefficientLaw
end

end OAI

end Source037_011

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveIntrinsicCoefficientLaw
section Source037_012


namespace OAI

namespace PiExponent.ProjectiveIntrinsicCoefficientLaw
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra

structure CoordinateData (R σ : Type) [CommRing R] where
  scheme : Scheme.{0}
  sheaf : scheme.Modules
  sections : σ → (structureSheaf scheme ⟶ sheaf)
  scalars : R →+* Γ(scheme,⊤)
  cover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (sections i)) = ⊤
  projectiveIso : scheme ≅ Proj (PolyGrade R σ)
  projective_eq : sectionsMorphism scalars sections cover = projectiveIso.hom

namespace CoordinateData
variable {R σ : Type} [CommRing R] (D : CoordinateData R σ)

def chartOpen (z : σ) : D.scheme.Opens := PiExponentSeshadri.SectionOpens.isoOpen (D.sections z)

def Sections (n : ℕ) : Type := structureSheaf D.scheme ⟶ modulePow D.scheme D.sheaf n

def Frame (n : ℕ) (z : σ) : Type :=
  (modulePow D.scheme D.sheaf n).restrict (D.chartOpen z).ι ≅
    structureSheaf (D.chartOpen z).toScheme

def frame (n : ℕ) (z : σ) : D.Frame n z := coordinatePowerFrame (D.sections z) n

def ringEquiv (z : σ) : Γ(D.scheme,D.chartOpen z) ≃+* MvPolynomial (ChartVariables z) R :=
  coordinateSectionRingEquiv D.sheaf D.scalars D.sections D.cover D.projectiveIso D.projective_eq z

def polynomial (n : ℕ) (z : σ) : D.Sections n → MvPolynomial (ChartVariables z) R :=
  ProjectiveGlobalPolynomials.coordinateChartPolynomial D.sheaf D.sections D.scalars
    D.cover D.projectiveIso D.projective_eq n z

def Law (n : ℕ) (z : σ) : Prop :=
  GlobalPolynomialCoefficientLaw.CoefficientLaw (D.chartOpen z) (D.frame n z)
    (D.ringEquiv z) (D.polynomial n z)

theorem law (n : ℕ) (z : σ) : D.Law n z :=
  GlobalPolynomialCoefficientLaw.coordinate_law D.sheaf D.sections D.scalars
    D.cover D.projectiveIso D.projective_eq n z

end CoordinateData

attribute [local irreducible] ProjectiveO1.lineBundle ProjectiveO1.coordinateSection
  ProjectiveO1.scalars ProjectiveO1.coordinateCocycle sectionsMorphism
  CoordinateAtlas.morphism atlasOfFramedSections
  CoordinateData.chartOpen CoordinateData.Sections CoordinateData.Frame
  CoordinateData.frame CoordinateData.ringEquiv CoordinateData.polynomial CoordinateData.Law

variable {R σ : Type} [CommRing R]

def intrinsicData : CoordinateData R σ where
  scheme := ProjectiveO1.projectiveSpace R σ
  sheaf := (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
  sections := ProjectiveO1.coordinateSection
  scalars := ProjectiveO1.scalars
  cover := ProjectiveO1.coordinateSection_cover
  projectiveIso := Iso.refl (ProjectiveO1.projectiveSpace R σ)
  projective_eq := ProjectiveO1.coordinate_sectionsMorphism_identity

def intrinsicBundle : LineBundle (intrinsicData (R := R) (σ := σ)).scheme :=
  ProjectiveO1.lineBundle (R := R) (σ := σ)

@[simp] theorem intrinsicBundle_sheaf :
    (intrinsicBundle (R := R) (σ := σ)).sheaf = (intrinsicData (R := R) (σ := σ)).sheaf := rfl

attribute [local semireducible] CoordinateData.Sections CoordinateData.chartOpen
  CoordinateData.polynomial CoordinateData.ringEquiv

theorem intrinsic_polynomial (n : ℕ) (z : σ) :
    (intrinsicData (R := R) (σ := σ)).polynomial n z =
      ProjectiveO1.globalSectionChartPolynomial (R := R) (σ := σ) n z := rfl

theorem intrinsic_ringEquiv (z : σ) :
    (intrinsicData (R := R) (σ := σ)).ringEquiv z =
      WeightedChartRingEvaluation.ambientRingEquiv (R := R) z := rfl

attribute [local irreducible] intrinsicData intrinsicBundle
  CoordinateData.Sections CoordinateData.chartOpen CoordinateData.polynomial CoordinateData.ringEquiv

theorem intrinsic_law (n : ℕ) (z : σ) : (intrinsicData (R := R) (σ := σ)).Law n z :=
  CoordinateData.law _ n z

end
end PiExponent.ProjectiveIntrinsicCoefficientLaw

end OAI

end Source037_012

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedRestrictionTensor
section Source038_000


namespace OAI

namespace PiExponent.ClosedRestrictionTensor
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure

lemma tensor_map_pure_val {Z : Scheme.{0}} {M N P Q : Z.Modules}
    (a : M ⟶ P) (b : N ⟶ Q) (U : Z.Opens)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensorMap a b).val.app (op U) (pure M N U m n) =
      pure P Q U (a.val.app (op U) m) (b.val.app (op U) n) :=
  map_pure a b U m n

lemma tensor_comm_pure_val {Z : Scheme.{0}} (M N : Z.Modules) (U : Z.Opens)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensorComm M N).hom.val.app (op U) (pure M N U m n) =
      pure N M U n m := moduleTensorComm_pure M N U m n

lemma projection_hom_pure_val {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : X.Modules) (L : Y.Modules) (U : Y.Opens)
    (m : M.val.obj (op (f ⁻¹ᵁ U))) (s : L.val.obj (op U)) :
    (ProjectionFormula.hom f M L).val.app (op U)
      (pure ((Scheme.Modules.pushforward f).obj M) L U m s) =
      pure M ((Scheme.Modules.pullback f).obj L) (f ⁻¹ᵁ U) m
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).val.app (op U) s) :=
  ProjectionFormula.hom_pure f M L U m s

lemma pushforward_hom_pure_val {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M N : X.Modules) (U : Y.Opens)
    (m : M.val.obj (op (f ⁻¹ᵁ U))) (n : N.val.obj (op (f ⁻¹ᵁ U))) :
    (PiExponentSeshadri.PushforwardTensor.hom f M N).val.app (op U)
      (pure ((Scheme.Modules.pushforward f).obj M) ((Scheme.Modules.pushforward f).obj N) U m n) =
      pure M N (f ⁻¹ᵁ U) m n :=
  PiExponentSeshadri.PushforwardTensor.hom_pure f M N U m n

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (L : LineBundle Y)

def powerProjectionIso (n : ℕ) :
    (moduleTwistFunctor L n).obj ((Scheme.Modules.pushforward f).obj (O X)) ≅
      (Scheme.Modules.pushforward f).obj ((L.pullback f).pow n).sheaf :=
  (ProjectionFormula.twistIso f (O X) L n).symm ≪≫
    (Scheme.Modules.pushforward f).mapIso (moduleTwistUnitIso (L.pullback f) n)

def powerUnit (n : ℕ) : (L.pow n).sheaf ⟶
    (Scheme.Modules.pushforward f).obj ((L.pullback f).pow n).sheaf :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (L.pow n).sheaf ≫
    (Scheme.Modules.pushforward f).map (PiExponentSeshadri.PullbackTensor.powIso f L n).hom

lemma powerProjectionIso_succ_pure (n : ℕ) (U : Y.Opens)
    (m : ((moduleTwistFunctor L n).obj ((Scheme.Modules.pushforward f).obj (O X))).val.obj (op U))
    (s : L.sheaf.val.obj (op U)) :
    (powerProjectionIso f L (n+1)).hom.val.app (op U)
      (pure _ L.sheaf U m s) =
      pure (L.pullback f).sheaf ((L.pullback f).pow n).sheaf (f ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf).val.app (op U) s)
        ((powerProjectionIso f L n).hom.val.app (op U) m) := by
  change (moduleTwistUnitIso (L.pullback f) (n+1)).hom.val.app (op (f ⁻¹ᵁ U))
    ((ProjectionFormula.hom f ((moduleTwistFunctor (L.pullback f) n).obj (O X)) L.sheaf).val.app (op U)
      ((moduleTensorMap (ProjectionFormula.twistIso f (O X) L n).inv (𝟙 L.sheaf)).val.app (op U)
        (pure _ L.sheaf U m s))) = _
  rw [tensor_map_pure_val]
  change (moduleTensorComm ((L.pullback f).pow n).sheaf (L.pullback f).sheaf).hom.val.app (op (f ⁻¹ᵁ U))
    ((moduleTensorMap (moduleTwistUnitIso (L.pullback f) n).hom (𝟙 (L.pullback f).sheaf)).val.app (op (f ⁻¹ᵁ U))
      ((ProjectionFormula.hom f ((moduleTwistFunctor (L.pullback f) n).obj (O X)) L.sheaf).val.app (op U)
        (pure _ L.sheaf U ((ProjectionFormula.twistIso f (O X) L n).inv.val.app (op U) m) s))) = _
  erw [projection_hom_pure_val f ((moduleTwistFunctor (L.pullback f) n).obj (O X))
    L.sheaf U ((ProjectionFormula.twistIso f (O X) L n).inv.val.app (op U) m) s]
  have ht := tensor_map_pure_val (Z := X) (moduleTwistUnitIso (L.pullback f) n).hom
    (𝟙 (L.pullback f).sheaf) (f ⁻¹ᵁ U)
    ((ProjectionFormula.twistIso f (O X) L n).inv.val.app (op U) m)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf).val.app (op U) s)
  exact (congrArg (fun r => (moduleTensorComm ((L.pullback f).pow n).sheaf
    (L.pullback f).sheaf).hom.val.app (op (f ⁻¹ᵁ U)) r) ht).trans
      (tensor_comm_pure_val _ _ _ _ _)

lemma powerUnit_succ_pure (n : ℕ) (U : Y.Opens)
    (s : L.sheaf.val.obj (op U)) (m : (L.pow n).sheaf.val.obj (op U)) :
    (powerUnit f L (n+1)).val.app (op U) (pure L.sheaf (L.pow n).sheaf U s m) =
      pure (L.pullback f).sheaf ((L.pullback f).pow n).sheaf (f ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf).val.app (op U) s)
        ((powerUnit f L n).val.app (op U) m) := by
  have h := PiExponentSeshadri.PullbackTensor.unit_hom f L.sheaf (L.pow n).sheaf
  have hp := congrArg (fun q => q.val.app (op U) (pure L.sheaf (L.pow n).sheaf U s m)) h
  change (PiExponentSeshadri.PullbackTensor.hom f L.sheaf (L.pow n).sheaf).val.app (op (f ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (moduleTensor Y L.sheaf (L.pow n).sheaf)).val.app (op U) (pure L.sheaf (L.pow n).sheaf U s m)) =
    (PiExponentSeshadri.PushforwardTensor.hom f _ _).val.app (op U)
      ((moduleTensorMap ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (L.pow n).sheaf)).val.app (op U)
        (pure L.sheaf (L.pow n).sheaf U s m)) at hp
  have hm := tensor_map_pure_val (Z := Y)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (L.pow n).sheaf) U s m
  have hv := pushforward_hom_pure_val f ((Scheme.Modules.pullback f).obj L.sheaf)
    ((Scheme.Modules.pullback f).obj (L.pow n).sheaf) U
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf).val.app (op U) s)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (L.pow n).sheaf).val.app (op U) m)
  have hp' := hp.trans ((congrArg (fun r => (PiExponentSeshadri.PushforwardTensor.hom f
    ((Scheme.Modules.pullback f).obj L.sheaf) ((Scheme.Modules.pullback f).obj (L.pow n).sheaf)).val.app
      (op U) r) hm).trans hv)
  change (moduleTensorMap (𝟙 (L.pullback f).sheaf) (PiExponentSeshadri.PullbackTensor.powIso f L n).hom).app
    (f ⁻¹ᵁ U)
    ((PiExponentSeshadri.PullbackTensor.hom f L.sheaf (L.pow n).sheaf).val.app (op (f ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (moduleTensor Y L.sheaf (L.pow n).sheaf)).val.app (op U) (pure L.sheaf (L.pow n).sheaf U s m))) = _
  exact (congrArg (fun r => (moduleTensorMap (𝟙 (L.pullback f).sheaf)
    (PiExponentSeshadri.PullbackTensor.powIso f L n).hom).val.app (op (f ⁻¹ᵁ U)) r) hp').trans
      (tensor_map_pure_val (Z := X) (𝟙 (L.pullback f).sheaf)
        (PiExponentSeshadri.PullbackTensor.powIso f L n).hom _ _ _)

theorem twist_structureMap_power (n : ℕ) :
    (moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f) ≫
        (powerProjectionIso f L n).hom =
      (moduleTwistUnitIso L n).hom ≫ powerUnit f L n := by
  induction n with
  | zero =>
    change PiExponentSeshadri.IdealModule.structureMap f =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y) ≫
        (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom
    exact (pullbackUnit_adjunction f).symm
  | succ n ih =>
    apply PiExponentSeshadri.TensorPure.hom_ext
    intro U m s
    change (powerProjectionIso f L (n+1)).hom.val.app (op U)
      ((moduleTensorMap ((moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f))
        (𝟙 L.sheaf)).val.app (op U) (pure _ L.sheaf U m s)) =
      (powerUnit f L (n+1)).val.app (op U)
        ((moduleTensorComm (L.pow n).sheaf L.sheaf).hom.val.app (op U)
          ((moduleTensorMap (moduleTwistUnitIso L n).hom (𝟙 L.sheaf)).val.app (op U)
            (pure _ L.sheaf U m s)))
    have h1 := tensor_map_pure_val (Z := Y)
      ((moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f)) (𝟙 L.sheaf) U m s
    have h2 := powerProjectionIso_succ_pure f L n U
      (((moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f)).val.app (op U) m) s
    have h3 := tensor_map_pure_val (Z := Y) (moduleTwistUnitIso L n).hom (𝟙 L.sheaf) U m s
    have h4 := tensor_comm_pure_val (L.pow n).sheaf L.sheaf U
      ((moduleTwistUnitIso L n).hom.val.app (op U) m) s
    have h5 := powerUnit_succ_pure f L n U s ((moduleTwistUnitIso L n).hom.val.app (op U) m)
    have hleft := (congrArg (fun r => (powerProjectionIso f L (n+1)).hom.val.app (op U) r) h1).trans h2
    have hright := (congrArg (fun r => (powerUnit f L (n+1)).val.app (op U) r)
      ((congrArg (fun r => (moduleTensorComm (L.pow n).sheaf L.sheaf).hom.val.app (op U) r) h3).trans h4)).trans h5
    exact hleft.trans ((congrArg (fun r => pure (L.pullback f).sheaf ((L.pullback f).pow n).sheaf
      (f ⁻¹ᵁ U) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf).val.app (op U) s) r)
      (congrArg (fun q => q.val.app (op U) m) ih)).trans hright.symm)

theorem power_restriction_eq (n : ℕ) :
    (moduleTwistUnitIso L n).inv ≫
      (moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f) ≫
      (ProjectionFormula.twistIso f (O X) L n).inv ≫
      (Scheme.Modules.pushforward f).map (moduleTwistUnitIso (L.pullback f) n).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (L.pow n).sheaf ≫
      (Scheme.Modules.pushforward f).map (PiExponentSeshadri.PullbackTensor.powIso f L n).hom := by
  change (moduleTwistUnitIso L n).inv ≫
    ((moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f) ≫
      (powerProjectionIso f L n).hom) = powerUnit f L n
  exact (congrArg (fun q => (moduleTwistUnitIso L n).inv ≫ q)
    (twist_structureMap_power f L n)).trans
      ((moduleTwistUnitIso L n).inv_hom_id_assoc (powerUnit f L n))

theorem push_pullbackSection {M : Y.Modules} (s : O Y ⟶ M) :
    PiExponentSeshadri.IdealModule.structureMap f ≫
      (Scheme.Modules.pushforward f).map (pullbackSection f s) =
      s ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M := by
  have hu : PiExponentSeshadri.IdealModule.structureMap f =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y) ≫
        (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom :=
    (pullbackUnit_adjunction f).symm
  let F := Scheme.Modules.pushforward f
  let P := Scheme.Modules.pullback f
  let e := pullbackUnitIso f
  have h := (F.map_comp e.hom (e.inv ≫ P.map s)).symm.trans
    (congrArg F.map (e.hom_inv_id_assoc (P.map s)))
  calc
    _ = ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y) ≫
        F.map e.hom) ≫ F.map (e.inv ≫ P.map s) :=
      congrArg (fun q : O Y ⟶ F.obj (O X) => q ≫ F.map (pullbackSection f s)) hu
    _ = (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y) ≫ F.map (P.map s) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun q => (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y) ≫ q) h)
    _ = _ := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality s).symm

theorem section_restriction_eq (n : ℕ) (s : O Y ⟶ (L.pow n).sheaf) :
    s ≫ (moduleTwistUnitIso L n).inv ≫
      (moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f) ≫
      (ProjectionFormula.twistIso f (O X) L n).inv ≫
      (Scheme.Modules.pushforward f).map (moduleTwistUnitIso (L.pullback f) n).hom =
    PiExponentSeshadri.IdealModule.structureMap f ≫
      (Scheme.Modules.pushforward f).map (pullbackPowerSection L f n s) := by
  refine (congrArg (fun q => s ≫ q) (power_restriction_eq f L n)).trans ?_
  symm
  simp -congrConsts only [pullbackPowerSection]
  erw [(Scheme.Modules.pushforward f).map_comp (pullbackSection f s)
    (PiExponentSeshadri.PullbackTensor.powIso f L n).hom, ← Category.assoc,
    push_pullbackSection f s, Category.assoc]

end
end PiExponent.ClosedRestrictionTensor

end OAI

end Source038_000

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionExtension
section Source038_001


namespace OAI

namespace PiExponent.ProjectiveSectionExtension
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
open GeometrySupport

variable {X Y : Scheme.{0}}

def quotientPowerRestriction (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ)
    (s : GlobalSections Y (modulePow Y L.sheaf n)) :
    GlobalSections Y ((moduleTwistFunctor L n).obj
      ((Scheme.Modules.pushforward f).obj (structureSheaf X))) :=
  s ≫ (moduleTwistUnitIso L n).inv ≫
    (moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f)

lemma idealModule_isFinitePresentation [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsClosedImmersion f] :
    (PiExponentSeshadri.IdealModule.idealModule f).IsFinitePresentation := by
  let : (PiExponentSeshadri.IdealModule.unit X).IsFinitePresentation :=
    LineBundleCoherent.structureSheaf_isFinitePresentation
  let : (PiExponentSeshadri.IdealModule.unit Y).IsFinitePresentation :=
    LineBundleCoherent.structureSheaf_isFinitePresentation
  let : ((Scheme.Modules.pushforward f).obj
      (PiExponentSeshadri.IdealModule.unit X)).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward f).obj
        (PiExponentSeshadri.IdealModule.unit X))).choose.isQuasicoherent
  exact FiniteGlobalPresentation.kernel_isFinitePresentation
    (PiExponentSeshadri.IdealModule.structureMap f)

theorem quotientPowerRestriction_surjective_of_h1_zero
    (L : LineBundle Y) (f : X ⟶ Y) [IsClosedImmersion f] (n : ℕ)
    (hzero : ∀ x : cohomology
      ((moduleTwistFunctor L n).obj (PiExponentSeshadri.IdealModule.idealModule f)) 1, x = 0) :
    Function.Surjective (quotientPowerRestriction L f n) := by
  let S := ShortComplex.mk (PiExponentSeshadri.IdealModule.inclusion f)
    (PiExponentSeshadri.IdealModule.structureMap f) (kernel.condition _)
  have hS : S.ShortExact := PiExponentSeshadri.IdealModule.closedSequence_exact f
  have hsurj := SerreSectionLifting.globalSections_surjective_of_h1_zero
    (S.map (moduleTwistFunctor L n)) (moduleTwistFunctor_shortExact L n S hS) hzero
  intro s
  obtain ⟨t, ht⟩ := hsurj s
  refine ⟨t ≫ (moduleTwistUnitIso L n).hom, ?_⟩
  change t ≫ (moduleTwistFunctor L n).map
    (PiExponentSeshadri.IdealModule.structureMap f) = s at ht
  change (t ≫ (moduleTwistUnitIso L n).hom) ≫ (moduleTwistUnitIso L n).inv ≫ _ = s
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ht

theorem eventual_projective_quotientPowerRestriction_surjective
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (quotientPowerRestriction (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n) := by
  let := idealModule_isFinitePresentation f
  obtain ⟨N, hN⟩ := ProjectiveO1.serre_vanishing R σ
    (PiExponentSeshadri.IdealModule.idealModule f)
  exact ⟨N, fun n hn => quotientPowerRestriction_surjective_of_h1_zero
    (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n (hN n hn 1 (by decide))⟩

end
end PiExponent.ProjectiveSectionExtension

end OAI

end Source038_001

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionPullback
section Source038_002


namespace OAI

noncomputable section
namespace PiExponent.ProjectiveSectionExtension
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X Y : Scheme.{0}}

def globalPushEquiv (f : X ⟶ Y) (M : X.Modules) :
    GlobalSections X M ≃ GlobalSections Y ((Scheme.Modules.pushforward f).obj M) :=
  Equiv.ofBijective (fun s => PiExponentSeshadri.IdealModule.structureMap f ≫
    (Scheme.Modules.pushforward f).map s)
    (ClosedImmersionSerreTransfer.globalHom_push_bijective f M)

def quotientPowerIso (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ) :
    (moduleTwistFunctor L n).obj ((Scheme.Modules.pushforward f).obj (structureSheaf X)) ≅
      (Scheme.Modules.pushforward f).obj (modulePow X (L.pullback f).sheaf n) :=
  (ProjectionFormula.twistIso f (structureSheaf X) L n).symm ≪≫
    (Scheme.Modules.pushforward f).mapIso (moduleTwistUnitIso (L.pullback f) n)

def quotientSectionsEquiv (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ) :
    GlobalSections Y ((moduleTwistFunctor L n).obj
      ((Scheme.Modules.pushforward f).obj (structureSheaf X))) ≃
    GlobalSections X (modulePow X (L.pullback f).sheaf n) :=
  (Iso.homCongr (Iso.refl (structureSheaf Y)) (quotientPowerIso L f n)).trans
    (globalPushEquiv f _).symm

theorem quotientSectionsEquiv_restriction (L : LineBundle Y) (f : X ⟶ Y)
    (n : ℕ) (s : GlobalSections Y (modulePow Y L.sheaf n)) :
    quotientSectionsEquiv L f n (quotientPowerRestriction L f n s) =
      pullbackPowerSection L f n s := by
  apply (globalPushEquiv f _).injective
  change globalPushEquiv f _ ((globalPushEquiv f _).symm
    (quotientPowerRestriction L f n s ≫ (quotientPowerIso L f n).hom)) = _
  rw [Equiv.apply_symm_apply]
  change (s ≫ (moduleTwistUnitIso L n).inv ≫
    (moduleTwistFunctor L n).map (PiExponentSeshadri.IdealModule.structureMap f)) ≫
      (ProjectionFormula.twistIso f (structureSheaf X) L n).inv ≫
        (Scheme.Modules.pushforward f).map (moduleTwistUnitIso (L.pullback f) n).hom = _
  change _ = PiExponentSeshadri.IdealModule.structureMap f ≫
    (Scheme.Modules.pushforward f).map (pullbackPowerSection L f n s)
  erw [Category.assoc, Category.assoc]
  simpa -congrConsts only [PiExponentSeshadri.Frames.O, structureSheaf,
    PiExponentSeshadri.IdealModule.unit] using! ClosedRestrictionTensor.section_restriction_eq f L n s

theorem eventual_projective_pullbackPowerSection_surjective
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (pullbackPowerSection (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n) := by
  obtain ⟨N, hN⟩ := eventual_projective_quotientPowerRestriction_surjective f
  refine ⟨N, fun n hn t => ?_⟩
  obtain ⟨s, hs⟩ := hN n hn ((quotientSectionsEquiv _ f n).symm t)
  refine ⟨s, ?_⟩
  rw [← quotientSectionsEquiv_restriction, hs, Equiv.apply_symm_apply]

theorem eventual_projective_homogeneous_extension
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n →
      ∀ t : GlobalSections X (modulePow X
        ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f).sheaf n),
      ∃ s : GlobalSections (ProjectiveO1.projectiveSpace R σ)
          (modulePow _ (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf n),
        ∃ p : MvPolynomial.homogeneousSubmodule σ R n,
          pullbackPowerSection (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n s = t ∧
          ∀ i, PiExponentSeshadri.Projective.dehomogenize i p.val =
            ProjectiveO1.globalSectionChartPolynomial n i s := by
  obtain ⟨N, hN⟩ := eventual_projective_pullbackPowerSection_surjective f
  refine ⟨N, fun n hn t => ?_⟩
  obtain ⟨s, hs⟩ := hN n hn t
  obtain ⟨p, hp, _⟩ := ProjectiveO1.globalSection_homogeneous_polynomial n s
  exact ⟨s, p, hs, hp⟩

end PiExponent.ProjectiveSectionExtension
end

end OAI

end Source038_002

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionInterface
section Source038_003


namespace OAI

namespace PiExponent.ProjectiveSectionInterface
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.AffineJetCoefficientInterface

variable {X Y : Scheme.{0}}

def sectionHom (L : LineBundle X) (n : ℕ) :
    Sections L n → GlobalSections X (modulePow X L.sheaf n) := fun s => s

def ofSectionHom (L : LineBundle X) (n : ℕ) :
    GlobalSections X (modulePow X L.sheaf n) → Sections L n := fun s => s

@[simp]
theorem sectionHom_ofSectionHom (L : LineBundle X) (n : ℕ)
    (s : GlobalSections X (modulePow X L.sheaf n)) :
    sectionHom L n (ofSectionHom L n s) = s := rfl

@[simp]
theorem ofSectionHom_sectionHom (L : LineBundle X) (n : ℕ) (s : Sections L n) :
    ofSectionHom L n (sectionHom L n s) = s := rfl

theorem sectionHom_injective (L : LineBundle X) (n : ℕ) :
    Function.Injective (sectionHom L n) := fun _ _ h => h

def pullback (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ) :
    Sections L n → Sections (L.pullback f) n := fun s =>
  ofSectionHom (L.pullback f) n (pullbackPowerSection L f n (sectionHom L n s))

@[simp]
theorem sectionHom_pullback (L : LineBundle Y) (f : X ⟶ Y) (n : ℕ)
    (s : Sections L n) :
    sectionHom (L.pullback f) n (pullback L f n s) =
      pullbackPowerSection L f n (sectionHom L n s) := rfl

attribute [local irreducible] AffineJetCoefficientInterface.Frame
  AffineJetCoefficientInterface.Sections

theorem eventual_homogeneous_extension
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n →
      ∀ s : Sections ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n,
      ∃ t : Sections (ProjectiveO1.lineBundle (R := R) (σ := σ)) n,
      ∃ p : MvPolynomial.homogeneousSubmodule σ R n,
        pullback (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n t = s ∧
        ∀ z, PiExponentSeshadri.Projective.dehomogenize z p.val =
          ProjectiveO1.globalSectionChartPolynomial n z
            (sectionHom (ProjectiveO1.lineBundle (R := R) (σ := σ)) n t) := by
  obtain ⟨N, hN⟩ := ProjectiveSectionExtension.eventual_projective_homogeneous_extension f
  refine ⟨N, fun n hn s => ?_⟩
  obtain ⟨t, p, ht, hp⟩ := hN n hn
    (sectionHom ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n s)
  refine ⟨ofSectionHom (ProjectiveO1.lineBundle (R := R) (σ := σ)) n t, p, ?_, ?_⟩
  · apply sectionHom_injective ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n
    rw [sectionHom_pullback, sectionHom_ofSectionHom, ht]
  · simpa -congrConsts only [sectionHom_ofSectionHom] using hp

end
end PiExponent.ProjectiveSectionInterface

end OAI

end Source038_003

-- Source: OAI.NumberTheory.PiExponent.Jets.AffineJetCoefficientFrame
section Source038_004


namespace OAI

noncomputable section
namespace PiExponent.AffineJetCoefficientFrame
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.AffineJetSupport PiExponent.AffineJetQuotient
variable {X : Scheme}

def untwistPowerFrame (A : LineBundle X) (U : X.Opens)
    (e : A.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) (n : ℕ) :
    (modulePow X A.sheaf n).restrict U.ι ≅ structureSheaf U.toScheme :=
  (Scheme.Modules.restrictFunctor U.ι).mapIso (moduleTwistUnitIso A n).symm ≪≫
    (moduleTwistRestrictFrame A U e n).app (structureSheaf X) ≪≫
    Scheme.Modules.restrictUnitIso U.ι

lemma restrictionSectionsIso_restrict_value {M : X.Modules}
    (s : O X ⟶ M) (U : X.Opens) :
    (restrictionSectionsIso M U).inv (s.app U (1 : Γ(X,U))) =
      (restrictSection U.ι s).app ⊤ (1 : Γ(U.toScheme,⊤)) := by
  have h : (restrictionSectionsIso M U).hom
      ((restrictSection U.ι s).app ⊤ (1 : Γ(U.toScheme,⊤))) =
      s.app U (1 : Γ(X,U)) := openSectionEquiv_restrict s U
  rw [← h]
  exact (restrictionSectionsIso M U).hom_inv_id_apply _

lemma restrictionSectionsIso_unit (U : X.Opens)
    (t : Γ((structureSheaf X).restrict U.ι,⊤)) :
    (restrictionSectionsIso (structureSheaf X) U).hom t =
      U.topIso.hom ((Scheme.Modules.restrictUnitIso U.ι).hom.app ⊤ t) := by
  change U.topIso.hom t = U.topIso.hom ((U.ι.appIso ⊤).hom t)
  rw [U.ι_appIso]
  rfl

theorem globalSectionCoefficient_eq (A : LineBundle X) (n : ℕ) (U : X.affineOpens)
    (e : A.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme)
    (s : GlobalSections X (modulePow X A.sheaf n)) :
    globalSectionCoefficient A n U e s =
      U.1.topIso.hom (coefficient (untwistPowerFrame A U.1 e n)
        (restrictSection U.1.ι s)) := by
  change (restrictionSectionsIso (structureSheaf X) U.1).hom
      (((moduleTwistRestrictFrame A U.1 e n).app (structureSheaf X)).hom.app ⊤
        ((restrictionSectionsIso ((moduleTwistFunctor A n).obj (structureSheaf X)) U.1).inv
          ((s ≫ (moduleTwistUnitIso A n).inv).app U.1 (1 : Γ(X,U.1))))) =
    U.1.topIso.hom ((Scheme.Modules.restrictUnitIso U.1.ι).hom.app ⊤
      (((moduleTwistRestrictFrame A U.1 e n).app (structureSheaf X)).hom.app ⊤
        ((restrictSection U.1.ι (s ≫ (moduleTwistUnitIso A n).inv)).app ⊤
          (1 : Γ(U.1.toScheme,⊤)))))
  exact (congrArg (fun t => (restrictionSectionsIso (structureSheaf X) U.1).hom
      (((moduleTwistRestrictFrame A U.1 e n).app (structureSheaf X)).hom.app ⊤ t))
    (restrictionSectionsIso_restrict_value (s ≫ (moduleTwistUnitIso A n).inv) U.1)).trans
      (restrictionSectionsIso_unit U.1 _)

open PiExponent.ExceptionalAffineChart PiExponent.AffineJetPolynomial
variable {R : Type} [CommRing R]

def polynomialPowerFrame (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (A : LineBundle X) (n : ℕ)
    (e : A.sheaf.restrict (chartOpen j).1.ι ≅ structureSheaf (chartOpen j).1.toScheme) :
    (modulePow X A.sheaf n).restrict j ≅ O (Spec (CommRingCat.of R)) :=
  (Scheme.Modules.restrictFunctorCongr j.isoOpensRange_hom_ι.symm).app _ ≪≫
    (Scheme.Modules.restrictFunctorComp j.isoOpensRange.hom j.opensRange.ι).app _ ≪≫
    restrictFrame j.isoOpensRange.hom (untwistPowerFrame A (chartOpen j).1 e n)

theorem polynomialCoefficient_eq (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (A : LineBundle X) (n : ℕ)
    (e : A.sheaf.restrict (chartOpen j).1.ι ≅ structureSheaf (chartOpen j).1.toScheme)
    (s : GlobalSections X (modulePow X A.sheaf n)) :
    polynomialCoefficient j A n e s =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom
        (coefficient (polynomialPowerFrame j A n e) (restrictSection j s)) := by
  have hframe : coefficient (polynomialPowerFrame j A n e) (restrictSection j s) =
      j.isoOpensRange.hom.appTop (coefficient (untwistPowerFrame A (chartOpen j).1 e n)
        (restrictSection (chartOpen j).1.ι s)) := by
    rw [polynomialPowerFrame, coefficient_transport]
    exact (congrArg (coefficient
      ((Scheme.Modules.restrictFunctorComp j.isoOpensRange.hom j.opensRange.ι).app
        (modulePow X A.sheaf n) ≪≫
          restrictFrame j.isoOpensRange.hom (untwistPowerFrame A (chartOpen j).1 e n)))
      (restrictSection_congr j.isoOpensRange_hom_ι.symm s)).trans
        (coefficient_restrict_comp j.isoOpensRange.hom j.opensRange.ι _ s)
  unfold polynomialCoefficient
  rw [globalSectionCoefficient_eq]
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      (j.isoOpensRange.hom.appTop ((chartOpen j).1.topIso.inv
        ((chartOpen j).1.topIso.hom _))) = _
  rw [(chartOpen j).1.topIso.hom_inv_id_apply]
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom hframe.symm

end PiExponent.AffineJetCoefficientFrame
end

end OAI

end Source038_004

-- Source: OAI.NumberTheory.PiExponent.Polynomials.GlobalPolynomialWeightedBound
section Source038_005


namespace OAI

noncomputable section
namespace PiExponent.GlobalPolynomialWeightedBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.WeightedSliceDegree PiExponent.AffineJetCoefficientInterface

theorem coefficient_bound {X Y : Scheme.{0}} {K ι B : Type}
    [Field K] [CommRing B] (L : LineBundle Y) (f : X ⟶ Y)
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (V : Y.Opens) (g : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ V.toScheme)
    (hg : φ ≫ f = g ≫ V.ι) (n : ℕ)
    (e : (modulePow Y L.sheaf n).restrict V.ι ≅ structureSheaf V.toScheme)
    (E : Γ(Y,V) ≃+* B) (P : (structureSheaf Y ⟶ modulePow Y L.sheaf n) → B)
    (hP : GlobalPolynomialCoefficientLaw.CoefficientLaw V e E P)
    (ev : B →+* MvPolynomial ι K)
    (hev : ∀ q, (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom
      (g.appTop (V.topIso.inv (E.symm q))) = ev q)
    (ρ : ι → ℝ) (r : ℝ) (eTarget : Frame φ (L.pullback f)) (s : Sections L n)
    (hbound : SupportBound ρ r (ev (P s))) :
    SupportBound ρ r (AffineJetCoefficientInterface.coefficient φ (L.pullback f) n eTarget
      (pullbackPowerSection L f n s)) := by
  obtain ⟨F, hF⟩ := GlobalPolynomialCoefficientLaw.exists_power_frame_of_law
    L f φ V g hg n e E P hP ev hev
  erw [AffineJetCoefficientInterface.coefficient_eq,
    AffineJetCoefficientFrame.polynomialCoefficient_eq]
  apply WeightedFrameDegree.coefficient_supportBound ρ r F
  exact Eq.mpr (congrArg (SupportBound ρ r) (hF s)) hbound

end PiExponent.GlobalPolynomialWeightedBound
end

end OAI

end Source038_005

-- Source: OAI.NumberTheory.PiExponent.Polynomials.WeightedHomogeneousSubstitution
section Source038_006


namespace OAI

namespace PiExponent.WeightedHomogeneousSubstitution
noncomputable section
open scoped BigOperators
open MvPolynomial
open WeightedSliceDegree
open PiExponentSeshadri.Projective


variable {σ ι K : Type*}

theorem supportBound_substitution [Field K] (ρ : ι → ℝ) (B : ℝ)
    (a : σ → ι →₀ ℕ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B)
    (n : ℕ) (p : MvPolynomial.homogeneousSubmodule σ K n) :
    SupportBound ρ ((n : ℝ) * B)
      (MvPolynomial.aeval (fun j => MvPolynomial.monomial (a j) (1 : K)) p.val) := by
  classical
  refine supportBound_aeval (fun _ : σ => B) ρ
    (fun j => MvPolynomial.monomial (a j) (1 : K)) ?_ ((n : ℝ) * B) p.val ?_
  · intro j b hb
    have he : b = a j := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
    simpa -congrConsts only [he] using ha j
  · intro b hb
    have hd : b.degree = n := by
      exact (p.property.degree_eq_sum_deg_support hb).symm
    simp -congrConsts only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
      ← Finset.sum_mul, ← Nat.cast_sum, ← Finsupp.degree_apply, hd, le_refl]

theorem dehomogenize_substitution [CommRing K] (a : σ → ι →₀ ℕ)
    (z : σ) (hz : a z = 0) (p : MvPolynomial σ K) :
    MvPolynomial.aeval (fun j : ChartVariables z => MvPolynomial.monomial (a j.val) (1 : K))
      (dehomogenize z p) =
    MvPolynomial.aeval (fun j => MvPolynomial.monomial (a j) (1 : K)) p := by
  classical
  have he :
      (MvPolynomial.aeval (R := K) (fun j : ChartVariables z =>
        MvPolynomial.monomial (a j.val) (1 : K))).toRingHom.comp (dehomogenize (R := K) z) =
      (MvPolynomial.aeval (R := K) (fun j => MvPolynomial.monomial (a j) (1 : K))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp -congrConsts [dehomogenize]
    · intro j
      by_cases hj : j = z
      · subst j
        simp -congrConsts [dehomogenize, hz]
      · simp -congrConsts [dehomogenize, hj]
  exact RingHom.congr_fun he p

theorem admissible_exponent_budget {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
    (j : AdmissibleBlowupGeometry.Index d) :
    Finsupp.weight (fun i => (d.curveDegreeWeights i : ℝ))
      (AdmissibleBlowupGeometry.exponents d j) ≤ (AdmissibleBlowupGeometry.scale d).radius := by
  have hq := (AdmissibleBlowupGeometry.scale d).budget d.curveDegreeWeights_pos j
  have hr : (∑ i, (d.curveDegreeWeights i : ℝ) *
      (AdmissibleBlowupGeometry.exponents d j i : ℝ)) ≤
      (AdmissibleBlowupGeometry.scale d).radius := by
    exact_mod_cast hq
  simpa -congrConsts only [Finsupp.weight_eq_sum, nsmul_eq_mul, mul_comm] using hr

theorem admissible_supportBound {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
    (n : ℕ) (p : MvPolynomial.homogeneousSubmodule (AdmissibleBlowupGeometry.Index d) ℂ n) :
    SupportBound (fun i => (d.curveDegreeWeights i : ℝ))
      ((n : ℝ) * (AdmissibleBlowupGeometry.scale d).radius)
      (MvPolynomial.aeval (fun j =>
        MvPolynomial.monomial (AdmissibleBlowupGeometry.exponents d j) (1 : ℂ)) p.val) :=
  supportBound_substitution _ _ _ (admissible_exponent_budget d) n p

theorem admissible_dehomogenize_substitution {ν Λ D : ℝ}
    (d : AdmissibleParameters ν Λ D)
    (p : MvPolynomial (AdmissibleBlowupGeometry.Index d) ℂ) :
    MvPolynomial.aeval (fun j : ChartVariables (AdmissibleBlowupGeometry.constantIndex d) =>
      MvPolynomial.monomial (AdmissibleBlowupGeometry.exponents d j.val) (1 : ℂ))
      (dehomogenize (AdmissibleBlowupGeometry.constantIndex d) p) =
    MvPolynomial.aeval (fun j =>
      MvPolynomial.monomial (AdmissibleBlowupGeometry.exponents d j) (1 : ℂ)) p :=
  dehomogenize_substitution _ _
    ((AdmissibleBlowupGeometry.scale d).exponents_constant d.curveDegreeWeights_pos) p

end
end PiExponent.WeightedHomogeneousSubstitution

end OAI

end Source038_006

-- Source: OAI.NumberTheory.PiExponent.Approximation.WeightedPullbackDegree
section Source038_007


namespace OAI

noncomputable section
namespace PiExponent.WeightedPullbackDegree
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.Projective
open PiExponent.WeightedCompactification PiExponent.WeightedSliceDegree
open PiExponent.AffineJetPolynomial PiExponent.AffineJetCoefficientFrame
open PiExponent.AffineJetCoefficientInterface
variable {K ι σ : Type} [Field K]
attribute [local irreducible] Frame Sections AffineJetCoefficientInterface.coefficient
  WeightedCompactification.affineChartMap
  AdmissibleBlowupGeometry.affineChart AdmissibleBlowupGeometry.hyperplane
  ProjectiveO1.lineBundle ProjectiveO1.coordinateSection ProjectiveO1.scalars
  ProjectiveO1.coordinateCocycle PiExponentSeshadri.Projective.sectionsMorphism
  PiExponentSeshadri.Projective.CoordinateAtlas.morphism PiExponentSeshadri.Projective.atlasOfFramedSections
  ProjectiveO1.globalSectionChartPolynomial
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.polynomial
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.frame
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.ringEquiv

theorem pullback_supportBound (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (ρ : ι → ℝ) (B : ℝ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B) (n : ℕ)
    (e : Frame (affineChartMap (R := K) a z hz coordinate hcoordinate)
      (lineBundle (R := K) a))
    (s : Sections (ProjectiveO1.lineBundle (R := K) (σ := σ)) n)
    (p : MvPolynomial.homogeneousSubmodule σ K n)
    (hp : dehomogenize z p.val = ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z
      (ProjectiveSectionInterface.sectionHom (ProjectiveO1.lineBundle (R := K) (σ := σ)) n s)) :
    SupportBound ρ ((n : ℝ) * B)
      (AffineJetCoefficientInterface.coefficient (affineChartMap (R := K) a z hz coordinate hcoordinate)
        (lineBundle (R := K) a) n e
        (ProjectiveSectionInterface.pullback (ProjectiveO1.lineBundle (R := K) (σ := σ))
          (projectiveMonomialMap (R := K) a) n s)) := by
  let D := ProjectiveIntrinsicCoefficientLaw.intrinsicData (R := K) (σ := σ)
  let ev : MvPolynomial (ChartVariables z) K →+* MvPolynomial ι K :=
    (MvPolynomial.aeval (R := K) (fun j : ChartVariables z =>
      MvPolynomial.monomial (a j.val) (1 : K))).toRingHom
  have hbound : SupportBound ρ ((n : ℝ) * B) (ev (D.polynomial n z (ProjectiveSectionInterface.sectionHom
      (ProjectiveO1.lineBundle (R := K) (σ := σ)) n s))) := by
    dsimp only [D]
    rw [ProjectiveIntrinsicCoefficientLaw.intrinsic_polynomial]
    rw [← hp]
    change SupportBound ρ ((n : ℝ) * B)
      (MvPolynomial.aeval (fun j : ChartVariables z =>
        MvPolynomial.monomial (a j.val) (1 : K)) (dehomogenize z p.val))
    rw [WeightedHomogeneousSubstitution.dehomogenize_substitution a z hz]
    exact WeightedHomogeneousSubstitution.supportBound_substitution ρ B a ha n p
  exact GlobalPolynomialWeightedBound.coefficient_bound
    (X := Proj (imageGrade (R := K) a)) (Y := D.scheme) (K := K) (ι := ι)
    (B := MvPolynomial (ChartVariables z) K)
    (ProjectiveIntrinsicCoefficientLaw.intrinsicBundle (R := K) (σ := σ))
    (projectiveMonomialMap (R := K) a)
    (affineChartMap (R := K) a z hz coordinate hcoordinate)
    (D.chartOpen z) (WeightedChartRingEvaluation.chartFactor (R := K) a z hz coordinate hcoordinate)
    (WeightedChartRingEvaluation.chartFactor_comp (R := K) a z hz coordinate hcoordinate) n
    (D.frame n z) (D.ringEquiv z) (D.polynomial n z)
    (ProjectiveIntrinsicCoefficientLaw.intrinsic_law (R := K) n z) ev
    (by
      intro q
      dsimp only [D]
      rw [ProjectiveIntrinsicCoefficientLaw.intrinsic_ringEquiv]
      exact WeightedChartRingEvaluation.chartFactor_pullback (R := K) a z hz coordinate hcoordinate q)
    ρ ((n : ℝ) * B) e s hbound

end PiExponent.WeightedPullbackDegree
end

end OAI

end Source038_007

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoefficientBound
section Source038_008


namespace OAI

noncomputable section
namespace PiExponent.ProjectiveCoefficientBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.AffineJetCoefficientInterface PiExponent.WeightedSliceDegree

def EventualBound {X : Scheme} {K ι : Type} [Field K]
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (L : LineBundle X) (ρ : ι → ℝ) (B : ℝ) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ e : Frame φ L, ∀ s : Sections L n,
    SupportBound ρ ((n : ℝ) * B) (AffineJetCoefficientInterface.coefficient φ L n e s)

variable {X : Scheme.{0}} {K ι σ : Type} [Field K] [Fintype σ] [Nonempty σ]

def HomogeneousPullbackBound
    (f : X ⟶ ProjectiveO1.projectiveSpace K σ)
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (ρ : ι → ℝ) (B : ℝ) : Prop :=
  ∀ n, ∀ e : Frame φ ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f),
    ∀ t : Sections (ProjectiveO1.lineBundle (R := K) (σ := σ)) n,
    ∀ p : MvPolynomial.homogeneousSubmodule σ K n,
    (∀ z, dehomogenize z p.val = ProjectiveO1.globalSectionChartPolynomial (R := K) n z
      (ProjectiveSectionInterface.sectionHom (ProjectiveO1.lineBundle (R := K) (σ := σ)) n t)) →
    SupportBound ρ ((n : ℝ) * B)
      (AffineJetCoefficientInterface.coefficient φ
        ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f) n e
        (ProjectiveSectionInterface.pullback (ProjectiveO1.lineBundle (R := K) (σ := σ)) f n t))

theorem eventual_of_homogeneous
    (f : X ⟶ ProjectiveO1.projectiveSpace K σ) [IsClosedImmersion f]
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (ρ : ι → ℝ) (B : ℝ) (h : HomogeneousPullbackBound f φ ρ B) :
    EventualBound φ ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f) ρ B := by
  obtain ⟨N, hN⟩ := ProjectiveSectionInterface.eventual_homogeneous_extension f
  refine ⟨N, fun n hn e s => ?_⟩
  obtain ⟨t, p, ht, hp⟩ := hN n hn s
  rw [← ht]
  exact h n e t p hp

end PiExponent.ProjectiveCoefficientBound
end

end OAI

end Source038_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.WeightedGlobalSectionBound
section Source038_009


namespace OAI

noncomputable section
namespace PiExponent.WeightedGlobalSectionBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.WeightedCompactification PiExponent.WeightedSliceDegree
open PiExponent.AffineJetCoefficientInterface PiExponent.ProjectiveCoefficientBound
variable {K ι σ : Type} [Field K] [Fintype σ]
attribute [local irreducible] Frame Sections AffineJetCoefficientInterface.coefficient
  LineBundle.pullback EventualBound ProjectiveO1.lineBundle
  WeightedCompactification.affineChartMap
  AdmissibleBlowupGeometry.affineChart AdmissibleBlowupGeometry.hyperplane

theorem eventual_supportBound (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (ρ : ι → ℝ) (B : ℝ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B) :
    EventualBound (affineChartMap (R := K) a z hz coordinate hcoordinate)
      (lineBundle (R := K) a) ρ B := by
  let : Nonempty σ := ⟨z⟩
  apply eventual_of_homogeneous (X := Proj (imageGrade (R := K) a))
    (K := K) (ι := ι) (σ := σ) (projectiveMonomialMap (R := K) a)
    (affineChartMap (R := K) a z hz coordinate hcoordinate) ρ B
  intro n e t p hp
  exact WeightedPullbackDegree.pullback_supportBound (K := K) (ι := ι) (σ := σ)
    a z hz coordinate hcoordinate ρ B ha n e t p (hp z)

theorem eventual_admissible_supportBound {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D) :
    EventualBound (AdmissibleBlowupGeometry.affineChart d) (AdmissibleBlowupGeometry.hyperplane d)
      (fun i => (d.curveDegreeWeights i : ℝ)) (AdmissibleBlowupGeometry.scale d).radius := by
  unfold AdmissibleBlowupGeometry.affineChart AdmissibleBlowupGeometry.hyperplane
  exact eventual_supportBound (K := ℂ) (ι := Fin (d.m+1))
    (σ := AdmissibleBlowupGeometry.Index d) (AdmissibleBlowupGeometry.exponents d)
    (AdmissibleBlowupGeometry.constantIndex d)
    ((AdmissibleBlowupGeometry.scale d).exponents_constant d.curveDegreeWeights_pos)
    (AdmissibleBlowupGeometry.coordinateIndex d)
    ((AdmissibleBlowupGeometry.scale d).exponents_coordinate d.curveDegreeWeights_pos)
    (fun i => (d.curveDegreeWeights i : ℝ)) (AdmissibleBlowupGeometry.scale d).radius
    (WeightedHomogeneousSubstitution.admissible_exponent_budget d)

end PiExponent.WeightedGlobalSectionBound
end

end OAI

end Source038_009

-- Source: OAI.NumberTheory.PiExponent.Jets.JetPowerIdealCoprime
section Source038_010


namespace OAI

noncomputable section
namespace PiExponent.JetPowerIdealCoprime
open MvPolynomial CompactJetPolynomial

variable {k : Type*} [Field k] {m : ℕ}

theorem pointIdeal_injective {σ : Type*} :
    Function.Injective (WeightedBezout.pointIdeal (k := k) (σ := σ)) := by
  intro a b hab
  funext i
  have hx : X i - C (a i) ∈ WeightedBezout.pointIdeal b := by
    rw [← hab]
    simp -congrConsts
  have hzero := (WeightedBezout.mem_pointIdeal b _).mp hx
  have hz : b i - a i = 0 := by simpa -congrConsts using hzero
  exact (sub_eq_zero.mp hz).symm

theorem center_pointIdeal_injective :
    Function.Injective (fun c : Fin m → k => WeightedBezout.pointIdeal (center c)) := by
  intro a b hab
  have h := pointIdeal_injective hab
  funext i
  exact congrFun h i.succ

theorem powerIdeal_pairwise_isCoprime {J : Type*}
    (c : J → Fin m → k) (hc : Function.Injective c)
    (G : Fin m → Polynomial k) (hG : ∀ i, (G i).eval 0 = 0)
    (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) :
    Pairwise (fun i j => IsCoprime (powerIdeal (c i) G e) (powerIdeal (c j) G e)) := by
  intro i j hij
  have hp : IsCoprime (WeightedBezout.pointIdeal (center (c i)))
      (WeightedBezout.pointIdeal (center (c j))) := by
    apply Ideal.isCoprime_of_isMaximal
    intro heq
    exact hij (hc (center_pointIdeal_injective heq))
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.radical_eq_top.mp
  rw [Ideal.radical_sup, radical_powerIdeal (c i) G hG e he,
    radical_powerIdeal (c j) G hG e he, hp.sup_eq, Ideal.radical_top]

theorem powerIdeal_pow_pairwise_isCoprime {J : Type*}
    (c : J → Fin m → k) (hc : Function.Injective c)
    (G : Fin m → Polynomial k) (hG : ∀ i, (G i).eval 0 = 0)
    (e : Fin (m+1) → ℕ) (he : ∀ i, 0 < e i) (n : ℕ) :
    Pairwise (fun i j => IsCoprime (powerIdeal (c i) G e ^ n) (powerIdeal (c j) G e ^ n)) := by
  intro i j hij
  exact (powerIdeal_pairwise_isCoprime c hc G hG e he hij).pow

end PiExponent.JetPowerIdealCoprime

end

end OAI

end Source038_010

-- Source: OAI.NumberTheory.PiExponent.Jets.AffineJetPackets
section Source038_011


namespace OAI

noncomputable section
namespace PiExponent.AffineJetPackets
open CompactJetPolynomial
open scoped BigOperators

variable {m : ℕ}

theorem formalJet_packet_eq_of_sub_mem_pow
    (c : Fin m → ℂ) (T : Fin m → ℕ) (e : Fin (m+1) → ℕ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (P Q : PiExponentApprox.FramePolynomial m)
    (hPQ : P - Q ∈ powerIdeal c (logPolynomials T) e ^ n) :
    JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet c P) =
      JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet c Q) := by
  apply (FormalLogTruncation.rationalCoefficientPacket_eq_iff v hv (n * R) _ _).mpr
  simpa -congrConsts only [map_sub] using formalJet_mem_weighted_of_mem_pow c T e v hv hT R he n
    (P - Q) hPQ

theorem formalJet_packets_surjective {J : Type*} [Fintype J]
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (hepos : ∀ i, 0 < e i)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ) :
    Function.Surjective (fun P : PiExponentApprox.FramePolynomial m => fun j =>
      JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet (c j) P)) := by
  classical
  intro packets
  choose P hP using fun j => AlgebraicJetPackets.formalJet_packet_surjective (c j)
    v hv (n * R) (packets j)
  have hcop := JetPowerIdealCoprime.powerIdeal_pow_pairwise_isCoprime c hc
    (logPolynomials T) (logPolynomials_eval_zero T) e hepos n
  obtain ⟨Q, hQ⟩ := Ideal.exists_forall_sub_mem_ideal hcop P
  refine ⟨Q, ?_⟩
  funext j
  exact (formalJet_packet_eq_of_sub_mem_pow (c j) T e v (fun i => (hv i).le)
    hT R he n Q (P j) (hQ j)).trans (hP j)

theorem packets_surjective_of_polynomialIdeal_quotient {α J : Type*} [Fintype J]
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (hepos : ∀ i, 0 < e i)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (f : α → PiExponentApprox.FramePolynomial m)
    (hf : Function.Surjective (fun a =>
      Ideal.Quotient.mk (CompactLogJetIdeal.polynomialIdeal c T e ^ n) (f a))) :
    Function.Surjective (fun a j =>
      JetGeometry.rationalCoefficientPacket v (n * R) (FormalLogJet.formalJet (c j) (f a))) := by
  intro packets
  obtain ⟨P, hP⟩ := formalJet_packets_surjective c hc T e hepos v hv hT R he n packets
  obtain ⟨a, ha⟩ := hf (Ideal.Quotient.mk _ P)
  have hdiff : f a - P ∈ CompactLogJetIdeal.polynomialIdeal c T e ^ n :=
    Ideal.Quotient.eq.mp ha
  refine ⟨a, ?_⟩
  funext j
  exact (formalJet_packet_eq_of_sub_mem_pow (c j) T e v (fun i => (hv i).le)
    hT R he n (f a) P (CompactLogJetIdeal.polynomialIdeal_pow_le c T e n j hdiff)).trans
      (congrFun hP j)

end PiExponent.AffineJetPackets

end

end OAI

end Source038_011

-- Source: OAI.NumberTheory.PiExponent.Jets.AffineJetFramedPackets
section Source038_012


namespace OAI

noncomputable section
namespace PiExponent.AffineJetFramedPackets
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealPullback
open PiExponent.AffineJetCoefficientInterface PiExponent.BlowupJetSurjectivity
variable {X : Scheme} {m : ℕ} {J : Type} [Fintype J]

theorem surjective_of_jetRestriction
    (c : J → Fin m → ℂ) (hc : Function.Injective c)
    (T : Fin m → ℕ) (e : Fin (m+1) → ℕ) (hepos : ∀ i, 0 < e i)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i)
    (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (R : ℚ) (he : ∀ i, R ≤ (e i : ℚ) * v i) (n : ℕ)
    (j : Spec (CommRingCat.of (PiExponentApprox.FramePolynomial m)) ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (A : LineBundle X) (frame : Frame j A)
    (hI : I.comap j = specIdeal (CompactLogJetIdeal.polynomialIdeal c T e))
    (hs : ((I^n).support : Set X) ⊆ j.opensRange)
    (hjet : Function.Surjective (jetRestriction I A n)) :
    Function.Surjective (fun s : Sections A n => fun k =>
      JetGeometry.rationalCoefficientPacket v (n * R)
        (FormalLogJet.formalJet (c k) (coefficient j A n frame s))) := by
  apply AffineJetPackets.packets_surjective_of_polynomialIdeal_quotient c hc T e hepos
    v hv hT R he n (coefficient j A n frame)
  exact AffineJetPolynomial.polynomialQuotient_surjective_of_jetRestriction
    I A n j frame (CompactLogJetIdeal.polynomialIdeal c T e) hI hs hjet

end PiExponent.AffineJetFramedPackets
end

end OAI

end Source038_012

-- Source: OAI.NumberTheory.PiExponent.Jets.AdmissibleJetPackets
section Source038_013


namespace OAI

noncomputable section
namespace PiExponent.AdmissibleJetPackets
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry
open PiExponent.BlowupJetSurjectivity PiExponent.ExceptionalAffineChart
attribute [local irreducible] AdmissibleBlowupGeometry.affineChart AdmissibleBlowupGeometry.hyperplane
  AdmissibleBlowupGeometry.centerIdeal
  AffineJetCoefficientInterface.Frame AffineJetCoefficientInterface.Sections
  AffineJetCoefficientInterface.coefficient
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)

abbrev affineOpen := chartOpen (affineChart d)

def sectionPolynomial (n : ℕ)
    (e : AffineJetCoefficientInterface.Frame (affineChart d) (hyperplane d)) :
    AffineJetCoefficientInterface.Sections (hyperplane d) n → PiExponentApprox.FramePolynomial d.m :=
  AffineJetCoefficientInterface.coefficient (affineChart d) (hyperplane d) n e

theorem formalPackets_surjective_of_jetRestriction (n : ℕ)
    (e : AffineJetCoefficientInterface.Frame (affineChart d) (hyperplane d))
    (hjet : Function.Surjective (jetRestriction (centerIdeal d) (hyperplane d) n)) :
    Function.Surjective (fun s j =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights (n * (scale d).radius)
        (FormalLogJet.formalJet (d.curveCenters j) (sectionPolynomial d n e s))) := by
  have hc : Function.Injective d.curveCenters := by
    let i : Fin d.m := ⟨0, by have := d.m_pos; omega⟩
    intro j k h
    exact d.curveCenters_injective i (congrFun h i)
  have he : ∀ i, (scale d).radius ≤ ((scale d).jetPowers i : ℚ) * d.curveJetWeights i := by
    intro i
    rw [mul_comm, (scale d).jetPowers_eq]
  have hs : (((centerIdeal d)^n).support : Set (compactification d)) ⊆
      (affineChart d).opensRange := by
    cases n with
    | zero => simp -congrConsts
    | succ n => simpa -congrConsts using centerIdeal_support_subset_chart d
  exact AffineJetFramedPackets.surjective_of_jetRestriction d.curveCenters hc
    (logCutoff d) (scale d).jetPowers (scale d).jetPowers_pos
    d.curveJetWeights d.curveJetWeights_pos (fun i => (logCutoff_strict d i).le)
    (scale d).radius he n (affineChart d) (centerIdeal d) (hyperplane d) e
    (centerIdeal_restrict d) hs hjet

end PiExponent.AdmissibleJetPackets
end

end OAI

end Source038_013

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CechExtFinite
section Source038_014


namespace OAI

namespace PiExponent.GeometrySupport.CechExtFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Abelian
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
variable {X : Scheme.{0}} {J : Type} (U : J → X.Opens)
variable {K : Type*} [Field K] (ρ : K →+* Γ(X,⊤))

private abbrev opPacked_Source038_014_schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V

attribute [local instance] PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme'

def ActualExt (_ρ : K →+* Γ(X,⊤)) (A M : X.Modules) (q : ℕ) : Type 1 := Ext.{1} A M q

instance (A M : X.Modules) (q : ℕ) : AddCommGroup (ActualExt ρ A M q) :=
  inferInstanceAs (AddCommGroup (Ext.{1} A M q))

instance globalModule (A M : X.Modules) (q : ℕ) :
    Module Γ(X,⊤) (ActualExt ρ A M q) :=
  inferInstanceAs (Module Γ(X,⊤) (Ext.{1} A M q))

instance scalarModule (A M : X.Modules) (q : ℕ) : Module K (ActualExt ρ A M q) :=
  Module.compHom _ ρ

def connecting (A : X.Modules) (S : ShortComplex X.Modules) (hS : S.ShortExact) (q : ℕ) :
    ActualExt ρ A S.X₃ q →ₗ[K] ActualExt ρ A S.X₁ (q+1) where
  toFun x := Ext.comp x hS.extClass rfl
  map_add' x y := Ext.add_comp x y hS.extClass rfl
  map_smul' a x := by
    change Ext.comp ((ρ a) • (show Ext.{1} A S.X₃ q from x)) hS.extClass rfl =
      (ρ a) • Ext.comp x hS.extClass rfl
    exact Ext.smul_comp (C := X.Modules) (R := Γ(X, ⊤)) x hS.extClass rfl (ρ a)

lemma connecting_surjective (A : X.Modules) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ) :
    Function.Surjective (connecting ρ A S hS q) := by
  intro x
  exact Ext.covariant_sequence_exact₁ A hS x (Ext.eq_zero_of_injective _) rfl

def LocallyAcyclic (M : X.Modules) : Prop :=
  ∀ (q : ℕ) (t : Fin (q+1) → J) (k : ℕ)
    (x : Ext.{1} (opPacked_Source038_014_schemeFreeOpen (CechHigher.intersection U t)) M (k+1)), x = 0

lemma locallyAcyclic_quotient (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Injective S.X₂] (hlocal : LocallyAcyclic U S.X₁) : LocallyAcyclic U S.X₃ := by
  intro q t k y
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃
    (opPacked_Source038_014_schemeFreeOpen (CechHigher.intersection U t)) hS y
    (n₁ := k+2) rfl (hlocal q t (k+1) _)
  rw [Ext.eq_zero_of_injective z, Ext.zero_comp] at hz
  exact hz.symm

open CechLinear

def descent (S : ShortComplex X.Modules) [Injective S.X₂] (q : ℕ) :
    cycles U ρ S.X₁ (q+1) →ₗ[K] cycles U ρ S.X₃ q :=
  ((mapLinear U ρ S.g q).comp
    ((primitive U ρ S.X₂ q).comp (mapCycles U ρ S.f (q+1)))).codRestrict
      (cycles U ρ S.X₃ q) (fun a => by
        change differentialLinear U ρ S.X₃ q
          (mapLinear U ρ S.g q (primitive U ρ S.X₂ q (mapCycles U ρ S.f (q + 1) a))) = 0
        refine (mapLinear_differential U ρ S.g q _).symm.trans ?_
        refine (congrArg (mapLinear U ρ S.g (q + 1))
          (primitive_spec U ρ S.X₂ q (mapCycles U ρ S.f (q + 1) a))).trans ?_
        change mapLinear U ρ S.g (q + 1) (mapLinear U ρ S.f (q + 1) a.val) = 0
        rw [← LinearMap.comp_apply, ← mapLinear_comp, S.zero, mapLinear_zero]
        rfl)


lemma descent_lift (S : ShortComplex X.Modules) [Injective S.X₂] (q : ℕ)
    (a : cycles U ρ S.X₁ (q+1)) (b : Cochain U ρ S.X₂ q)
    (c : cycles U ρ S.X₃ q)
    (hdb : differentialLinear U ρ S.X₂ q b = mapLinear U ρ S.f (q+1) a.val)
    (hbg : mapLinear U ρ S.g q b = c.val) :
    ∃ z : cycles U ρ S.X₂ q, descent U ρ S q a - c = mapCycles U ρ S.g q z := by
  let β := primitive U ρ S.X₂ q (mapCycles U ρ S.f (q+1) a)
  have hβ : differentialLinear U ρ S.X₂ q β = mapLinear U ρ S.f (q+1) a.val :=
    primitive_spec U ρ S.X₂ q (mapCycles U ρ S.f (q+1) a)
  let z : cycles U ρ S.X₂ q := ⟨β-b, by
    change differentialLinear U ρ S.X₂ q (β-b) = 0
    rw [map_sub, hβ, hdb, sub_self]⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  change mapLinear U ρ S.g q β - c.val = mapLinear U ρ S.g q (β-b)
  rw [map_sub, hbg]

def comparisonStep (A : X.Modules) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ)
    (F : cycles U ρ S.X₃ q →ₗ[K] ActualExt ρ A S.X₃ q) :
    cycles U ρ S.X₁ (q+1) →ₗ[K] ActualExt ρ A S.X₁ (q+1) :=
  (connecting ρ A S hS q).comp (F.comp (descent U ρ S q))

lemma comparisonStep_surjective (V : X.Opens) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ)
    (hlocal : LocallyAcyclic U S.X₁)
    (F : cycles U ρ S.X₃ q →ₗ[K] ActualExt ρ (opPacked_Source038_014_schemeFreeOpen V) S.X₃ q)
    (hF : Function.Surjective F)
    (hmiddle : ∀ z : cycles U ρ S.X₂ q,
      connecting ρ (opPacked_Source038_014_schemeFreeOpen V) S hS q (F (mapCycles U ρ S.g q z)) = 0) :
    Function.Surjective (comparisonStep U ρ (opPacked_Source038_014_schemeFreeOpen V) S hS q F) := by
  intro x
  obtain ⟨y, hy⟩ := connecting_surjective ρ (opPacked_Source038_014_schemeFreeOpen V) S hS q x
  obtain ⟨c, hc⟩ := hF y
  obtain ⟨b,a,hb,ha,had⟩ := CechHigher.connecting_cocycle X.ringCatSheaf U S hS
    (fun t z => hlocal q t 0 z) c.val c.property
  let a' : cycles U ρ S.X₁ (q+1) := ⟨a,had⟩
  obtain ⟨z,hz⟩ := descent_lift U ρ S q a' b c ha.symm hb
  let H := (connecting ρ (opPacked_Source038_014_schemeFreeOpen V) S hS q).comp F
  have he : H (descent U ρ S q a') = H c := by
    apply sub_eq_zero.mp
    rw [← H.map_sub, hz]
    exact hmiddle z
  refine ⟨a', ?_⟩
  change H (descent U ρ S q a') = x
  rw [he]
  change connecting ρ (opPacked_Source038_014_schemeFreeOpen V) S hS q (F c) = x
  rw [hc,hy]

lemma comparisonStep_boundary (A : X.Modules) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ)
    (F : cycles U ρ S.X₃ q →ₗ[K] ActualExt ρ A S.X₃ q)
    (hmiddle : ∀ z : cycles U ρ S.X₂ q,
      connecting ρ A S hS q (F (mapCycles U ρ S.g q z)) = 0)
    (b : Cochain U ρ S.X₁ q) :
    comparisonStep U ρ A S hS q F (boundaryToCycles U ρ S.X₁ q b) = 0 := by
  have hdb : differentialLinear U ρ S.X₂ q (mapLinear U ρ S.f q b) =
      mapLinear U ρ S.f (q+1) (boundaryToCycles U ρ S.X₁ q b).val :=
    (mapLinear_differential U ρ S.f q b).symm
  have hbg : mapLinear U ρ S.g q (mapLinear U ρ S.f q b) =
      (0 : cycles U ρ S.X₃ q).val := by
    rw [← LinearMap.comp_apply, ← mapLinear_comp, S.zero, mapLinear_zero]
    rfl
  obtain ⟨z,hz⟩ := descent_lift U ρ S q (boundaryToCycles U ρ S.X₁ q b)
    (mapLinear U ρ S.f q b) 0 hdb hbg
  rw [sub_zero] at hz
  change connecting ρ A S hS q (F (descent U ρ S q (boundaryToCycles U ρ S.X₁ q b))) = 0
  rw [hz]
  exact hmiddle z

def mkZeroLinear (A M : X.Modules) :
    letI : Module Γ(X,⊤) (A ⟶ M) := sheafHomModule X A M
    letI := Module.compHom (A ⟶ M) ρ
    (A ⟶ M) →ₗ[K] ActualExt ρ A M 0 := by
  letI : Module Γ(X,⊤) (A ⟶ M) := sheafHomModule X A M
  letI := Module.compHom (A ⟶ M) ρ
  refine {
    toFun := Ext.mk₀
    map_add' := Ext.mk₀_add
    map_smul' := ?_ }
  intro r f
  change Ext.mk₀ ((ρ r) • f) = (ρ r) • (show Ext.{1} A M 0 from Ext.mk₀ f)
  exact Ext.mk₀_smul (C := X.Modules) (R := Γ(X,⊤)) (X := A) (Y := M) (ρ r) f

@[simp] theorem mkZeroLinear_apply (A M : X.Modules) (f : A ⟶ M) :
    mkZeroLinear ρ A M f = Ext.mk₀ f := rfl

def zeroComparison (M : X.Modules) (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) :
    cycles U ρ M 0 →ₗ[K] ActualExt ρ (opPacked_Source038_014_schemeFreeOpen V) M 0 := by
  letI : Module Γ(X,⊤) (opPacked_Source038_014_schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
  letI := Module.compHom (opPacked_Source038_014_schemeFreeOpen V ⟶ M) ρ
  exact (mkZeroLinear ρ (opPacked_Source038_014_schemeFreeOpen V) M).comp
    (CechZero.sectionsEquiv U ρ M V hUV hcover).symm.toLinearMap

lemma zeroComparison_surjective (M : X.Modules) (V : X.Opens)
    (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i) :
    Function.Surjective (zeroComparison U ρ M V hUV hcover) := by
  intro x
  obtain ⟨f,hf⟩ := (Ext.mk₀_bijective (opPacked_Source038_014_schemeFreeOpen V) M).surjective x
  refine ⟨CechZero.sectionsEquiv U ρ M V hUV hcover f, ?_⟩
  change Ext.mk₀ ((CechZero.sectionsEquiv U ρ M V hUV hcover).symm
    (CechZero.sectionsEquiv U ρ M V hUV hcover f)) = x
  rw [LinearEquiv.symm_apply_apply,hf]

lemma zeroComparison_middle (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (z : cycles U ρ S.X₂ 0) :
    connecting ρ (opPacked_Source038_014_schemeFreeOpen V) S hS 0
      (zeroComparison U ρ S.X₃ V hUV hcover (mapCycles U ρ S.g 0 z)) = 0 := by
  change Ext.comp (Ext.mk₀ ((CechZero.sectionsEquiv U ρ S.X₃ V hUV hcover).symm
    (mapCycles U ρ S.g 0 z))) hS.extClass rfl = 0
  rw [CechZero.sectionsEquiv_symm_mapCycles, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

theorem exists_comparison (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (n : ℕ) (M : X.Modules)
    (hlocal : LocallyAcyclic U M) :
    ∃ F : cycles U ρ M (n+1) →ₗ[K] ActualExt ρ (opPacked_Source038_014_schemeFreeOpen V) M (n+1),
      Function.Surjective F ∧ ∀ b : Cochain U ρ M n, F (boundaryToCycles U ρ M n b) = 0 := by
  let : EnoughInjectives X.Modules := PiExponentSeshadri.ModuleGrothendieck.enoughInjectives X.ringCatSheaf
  induction n generalizing M with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    let F := zeroComparison U ρ S.X₃ V hUV hcover
    have hmid := zeroComparison_middle U ρ V hUV hcover S hS
    exact ⟨comparisonStep U ρ (opPacked_Source038_014_schemeFreeOpen V) S hS 0 F,
      comparisonStep_surjective U ρ V S hS 0 hlocal F
        (zeroComparison_surjective U ρ S.X₃ V hUV hcover) hmid,
      comparisonStep_boundary U ρ (opPacked_Source038_014_schemeFreeOpen V) S hS 0 F hmid⟩
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨F,hF,hFb⟩ := ih S.X₃ (locallyAcyclic_quotient U S hS hlocal)
    have hmid (z : cycles U ρ S.X₂ (n+1)) :
        connecting ρ (opPacked_Source038_014_schemeFreeOpen V) S hS (n+1)
          (F (mapCycles U ρ S.g (n+1) z)) = 0 := by
      obtain ⟨b,rfl⟩ := boundaryToCycles_surjective U ρ S.X₂ n z
      rw [mapCycles_boundary,hFb,map_zero]
    exact ⟨comparisonStep U ρ (opPacked_Source038_014_schemeFreeOpen V) S hS (n+1) F,
      comparisonStep_surjective U ρ V S hS (n+1) hlocal F hF hmid,
      comparisonStep_boundary U ρ (opPacked_Source038_014_schemeFreeOpen V) S hS (n+1) F hmid⟩

def sourceIso {A B : X.Modules} (e : A ≅ B) (M : X.Modules) (q : ℕ) :
    ActualExt ρ A M q ≃ₗ[K] ActualExt ρ B M q where
  toFun x := (Ext.mk₀ e.inv).comp x (zero_add q)
  invFun x := (Ext.mk₀ e.hom).comp x (zero_add q)
  left_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp (show Ext.{1} A M q from x) (zero_add q)) (zero_add q) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp (show Ext.{1} B M q from x) (zero_add q)) (zero_add q) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  map_add' x y := Ext.comp_add _ x y _
  map_smul' a x := by
    change (Ext.mk₀ e.inv).comp ((ρ a) • (show Ext.{1} A M q from x)) _ =
      (ρ a) • (Ext.mk₀ e.inv).comp x _
    exact Ext.comp_smul (C := X.Modules) (R := Γ(X, ⊤)) (Ext.mk₀ e.inv) x (zero_add q) (ρ a)

theorem affine_exists_comparison [IsNoetherian X] (hcover : ⊤ ≤ ⨆ i, U i)
    (M : X.Modules) [M.IsQuasicoherent]
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → J), IsAffineOpen (CechHigher.intersection U t))
    (n : ℕ) :
    ∃ F : cycles U ρ M (n+1) →ₗ[K] ActualExt ρ (structureSheaf X) M (n+1),
      Function.Surjective F ∧ ∀ b : Cochain U ρ M n, F (boundaryToCycles U ρ M n b) = 0 := by
  obtain ⟨F,hF,hFb⟩ := exists_comparison U ρ ⊤ (fun _ => le_top) hcover n M
    (fun q t k y => PiExponentSeshadri.FiniteCoverCohomology.affine_open_ext_zero
      (CechHigher.intersection U t) (haffine q t) M k y)
  let e := sourceIso (X := X) ρ (A := opPacked_Source038_014_schemeFreeOpen ⊤) (B := structureSheaf X)
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf) M (n+1)
  refine ⟨e.toLinearMap.comp F, e.surjective.comp hF, ?_⟩
  intro b
  change e (F (boundaryToCycles U ρ M n b)) = 0
  rw [hFb,map_zero]

end
end PiExponent.GeometrySupport.CechExtFinite

end OAI

end Source038_014

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveMonomialFinite
section Source038_015


namespace OAI

namespace PiExponent.ProjectiveMonomialFinite
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open ProjectiveMonomialCech ProjectiveMonomialCechHigher

variable {ι K : Type*} [Fintype ι]

def AllNegative {d : ℤ} (a : Monomial ι d) : Prop := ∀ i, a.val i < 0

theorem allNegative_coordinate_bounds {d : ℤ} {a : Monomial ι d}
    (ha : AllNegative a) (i : ι) : d ≤ a.val i ∧ a.val i ≤ 0 := by
  classical
  refine ⟨?_, le_of_lt (ha i)⟩
  calc
    d = ∑ j, a.val j := a.property.symm
    _ ≤ a.val i := by
      calc
        (∑ j, a.val j) ≤ ∑ j, if j = i then a.val i else 0 := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs with h
          · subst j; exact le_rfl
          · exact (ha j).le
        _ = a.val i := by simp -congrConsts

instance allNegative_finite (d : ℤ) : Finite {a : Monomial ι d // AllNegative a} := by
  let f : {a : Monomial ι d // AllNegative a} → (ι → Set.Icc d 0) :=
    fun a i => ⟨a.val.val i, allNegative_coordinate_bounds a.property i⟩
  exact Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i))

instance allNonnegative_finite (d : ℤ) :
    Finite {a : Monomial ι d // ∀ i, 0 ≤ a.val i} := by
  classical
  have hb (a : Monomial ι d) (ha : ∀ i, 0 ≤ a.val i) (i : ι) :
      a.val i ∈ Set.Icc 0 d := by
    refine ⟨ha i, ?_⟩
    calc
      a.val i ≤ ∑ j, a.val j := Finset.single_le_sum (fun j _ => ha j) (by simp -congrConsts)
      _ = d := a.property
  let f : {a : Monomial ι d // ∀ i, 0 ≤ a.val i} → (ι → Set.Icc 0 d) :=
    fun a i => ⟨a.val.val i, hb a.val a.property i⟩
  exact Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i))

instance monomial_subsingleton [Subsingleton ι] (d : ℤ) : Subsingleton (Monomial ι d) := by
  classical
  constructor
  intro a b
  apply Subtype.ext
  funext i
  have hi : (Finset.univ : Finset ι) = {i} := by
    ext j
    simp -congrConsts [Subsingleton.elim j i]
  have ha : a.val i = d := by simpa -congrConsts only [hi, Finset.sum_singleton] using a.property
  have hb : b.val i = d := by simpa -congrConsts only [hi, Finset.sum_singleton] using b.property
  exact ha.trans hb.symm

variable [AddCommGroup K]

def filterCochain {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) : Cochain ι (Laurent ι K d) q := by
  classical
  exact fun t => (c t).filter p

@[simp] theorem filterCochain_apply {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (t : Fin (q + 1) → ι)
    (a : Monomial ι d) : filterCochain p c t a = if p a then c t a else 0 := by
  classical
  rfl

theorem filterCochain_regular {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (hc : Regular c) :
    Regular (filterCochain p c) := by
  classical
  intro t a ha i hi
  have hn : c t a ≠ 0 := by
    intro hz
    simp -congrConsts [filterCochain_apply, hz] at ha
  exact hc t a hn i hi

theorem differential_filterCochain {d : ℤ} {q : ℕ}
    (p : Monomial ι d → Prop) (c : Cochain ι (Laurent ι K d) q) :
    differential (filterCochain p c) = filterCochain p (differential c) := by
  classical
  funext t
  ext a
  simp -congrConsts only [differential_apply, filterCochain_apply]
  by_cases h : p a
  · simp -congrConsts only [h, ite_true]
  · simp -congrConsts [differential, h]

theorem filterCochain_closed {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (hc : differential c = 0) :
    differential (filterCochain p c) = 0 := by
  rw [differential_filterCochain, hc]
  funext t
  ext a
  simp -congrConsts

theorem exact_of_obstruction_zero {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hclosed : differential c = 0)
    (hzero : ∀ t a, AllNegative a → c t a = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q, Regular b ∧ differential b = c := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
      refine ⟨fun t => isEmptyElim (t 0), ?_, ?_⟩
      · intro t
        exact isEmptyElim (t 0)
      · funext t
        exact isEmptyElim (t 0)
  | inr h =>
      let pivot : Monomial ι d → ι := fun a =>
        if ha : ∃ i, 0 ≤ a.val i then Classical.choose ha else Classical.choice h
      have hpivot (a : Monomial ι d) (ha : ¬ AllNegative a) : 0 ≤ a.val (pivot a) := by
        have hex : ∃ i, 0 ≤ a.val i := by
          simpa -congrConsts only [AllNegative, not_forall, not_lt] using ha
        simp -congrConsts only [pivot, dif_pos hex]
        exact Classical.choose_spec hex
      refine ⟨contraction pivot c, ?_, ?_⟩
      · intro t a ha k hk
        have hn : ¬ AllNegative a := by
          intro hb
          exact ha (hzero (Fin.cons (pivot a) t) a hb)
        obtain ⟨j, hj⟩ := hc (Fin.cons (pivot a) t) a ha k hk
        cases j using Fin.cases with
        | zero =>
            simp -congrConsts only [Fin.cons_zero] at hj
            rw [← hj] at hk
            exact False.elim ((not_lt_of_ge (hpivot a hn)) hk)
        | succ j => exact ⟨j, by simpa -congrConsts only [Fin.cons_succ] using hj⟩
      · have hid := contraction_identity pivot c
        rw [hclosed] at hid
        have hz : contraction pivot (0 : Cochain ι (Laurent ι K d) (q + 2)) = 0 := by
          funext t
          ext a
          rfl
        simpa -congrConsts only [hz, zero_add] using hid

theorem cocycle_eq_boundary_add_negative {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hclosed : differential c = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q,
      Regular b ∧ c = differential b + filterCochain AllNegative c := by
  classical
  let good := filterCochain (fun a => ¬ AllNegative a) c
  have hgood : Regular good := filterCochain_regular _ c hc
  have hgoodclosed : differential good = 0 := filterCochain_closed _ c hclosed
  obtain ⟨b, hb, hdb⟩ := exact_of_obstruction_zero good hgood hgoodclosed (by
    intro t a ha
    simp -congrConsts [good, ha])
  refine ⟨b, hb, ?_⟩
  rw [hdb]
  funext t
  ext a
  simp -congrConsts only [Pi.add_apply, Finsupp.add_apply, good, filterCochain_apply]
  by_cases ha : AllNegative a <;> simp -congrConsts [ha]

end
end PiExponent.ProjectiveMonomialFinite

end OAI

end Source038_015

-- Source: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveMonomialCohomology
section Source039_000


namespace OAI

namespace PiExponent.ProjectiveMonomialCohomology
noncomputable section
open scoped BigOperators
open ProjectiveMonomialCech ProjectiveMonomialCechHigher ProjectiveMonomialFinite

variable {ι K : Type*} [Fintype ι] [CommRing K]

def differentialLinear (d : ℤ) (q : ℕ) :
    Cochain ι (Laurent ι K d) q →ₗ[K] Cochain ι (Laurent ι K d) (q + 1) where
  toFun := differential
  map_add' c e := by
    funext t
    simp -congrConsts only [differential, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext t
    simp -congrConsts only [differential, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

def regularCochains (d : ℤ) (q : ℕ) : Submodule K (Cochain ι (Laurent ι K d) q) where
  carrier := {c | Regular c}
  zero_mem' := by intro t a h; exact (h rfl).elim
  add_mem' {c e} hc he := by
    intro t a h i hi
    by_cases hca : c t a = 0
    · apply he t a _ i hi
      simpa -congrConsts only [Pi.add_apply, Finsupp.add_apply, hca, zero_add] using h
    · exact hc t a hca i hi
  smul_mem' r c hc := by
    intro t a h i hi
    apply hc t a _ i hi
    intro hz
    apply h
    simp -congrConsts [hz]

def cycles (d : ℤ) (q : ℕ) : Submodule K (Cochain ι (Laurent ι K d) q) :=
  regularCochains d q ⊓ (differentialLinear d q).ker

theorem degreeZero_coeff_eq {d : ℤ} (c : cycles (ι := ι) (K := K) d 0) (i j : ι) :
    c.val (fun _ => i) = c.val (fun _ => j) := by
  have hc := congrFun c.property.2 ![i, j]
  change differential c.val ![i, j] = 0 at hc
  rw [differential, Fin.sum_univ_two] at hc
  have h0 : (![i, j] ∘ (0 : Fin 2).succAbove) = (fun _ : Fin 1 => j) := by
    funext k
    fin_cases k
    rfl
  have h1 : (![i, j] ∘ (1 : Fin 2).succAbove) = (fun _ : Fin 1 => i) := by
    funext k
    fin_cases k
    rfl
  have hh : c.val (fun _ => j) - c.val (fun _ => i) = 0 := by
    simpa -congrConsts only [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      neg_one_zsmul, sub_eq_add_neg] using hc
  exact (sub_eq_zero.mp hh).symm

theorem degreeZero_nonnegative [Nontrivial ι] {d : ℤ}
    (c : cycles (ι := ι) (K := K) d 0) (t : Fin 1 → ι) (a : Monomial ι d)
    (ha : c.val t a ≠ 0) : ∀ i, 0 ≤ a.val i := by
  intro i
  by_contra hi
  have hin : a.val i < 0 := lt_of_not_ge hi
  obtain ⟨j, hj⟩ := exists_ne i
  have ht : t = (fun _ => t 0) := by
    funext k
    exact congrArg t (Fin.eq_zero k)
  have he : c.val t = c.val (fun _ => j) := by
    rw [ht]
    exact degreeZero_coeff_eq c (t 0) j
  rw [he] at ha
  obtain ⟨k, hk⟩ := c.property.1 (fun _ => j) a ha i hin
  exact hj hk

def degreeZeroCoefficients (d : ℤ) (i : ι) :
    cycles (ι := ι) (K := K) d 0 →ₗ[K]
      ({a : Monomial ι d // ∀ j, 0 ≤ a.val j} → K) where
  toFun c a := c.val (fun _ => i) a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem degreeZeroCoefficients_injective [Nontrivial ι] (d : ℤ) (i : ι) :
    Function.Injective (degreeZeroCoefficients (ι := ι) (K := K) d i) := by
  intro c e h
  apply Subtype.ext
  funext t
  ext a
  by_cases ha : ∀ j, 0 ≤ a.val j
  · have hc : c.val t = c.val (fun _ => i) := by
      have ht : t = (fun _ => t 0) := by
        funext k
        exact congrArg t (Fin.eq_zero k)
      rw [ht]
      exact degreeZero_coeff_eq c (t 0) i
    have he : e.val t = e.val (fun _ => i) := by
      have ht : t = (fun _ => t 0) := by
        funext k
        exact congrArg t (Fin.eq_zero k)
      rw [ht]
      exact degreeZero_coeff_eq e (t 0) i
    rw [hc, he]
    exact congrFun h ⟨a, ha⟩
  · have hc : c.val t a = 0 := by
      by_contra hh
      exact ha (degreeZero_nonnegative c t a hh)
    have he : e.val t a = 0 := by
      by_contra hh
      exact ha (degreeZero_nonnegative e t a hh)
    rw [hc, he]

instance degreeZero_finite [IsNoetherianRing K] (d : ℤ) :
    Module.Finite K (cycles (ι := ι) (K := K) d 0) := by
  cases subsingleton_or_nontrivial ι with
  | inl h => infer_instance
  | inr h =>
      let i : ι := Classical.choice (inferInstance : Nonempty ι)
      exact Module.Finite.of_injective (degreeZeroCoefficients d i)
        (degreeZeroCoefficients_injective d i)

def boundaryMap (d : ℤ) (q : ℕ) :
    regularCochains (ι := ι) (K := K) d q →ₗ[K] cycles (ι := ι) (K := K) d (q + 1) :=
  ((differentialLinear (ι := ι) (K := K) d q).comp (regularCochains d q).subtype).codRestrict
    (cycles d (q + 1)) (fun c =>
      ⟨differential_regular c.val c.property, differential_squared c.val⟩)

def negativeCycles (d : ℤ) (q : ℕ) : Submodule K (cycles (ι := ι) (K := K) d (q + 1)) where
  carrier := {c | ∀ t a, ¬ AllNegative a → c.val t a = 0}
  zero_mem' := by
    intro t a ha
    rfl
  add_mem' {c e} hc he := by
    intro t a ha
    change c.val t a + e.val t a = 0
    rw [hc t a ha, he t a ha, zero_add]
  smul_mem' r c hc := by
    intro t a ha
    change r • (c.val t a) = 0
    rw [hc t a ha, smul_zero]

def negativeCoefficients (d : ℤ) (q : ℕ) :
    negativeCycles (ι := ι) (K := K) d q →ₗ[K]
      ((Fin (q + 2) → ι) → ({a : Monomial ι d // AllNegative a} → K)) where
  toFun c t a := c.val.val t a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem negativeCoefficients_injective (d : ℤ) (q : ℕ) :
    Function.Injective (negativeCoefficients (ι := ι) (K := K) d q) := by
  intro c e h
  apply Subtype.ext
  apply Subtype.ext
  funext t
  ext a
  by_cases ha : AllNegative a
  · exact congrFun (congrFun h t) ⟨a, ha⟩
  · rw [c.property t a ha, e.property t a ha]

instance negativeCycles_finite [IsNoetherianRing K] (d : ℤ) (q : ℕ) :
    Module.Finite K (negativeCycles (ι := ι) (K := K) d q) :=
  Module.Finite.of_injective (negativeCoefficients d q) (negativeCoefficients_injective d q)

theorem exists_negative_representative (d : ℤ) (q : ℕ)
    (c : cycles (ι := ι) (K := K) d (q + 1)) :
    ∃ z : negativeCycles (ι := ι) (K := K) d q,
      ∃ b : regularCochains (ι := ι) (K := K) d q,
        c = boundaryMap d q b + z.val := by
  classical
  let z : cycles (ι := ι) (K := K) d (q + 1) :=
    ⟨filterCochain AllNegative c.val,
      filterCochain_regular _ c.val c.property.1,
      filterCochain_closed _ c.val c.property.2⟩
  have hz : z ∈ negativeCycles d q := by
    intro t a ha
    change filterCochain AllNegative c.val t a = 0
    simp -congrConsts [ha]
  obtain ⟨b, hb, heq⟩ := cocycle_eq_boundary_add_negative c.val c.property.1 c.property.2
  exact ⟨⟨z, hz⟩, ⟨b, hb⟩, Subtype.ext heq⟩

theorem finite_of_boundary_annihilating_surjective [IsNoetherianRing K] (d : ℤ) (q : ℕ)
    {V : Type*} [AddCommGroup V] [Module K V]
    (f : cycles (ι := ι) (K := K) d (q + 1) →ₗ[K] V)
    (hboundary : ∀ b, f (boundaryMap d q b) = 0)
    (hsurj : Function.Surjective f) : Module.Finite K V := by
  let g : negativeCycles (ι := ι) (K := K) d q →ₗ[K] V :=
    f.comp (negativeCycles d q).subtype
  apply Module.Finite.of_surjective g
  intro x
  obtain ⟨c, hc⟩ := hsurj x
  obtain ⟨z, b, heq⟩ := exists_negative_representative d q c
  refine ⟨z, ?_⟩
  change f z.val = x
  rw [← hc, heq, map_add, hboundary, zero_add]

end
end PiExponent.ProjectiveMonomialCohomology

end OAI

end Source039_000

-- Source: OAI.NumberTheory.PiExponent.Cohomology.LaurentCechFinite
section Source039_001


namespace OAI

namespace PiExponent.GeometrySupport.LaurentCechFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open ProjectiveTwistCech

variable {X : Scheme.{0}} {ι K : Type} [Fintype ι] [Field K]
  {U : ι → X.Opens} {M : X.Modules} {d : ℤ}

private abbrev opPacked_Source039_001_schemeFreeOpen (V : X.Opens) : X.Modules :=
  PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V

@[instance_reducible] private def opPacked_Source039_001_freeOpenHomAddCommGroup (V : X.Opens) (N : X.Modules) :
    AddCommGroup (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  inferInstanceAs (AddCommGroup (opPacked_Source039_001_schemeFreeOpen V ⟶ N))

attribute [local instance] opPacked_Source039_001_freeOpenHomAddCommGroup

local instance (V : X.Opens) (N : X.Modules) :
    Module Γ(X, ⊤) (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  sheafHomModule X _ N

variable (ρ : K →+* Γ(X, ⊤)) (P : LaurentCechPresentation (K := K) U M d)
  (hlinear : ∀ q t (r : K) b,
    P.coefficient q t ((ρ r) • b) = r • P.coefficient q t b)

def cochainMap (q : ℕ) :
    CechLinear.Cochain U ρ M q →ₗ[K] ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q where
  toFun c := ⟨P.toLaurent c, fun t => P.regular q t (c t)⟩
  map_add' c e := by
    apply Subtype.ext
    funext t
    exact map_add (P.coefficient q t) (c t) (e t)
  map_smul' r c := by
    apply Subtype.ext
    funext t
    exact hlinear q t r (c t)

theorem cochainMap_injective (q : ℕ) :
    Function.Injective (cochainMap ρ P hlinear q) := by
  intro c e h
  funext t
  apply P.injective q t
  exact congrFun (congrArg Subtype.val h) t

theorem cochainMap_surjective (q : ℕ) :
    Function.Surjective (cochainMap ρ P hlinear q) := by
  intro c
  choose b hb using fun t => P.surjective q t (c.val t) (c.property t)
  exact ⟨b, Subtype.ext (funext hb)⟩

def cochainEquiv (q : ℕ) :
    CechLinear.Cochain U ρ M q ≃ₗ[K] ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q :=
  LinearEquiv.ofBijective (cochainMap ρ P hlinear q)
    ⟨cochainMap_injective ρ P hlinear q, cochainMap_surjective ρ P hlinear q⟩

def cyclesMap (q : ℕ) :
    CechLinear.cycles U ρ M q →ₗ[K] ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d q where
  toFun c := ⟨P.toLaurent c.val, fun t => P.regular q t _, by
    change ProjectiveMonomialCechHigher.differential (P.toLaurent c.val) = 0
    have hc : CechLinear.differentialLinear U ρ M q c.val = 0 := c.property
    refine (P.toLaurent_differential c.val).symm.trans
      ((congrArg (fun c : CechLinear.Cochain U ρ M (q + 1) => P.toLaurent c) hc).trans ?_)
    funext t
    exact map_zero _⟩
  map_add' c e := by
    apply Subtype.ext
    funext t
    exact map_add (P.coefficient q t) (c.val t) (e.val t)
  map_smul' r c := by
    apply Subtype.ext
    funext t
    exact hlinear q t r (c.val t)

theorem cyclesMap_injective (q : ℕ) :
    Function.Injective (cyclesMap ρ P hlinear q) := by
  intro c e h
  apply Subtype.ext
  funext t
  apply P.injective q t
  exact congrFun (congrArg Subtype.val h) t

theorem cyclesMap_surjective (q : ℕ) :
    Function.Surjective (cyclesMap ρ P hlinear q) := by
  intro c
  choose b hb using fun t => P.surjective q t (c.val t) (c.property.1 t)
  have he : P.toLaurent b = c.val := funext hb
  have hc : CechLinear.differentialLinear U ρ M q b = 0 := by
    funext t
    apply P.injective (q + 1) t
    have h := P.toLaurent_differential b
    have hc : ProjectiveMonomialCechHigher.differential c.val = 0 := c.property.2
    rw [he, hc] at h
    exact (congrFun h t).trans (map_zero (P.coefficient (q + 1) t)).symm
  exact ⟨⟨b, hc⟩, Subtype.ext he⟩

def cyclesEquiv (q : ℕ) :
    CechLinear.cycles U ρ M q ≃ₗ[K] ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d q :=
  LinearEquiv.ofBijective (cyclesMap ρ P hlinear q)
    ⟨cyclesMap_injective ρ P hlinear q, cyclesMap_surjective ρ P hlinear q⟩

theorem cyclesEquiv_boundary (q : ℕ) (c : CechLinear.Cochain U ρ M q) :
    cyclesEquiv ρ P hlinear (q + 1) (CechLinear.boundaryToCycles U ρ M q c) =
      ProjectiveMonomialCohomology.boundaryMap d q (cochainEquiv ρ P hlinear q c) := by
  apply Subtype.ext
  exact P.toLaurent_differential c

theorem cyclesEquiv_symm_boundary (q : ℕ) (b : ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q) :
    (cyclesEquiv ρ P hlinear (q + 1)).symm (ProjectiveMonomialCohomology.boundaryMap d q b) =
      CechLinear.boundaryToCycles U ρ M q ((cochainEquiv ρ P hlinear q).symm b) := by
  apply (cyclesEquiv ρ P hlinear (q + 1)).injective
  rw [LinearEquiv.apply_symm_apply, cyclesEquiv_boundary, LinearEquiv.apply_symm_apply]

include P hlinear in

theorem degreeZero_finite : Module.Finite K (CechLinear.cycles U ρ M 0) := by
  let : Module.Finite K (ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d 0) :=
    ProjectiveMonomialCohomology.degreeZero_finite d
  exact Module.Finite.of_surjective (cyclesEquiv ρ P hlinear 0).symm.toLinearMap
    (cyclesEquiv ρ P hlinear 0).symm.surjective

include P hlinear in

theorem finite_of_comparison (q : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
    (f : CechLinear.cycles U ρ M (q + 1) →ₗ[K] V)
    (hboundary : ∀ b, f (CechLinear.boundaryToCycles U ρ M q b) = 0)
    (hsurj : Function.Surjective f) : Module.Finite K V := by
  let g := f.comp (cyclesEquiv ρ P hlinear (q + 1)).symm.toLinearMap
  apply ProjectiveMonomialCohomology.finite_of_boundary_annihilating_surjective d q g
  · intro b
    change f ((cyclesEquiv ρ P hlinear (q + 1)).symm
      (ProjectiveMonomialCohomology.boundaryMap d q b)) = 0
    rw [cyclesEquiv_symm_boundary]
    exact hboundary _
  · exact hsurj.comp (cyclesEquiv ρ P hlinear (q + 1)).symm.surjective

end
end PiExponent.GeometrySupport.LaurentCechFinite

end OAI

end Source039_001

-- Source: OAI.NumberTheory.PiExponent.Cohomology.LaurentExtFinite
section Source039_002


namespace OAI

namespace PiExponent.GeometrySupport.ActualLaurentExtFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {ι K : Type} [Fintype ι] [Field K]
variable {U : ι → X.Opens} {M : X.Modules} {d : ℤ}
variable (ρ : K →+* Γ(X,⊤)) (P : ProjectiveTwistCech.LaurentCechPresentation (K := K) U M d)
private abbrev opPacked_Source039_002_opPrivate039_002_schemeFreeOpen (V : X.Opens) : X.Modules :=
  PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V

@[instance_reducible] private def opPacked_Source039_002_opPrivate039_002_freeOpenHomAddCommGroup (V : X.Opens) (N : X.Modules) :
    AddCommGroup (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  inferInstanceAs (AddCommGroup (opPacked_Source039_002_opPrivate039_002_schemeFreeOpen V ⟶ N))

attribute [local instance] opPacked_Source039_002_opPrivate039_002_freeOpenHomAddCommGroup

local instance (V : X.Opens) (N : X.Modules) :
    Module Γ(X,⊤) (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  sheafHomModule X _ N
variable (hlinear : ∀ q t (r : K) b,
  P.coefficient q t ((ρ r) • b) = r • P.coefficient q t b)
include P hlinear

theorem actualExt_zero_finite (hcover : ⊤ ≤ ⨆ i, U i) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M 0) := by
  let := LaurentCechFinite.degreeZero_finite ρ P hlinear
  let F := CechExtFinite.zeroComparison U ρ M ⊤ (fun _ => le_top) hcover
  let e := CechExtFinite.sourceIso (X := X) ρ
    (A := opPacked_Source039_002_opPrivate039_002_schemeFreeOpen ⊤) (B := structureSheaf X)
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf) M 0
  exact Module.Finite.of_surjective (e.toLinearMap.comp F)
    (e.surjective.comp (CechExtFinite.zeroComparison_surjective U ρ M ⊤
      (fun _ => le_top) hcover))

theorem actualExt_succ_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M (q+1)) := by
  obtain ⟨F, hF, hboundary⟩ :=
    CechExtFinite.affine_exists_comparison U ρ hcover M haffine q
  exact LaurentCechFinite.finite_of_comparison ρ P hlinear q F hboundary hF

theorem actualExt_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M q) := by
  cases q with
  | zero => exact actualExt_zero_finite ρ P hlinear hcover
  | succ q => exact actualExt_succ_finite ρ P hlinear hcover haffine q

theorem cohomology_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    letI := Module.compHom (cohomology M q) ρ
    Module.Finite K (cohomology M q) := by
  exact actualExt_finite ρ P hlinear hcover haffine q

end
end PiExponent.GeometrySupport.ActualLaurentExtFinite

end OAI

end Source039_002

-- Source: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveFramedCech
section Source039_003


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveTupleCharts
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
variable (N : X.Modules)
variable (e : ∀ i, N.restrict (SectionOpens.isoOpen (s i)).ι ≅
  structureSheaf (SectionOpens.isoOpen (s i)).toScheme) (d : ℤ)

private abbrev opPacked_Source039_003_opPrivate039_003_schemeFreeOpen (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

def coordinateFramedOverlap (i : σ) (a : Finset (ChartVariables i)) :
    (opPacked_Source039_003_opPrivate039_003_schemeFreeOpen (coordinateFiniteOpen M s i a) ⟶ N) →+ Laurent σ K d :=
  framedLaurentOverlap _ N i d a (restrictOpenFrame inf_le_left (e i))
    (coordinateFiniteRingEquiv M s k hc f hf i a)

lemma coordinateFramedOverlap_injective (i : σ) (a : Finset (ChartVariables i)) :
    Function.Injective (coordinateFramedOverlap M s k hc f hf N e d i a) :=
  framedLaurentOverlap_injective _ _ _ _ _ _ _

lemma coordinateFramedOverlap_regular (i : σ) (a : Finset (ChartVariables i))
    (b : opPacked_Source039_003_opPrivate039_003_schemeFreeOpen (coordinateFiniteOpen M s i a) ⟶ N) :
    RegularOn ({i} ∪ Subtype.val '' (a : Set (ChartVariables i)))
      (coordinateFramedOverlap M s k hc f hf N e d i a b) :=
  framedLaurentOverlap_regular _ _ _ _ _ _ _ b

lemma coordinateFramedOverlap_surjective (i : σ) (a : Finset (ChartVariables i))
    (p : Laurent σ K d) (hp : RegularOn ({i} ∪ Subtype.val '' (a : Set (ChartVariables i))) p) :
    ∃ b, coordinateFramedOverlap M s k hc f hf N e d i a b = p :=
  framedLaurentOverlap_surjective_regular _ _ _ _ _ _ _ p hp

attribute [local irreducible] coordinateFramedOverlap

def coordinateFramedTuple (q : ℕ) (t : Fin (q + 1) → σ) :
    (opPacked_Source039_003_opPrivate039_003_schemeFreeOpen
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶ N) →+
      Laurent σ K d :=
  (coordinateFramedOverlap M s k hc f hf N e d (t 0) (tupleVariables t 0)).comp
    (freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0)).toAddMonoidHom

lemma coordinateFramedTuple_injective (q : ℕ) (t : Fin (q + 1) → σ) :
    Function.Injective (coordinateFramedTuple M s k hc f hf N e d q t) := by
  intro b c h
  apply (freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0)).injective
  apply coordinateFramedOverlap_injective M s k hc f hf N e d (t 0) (tupleVariables t 0)
  exact h

lemma coordinateFramedTuple_regular (q : ℕ) (t : Fin (q + 1) → σ)
    (b : opPacked_Source039_003_opPrivate039_003_schemeFreeOpen
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶ N) :
    RegularOn (Set.range t) (coordinateFramedTuple M s k hc f hf N e d q t b) := by
  have h := coordinateFramedOverlap_regular M s k hc f hf N e d (t 0) (tupleVariables t 0)
    (freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0) b)
  change RegularOn (Set.range t) ((coordinateFramedOverlap M s k hc f hf N e d (t 0)
    (tupleVariables t 0)) ((freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0)) b))
  simpa -congrConsts only [tupleVariables_support] using h

lemma coordinateFramedTuple_surjective (q : ℕ) (t : Fin (q + 1) → σ)
    (p : Laurent σ K d) (hp : RegularOn (Set.range t) p) :
    ∃ b, coordinateFramedTuple M s k hc f hf N e d q t b = p := by
  obtain ⟨b, hb⟩ := coordinateFramedOverlap_surjective M s k hc f hf N e d (t 0)
    (tupleVariables t 0) p (by simpa -congrConsts only [tupleVariables_support] using hp)
  refine ⟨(freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0)).symm b, ?_⟩
  change coordinateFramedOverlap M s k hc f hf N e d (t 0) (tupleVariables t 0)
    ((freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0))
      ((freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0)).symm b)) = p
  rw [AddEquiv.apply_symm_apply]
  exact hb

def coordinateFramedLaurentPresentation
    (hres : ∀ i j (a : Finset (ChartVariables i)) (b : Finset (ChartVariables j))
      (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
      (z : opPacked_Source039_003_opPrivate039_003_schemeFreeOpen (coordinateFiniteOpen M s i a) ⟶ N),
      coordinateFramedOverlap M s k hc f hf N e d j b
        (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z) =
      coordinateFramedOverlap M s k hc f hf N e d i a z) :
    PiExponent.ProjectiveTwistCech.LaurentCechPresentation (K := K)
      (fun i => SectionOpens.isoOpen (s i)) N d where
  coefficient := coordinateFramedTuple M s k hc f hf N e d
  injective := coordinateFramedTuple_injective M s k hc f hf N e d
  regular := coordinateFramedTuple_regular M s k hc f hf N e d
  surjective := coordinateFramedTuple_surjective M s k hc f hf N e d
  restriction q t j z := by
    change coordinateFramedOverlap M s k hc f hf N e d (t 0) (tupleVariables t 0)
      (freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0)
        (freeOpenMap X.ringCatSheaf (homOfLE
          (PiExponent.GeometrySupport.CechHigher.faceLE (fun i => SectionOpens.isoOpen (s i)) t j)) ≫ z)) =
      coordinateFramedOverlap M s k hc f hf N e d ((t ∘ j.succAbove) 0)
        (tupleVariables (t ∘ j.succAbove) 0)
        (freeOpenHomCongr N (coordinateFiniteOpen_tuple M s (t ∘ j.succAbove) 0) z)
    erw [freeOpenHomCongr_restrict]
    exact hres _ _ _ _ _ _

end
end PiExponentSeshadri.Projective

end OAI

end Source039_003

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateScalars
section Source039_004


namespace OAI

noncomputable section

namespace PiExponentSeshadri.ProjectiveChartSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque

private abbrev opPacked_Source039_004_opPrivate039_004_schemeFreeOpen (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

variable {X : Scheme} (U : X.Opens) (M : X.Modules)
local instance instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomSheafOfModulesRingCatSheafFreeOpen :
    Module Γ(X,⊤) (opPacked_Source039_004_opPrivate039_004_schemeFreeOpen X U ⟶ M) :=
  sheafHomModule X _ M

lemma freeOpenAddEquiv_smul (r : Γ(X,⊤)) (b : opPacked_Source039_004_opPrivate039_004_schemeFreeOpen X U ⟶ M) :
    freeOpenAddEquiv U M (r • b) = restrictScalar X U r • freeOpenAddEquiv U M b := by
  rfl

lemma framedHomCoefficientsEquiv_smul
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,⊤)) (b : opPacked_Source039_004_opPrivate039_004_schemeFreeOpen X U ⟶ M) :
    framedHomCoefficientsEquiv U M e (r • b) =
      restrictScalar X U r * framedHomCoefficientsEquiv U M e b := by
  change framedCoefficientsEquiv U M e (freeOpenAddEquiv U M (r • b)) = _
  rw [freeOpenAddEquiv_smul, framedCoefficientsEquiv_smul]
  rfl
end PiExponentSeshadri.ProjectiveChartSections

namespace PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.ProjectiveMonomialCech
variable {K σ : Type} [CommRing K] [Fintype σ]

lemma groupAlgebraToLaurent_smul (i : σ) (d : ℤ) (c : K)
    (z : chartGroupAlgebra (R := K) i) :
    groupAlgebraToLaurent i d (c • z) = c • groupAlgebraToLaurent i d z := by
  ext a
  rfl

lemma overlapLaurent_constant_mul (i : σ) (d : ℤ) (a : Finset {j : σ // j ≠ i})
    (c : K) (z : Localization.Away (chartProduct (R := K) i a)) :
    overlapLaurent i d a (algebraMap (MvPolynomial {j : σ // j ≠ i} K) _ (MvPolynomial.C c) * z) =
      c • overlapLaurent i d a z := by
  change groupAlgebraToLaurent i d
    (overlapToGroupAlgebra i a (algebraMap (MvPolynomial {j : σ // j ≠ i} K) _ (MvPolynomial.C c) * z)) = _
  rw [map_mul, overlapToGroupAlgebra_base]
  have hc : polynomialToGroupAlgebra i (MvPolynomial.C c) =
      AddMonoidAlgebra.single 0 c := by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  have hs (z' : chartGroupAlgebra (R := K) i) :
      AddMonoidAlgebra.single 0 c * z' = c • z' := by
    ext a'
    simp -congrConsts only [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hc, hs, groupAlgebraToLaurent_smul]
  rfl
end PiExponent.GeometrySupport.ProjectiveLaurentVertex

namespace PiExponentSeshadri.Projective
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveTupleCharts
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
variable (N : X.Modules)
local instance instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomSheafOfModulesRingCatSheafFreeOpen
    (U : X.Opens) : Module Γ(X,⊤) (opPacked_Source039_004_opPrivate039_004_schemeFreeOpen X U ⟶ N) :=
  sheafHomModule X _ N
variable (e : ∀ i, N.restrict (SectionOpens.isoOpen (s i)).ι ≅
  structureSheaf (SectionOpens.isoOpen (s i)).toScheme) (d : ℤ)

lemma coordinateFramedOverlap_smul (i : σ) (a : Finset (ChartVariables i))
    (c : K) (b : opPacked_Source039_004_opPrivate039_004_schemeFreeOpen X (coordinateFiniteOpen M s i a) ⟶ N) :
    coordinateFramedOverlap M s k hc f hf N e d i a ((k c) • b) =
      c • coordinateFramedOverlap M s k hc f hf N e d i a b := by
  let g := framedHomCoefficientsEquiv (coordinateFiniteOpen M s i a) N
    (restrictOpenFrame inf_le_left (e i))
  let r := coordinateFiniteRingEquiv M s k hc f hf i a
  change overlapLaurent i d a (r (g ((k c) • b))) = c • overlapLaurent i d a (r (g b))
  have hs : g ((k c) • b) = restrictScalar X (coordinateFiniteOpen M s i a) (k c) * g b :=
    framedHomCoefficientsEquiv_smul (coordinateFiniteOpen M s i a) N
      (restrictOpenFrame inf_le_left (e i)) (k c) b
  have hr : r (restrictScalar X (coordinateFiniteOpen M s i a) (k c)) =
      algebraMap _ _ (MvPolynomial.C c) :=
    coordinateFiniteRingEquiv_constant M s k hc f hf i a c
  rw [hs, map_mul, hr]
  exact overlapLaurent_constant_mul i d a c _

attribute [local irreducible] coordinateFramedOverlap
lemma coordinateFramedTuple_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : opPacked_Source039_004_opPrivate039_004_schemeFreeOpen X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶ N) :
    coordinateFramedTuple M s k hc f hf N e d q t ((k c) • b) =
      c • coordinateFramedTuple M s k hc f hf N e d q t b := by
  have htrans : freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0) ((k c) • b) =
      (k c) • freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0) b := by
    change freeOpenMap X.ringCatSheaf (eqToHom (coordinateFiniteOpen_tuple M s t 0)) ≫
      ((k c) • b) = _
    exact Linear.comp_smul (C := X.Modules) _ _ _ _ (k c) b
  change coordinateFramedOverlap M s k hc f hf N e d (t 0) (tupleVariables t 0)
    (freeOpenHomCongr N (coordinateFiniteOpen_tuple M s t 0) ((k c) • b)) = _
  rw [htrans]
  exact coordinateFramedOverlap_smul M s k hc f hf N e d _ _ c _

end PiExponentSeshadri.Projective

end

end OAI

end Source039_004

-- Source: OAI.NumberTheory.PiExponent.Approximation.CocycleTensor
section Source039_005


namespace OAI

noncomputable section

namespace PiExponentSeshadri.LineBundleGluing
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open PiExponentSeshadri.Geometry PiExponentSeshadri.TensorPure
variable {X : Scheme} {ι : Type} {U : ι → X.Opens}

def Cocycle.one : Cocycle U where
  transition _ _ _ _ _ := 1
  restriction _ _ _ _ _ := by simp -congrConsts
  identity _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := one_mul _

def Cocycle.inverse (c : Cocycle U) : Cocycle U where
  transition i j W hi hj := (c.transition i j W hi hj)⁻¹
  restriction := by
    intro i j V W h hi hj
    have h' : restrictUnit h (c.transition i j _ hi hj) =
        c.transition i j _ (h.trans hi) (h.trans hj) := Units.ext (c.restriction i j h hi hj)
    exact congrArg Units.val ((map_inv (restrictUnit h) _).symm.trans (congrArg Inv.inv h'))
  identity i W hi := by rw [c.identity, inv_one]
  cocycle i j k W hi hj hk := by rw [← mul_inv, c.cocycle]

def inverseProduct (c : Cocycle U) (V : X.Opens)
    (s : sections c V) (t : sections c.inverse V) : sections (Cocycle.one (U := U)) V :=
  ⟨fun p => s.val p * t.val p, by
    constructor
    · intro i W W' hW hi h
      change X.presheaf.map (homOfLE h).op (_ * _) = _
      rw [map_mul, s.property.1 i W W' hW hi h, t.property.1 i W W' hW hi h]
    · intro i j W hW hi hj
      change s.val ⟨i,W,hW,hi⟩ * t.val ⟨i,W,hW,hi⟩ = 1 * _
      rw [s.property.2 i j W hW hi hj, t.property.2 i j W hW hi hj, one_mul]
      change (_ * _) * ((↑((c.transition i j W hi hj)⁻¹ : Γ(X,W)ˣ) : Γ(X,W)) * _) = _
      rw [mul_mul_mul_comm, Units.mul_inv, one_mul]⟩

def inverseProductMap (c : Cocycle U) :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (presheaf c) (presheaf c.inverse) ⟶ presheaf (Cocycle.one (U := U)) where
  app V := ModuleCat.MonoidalCategory.tensorLift (inverseProduct c V.unop)
    (by intros; apply Subtype.ext; funext p; exact add_mul _ _ _)
    (by intros; apply Subtype.ext; funext p; exact mul_assoc _ _ _)
    (by intros; apply Subtype.ext; funext p; exact mul_add _ _ _)
    (by intros; apply Subtype.ext; funext p; exact mul_left_comm _ _ _)
  naturality {V W} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    rfl

def trivialCoefficientMap : (structureSheaf X).val ⟶ presheaf (Cocycle.one (U := U)) where
  app V := ModuleCat.ofHom (R := Γ(X, V.unop))
    (X := ModuleCat.of Γ(X, V.unop) Γ(X, V.unop))
    (Y := ModuleCat.of Γ(X, V.unop) (sections (Cocycle.one (U := U)) V.unop)) {
    toFun a := ⟨fun p => X.presheaf.map (homOfLE p.2.property.1).op a, by
      constructor
      · intro i W W' hW hi h
        change (X.presheaf.map _ ≫ X.presheaf.map _) a = _
        rw [← Functor.map_comp]
        rfl
      · intros; exact (one_mul _).symm⟩
    map_add' a b := by apply Subtype.ext; funext p; exact map_add _ _ _
    map_smul' a b := by apply Subtype.ext; funext p; exact map_mul _ _ _ }
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    change (X.presheaf.map _ ≫ X.presheaf.map _) a = _
    rw [← Functor.map_comp]
    rfl

lemma cocycleUnit_restrict_isIso (c : Cocycle U) (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map ((adj X).unit.app (presheaf c))) := by
  let R : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules (U i).toScheme.ringCatSheaf.obj := modulePresheafRestrict (U i).ι
  have hη : IsIso ((adj (U i).toScheme).unit.app (R.obj (presheaf c))) :=
    sheafification_unit_isIso_of_iso _ (structureSheaf (U i).toScheme)
      (chartPresheafFrame c i)
  have hh : IsIso (R.map ((adj X).unit.app (presheaf c)) ≫
      ((moduleSheafificationRestrict (U i).ι).hom.app (presheaf c)).val) := by
    erw [sheafify_restrict_unit]
    exact hη
  let V : (U i).toScheme.Modules ⥤ PresheafOfModules (U i).toScheme.ringCatSheaf.obj :=
    SheafOfModules.forget (U i).toScheme.ringCatSheaf
  let hv : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      (((moduleSheafificationRestrict (U i).ι).hom.app (presheaf c)).val) :=
    (V.mapIso ((moduleSheafificationRestrict (U i).ι).app (presheaf c))).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hv).mp hh

lemma trivialCoefficientMap_frame (i : ι) :
    (modulePresheafRestrict (U i).ι).map (trivialCoefficientMap (U := U)) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom =
    (Scheme.Modules.restrictUnitIso (U i).ι).hom.val := by
  ext V a
  change X.presheaf.map (homOfLE (show (U i).ι ''ᵁ V.unop ≤ (U i).ι ''ᵁ V.unop from le_rfl)).op a = _
  simp -congrConsts only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id]
  change a = ((U i).ι.appIso V.unop).hom a
  simp -congrConsts only [Scheme.Opens.ι_appIso, Iso.refl_hom]
  rfl

lemma trivialCoefficientMap_restrict_isIso (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map (trivialCoefficientMap (U := U))) := by
  let V : (U i).toScheme.Modules ⥤ PresheafOfModules (U i).toScheme.ringCatSheaf.obj :=
    SheafOfModules.forget (U i).toScheme.ringCatSheaf
  have hv : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      ((Scheme.Modules.restrictUnitIso (U i).ι).hom.val) :=
    (V.mapIso (Scheme.Modules.restrictUnitIso (U i).ι)).isIso_hom
  have hh : IsIso ((modulePresheafRestrict (U i).ι).map (trivialCoefficientMap (U := U)) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom) := by
    rw [trivialCoefficientMap_frame]
    exact hv
  let hc : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom :=
    (chartPresheafFrame (Cocycle.one (U := U)) i).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hc).mp hh

lemma inverseProductMap_frame (c : Cocycle U) (i : ι) :
    (modulePresheafRestrict (U i).ι).map (inverseProductMap c) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom =
    (modulePresheafTensorRestrict (U i) (presheaf c) (presheaf c.inverse)).hom ≫
      PresheafOfModules.Monoidal.tensorHom (R := (U i).toScheme.presheaf)
        (chartPresheafFrame c i).hom (chartPresheafFrame c.inverse i).hom ≫
      (by
        let : MonoidalCategory (PresheafOfModules (U i).toScheme.ringCatSheaf.obj) :=
          PresheafOfModules.monoidalCategory (R := (U i).toScheme.presheaf)
        exact (λ_ (structureSheaf (U i).toScheme).val).hom) := by
  let : MonoidalCategory (PresheafOfModules (U i).toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := (U i).toScheme.presheaf)
  let l := (modulePresheafRestrict (U i).ι).map (inverseProductMap c) ≫
    (chartPresheafFrame (Cocycle.one (U := U)) i).hom
  let r := (modulePresheafTensorRestrict (U i) (presheaf c) (presheaf c.inverse)).hom ≫
    PresheafOfModules.Monoidal.tensorHom (R := (U i).toScheme.presheaf)
      (chartPresheafFrame c i).hom (chartPresheafFrame c.inverse i).hom ≫
    (λ_ (structureSheaf (U i).toScheme).val).hom
  change l = r
  ext V : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ((l.app V).hom.map_zero).trans ((r.app V).hom.map_zero).symm
  | tmul s t => rfl
  | add a b ha hb =>
      exact ((l.app V).hom.map_add a b).trans
        ((congrArg₂ (· + ·) ha hb).trans ((r.app V).hom.map_add a b).symm)

lemma inverseProductMap_restrict_isIso (c : Cocycle U) (i : ι) :
    IsIso ((modulePresheafRestrict (U i).ι).map (inverseProductMap c)) := by
  let : MonoidalCategory (PresheafOfModules (U i).toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := (U i).toScheme.presheaf)
  let e := modulePresheafTensorRestrict (U i) (presheaf c) (presheaf c.inverse) ≪≫
    tensorIso (chartPresheafFrame c i) (chartPresheafFrame c.inverse i) ≪≫
      λ_ (structureSheaf (U i).toScheme).val
  have hh : IsIso ((modulePresheafRestrict (U i).ι).map (inverseProductMap c) ≫
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom) := by
    rw [inverseProductMap_frame]
    exact e.isIso_hom
  let hc : IsIso (C := PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
      (chartPresheafFrame (Cocycle.one (U := U)) i).hom :=
    (chartPresheafFrame (Cocycle.one (U := U)) i).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules (U i).toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hc).mp hh

lemma sheafification_isIso_of_chart {P Q : PresheafOfModules X.ringCatSheaf.obj}
    (f : P ⟶ Q) (hcover : ⊤ ≤ ⨆ i, U i)
    (hf : ∀ i, IsIso ((modulePresheafRestrict (U i).ι).map f)) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) := by
  apply PiExponent.NumericalAmpleness.isIso_of_locally_isIso
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover (show x ∈ (⊤ : X.Opens) from trivial))
  refine ⟨U i, hi, ?_⟩
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict (U i).ι) f).mpr
  have := hf i
  change IsIso ((PresheafOfModules.sheafification (𝟙 (U i).toScheme.ringCatSheaf.obj)).map
    ((modulePresheafRestrict (U i).ι).map f))
  infer_instance

end PiExponentSeshadri.LineBundleGluing

end

end OAI

end Source039_005

-- Source: OAI.NumberTheory.PiExponent.Approximation.CocycleTensorIso
section Source039_006


namespace OAI

namespace PiExponentSeshadri.LineBundleGluing
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open PiExponentSeshadri.Geometry PiExponentSeshadri.TensorPure
variable {X : Scheme} {ι : Type} {U : ι → X.Opens}

lemma tensorHom_restrict_isIso (W : X.Opens)
    {P P' Q Q' : PresheafOfModules X.ringCatSheaf.obj} (f : P ⟶ P') (g : Q ⟶ Q')
    [IsIso ((modulePresheafRestrict W.ι).map f)]
    [IsIso ((modulePresheafRestrict W.ι).map g)] :
    IsIso ((modulePresheafRestrict W.ι).map
      (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f g)) := by
  let R := modulePresheafRestrict W.ι
  let : MonoidalCategory (PresheafOfModules W.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := W.toScheme.presheaf)
  have hh : IsIso (R.map (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f g) ≫
      (modulePresheafTensorRestrict W P' Q').hom) := by
    rw [modulePresheafTensorRestrict_natural]
    change IsIso (_ ≫ (R.map f ⊗ₘ R.map g))
    infer_instance
  let hc : IsIso (C := PresheafOfModules W.toScheme.ringCatSheaf.obj)
      (modulePresheafTensorRestrict W P' Q').hom :=
    (modulePresheafTensorRestrict W P' Q').isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules W.toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hc).mp hh

def cocycleTensorComparison (c d : Cocycle U) (hcover : ⊤ ≤ ⨆ i, U i) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (presheaf c) (presheaf d)) ≅ moduleTensor X (sheaf c) (sheaf d) := by
  let f := PresheafOfModules.Monoidal.tensorHom (R := X.presheaf)
    ((adj X).unit.app (presheaf c)) ((adj X).unit.app (presheaf d))
  have ht : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) := by
    apply sheafification_isIso_of_chart f hcover
    intro i
    have := cocycleUnit_restrict_isIso c i
    have := cocycleUnit_restrict_isIso d i
    exact tensorHom_restrict_isIso (U i) _ _
  exact @asIso _ _ _ _ ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f) ht

def trivialSheafIso (hcover : ⊤ ≤ ⨆ i, U i) :
    sheaf (Cocycle.one (U := U)) ≅ structureSheaf X := by
  have ht : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (trivialCoefficientMap (U := U))) :=
    sheafification_isIso_of_chart _ hcover trivialCoefficientMap_restrict_isIso
  exact (@asIso _ _ _ _ ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (trivialCoefficientMap (U := U))) ht).symm ≪≫
      (asIso (adj X).counit).app (structureSheaf X)

def tensorInverseIso (c : Cocycle U) (hcover : ⊤ ≤ ⨆ i, U i) :
    moduleTensor X (sheaf c) (sheaf c.inverse) ≅ structureSheaf X := by
  have ht : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (inverseProductMap c)) :=
    sheafification_isIso_of_chart _ hcover (inverseProductMap_restrict_isIso c)
  exact (cocycleTensorComparison c c.inverse hcover).symm ≪≫
    @asIso _ _ _ _ ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (inverseProductMap c)) ht ≪≫
      trivialSheafIso hcover

end
end PiExponentSeshadri.LineBundleGluing

end OAI

end Source039_006

-- Source: OAI.NumberTheory.PiExponent.Geometry.LineBundleInverse
section Source039_007


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme}

def LineBundle.inverseCover (L : LineBundle X) (x : X) : X.Opens :=
  (L.locallyRankOne x).choose

lemma LineBundle.mem_inverseCover (L : LineBundle X) (x : X) :
    x ∈ L.inverseCover x := (L.locallyRankOne x).choose_spec.1

def LineBundle.inverseCoverFrame (L : LineBundle X) (x : X) :
    L.sheaf.restrict (L.inverseCover x).ι ≅ structureSheaf (L.inverseCover x).toScheme :=
  (L.locallyRankOne x).choose_spec.2.some

lemma LineBundle.inverseCover_covers (L : LineBundle X) :
    ⊤ ≤ ⨆ x, L.inverseCover x := by
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, L.mem_inverseCover x⟩

def LineBundle.inverseCocycle (L : LineBundle X) :
    LineBundleGluing.Cocycle L.inverseCover :=
  LineBundleFrameCocycle.ofFrames L.sheaf L.inverseCover L.inverseCoverFrame

def LineBundle.inverse (L : LineBundle X) : LineBundle X :=
  LineBundleGluing.lineBundle L.inverseCocycle.inverse L.inverseCover_covers

def lineTensorInverseIso (L : LineBundle X) :
    moduleTensor X L.sheaf L.inverse.sheaf ≅ structureSheaf X :=
  moduleTensorIso
    (LineBundleFrameCocycle.isoSheaf L.sheaf L.inverseCover L.inverseCoverFrame
      L.inverseCover_covers) (Iso.refl _) ≪≫
    LineBundleGluing.tensorInverseIso L.inverseCocycle L.inverseCover_covers

def moduleTensorInverseCancelIso (M : X.Modules) (L : LineBundle X) :
    moduleTensor X (moduleTensor X M L.sheaf) L.inverse.sheaf ≅ M :=
  moduleLineTensorAssoc M L L.inverse ≪≫
    moduleTensorIso (Iso.refl M) (lineTensorInverseIso L) ≪≫ moduleTensorRightUnit M

def LineBundle.dualSection (L : LineBundle X) (s : structureSheaf X ⟶ L.sheaf) :
    L.inverse.sheaf ⟶ structureSheaf X :=
  (moduleTensorUnit L.inverse.sheaf).inv ≫ moduleTensorMap s (𝟙 _) ≫
    (lineTensorInverseIso L).hom

end
end PiExponentSeshadri.Geometry

end OAI

end Source039_007

-- Source: OAI.NumberTheory.PiExponent.Approximation.InverseFrames
section Source039_008


namespace OAI

namespace PiExponent.InverseFrames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure
variable {X : Scheme.{0}} {M N : X.Modules}

def regularValue {P : X.Modules} (f : P ⟶ O X) (U : X.Opens)
    (x : P.val.obj (op U)) : Γ(X,U) := f.app U x

def pairingFrame (E : moduleTensor X M N ≅ O X) (e : M ≅ O X) : N ≅ O X :=
  (moduleTensorUnit N).symm ≪≫ moduleTensorIso e.symm (Iso.refl N) ≪≫ E

lemma unit_inv_pure (N : X.Modules) (U : X.Opens) (x : N.val.obj (op U)) :
    (moduleTensorUnit N).inv.app U x = PiExponentSeshadri.TensorPure.pure (O X) N U (1 : Γ(X,U)) x := by
  have h : (moduleTensorUnit N).hom.app U (PiExponentSeshadri.TensorPure.pure (O X) N U (1 : Γ(X,U)) x) = x := by
    change (moduleTensorUnit N).hom.app U
      (PiExponentSeshadri.TensorPure.pure (structureSheaf X) N U (1 : Γ(X,U)) x) = x
    exact (unit_pure N U (1 : Γ(X,U)) x).trans (one_smul Γ(X,U) (show Γ(N,U) from x))
  calc
    (moduleTensorUnit N).inv.app U x =
        (moduleTensorUnit N).inv.app U
          ((moduleTensorUnit N).hom.app U (PiExponentSeshadri.TensorPure.pure (O X) N U (1 : Γ(X,U)) x)) :=
      congrArg (fun z => (moduleTensorUnit N).inv.app U z) h.symm
    _ = _ := congrArg (fun f => f.app U (PiExponentSeshadri.TensorPure.pure (O X) N U (1 : Γ(X,U)) x))
      (moduleTensorUnit N).hom_inv_id

lemma pairingFrame_apply (E : moduleTensor X M N ≅ O X) (e : M ≅ O X)
    (U : X.Opens) (x : N.val.obj (op U)) :
    (pairingFrame E e).hom.app U x =
      E.hom.app U (PiExponentSeshadri.TensorPure.pure M N U (e.inv.app U (1 : Γ(X,U))) x) := by
  change E.hom.app U ((moduleTensorMap e.inv (𝟙 N)).app U
    ((moduleTensorUnit N).inv.app U x)) = _
  rw [unit_inv_pure]
  exact congrArg (fun z => E.hom.app U z)
    (PiExponentSeshadri.TensorPure.map_pure e.inv (𝟙 N) U (1 : Γ(X,U)) x)

lemma frame_generator_change (e f : M ≅ O X) :
    f.inv.app ⊤ (1 : Γ(X,⊤)) = (frameChange f e : Γ(X,⊤)) • e.inv.app ⊤ (1 : Γ(X,⊤)) := by
  have h := e.inv.app_smul (r := (frameChange f e : Γ(X,⊤)))
    (x := (1 : Γ(X,⊤)))
  change e.inv.app ⊤ ((frameChange f e : Γ(X,⊤)) * (1 : Γ(X,⊤)) : Γ(X,⊤)) = _ at h
  rw [mul_one] at h
  rw [← h]
  change f.inv.app ⊤ (1 : Γ(X,⊤)) = e.inv.app ⊤ (e.hom.app ⊤ (f.inv.app ⊤ (1 : Γ(X,⊤))))
  exact (congrArg (fun t => t.app ⊤ (f.inv.app ⊤ (1 : Γ(X,⊤)))) e.hom_inv_id).symm

lemma pairingFrame_change_apply (E : moduleTensor X M N ≅ O X)
    (e f : M ≅ O X) (x : N.val.obj (op (⊤ : X.Opens))) :
    regularValue (pairingFrame E f).hom ⊤ x =
      (frameChange f e : Γ(X,⊤)) * regularValue (pairingFrame E e).hom ⊤ x := by
  dsimp only [regularValue]
  have hf := pairingFrame_apply E f ⊤ x
  have he := pairingFrame_apply E e ⊤ x
  have hg := congrArg (fun m => E.hom.app ⊤ (PiExponentSeshadri.TensorPure.pure M N ⊤ m x))
    (frame_generator_change e f)
  have hs := congrArg (fun z => E.hom.app ⊤ z)
    (pure_smul_left M N ⊤ (frameChange f e : Γ(X,⊤)) (e.inv.app ⊤ (1 : Γ(X,⊤))) x)
  have hm := E.hom.app_smul (r := (frameChange f e : Γ(X,⊤)))
    (x := PiExponentSeshadri.TensorPure.pure M N ⊤ (e.inv.app ⊤ (1 : Γ(X,⊤))) x)
  exact hf.trans (hg.trans (hs.trans (hm.trans
    (congrArg (fun a : Γ(X,⊤) => (frameChange f e : Γ(X,⊤)) * a) he.symm))))

lemma pairingFrame_frameChange (E : moduleTensor X M N ≅ O X)
    (e f : M ≅ O X) :
    frameChange (pairingFrame E e) (pairingFrame E f) = frameChange f e := by
  apply Units.ext
  change (pairingFrame E f).hom.app ⊤ ((pairingFrame E e).inv.app ⊤ (1 : Γ(X,⊤))) = _
  change regularValue (pairingFrame E f).hom ⊤ ((pairingFrame E e).inv.app ⊤ (1 : Γ(X,⊤))) = _
  erw [pairingFrame_change_apply]
  have h := congrArg (fun t => t.app ⊤ (1 : Γ(X,⊤))) (pairingFrame E e).inv_hom_id
  change (pairingFrame E e).hom.app ⊤ ((pairingFrame E e).inv.app ⊤ (1 : Γ(X,⊤))) = (1 : Γ(X,⊤)) at h
  have hv : regularValue (pairingFrame E e).hom ⊤
      ((pairingFrame E e).inv.app ⊤ (1 : Γ(X,⊤))) = 1 := h
  rw [hv, mul_one]

lemma pairing_apply (E : moduleTensor X M N ≅ O X) (e : M ≅ O X)
    (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    regularValue E.hom U (PiExponentSeshadri.TensorPure.pure M N U m n) =
      regularValue e.hom U m * regularValue (pairingFrame E e).hom U n := by
  have hm : m = (regularValue e.hom U m) • e.inv.app U (1 : Γ(X,U)) := by
    have h := e.inv.app_smul (r := (regularValue e.hom U m))
      (x := (1 : Γ(X,U)))
    change e.inv.app U (regularValue e.hom U m * (1 : Γ(X,U)) : Γ(X,U)) = _ at h
    rw [mul_one] at h
    rw [← h]
    exact (congrArg (fun t => t.app U m) e.hom_inv_id).symm
  calc
    regularValue E.hom U (PiExponentSeshadri.TensorPure.pure M N U m n) =
        regularValue E.hom U (PiExponentSeshadri.TensorPure.pure M N U ((regularValue e.hom U m) • e.inv.app U (1 : Γ(X,U))) n) :=
      congrArg (fun z => regularValue E.hom U (PiExponentSeshadri.TensorPure.pure M N U z n)) hm
    _ = (regularValue e.hom U m) * regularValue E.hom U (PiExponentSeshadri.TensorPure.pure M N U (e.inv.app U (1 : Γ(X,U))) n) := by
      erw [pure_smul_left]
      exact E.hom.app_smul _ _
    _ = _ := by
      dsimp only [regularValue]
      rw [pairingFrame_apply]

lemma pairing_inverse_generator (E : moduleTensor X M N ≅ O X) (e : M ≅ O X)
    (U : X.Opens) (m : M.val.obj (op U)) :
    E.hom.app U (PiExponentSeshadri.TensorPure.pure M N U m ((pairingFrame E e).inv.app U (1 : Γ(X,U)))) = e.hom.app U m := by
  change regularValue E.hom U _ = regularValue e.hom U m
  erw [pairing_apply]
  have h := congrArg (fun t => t.app U (1 : Γ(X,U))) (pairingFrame E e).inv_hom_id
  change (pairingFrame E e).hom.app U ((pairingFrame E e).inv.app U (1 : Γ(X,U))) = (1 : Γ(X,U)) at h
  have hv : regularValue (pairingFrame E e).hom U
      ((pairingFrame E e).inv.app U (1 : Γ(X,U))) = 1 := h
  rw [hv, mul_one]

def dualMap (E : moduleTensor X M N ≅ O X) (s : O X ⟶ M) : N ⟶ O X :=
  (moduleTensorUnit N).inv ≫ moduleTensorMap s (𝟙 N) ≫ E.hom

lemma dualMap_apply (E : moduleTensor X M N ≅ O X) (s : O X ⟶ M)
    (U : X.Opens) (n : N.val.obj (op U)) :
    (dualMap E s).app U n = E.hom.app U (PiExponentSeshadri.TensorPure.pure M N U (s.app U (1 : Γ(X,U))) n) := by
  change E.hom.app U ((moduleTensorMap s (𝟙 N)).app U
    ((moduleTensorUnit N).inv.app U n)) = _
  rw [unit_inv_pure]
  exact congrArg (fun z => E.hom.app U z)
    (PiExponentSeshadri.TensorPure.map_pure s (𝟙 N) U (1 : Γ(X,U)) n)

lemma dualMap_coefficient (E : moduleTensor X M N ≅ O X) (e : M ≅ O X)
    (s : O X ⟶ M) :
    endValue ((pairingFrame E e).inv ≫ dualMap E s) = coefficient e s := by
  change (dualMap E s).app ⊤ ((pairingFrame E e).inv.app ⊤ (1 : Γ(X,⊤))) = e.hom.app ⊤ (s.app ⊤ (1 : Γ(X,⊤)))
  exact (dualMap_apply E s ⊤ ((pairingFrame E e).inv.app ⊤ (1 : Γ(X,⊤)))).trans
    (pairing_inverse_generator E e ⊤ (s.app ⊤ (1 : Γ(X,⊤))))

def restrictPairing (E : moduleTensor X M N ≅ O X) (U : X.Opens) :
    moduleTensor U.toScheme (M.restrict U.ι) (N.restrict U.ι) ≅ O U.toScheme :=
  (moduleTensorRestrict U M N).symm ≪≫
    (Scheme.Modules.restrictFunctor U.ι).mapIso E ≪≫ Scheme.Modules.restrictUnitIso U.ι

def inverseOpenFrame (E : moduleTensor X M N ≅ O X) (U : X.Opens)
    (e : M.restrict U.ι ≅ O U.toScheme) : N.restrict U.ι ≅ O U.toScheme :=
  pairingFrame (restrictPairing E U) e

lemma inverseOpenFrame_frameChange (E : moduleTensor X M N ≅ O X) (U : X.Opens)
    (e f : M.restrict U.ι ≅ O U.toScheme) :
    frameChange (inverseOpenFrame E U e) (inverseOpenFrame E U f) = frameChange f e :=
  pairingFrame_frameChange (restrictPairing E U) e f

end
end PiExponent.InverseFrames

end OAI

end Source039_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.InverseFrameRestriction
section Source039_009


namespace OAI

namespace PiExponent.InverseFrames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure
variable {X : Scheme.{0}} {M N : X.Modules}

lemma restrictPairing_pure (E : moduleTensor X M N ≅ O X) (U : X.Opens)
    (A : U.toScheme.Opens) (m : Γ(M.restrict U.ι,A)) (n : Γ(N.restrict U.ι,A)) :
    (restrictPairing E U).hom.app A (PiExponentSeshadri.TensorPure.pure (M.restrict U.ι) (N.restrict U.ι) A m n) =
      E.hom.app (U.ι ''ᵁ A) (PiExponentSeshadri.TensorPure.pure M N (U.ι ''ᵁ A) m n) := by
  change (Scheme.Modules.restrictUnitIso U.ι).hom.app A
    (((Scheme.Modules.restrictFunctor U.ι).map E.hom).app A
      ((moduleTensorRestrict U M N).inv.app A
        (PiExponentSeshadri.TensorPure.pure (M.restrict U.ι) (N.restrict U.ι) A m n))) = _
  refine (congrArg (fun z => (Scheme.Modules.restrictUnitIso U.ι).hom.app A
    (((Scheme.Modules.restrictFunctor U.ι).map E.hom).app A z))
    (restrict_pure_inv U M N A m n)).trans ?_
  change (U.ι.appIso A).hom (E.hom.app (U.ι ''ᵁ A) (PiExponentSeshadri.TensorPure.pure M N (U.ι ''ᵁ A) m n)) = _
  rw [Scheme.Opens.ι_appIso]
  rfl

lemma inverseOpenFrame_pairing (E : moduleTensor X M N ≅ O X) (U : X.Opens)
    (e : M.restrict U.ι ≅ O U.toScheme)
    (A : U.toScheme.Opens) (m : Γ(M.restrict U.ι,A)) (n : Γ(N.restrict U.ι,A)) :
    E.hom.app (U.ι ''ᵁ A) (PiExponentSeshadri.TensorPure.pure M N (U.ι ''ᵁ A) m n) =
      regularValue e.hom A m * regularValue (inverseOpenFrame E U e).hom A n := by
  rw [← restrictPairing_pure]
  exact pairing_apply (restrictPairing E U) e A m n

lemma pairing_restrict (E : moduleTensor X M N ≅ O X) {U V : X.Opens}
    (h : V ≤ U) (m : Γ(M,U)) (n : Γ(N,U)) :
    X.presheaf.map (homOfLE h).op (E.hom.app U (PiExponentSeshadri.TensorPure.pure M N U m n)) =
      E.hom.app V (PiExponentSeshadri.TensorPure.pure M N V (M.presheaf.map (homOfLE h).op m)
        (N.presheaf.map (homOfLE h).op n)) := by
  have hn := CategoryTheory.congr_fun (E.hom.mapPresheaf.naturality (homOfLE h).op)
    (PiExponentSeshadri.TensorPure.pure M N U m n)
  change E.hom.app V ((moduleTensor X M N).presheaf.map (homOfLE h).op
    (PiExponentSeshadri.TensorPure.pure M N U m n)) =
    X.presheaf.map (homOfLE h).op (E.hom.app U (PiExponentSeshadri.TensorPure.pure M N U m n)) at hn
  exact hn.symm.trans (congrArg (fun z => E.hom.app V z)
    (pure_restrict M N (homOfLE h) m n))

private lemma opPacked_Source039_009_restrictionMap_cycle {C : Type*} [Category C]
    (F : X.Opensᵒᵖ ⥤ C) {U V : X.Opens} (h : V ≤ U) (k : U ≤ V) :
    F.map (homOfLE h).op ≫ F.map (homOfLE k).op = 𝟙 (F.obj (op U)) := by
  rw [← Functor.map_comp]
  rw [show (homOfLE h).op ≫ (homOfLE k).op = 𝟙 (op U) from Subsingleton.elim _ _]
  exact F.map_id _

lemma inverseOpenFrame_restrict_pairing (E : moduleTensor X M N ≅ O X)
    {U V : X.Opens} (h : V ≤ U) (e : M.restrict U.ι ≅ O U.toScheme)
    (A : V.toScheme.Opens) (m : Γ(M.restrict V.ι,A)) (n : Γ(N.restrict V.ι,A)) :
    E.hom.app (V.ι ''ᵁ A) (PiExponentSeshadri.TensorPure.pure M N (V.ι ''ᵁ A) m n) =
      regularValue (restrictOpenFrame h e).hom A m *
        regularValue (restrictOpenFrame h (inverseOpenFrame E U e)).hom A n := by
  let B := X.homOfLE h ''ᵁ A
  have h₁ : V.ι ''ᵁ A ≤ U.ι ''ᵁ B := by simp -congrConsts [B, ← Scheme.Hom.comp_image]
  have h₂ : U.ι ''ᵁ B ≤ V.ι ''ᵁ A := by simp -congrConsts [B, ← Scheme.Hom.comp_image]
  let m' := M.presheaf.map (homOfLE h₂).op m
  let n' := N.presheaf.map (homOfLE h₂).op n
  have hp := inverseOpenFrame_pairing E U e B m' n'
  have hs := congrArg (fun x : Γ(U.toScheme,B) => X.presheaf.map (homOfLE h₁).op x) hp
  have hs := hs.trans ((X.presheaf.map (homOfLE h₁).op).hom.map_mul _ _)
  have hr := pairing_restrict E h₁ m' n'
  have hm : M.presheaf.map (homOfLE h₁).op m' = m := by
    change (M.presheaf.map _ ≫ M.presheaf.map _) m = m
    exact CategoryTheory.congr_fun (opPacked_Source039_009_restrictionMap_cycle M.presheaf h₂ h₁) m
  have hn : N.presheaf.map (homOfLE h₁).op n' = n := by
    change (N.presheaf.map _ ≫ N.presheaf.map _) n = n
    exact CategoryTheory.congr_fun (opPacked_Source039_009_restrictionMap_cycle N.presheaf h₂ h₁) n
  rw [hm, hn] at hr
  dsimp only [regularValue]
  rw [restrictOpenFrame_app, restrictOpenFrame_app]
  exact hr.symm.trans hs

lemma inverseOpenFrame_restrict (E : moduleTensor X M N ≅ O X)
    {U V : X.Opens} (h : V ≤ U) (e : M.restrict U.ι ≅ O U.toScheme) :
    restrictOpenFrame h (inverseOpenFrame E U e) =
      inverseOpenFrame E V (restrictOpenFrame h e) := by
  apply Iso.ext
  ext A n
  let eV := restrictOpenFrame h e
  have h1 := inverseOpenFrame_restrict_pairing E h e A (eV.inv.app A (1 : Γ(V.toScheme,A))) n
  have h2 := inverseOpenFrame_pairing E V eV A (eV.inv.app A (1 : Γ(V.toScheme,A))) n
  have he : regularValue eV.hom A (eV.inv.app A (1 : Γ(V.toScheme,A))) = (1 : Γ(V.toScheme,A)) :=
    congrArg (fun g => g.app A (1 : Γ(V.toScheme,A))) eV.inv_hom_id
  change _ = regularValue eV.hom A (eV.inv.app A (1 : Γ(V.toScheme,A))) * _ at h1
  rw [he, one_mul] at h1 h2
  exact h1.symm.trans h2

end
end PiExponent.InverseFrames

end OAI

end Source039_009

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeFrames
section Source039_010


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.InverseFrames
variable {X : Scheme} {M N : X.Modules}

def negativeCoordinateFrame (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si : O X ⟶ M) :
    N.restrict (SectionOpens.isoOpen si).ι ≅ O (SectionOpens.isoOpen si).toScheme :=
  inverseOpenFrame E _ (coordinatePowerFrame si n)

lemma negativeCoordinateFrame_frameChange (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si sj : O X ⟶ M)
    {W : X.Opens} (hi : W ≤ SectionOpens.isoOpen si) (hj : W ≤ SectionOpens.isoOpen sj) :
    W.topIso.hom
      (frameChange (restrictOpenFrame hi (negativeCoordinateFrame n E si))
        (restrictOpenFrame hj (negativeCoordinateFrame n E sj)) : Γ(W.toScheme,⊤)) =
      coordinateRatioOn si sj hi ^ n := by
  have h := (congrArg₂
    (fun e f : N.restrict W.ι ≅ O W.toScheme => frameChange e f)
    (inverseOpenFrame_restrict E hi (coordinatePowerFrame si n))
    (inverseOpenFrame_restrict E hj (coordinatePowerFrame sj n))).trans
      (inverseOpenFrame_frameChange E W _ _)
  have hv := congrArg
    (fun z : Γ(W.toScheme,⊤)ˣ => W.topIso.hom (z : Γ(W.toScheme,⊤))) h
  refine hv.trans ?_
  erw [coordinatePowerFrame_frameChange, map_pow, topIso_hom_restrict]
  rfl

lemma negativeCoordinateFrame_hom_change_restrict (n : ℕ)
    (E : moduleTensor X (modulePow X M n) N ≅ O X) (si sj : O X ⟶ M)
    {U W : X.Opens} (hi : U ≤ SectionOpens.isoOpen si)
    (hj : W ≤ SectionOpens.isoOpen sj) (h : W ≤ U)
    (b : freeOpen X.ringCatSheaf U ⟶ N) :
    framedHomCoefficientsEquiv W N (restrictOpenFrame hj (negativeCoordinateFrame n E sj))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
      coordinateRatioOn si sj (h.trans hi) ^ n * X.presheaf.map (homOfLE h).op
        (framedHomCoefficientsEquiv U N (restrictOpenFrame hi (negativeCoordinateFrame n E si)) b) := by
  erw [framedHomCoefficientsEquiv_change W N
    (restrictOpenFrame (h.trans hi) (negativeCoordinateFrame n E si)),
    negativeCoordinateFrame_frameChange]
  congr 1
  have hr := framedHomCoefficientsEquiv_restrict N h
    (restrictOpenFrame hi (negativeCoordinateFrame n E si)) b
  rw [restrictOpenFrame_trans] at hr
  exact hr

end
end PiExponentSeshadri.Projective

end OAI

end Source039_010

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeTransitions
section Source039_011


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveLaurentTransitions
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)

lemma coordinateFiniteRingEquiv_cross_ratio_full (i j : σ)
    (b : Finset (ChartVariables j))
    (hi : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s i)) (l : σ) :
    overlapToFull j b (coordinateFiniteRingEquiv M s k hc f hf j b
      (coordinateRatioOn (s i) (s l) hi)) =
      AddMonoidAlgebra.single (standardExponent l 1 - standardExponent i 1) 1 := by
  let r := coordinateFiniteRingEquiv M s k hc f hf j b
  let hj : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s j) := inf_le_left
  have hinv : r (coordinateRatioOn (s j) (s i) hj) *
      r (coordinateRatioOn (s i) (s j) hi) = 1 := by
    rw [← map_mul, coordinateRatioOn_reciprocal, map_one]
  calc
    _ = overlapToFull j b
        (r (coordinateRatioOn (s j) (s l) hj) * r (coordinateRatioOn (s i) (s j) hi)) := by
      rw [coordinateRatioOn_change (s j) (s i) (s l) hj hi, map_mul, mul_comm]
    _ = _ := overlapToFull_ratio i j l b _ _ _
      (coordinateFiniteRingEquiv_ratio_full M s k hc f hf j b l)
      (coordinateFiniteRingEquiv_ratio_full M s k hc f hf j b i) hinv

lemma coordinateNegativeFrameFactor_full (n : ℕ) (i j : σ)
    (b : Finset (ChartVariables j))
    (hi : coordinateFiniteOpen M s j b ≤ SectionOpens.isoOpen (s i)) :
    overlapToFull j b
      ((coordinateFiniteRingEquiv M s k hc f hf j b
        (coordinateRatioOn (s i) (s j) hi)) ^ n) =
      AddMonoidAlgebra.single
        (standardExponent i (-(n : ℤ)) - standardExponent j (-(n : ℤ))) 1 := by
  classical
  rw [map_pow, coordinateFiniteRingEquiv_cross_ratio_full,
    AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  funext a
  simp -congrConsts only [Pi.smul_apply, Pi.sub_apply, standardExponent]
  split_ifs <;> simp -congrConsts

lemma coordinateNegativeLaurent_change (n : ℕ) (i j : σ)
    (a : Finset (ChartVariables i)) (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
    (z : Localization.Away (chartProduct (R := K) i a)) :
    overlapLaurent j (-(n : ℤ)) b
      ((coordinateFiniteRingEquiv M s k hc f hf j b
        (coordinateRatioOn (s i) (s j) (h.trans inf_le_left))) ^ n *
        coordinateFiniteTransition M s k hc f hf i j a b h z) =
      overlapLaurent i (-(n : ℤ)) a z :=
  overlapLaurent_change_pivot i j (-(n : ℤ)) a b
    (coordinateFiniteTransition M s k hc f hf i j a b h)
    (coordinateFiniteTransition_full M s k hc f hf i j a b h) _
    (coordinateNegativeFrameFactor_full M s k hc f hf n i j b (h.trans inf_le_left)) z

end
end PiExponentSeshadri.Projective

end OAI

end Source039_011

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeCoordinates
section Source039_012


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveCoordinateAcyclicity
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
variable (n : ℕ) (N : X.Modules) (E : moduleTensor X (modulePow X M n) N ≅ O X)

lemma negativeCoordinateOverlap_restrict (i j : σ)
    (a : Finset (ChartVariables i)) (b : Finset (ChartVariables j))
    (h : coordinateFiniteOpen M s j b ≤ coordinateFiniteOpen M s i a)
    (z : freeOpen X.ringCatSheaf (coordinateFiniteOpen M s i a) ⟶ N) :
    coordinateFramedOverlap M s k hc f hf N (fun i => negativeCoordinateFrame n E (s i))
      (-(n : ℤ)) j b (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z) =
    coordinateFramedOverlap M s k hc f hf N (fun i => negativeCoordinateFrame n E (s i))
      (-(n : ℤ)) i a z := by
  let ci := framedHomCoefficientsEquiv (coordinateFiniteOpen M s i a) N
    (restrictOpenFrame inf_le_left (negativeCoordinateFrame n E (s i))) z
  let ri := coordinateFiniteRingEquiv M s k hc f hf i a
  let rj := coordinateFiniteRingEquiv M s k hc f hf j b
  let u := coordinateRatioOn (s i) (s j) (h.trans inf_le_left)
  have ht : coordinateFiniteTransition M s k hc f hf i j a b h (ri ci) =
      rj (X.presheaf.map (homOfLE h).op ci) := by
    simp -congrConsts only [coordinateFiniteTransition, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ri, RingEquiv.symm_apply_apply, rj]
  dsimp only [coordinateFramedOverlap, framedLaurentOverlap, framedHomRingEquiv]
  dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.trans_apply, RingEquiv.coe_toAddEquiv]
  change overlapLaurent j (-(n : ℤ)) b
    (rj (framedHomCoefficientsEquiv (coordinateFiniteOpen M s j b) N
      (restrictOpenFrame inf_le_left (negativeCoordinateFrame n E (s j)))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z))) =
    overlapLaurent i (-(n : ℤ)) a (ri ci)
  have hcoef : framedHomCoefficientsEquiv (coordinateFiniteOpen M s j b) N
      (restrictOpenFrame inf_le_left (negativeCoordinateFrame n E (s j)))
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ z) =
      u ^ n * X.presheaf.map (homOfLE h).op ci :=
    negativeCoordinateFrame_hom_change_restrict n E (s i) (s j)
      (U := coordinateFiniteOpen M s i a) (W := coordinateFiniteOpen M s j b)
      inf_le_left inf_le_left h z
  rw [hcoef, map_mul, map_pow]
  change overlapLaurent j (-(n : ℤ)) b
    ((rj u) ^ n * rj (X.presheaf.map (homOfLE h).op ci)) = _
  rw [← ht]
  exact coordinateNegativeLaurent_change M s k hc f hf n i j a b h (ri ci)

def negativeCoordinateLaurentPresentation :
    PiExponent.ProjectiveTwistCech.LaurentCechPresentation (K := K)
      (fun i => SectionOpens.isoOpen (s i)) N (-(n : ℤ)) :=
  coordinateFramedLaurentPresentation M s k hc f hf N
    (fun i => negativeCoordinateFrame n E (s i)) (-(n : ℤ))
    (negativeCoordinateOverlap_restrict M s k hc f hf n N E)

def coordinateInversePowerLaurentPresentation :
    PiExponent.ProjectiveTwistCech.LaurentCechPresentation (K := K)
      (fun i => SectionOpens.isoOpen (s i))
      (((coordinateLineBundle M s hc).pow n).inverse.sheaf) (-(n : ℤ)) :=
  negativeCoordinateLaurentPresentation M s k hc f hf n _
    (lineTensorInverseIso ((coordinateLineBundle M s hc).pow n))

end
end PiExponentSeshadri.Projective

end OAI

end Source039_012

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveNegativeScalars
section Source039_013


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque
open PiExponent.GeometrySupport.ProjectiveCoordinateAcyclicity
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] coordinateFramedTuple negativeCoordinateFrame
private abbrev opPacked_Source039_013_opPrivate039_013_schemeFreeOpen (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U

variable {X : Scheme} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆i,SectionOpens.isoOpen (s i))=⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc=f.hom)
variable (n : ℕ) (N : X.Modules) (E : moduleTensor X (modulePow X M n) N ≅ O X)
local instance instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomSheafOfModulesRingCatSheafFreeOpen_1
    (U : X.Opens) (P : X.Modules) :
    Module Γ(X,⊤) (opPacked_Source039_013_opPrivate039_013_schemeFreeOpen X U ⟶ P) := sheafHomModule X _ P

lemma negativeCoordinateLaurentPresentation_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : opPacked_Source039_013_opPrivate039_013_schemeFreeOpen X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶ N) :
    (negativeCoordinateLaurentPresentation M s k hc f hf n N E).coefficient q t ((k c) • b) =
      c • (negativeCoordinateLaurentPresentation M s k hc f hf n N E).coefficient q t b :=
  coordinateFramedTuple_smul M s k hc f hf N (fun i => negativeCoordinateFrame n E (s i))
    (-(n : ℤ)) q t c b

lemma coordinateInversePowerLaurentPresentation_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : opPacked_Source039_013_opPrivate039_013_schemeFreeOpen X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶
        ((coordinateLineBundle M s hc).pow n).inverse.sheaf) :
    (coordinateInversePowerLaurentPresentation M s k hc f hf n).coefficient q t ((k c) • b) =
      c • (coordinateInversePowerLaurentPresentation M s k hc f hf n).coefficient q t b :=
  negativeCoordinateLaurentPresentation_smul M s k hc f hf n _
    (lineTensorInverseIso ((coordinateLineBundle M s hc).pow n)) q t c b

lemma coordinateLaurentCechPresentation_smul (q : ℕ) (t : Fin (q + 1) → σ)
    (c : K) (b : opPacked_Source039_013_opPrivate039_013_schemeFreeOpen X
      (PiExponent.GeometrySupport.CechHigher.intersection (fun i => SectionOpens.isoOpen (s i)) t) ⟶
        modulePow X M n) :
    (coordinateLaurentCechPresentation M s k hc f hf n).coefficient q t ((k c) • b) =
      c • (coordinateLaurentCechPresentation M s k hc f hf n).coefficient q t b := by
  have h :
      coordinateFramedTuple M s k hc f hf (modulePow X M n)
        (fun i => coordinatePowerFrame (s i) n) n q t ((k c) • b) =
      c • coordinateFramedTuple M s k hc f hf (modulePow X M n)
        (fun i => coordinatePowerFrame (s i) n) n q t b := by
    simpa -congrConsts only using! coordinateFramedTuple_smul M s k hc f hf (modulePow X M n)
      (fun i => coordinatePowerFrame (s i) n) n q t c b
  erw [coordinateFramedTuple, coordinateFramedOverlap] at h
  simpa -congrConsts only [coordinateLaurentCechPresentation,
    PiExponent.GeometrySupport.ProjectiveTupleCharts.coordinateTupleCoefficient,
    coordinatePowerOverlap] using! h

end
end PiExponentSeshadri.Projective

end OAI

end Source039_013

-- Source: OAI.NumberTheory.PiExponent.Cohomology.EulerExact
section Source040_000


namespace OAI

noncomputable section

namespace PiExponentSeshadri

namespace Cohomology
open CategoryTheory CategoryTheory.Abelian

def alternatingTrunc (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d+1), (-1 : ℤ)^i * a i

lemma alternatingTrunc_succ (a : ℕ → ℤ) (d : ℕ) :
    alternatingTrunc a (d+1) = alternatingTrunc a d + (-1 : ℤ)^(d+1) * a (d+1) := by
  exact Finset.sum_range_succ _ _

lemma alternating_rank_identity (a b c f g h : ℕ → ℤ)
    (hB : ∀ n, b n = f n + g n) (hC : ∀ n, c n = g n + h n)
    (hA0 : a 0 = f 0) (hA : ∀ n, a (n+1) = h n + f (n+1)) (d : ℕ) :
    alternatingTrunc b d - alternatingTrunc a d - alternatingTrunc c d =
      (-1 : ℤ)^(d+1) * h d := by
  induction d with
  | zero => simp -congrConsts [alternatingTrunc, hB, hC, hA0]
  | succ d ih =>
    simp -congrConsts only [alternatingTrunc_succ]
    calc
      _ = (alternatingTrunc b d - alternatingTrunc a d - alternatingTrunc c d) +
          (-1 : ℤ)^(d+1) * (b (d+1) - a (d+1) - c (d+1)) := by ring
      _ = _ := by rw [ih, hB, hC, hA, pow_succ _ (d+1)]; ring

lemma finrank_middle_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hfg : Function.Exact f g) :
    Module.finrank K V = Module.finrank K f.range + Module.finrank K g.range := by
  have hh := LinearMap.finrank_range_add_finrank_ker g
  rw [hfg.linearMap_ker_eq] at hh
  omega

universe w v u t
variable {K : Type t} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear K C] [HasExt.{w} C]

def extEuler (E M : C) (d : ℕ) : ℤ :=
  alternatingTrunc (fun n => Module.finrank K (Ext E M n)) d

variable (E : C) {S : ShortComplex C} (hS : S.ShortExact)

def cohomologyMap₁ (n : ℕ) : Ext E S.X₁ n →ₗ[K] Ext E S.X₂ n :=
  (Ext.mk₀ S.f).postcompOfLinear K E (add_zero n)

def cohomologyMap₂ (n : ℕ) : Ext E S.X₂ n →ₗ[K] Ext E S.X₃ n :=
  (Ext.mk₀ S.g).postcompOfLinear K E (add_zero n)

def cohomologyBoundary (n : ℕ) : Ext E S.X₃ n →ₗ[K] Ext E S.X₁ (n+1) :=
  hS.extClass.postcompOfLinear K E rfl

include hS in
lemma cohomology_exact₂ (n : ℕ) :
    Function.Exact (cohomologyMap₁ (K := K) E (S := S) n)
      (cohomologyMap₂ (K := K) E (S := S) n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₂ E hS x
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) = 0
    simp -congrConsts [Ext.mk₀_comp_mk₀]

lemma cohomology_exact₃ (n : ℕ) :
    Function.Exact (cohomologyMap₂ (K := K) E (S := S) n)
      (cohomologyBoundary (K := K) E hS n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₃ E hS x rfl
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

lemma cohomology_exact₁ (n : ℕ) :
    Function.Exact (cohomologyBoundary (K := K) E hS n)
      (cohomologyMap₁ (K := K) E (S := S) (n+1)) := by
  intro x
  constructor
  · exact fun hx => Ext.covariant_sequence_exact₁ E hS x hx rfl
  · rintro ⟨y, rfl⟩
    change (y.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (n+1)) = 0
    rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]

theorem extEuler_add_of_boundary_zero (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₃ n))
    (hvan : cohomologyBoundary (K := K) E hS d = 0) :
    extEuler (K := K) E S.X₂ d =
      extEuler (K := K) E S.X₁ d + extEuler (K := K) E S.X₃ d := by
  classical
  let a (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₁ n)
  let b (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₂ n)
  let c (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₃ n)
  let f (n : ℕ) : ℤ := Module.finrank K (cohomologyMap₁ (K := K) E (S := S) n).range
  let g (n : ℕ) : ℤ := Module.finrank K (cohomologyMap₂ (K := K) E (S := S) n).range
  let h (n : ℕ) : ℤ := Module.finrank K (cohomologyBoundary (K := K) E hS n).range
  have hB (n : ℕ) (hn : n ≤ d) : b n = f n + g n := by
    let := hfinite₂ n hn
    dsimp only [b, f, g]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₂ (K := K) E hS n)
  have hC (n : ℕ) (hn : n ≤ d) : c n = g n + h n := by
    let := hfinite₃ n hn
    dsimp only [c, g, h]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₃ (K := K) E hS n)
  have hA0 : a 0 = f 0 := by
    have : Mono S.f := hS.mono_f
    dsimp only [a, f]
    exact_mod_cast (LinearMap.finrank_range_of_inj
      (f := cohomologyMap₁ (K := K) E (S := S) 0)
      (Ext.postcomp_mk₀_injective_of_mono E S.f)).symm
  have hA (n : ℕ) (hn : n+1 ≤ d) : a (n+1) = h n + f (n+1) := by
    let := hfinite₁ (n+1) hn
    dsimp only [a, h, f]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₁ (K := K) E hS n)
  have hind (n : ℕ) (hn : n ≤ d) :
      alternatingTrunc b n - alternatingTrunc a n - alternatingTrunc c n =
        (-1 : ℤ)^(n+1) * h n := by
    induction n with
    | zero => simp -congrConsts [alternatingTrunc, hB 0 hn, hC 0 hn, hA0]
    | succ n ih =>
      have hi := ih (by omega)
      simp -congrConsts only [alternatingTrunc_succ]
      calc
        _ = (alternatingTrunc b n - alternatingTrunc a n - alternatingTrunc c n) +
          (-1 : ℤ)^(n+1) * (b (n+1) - a (n+1) - c (n+1)) := by ring
        _ = _ := by rw [hi, hB (n+1) hn, hC (n+1) hn, hA n hn, pow_succ _ (n+1)]; ring
  have hd : h d = 0 := by
    dsimp only [h]
    rw [hvan, LinearMap.range_zero]
    rw [finrank_bot]
    rfl
  have hh := hind d le_rfl
  rw [hd, mul_zero] at hh
  change alternatingTrunc b d = alternatingTrunc a d + alternatingTrunc c d
  omega

include hS in

theorem extEuler_add (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₃ n))
    [Subsingleton (Ext E S.X₁ (d+1))] :
    extEuler (K := K) E S.X₂ d =
      extEuler (K := K) E S.X₁ d + extEuler (K := K) E S.X₃ d :=
  extEuler_add_of_boundary_zero E hS d hfinite₁ hfinite₂ hfinite₃ (Subsingleton.elim _ _)

end Cohomology

namespace Geometry
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))

@[instance_reducible]
def sheafComplexLinear : Linear ℂ X.Modules where
  homModule M N := Module.compHom _ (baseScalars f)
  smul_comp M N P r g h := by
    change ((baseScalars f r) • g) ≫ h = (baseScalars f r) • (g ≫ h)
    exact Linear.smul_comp _ _ _ _ _ _
  comp_smul M N P g r h := by
    change g ≫ ((baseScalars f r) • h) = (baseScalars f r) • (g ≫ h)
    exact Linear.comp_smul _ _ _ _ _ _

@[instance_reducible]
def complexExtModule (M : X.Modules) (n : ℕ) : Module ℂ (cohomology M n) :=
  letI := sheafComplexLinear f
  inferInstance

lemma complexExtModule_eq (M : X.Modules) (n : ℕ) :
    complexExtModule f M n = Module.compHom (cohomology M n) (baseScalars f) := by
  apply Module.ext'
  intro r x
  let := sheafComplexLinear f
  change r • x = (baseScalars f r) • x
  rw [Ext.smul_eq_comp_mk₀ (R := ℂ), Ext.smul_eq_comp_mk₀ (R := Γ(X, ⊤))]
  rfl

lemma eulerCharacteristic_eq_extEuler (M : X.Modules) (d : ℕ) :
    eulerCharacteristic f d M =
      letI := sheafComplexLinear f
      Cohomology.extEuler (K := ℂ) (structureSheaf X) M d := by
  unfold eulerCharacteristic Cohomology.extEuler Cohomology.alternatingTrunc
  apply Finset.sum_congr rfl
  intro n hn
  have hh := complexExtModule_eq f M n
  unfold cohomologyDimension
  rw [← hh]

theorem eulerCharacteristic_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₁ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₂ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₃ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₃ n))
    [Subsingleton (cohomology S.X₁ (d+1))] :
    eulerCharacteristic f d S.X₂ =
      eulerCharacteristic f d S.X₁ + eulerCharacteristic f d S.X₃ := by
  let := sheafComplexLinear f
  rw [eulerCharacteristic_eq_extEuler, eulerCharacteristic_eq_extEuler,
    eulerCharacteristic_eq_extEuler]
  apply Cohomology.extEuler_add (K := ℂ) (structureSheaf X) hS d
  · intro n hn
    have hh := complexExtModule_eq f S.X₁ n
    change @FiniteDimensional ℂ (cohomology S.X₁ n) _ _ (complexExtModule f S.X₁ n)
    rw [hh]
    exact hfinite₁ n hn
  · intro n hn
    have hh := complexExtModule_eq f S.X₂ n
    change @FiniteDimensional ℂ (cohomology S.X₂ n) _ _ (complexExtModule f S.X₂ n)
    rw [hh]
    exact hfinite₂ n hn
  · intro n hn
    have hh := complexExtModule_eq f S.X₃ n
    change @FiniteDimensional ℂ (cohomology S.X₃ n) _ _ (complexExtModule f S.X₃ n)
    rw [hh]
    exact hfinite₃ n hn

end Geometry

end PiExponentSeshadri

end

end OAI

end Source040_000

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedPushforwardLinear
section Source040_001


namespace OAI

namespace PiExponent.ClosedImmersionSerreTransfer

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite PiExponentSeshadri.Geometry

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local instance closedPushforwardLinearSourceHasExt : HasExt.{1} X.Modules := schemeHasExt
local instance closedPushforwardLinearTargetHasExt : HasExt.{1} Y.Modules := schemeHasExt

lemma baseScalars_comp_actual (p : Y ⟶ Spec (CommRingCat.of ℂ)) :
    baseScalars (f ≫ p) = f.appTop.hom.comp (baseScalars p) := by
  ext c
  simp -congrConsts only [baseScalars, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply]

lemma scalar_naturality (p : Y ⟶ Spec (CommRingCat.of ℂ)) (U : Y.Opens) (r : ℂ) :
    restrictScalar X (f ⁻¹ᵁ U) (baseScalars (f ≫ p) r) =
      f.app U (restrictScalar Y U (baseScalars p r)) := by
  rw [baseScalars_comp_actual]
  change X.presheaf.map (homOfLE le_top).op (f.appTop (baseScalars p r)) = _
  exact (CategoryTheory.congr_fun (f.naturality (homOfLE le_top).op) (baseScalars p r)).symm

theorem complexLinearPushforward (p : Y ⟶ Spec (CommRingCat.of ℂ)) :
    letI := sheafComplexLinear (f ≫ p)
    letI := sheafComplexLinear p
    (Scheme.Modules.pushforward f).Linear ℂ := by
  let := sheafComplexLinear (f ≫ p)
  let := sheafComplexLinear p
  constructor
  intro M N g r
  ext U m
  let y : Γ(N, f ⁻¹ᵁ U) := g.val.app (op (f ⁻¹ᵁ U)) m
  change restrictScalar X (f ⁻¹ᵁ U) (baseScalars (f ≫ p) r) • y =
    f.app U (restrictScalar Y U (baseScalars p r)) • y
  rw [scalar_naturality]

variable [IsClosedImmersion f]

lemma cohomologyMap_comp {M N : X.Modules} {n m k : ℕ}
    (x : cohomology M n) (y : Ext.{1} M N m) (h : n + m = k) :
    cohomologyMap f N k (x.comp y h) =
      (cohomologyMap f M n x).comp (y.mapExactFunctor (Scheme.Modules.pushforward f)) h :=
  PiExponentSeshadri.ExtSectionComparison.mapFrom_comp
    (Scheme.Modules.pushforward f) (structureMap f) x y h

def typedCohomologyMap (M : X.Modules) (n : ℕ) :
    cohomology M n →+ cohomology ((Scheme.Modules.pushforward f).obj M) n :=
  cohomologyMap f M n

lemma typedCohomologyMap_comp {M N : X.Modules} {n m k : ℕ}
    (x : cohomology M n) (y : Ext.{1} M N m) (h : n + m = k) :
    typedCohomologyMap f N k (x.comp y h) =
      (typedCohomologyMap f M n x).comp
        (y.mapExactFunctor (Scheme.Modules.pushforward f)) h :=
  cohomologyMap_comp f x y h

lemma typedCohomologyMap_bijective (M : X.Modules) (n : ℕ) :
    Function.Bijective (typedCohomologyMap f M n) :=
  cohomologyMap_bijective f M n

def cohomologyLinearMap (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    letI := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
    cohomology M n →ₗ[ℂ] cohomology ((Scheme.Modules.pushforward f).obj M) n := by
  letI := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
  letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
  exact { toFun := typedCohomologyMap f M n
          map_add' := (typedCohomologyMap f M n).map_add
          map_smul' := by
            intro r x
            change typedCohomologyMap f M n ((baseScalars (f ≫ p) r) • x) =
              (baseScalars p r) • (typedCohomologyMap f M n x)
            rw [Ext.smul_eq_comp_mk₀, typedCohomologyMap_comp, Ext.smul_eq_comp_mk₀,
              Ext.mapExactFunctor_mk₀]
            congr 2
            ext U m
            change Γ(M, f ⁻¹ᵁ U) at m
            change restrictScalar X (f ⁻¹ᵁ U) (baseScalars (f ≫ p) r) • m =
              f.app U (restrictScalar Y U (baseScalars p r)) • m
            rw [scalar_naturality] }

lemma cohomologyLinearMap_eq (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    ⇑(cohomologyLinearMap f p M n) = typedCohomologyMap f M n := rfl

def cohomologyLinearEquiv (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    letI := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
    letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
    cohomology M n ≃ₗ[ℂ] cohomology ((Scheme.Modules.pushforward f).obj M) n := by
  exact LinearEquiv.ofBijective (cohomologyLinearMap f p M n)
    (by rw [cohomologyLinearMap_eq]; exact typedCohomologyMap_bijective f M n)

theorem finiteDimensional_of_pushforward
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ)
    (hfinite : letI := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((Scheme.Modules.pushforward f).obj M) n)) :
    letI := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M n) := by
  let := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
  have := hfinite
  exact FiniteDimensional.of_injective (cohomologyLinearEquiv f p M n).toLinearMap
    (cohomologyLinearEquiv f p M n).injective

lemma cohomologyDimension_pushforward
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (n : ℕ) :
    cohomologyDimension p ((Scheme.Modules.pushforward f).obj M) n =
      cohomologyDimension (f ≫ p) M n := by
  let := Module.compHom (cohomology M n) (baseScalars (f ≫ p))
  let := Module.compHom (cohomology ((Scheme.Modules.pushforward f).obj M) n) (baseScalars p)
  exact (cohomologyLinearEquiv f p M n).finrank_eq.symm

theorem euler_pushforward (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d : ℕ) :
    eulerCharacteristic p d ((Scheme.Modules.pushforward f).obj M) =
      eulerCharacteristic (f ≫ p) d M := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [cohomologyDimension_pushforward]

end
end PiExponent.ClosedImmersionSerreTransfer

end OAI

end Source040_001

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CohomologyIso
section Source040_002


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
variable {X : Scheme.{0}}

def cohomologyIso (f : X ⟶ Spec (CommRingCat.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (n : ℕ) :
    let _ := Module.compHom (cohomology M n) (baseScalars f)
    let _ := Module.compHom (cohomology N n) (baseScalars f)
    cohomology M n ≃ₗ[ℂ] cohomology N n := by
  dsimp only
  letI := Module.compHom (cohomology M n) (baseScalars f)
  letI := Module.compHom (cohomology N n) (baseScalars f)
  let g := (Ext.mk₀ e.hom).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  let h := (Ext.mk₀ e.inv).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  refine
    { toFun := g
      invFun := h
      map_add' := g.map_add
      map_smul' := fun r x => g.map_smul (baseScalars f r) x
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    change (x.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      e.hom_inv_id, Ext.comp_mk₀_id]
  · intro x
    change (x.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      e.inv_hom_id, Ext.comp_mk₀_id]

lemma eulerCharacteristic_iso (f : X ⟶ Spec (CommRingCat.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (d : ℕ) :
    eulerCharacteristic f d M = eulerCharacteristic f d N := by
  apply Finset.sum_congr rfl
  intro n _
  congr 2
  let := Module.compHom (cohomology M n) (baseScalars f)
  let := Module.compHom (cohomology N n) (baseScalars f)
  exact (cohomologyIso f e n).finrank_eq

end
end PiExponentSeshadri.Geometry

end OAI

end Source040_002

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CoherentExtFiniteness
section Source040_003


namespace OAI

namespace PiExponent.CoherentExtFiniteness
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open PiExponentSeshadri.Geometry

theorem finite_middle_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K U] [Module.Finite K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact h x
  exact Module.Finite.of_exact he g.surjective_rangeRestrict

universe w v u t k
variable {K : Type k} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear K C] [HasExt.{w} C]

def extLinearEquivBiproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ) :
    Ext.{w} A c.pt q ≃ₗ[K] ∀ j, Ext.{w} A (B j) q :=
  { Ext.addEquivBiproduct A hc q with
    map_smul' := by
      intro a x
      funext j
      exact Ext.smul_comp x (Ext.mk₀ (c.π j)) (add_zero q) a }

theorem ext_finite_of_biproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hfinite : ∀ j, Module.Finite K (Ext.{w} A (B j) q)) :
    Module.Finite K (Ext.{w} A c.pt q) := by
  let (j : J) : Module.Finite K (Ext.{w} A (B j) q) := hfinite j
  exact Module.Finite.of_surjective (extLinearEquivBiproduct (K := K) A hc q).symm.toLinearMap
    (extLinearEquivBiproduct (K := K) A hc q).symm.surjective

structure FiniteCohomologyPresentation {ι : Type t} (A : C) (F : ι → C) (i : ι) where
  kernel : ι
  middle : C
  left : F kernel ⟶ middle
  right : middle ⟶ F i
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  finite : ∀ q, Module.Finite K (Ext.{w} A middle q)

theorem ext_finite_of_presentations {ι : Type t} (A : C) (F : ι → C) (l : ℕ)
    (hbound : ∀ i q, l ≤ q → ∀ x : Ext.{w} A (F i) q, x = 0)
    (presentation : ∀ i, FiniteCohomologyPresentation (K := K) A F i)
    (i : ι) (q : ℕ) : Module.Finite K (Ext.{w} A (F i) q) := by
  have hdown : ∀ k q, l ≤ q + k → ∀ i, Module.Finite K (Ext.{w} A (F i) q) := by
    intro k
    induction k with
    | zero =>
      intro q hq i
      let : Subsingleton (Ext.{w} A (F i) q) :=
        ⟨fun x y => (hbound i q (by omega) x).trans (hbound i q (by omega) y).symm⟩
      infer_instance
    | succ k ih =>
      intro q hq i
      let P := presentation i
      let S := ShortComplex.mk P.left P.right P.comp_zero
      let : Module.Finite K (Ext.{w} A S.X₂ q) := P.finite q
      let : Module.Finite K (Ext.{w} A S.X₁ (q+1)) := ih (q+1) (by omega) P.kernel
      exact finite_middle_of_exact
        (PiExponentSeshadri.Cohomology.cohomologyMap₂ (K := K) A (S := S) q)
        (PiExponentSeshadri.Cohomology.cohomologyBoundary (K := K) A P.shortExact q)
        (PiExponentSeshadri.Cohomology.cohomology_exact₃ (K := K) A P.shortExact q)
  exact hdown l q (Nat.le_add_left _ _) i

variable {X : Scheme.{0}}

theorem cohomology_finite_of_biproduct
    (p : X ⟶ Spec (CommRingCat.of ℂ)) {J : Type*} [Fintype J]
    {B : J → X.Modules} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hfinite : ∀ j, letI := Module.compHom (cohomology (B j) q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (B j) q)) :
    letI := Module.compHom (cohomology c.pt q) (baseScalars p)
    FiniteDimensional ℂ (cohomology c.pt q) := by
  let := sheafComplexLinear p
  have hfin : ∀ j, Module.Finite ℂ (Ext.{1} (structureSheaf X) (B j) q) := by
    intro j
    change @Module.Finite ℂ (cohomology (B j) q) _ _ (complexExtModule p (B j) q)
    rw [complexExtModule_eq]
    exact hfinite j
  have hf := ext_finite_of_biproduct (K := ℂ) (structureSheaf X) hc q hfin
  change @Module.Finite ℂ (cohomology c.pt q) _ _ (complexExtModule p c.pt q) at hf
  rw [complexExtModule_eq] at hf
  exact hf

structure CoherentFinitePresentation (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) where
  kernel : X.Modules
  kernel_coherent : kernel.IsFinitePresentation
  middle : X.Modules
  left : kernel ⟶ middle
  right : middle ⟶ M
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  middle_finite : ∀ q, letI := Module.compHom (cohomology middle q) (baseScalars p)
    FiniteDimensional ℂ (cohomology middle q)

theorem coherent_cohomology_finite_of_presentations
    [IsNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (l : ℕ) (hl : 0 < l) (U : Fin l → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (presentation : ∀ (M : X.Modules) [M.IsFinitePresentation],
      Nonempty (CoherentFinitePresentation p M))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  let := sheafComplexLinear p
  let F : {N : X.Modules // N.IsFinitePresentation} → X.Modules := Subtype.val
  let P (i : {N : X.Modules // N.IsFinitePresentation}) :
      FiniteCohomologyPresentation (K := ℂ) (structureSheaf X) F i := by
    letI : i.val.IsFinitePresentation := i.property
    let S := Classical.choice (presentation i.val)
    exact
      { kernel := ⟨S.kernel, S.kernel_coherent⟩
        middle := S.middle
        left := S.left
        right := S.right
        comp_zero := S.comp_zero
        shortExact := S.shortExact
        finite := fun n => by
          change @Module.Finite ℂ (cohomology S.middle n) _ _ (complexExtModule p S.middle n)
          rw [complexExtModule_eq]
          exact S.middle_finite n }
  have hbound : ∀ i n, l ≤ n → ∀ x : Ext.{1} (structureSheaf X) (F i) n, x = 0 := by
    intro i n hn x
    let : i.val.IsFinitePresentation := i.property
    let : i.val.IsQuasicoherent :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData i.val).choose.isQuasicoherent
    exact PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover l hl U hU hcover i.val n hn x
  have hf := ext_finite_of_presentations (K := ℂ) (structureSheaf X) F l hbound P
    ⟨M, inferInstance⟩ q
  change @Module.Finite ℂ (cohomology M q) _ _ (complexExtModule p M q) at hf
  rw [complexExtModule_eq] at hf
  exact hf

end
end PiExponent.CoherentExtFiniteness

end OAI

end Source040_003

-- Source: OAI.NumberTheory.PiExponent.Approximation.NegativeTwistPresentations
section Source040_004


namespace OAI

namespace PiExponent.NegativeTwistPresentations
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport.TwistPresentations
variable {X : Scheme.{0}}

def op_twistCancelIso (M : X.Modules) (L N : LineBundle X)
    (e : moduleTensor X L.sheaf N.sheaf ≅ structureSheaf X) :
    moduleTensor X (moduleTensor X M L.sheaf) N.sheaf ≅ M :=
  moduleLineTensorAssoc M L N ≪≫ moduleTensorIso (Iso.refl M) e ≪≫ moduleTensorRightUnit M

variable (L N : LineBundle X) {M : X.Modules} {n : ℕ}
    (s : ((moduleTwistFunctor L n).obj M).GeneratingSections)
    (e : moduleTensor X (L.pow n).sheaf N.sheaf ≅ structureSheaf X)

def presentationMap : moduleTensor X (SheafOfModules.free s.I) N.sheaf ⟶ M :=
  moduleTensorMap (s.π ≫ (moduleTwistPowerIso L M n).hom) (𝟙 N.sheaf) ≫
    (op_twistCancelIso M (L.pow n) N e).hom

instance presentationMap_epi : Epi (presentationMap L N s e) := by
  let g : (SheafOfModules.free s.I : X.Modules) ⟶ moduleTensor X M (L.pow n).sheaf :=
    s.π ≫ (moduleTwistPowerIso L M n).hom
  let : Epi (C := X.Modules) s.π := s.epi
  let hg : Epi (C := X.Modules) g := epi_comp (C := X.Modules) s.π (moduleTwistPowerIso L M n).hom
  let : Epi (C := X.Modules) (moduleTensorMap g (𝟙 N.sheaf)) :=
    @moduleTensorMap_epi X _ _ g hg N
  exact epi_comp (C := X.Modules) (moduleTensorMap g (𝟙 N.sheaf))
    (op_twistCancelIso M (L.pow n) N e).hom

def middleIsoBiproduct [Fintype s.I] [HasFiniteBiproducts X.Modules] :
    moduleTensor X (SheafOfModules.free s.I) N.sheaf ≅ ⨁ (fun _ : s.I => N.sheaf) :=
  twistFreeIsoBiproduct N 1 s.I ≪≫
    biproduct.mapIso (fun _ : s.I => moduleTensorRightUnit N.sheaf)

theorem middle_isFinitePresentation [hs : s.IsFiniteType] :
    (moduleTensor X (SheafOfModules.free s.I) N.sheaf).IsFinitePresentation := by
  let : Finite s.I := hs.finite
  have := PiExponent.FiniteGlobalPresentation.free_isFinitePresentation X s.I
  exact PiExponent.FiniteGlobalPresentation.moduleTwist_isFinitePresentation N 1
    (SheafOfModules.free s.I)

theorem kernel_isFinitePresentation [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [s.IsFiniteType] : (kernel (presentationMap L N s e)).IsFinitePresentation := by
  have := middle_isFinitePresentation L N s
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  exact PiExponent.FiniteGlobalPresentation.kernel_isFinitePresentation (presentationMap L N s e)

theorem presentation_shortExact :
    (ShortComplex.mk (kernel.ι (presentationMap L N s e)) (presentationMap L N s e)
      (kernel.condition (presentationMap L N s e))).ShortExact :=
  { exact := ShortComplex.exact_kernel (presentationMap L N s e) }

theorem middle_cohomology_finite (p : X ⟶ Spec (CommRingCat.of ℂ)) [hs : s.IsFiniteType]
    (q : ℕ)
    (hN : letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q)) :
    letI := Module.compHom
      (cohomology (moduleTensor X (SheafOfModules.free s.I) N.sheaf) q) (baseScalars p)
    FiniteDimensional ℂ (cohomology (moduleTensor X (SheafOfModules.free s.I) N.sheaf) q) := by
  let : Finite s.I := hs.finite
  let : Fintype s.I := Fintype.ofFinite s.I
  let : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let B := ⨁ (fun _ : s.I => N.sheaf)
  let := Module.compHom (cohomology B q) (baseScalars p)
  let := Module.compHom
    (cohomology (moduleTensor X (SheafOfModules.free s.I) N.sheaf) q) (baseScalars p)
  have : FiniteDimensional ℂ (cohomology B q) :=
    CoherentExtFiniteness.cohomology_finite_of_biproduct p
      (biproduct.isBilimit (fun _ : s.I => N.sheaf)) q (fun _ => hN)
  exact Module.Finite.of_surjective (cohomologyIso p (middleIsoBiproduct L N s) q).symm.toLinearMap
    (cohomologyIso p (middleIsoBiproduct L N s) q).symm.surjective

def coherentFinitePresentation [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [s.IsFiniteType]
    (hN : ∀ q, letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q)) :
    CoherentExtFiniteness.CoherentFinitePresentation p M where
  kernel := kernel (presentationMap L N s e)
  kernel_coherent := kernel_isFinitePresentation L N s e
  middle := moduleTensor X (SheafOfModules.free s.I) N.sheaf
  left := kernel.ι (presentationMap L N s e)
  right := presentationMap L N s e
  comp_zero := kernel.condition (presentationMap L N s e)
  shortExact := presentation_shortExact L N s e
  middle_finite := fun q => middle_cohomology_finite L N s p q (hN q)

end
end PiExponent.NegativeTwistPresentations

end OAI

end Source040_004

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PositiveCoherentExtFiniteness
section Source040_005


namespace OAI

noncomputable section

namespace PiExponent

namespace CoherentExtFiniteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

structure PositiveCoherentFinitePresentation
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) where
  kernel : X.Modules
  kernel_coherent : kernel.IsFinitePresentation
  middle : X.Modules
  left : kernel ⟶ middle
  right : middle ⟶ M
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  middle_finite : ∀ q, 0 < q → letI := Module.compHom (cohomology middle q) (baseScalars p)
    FiniteDimensional ℂ (cohomology middle q)

theorem positive_coherent_cohomology_finite_of_presentations
    [IsNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (l : ℕ) (hl : 0 < l) (U : Fin l → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (presentation : ∀ (M : X.Modules) [M.IsFinitePresentation],
      Nonempty (PositiveCoherentFinitePresentation p M))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  let := sheafComplexLinear p
  have hdown : ∀ k q, 0 < q → l ≤ q + k →
      ∀ (A : X.Modules) [A.IsFinitePresentation], Module.Finite ℂ (cohomology A q) := by
    intro k
    induction k with
    | zero =>
      intro q hq hbound A hA
      let : A.IsQuasicoherent :=
        (SheafOfModules.IsFinitePresentation.exists_quasicoherentData A).choose.isQuasicoherent
      have hz : ∀ x : cohomology A q, x = 0 :=
        PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover l hl U hU hcover A q (by omega)
      let : Subsingleton (cohomology A q) := ⟨fun x y => (hz x).trans (hz y).symm⟩
      infer_instance
    | succ k ih =>
      intro q hq hbound A hA
      let P := Classical.choice (presentation A)
      let S := ShortComplex.mk P.left P.right P.comp_zero
      let : P.kernel.IsFinitePresentation := P.kernel_coherent
      let : Module.Finite ℂ (Ext.{1} (structureSheaf X) S.X₂ q) := by
        change @Module.Finite ℂ (cohomology P.middle q) _ _ (complexExtModule p P.middle q)
        rw [complexExtModule_eq]
        exact P.middle_finite q hq
      let : Module.Finite ℂ (Ext.{1} (structureSheaf X) S.X₁ (q+1)) :=
        ih (q+1) (by omega) (by omega) P.kernel
      exact finite_middle_of_exact
        (PiExponentSeshadri.Cohomology.cohomologyMap₂ (K := ℂ) (structureSheaf X) (S := S) q)
        (PiExponentSeshadri.Cohomology.cohomologyBoundary (K := ℂ) (structureSheaf X) P.shortExact q)
        (PiExponentSeshadri.Cohomology.cohomology_exact₃ (K := ℂ) (structureSheaf X) P.shortExact q)
  have hf := hdown l q hq (Nat.le_add_left _ _) M
  change @Module.Finite ℂ (cohomology M q) _ _ (complexExtModule p M q) at hf
  rw [complexExtModule_eq] at hf
  exact hf

end CoherentExtFiniteness

namespace NegativeTwistPresentations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

def positiveCoherentFinitePresentation [IsLocallyNoetherian X]
    (L N : LineBundle X) {M : X.Modules} [M.IsFinitePresentation] {n : ℕ}
    (s : ((moduleTwistFunctor L n).obj M).GeneratingSections) [s.IsFiniteType]
    (e : moduleTensor X (L.pow n).sheaf N.sheaf ≅ structureSheaf X)
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (hN : ∀ q, 0 < q → letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q)) :
    CoherentExtFiniteness.PositiveCoherentFinitePresentation p M where
  kernel := kernel (presentationMap L N s e)
  kernel_coherent := kernel_isFinitePresentation L N s e
  middle := moduleTensor X (SheafOfModules.free s.I) N.sheaf
  left := kernel.ι (presentationMap L N s e)
  right := presentationMap L N s e
  comp_zero := kernel.condition (presentationMap L N s e)
  shortExact := presentation_shortExact L N s e
  middle_finite := fun q hq => middle_cohomology_finite L N s p q (hN q hq)

end NegativeTwistPresentations

end PiExponent

end

end OAI

end Source040_005

-- Source: OAI.NumberTheory.PiExponent.Geometry.CoherentProjectiveFinite
section Source040_006


namespace OAI

namespace PiExponent.CoherentProjectiveFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry

variable {X Y : Scheme.{0}}

theorem coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  apply CoherentExtFiniteness.coherent_cohomology_finite_of_presentations p
    l hl (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) haffine hcover _ M q
  intro A hA
  obtain ⟨n, hn⟩ := AmpleGlobalGeneration.eventual_global_generators_of_section_cover
    L A s hcover haffine
  obtain ⟨g, hg⟩ := hn n le_rfl
  let : g.IsFiniteType := hg
  exact ⟨NegativeTwistPresentations.coherentFinitePresentation L (N n) g (hpair n) p
    (hfinite n)⟩

theorem closed_coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) := by
  exact ClosedImmersionSerreTransfer.finiteDimensional_of_pushforward f p M q
    (coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine N hpair hfinite
      ((Scheme.Modules.pushforward f).obj M) q)

theorem positive_coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, 0 < q → letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  apply CoherentExtFiniteness.positive_coherent_cohomology_finite_of_presentations p
    l hl (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) haffine hcover _ M q hq
  intro A hA
  obtain ⟨n, hn⟩ := AmpleGlobalGeneration.eventual_global_generators_of_section_cover
    L A s hcover haffine
  obtain ⟨g, hg⟩ := hn n le_rfl
  let : g.IsFiniteType := hg
  exact ⟨NegativeTwistPresentations.positiveCoherentFinitePresentation L (N n) g (hpair n) p
    (hfinite n)⟩

theorem closed_positive_coherent_cohomology_finite_of_standard_twists
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (N : ℕ → LineBundle Y)
    (hpair : ∀ n, moduleTensor Y (L.pow n).sheaf (N n).sheaf ≅ structureSheaf Y)
    (hfinite : ∀ n q, 0 < q → letI := Module.compHom (cohomology (N n).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (N n).sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) := by
  exact ClosedImmersionSerreTransfer.finiteDimensional_of_pushforward f p M q
    (positive_coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine N hpair hfinite
      ((Scheme.Modules.pushforward f).obj M) q hq)

end
end PiExponent.CoherentProjectiveFinite

end OAI

end Source040_006

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CoherentInverseFinite
section Source040_007


namespace OAI

namespace PiExponent.CoherentProjectiveFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}

theorem positive_coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q, 0 < q →
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) :=
  positive_coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q hq

theorem closed_positive_coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f] (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q, 0 < q →
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : 0 < q) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) :=
  closed_positive_coherent_cohomology_finite_of_standard_twists f p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q hq

theorem coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q,
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : Y.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) :=
  coherent_cohomology_finite_of_standard_twists p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q

theorem closed_coherent_cohomology_finite_of_inverse_powers
    [IsNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (f : X ⟶ Y) [IsClosedImmersion f] (p : Y ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hcover : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (haffine : ∀ i, IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s i)))
    (hfinite : ∀ n q,
      letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).inverse.sheaf q))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars (f ≫ p))
    FiniteDimensional ℂ (cohomology M q) :=
  closed_coherent_cohomology_finite_of_standard_twists f p L l hl s hcover haffine
    (fun n => (L.pow n).inverse) (fun n => lineTensorInverseIso (L.pow n)) hfinite M q

end
end PiExponent.CoherentProjectiveFinite

end OAI

end Source040_007

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveCoordinateFinite
section Source040_008


namespace OAI

namespace PiExponent.GeometrySupport.ProjectiveCoordinateFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveTupleCharts
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] negativeCoordinateLaurentPresentation
  coordinateFramedTuple negativeCoordinateFrame LineBundle.inverse lineTensorInverseIso
variable {X Y : Scheme.{0}} {K σ : Type} [Field K] [Fintype σ]

theorem inversePower_cohomology_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (L : LineBundle X) (s : σ → (structureSheaf X ⟶ L.sheaf)) (k : K →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)
    (n q : ℕ) :
    letI := Module.compHom (cohomology (L.pow n).inverse.sheaf q) k
    Module.Finite K (cohomology (L.pow n).inverse.sheaf q) := by
  let := LineBundleCoherent.lineBundle_isFinitePresentation (L.pow n).inverse
  let : (L.pow n).inverse.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (L.pow n).inverse.sheaf).choose.isQuasicoherent
  exact ActualLaurentExtFinite.cohomology_finite k
    (negativeCoordinateLaurentPresentation L.sheaf s k hc f hf n _
      (lineTensorInverseIso (L.pow n)))
    (negativeCoordinateLaurentPresentation_smul L.sheaf s k hc f hf n _
      (lineTensorInverseIso (L.pow n)))
    hc.ge
    (fun r t => IsAffineOpen.iInf
      (fun i => coordinateOpen_isAffine L.sheaf s k hc f hf (t i))) q

theorem coordinateBundle_cohomology_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf X ⟶ L.sheaf))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade ℂ (Fin l)))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  exact CoherentProjectiveFinite.coherent_cohomology_finite_of_inverse_powers
    p L l hl s hc (coordinateOpen_isAffine L.sheaf s (baseScalars p) hc f hf)
    (inversePower_cohomology_finite L s (baseScalars p) hc f hf) M q

theorem closed_coordinateBundle_cohomology_finite [IsNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle Y) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf Y ⟶ L.sheaf))
    (hc : (⨆ j, PiExponentSeshadri.SectionOpens.isoOpen (s j)) = ⊤)
    (f : Y ≅ Proj (PolyGrade ℂ (Fin l)))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars (i ≫ p))
    FiniteDimensional ℂ (cohomology M q) := by
  exact CoherentProjectiveFinite.closed_coherent_cohomology_finite_of_inverse_powers
    i p L l hl s hc (coordinateOpen_isAffine L.sheaf s (baseScalars p) hc f hf)
    (inversePower_cohomology_finite L s (baseScalars p) hc f hf) M q

end
end PiExponent.GeometrySupport.ProjectiveCoordinateFinite

end OAI

end Source040_008

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CohomologyFinite
section Source040_009


namespace OAI

namespace PiExponent.CohomologyFiniteness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open GeometrySupport.ProjectiveCoordinateFinite
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y : Scheme.{0}}

def CohomologyFinite (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (q : ℕ) : Prop :=
  letI := Module.compHom (cohomology M q) (baseScalars p)
  FiniteDimensional ℂ (cohomology M q)

theorem finiteDimensional (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (q : ℕ)
    (h : CohomologyFinite p M q) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := h

theorem coordinateBundle_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (l : ℕ) (hl : 0 < l)
    (s : Fin l → (structureSheaf X ⟶ L.sheaf))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade ℂ (Fin l)))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) : CohomologyFinite p M q :=
  coordinateBundle_cohomology_finite p L l hl s hc f hf M q

theorem closedPushforward_finite (i : X ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (q : ℕ)
    (h : CohomologyFinite p ((Scheme.Modules.pushforward i).obj M) q) :
    CohomologyFinite (i ≫ p) M q :=
  ClosedImmersionSerreTransfer.finiteDimensional_of_pushforward i p M q h

end
end PiExponent.CohomologyFiniteness

end OAI

end Source040_009

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveFiniteCoordinates
section Source040_010


namespace OAI

noncomputable section

namespace PiExponent

namespace CohomologyFiniteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open GeometrySupport.ProjectiveCoordinateFinite
attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} {σ : Type} [Fintype σ] [Nonempty σ]

theorem finiteIndex_coordinateBundle_finite [IsNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : σ → (structureSheaf X ⟶ L.sheaf))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade ℂ σ))
    (hf : sectionsMorphism (baseScalars p) s hc = f.hom)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) : CohomologyFinite p M q := by
  let e := Fintype.equivFin σ
  let t : Fin (Fintype.card σ) → (structureSheaf X ⟶ L.sheaf) := fun i => s (e.symm i)
  have ht : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (t i)) = ⊤ :=
    (Equiv.iSup_comp (g := fun j => PiExponentSeshadri.SectionOpens.isoOpen (s j)) e.symm).trans hc
  exact CoherentProjectiveFinite.coherent_cohomology_finite_of_inverse_powers
    p L (Fintype.card σ) Fintype.card_pos t ht
    (fun i => GeometrySupport.ProjectiveTupleCharts.coordinateOpen_isAffine L.sheaf s (baseScalars p) hc f hf (e.symm i))
    (inversePower_cohomology_finite L s (baseScalars p) hc f hf) M q

end CohomologyFiniteness

namespace ProjectiveFiniteCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveO1 CohomologyFiniteness
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local irreducible] ProjectiveO1.lineBundle ProjectiveO1.coordinateCocycle
  ProjectiveO1.coordinateSection sectionsMorphism CoordinateAtlas.morphism atlasOfFramedSections
  CohomologyFinite
variable {X : Scheme.{0}} {σ : Type} [Finite σ] [Nonempty σ]

theorem projectiveSpace_cohomology_finite
    (M : (projectiveSpace ℂ σ).Modules) [M.IsFinitePresentation] (q : ℕ) :
    CohomologyFinite (polynomialProjectiveProjection ℂ σ) M q := by
  let : Fintype σ := Fintype.ofFinite σ
  have hid : sectionsMorphism
      (X := projectiveSpace ℂ σ) (K := ℂ) (σ := σ)
      (M := (lineBundle (R := ℂ) (σ := σ)).sheaf)
      (baseScalars (polynomialProjectiveProjection ℂ σ))
      (coordinateSection (R := ℂ) (σ := σ))
      (coordinateSection_cover (R := ℂ) (σ := σ)) =
      (Iso.refl (projectiveSpace ℂ σ)).hom :=
    coordinate_sectionsMorphism_identity (R := ℂ) (σ := σ)
  exact finiteIndex_coordinateBundle_finite (X := projectiveSpace ℂ σ)
    (polynomialProjectiveProjection ℂ σ)
    (lineBundle (R := ℂ) (σ := σ)) (coordinateSection (R := ℂ) (σ := σ))
    (coordinateSection_cover (R := ℂ) (σ := σ))
    (Iso.refl (projectiveSpace ℂ σ)) hid M q

theorem projectiveEmbedding_cohomology_finite
    (i : X ⟶ projectiveSpace ℂ σ) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q)
      (baseScalars (i ≫ polynomialProjectiveProjection ℂ σ))
    FiniteDimensional ℂ (cohomology M q) := by
  exact finiteDimensional (i ≫ polynomialProjectiveProjection ℂ σ) M q
    (closedPushforward_finite i (polynomialProjectiveProjection ℂ σ) M q
      (projectiveSpace_cohomology_finite ((Scheme.Modules.pushforward i).obj M) q))

theorem projectiveOver_cohomology_finite (p : X ⟶ Spec (CommRingCat.of ℂ))
    (i : X ⟶ projectiveSpace ℂ σ) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ σ = p)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  subst p
  exact projectiveEmbedding_cohomology_finite i M q

end ProjectiveFiniteCoordinates

end PiExponent

end

end OAI

end Source040_010

-- Source: OAI.NumberTheory.PiExponent.Cohomology.AmpleCohomologyFinite
section Source040_011


namespace OAI

noncomputable section
namespace PiExponent.AmpleCohomologyFinite
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}

theorem projectiveBase_eq_polynomialProjectiveProjection
    {R σ : Type} [CommRing R] :
    projectiveBase (K := R) (σ := σ) = polynomialProjectiveProjection R σ := by
  rfl

theorem cohomology_finite_of_ample [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨d, hd, σ, hσ, s, hs, hclosed⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype σ := hσ
  have : Nonempty σ := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have hx : x ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
      rw [hs]
      trivial
    obtain ⟨i, -⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let k : ℂ →+* Γ(X, ⊤) := baseScalars p
  let i : X ⟶ ProjectiveO1.projectiveSpace ℂ σ := sectionsMorphism k s hs
  have : IsClosedImmersion i := hclosed
  have hover : i ≫ polynomialProjectiveProjection ℂ σ = p := by
    rw [← projectiveBase_eq_polynomialProjectiveProjection]
    exact (sectionsMorphism_over k s hs).trans (toSpec_scalarMap p)
  exact ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p i hover M q

end PiExponent.AmpleCohomologyFinite

end

end OAI

end Source040_011

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionReindex
section Source040_012


namespace OAI

noncomputable section

universe u

namespace PiExponentSeshadri.Projective

section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K σ : Type u} [CommRing K]

lemma reindex_polynomial_irrelevant_le :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ K)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X (R := K) : σ → MvPolynomial σ K)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn p hp
  change p ∈ idealOfVars σ K
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff]
  intro d hd
  change 1 ≤ d.sum fun _ v => v
  rw [Finsupp.sum, ← hp.degree_eq_sum_deg_support hd]
  exact hn

def reindexCoordinateCover : (Proj (homogeneousSubmodule σ K)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan _ (X (R := K))
    (m := fun _ => 1) (fun i => isHomogeneous_X K i) (fun _ => by decide)
    reindex_polynomial_irrelevant_le

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open PiExponentSeshadri.Frames MvPolynomial
variable {K σ : Type u} [CommRing K] {X : Scheme.{u}}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem sectionsMorphism_isClosedImmersion {M : X.Modules} (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (haff : ∀ i, IsAffine (SectionOpens.isoOpen (s i)).toScheme)
    (hgen : ∀ i, Function.Surjective
      (eval₂Hom (((SectionOpens.isoOpen (s i)).ι.appTop.hom).comp k)
        (fun j => coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j))))) :
    IsClosedImmersion (sectionsMorphism k s hcover) := by
  let V := reindexCoordinateCover (K := K) (σ := σ)
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) V.openCover
  intro i
  change σ at i
  let U := SectionOpens.isoOpen (s i)
  let : IsAffine U.toScheme := haff i
  let k' := U.ι.appTop.hom.comp k
  let a : σ → Γ(U.toScheme, ⊤) := fun j => coefficient (sectionFrame (s i)) (restrictSection U.ι (s j))
  have hi : a i = 1 := sectionFrame_normalized (s i)
  let g : U.toScheme ⟶ Spec (CommRingCat.of
      (HomogeneousLocalization.Away (homogeneousSubmodule σ K) (MvPolynomial.X i))) :=
    U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k' a) (MvPolynomial.X i)
      (by simpa -congrConsts only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : Γ(U.toScheme, ⊤))))))
  have hg : IsClosedImmersion g := normalized_coordinates_closed k' a i hi (hgen i)
  have hV : IsOpenImmersion (V.f i) := by
    exact inferInstanceAs (IsOpenImmersion
      (Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide)))
  have H : IsPullback g U.ι (V.f i) (sectionsMorphism k s hcover) := by
    apply @IsOpenImmersion.isPullback _ _ _ _ g U.ι (V.f i)
      (sectionsMorphism k s hcover) (inferInstanceAs (IsOpenImmersion U.ι)) hV
    · exact (sectionsMorphism_local k s hcover i).trans (Category.assoc _ _ _).symm
    · change _ ⁻¹ᵁ (Proj.awayι (homogeneousSubmodule σ K) (MvPolynomial.X i) _ _).opensRange = _
      erw [Proj.opensRange_awayι, sectionsMorphism_preimage, Scheme.Opens.opensRange_ι]
  change IsClosedImmersion (pullback.snd (sectionsMorphism k s hcover) (V.f i))
  have hcomp : IsClosedImmersion (H.flip.isoPullback.inv ≫ g) :=
    @IsClosedImmersion.comp _ _ _ _ _
      (inferInstanceAs (IsClosedImmersion H.flip.isoPullback.inv)) hg
  exact H.flip.isoPullback_inv_snd ▸ hcomp

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open HomogeneousLocalization PiExponentSeshadri.Frames
open scoped AlgebraicGeometry
variable {K R σ : Type u} [CommRing K] [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

lemma normalized_eval₂_of_evalAway (k : K →+* R) (a : σ → R) (i : σ) (hi : a i = 1)
    (h : Function.Surjective (evalAway (𝒜 := homogeneousSubmodule σ K)
      (eval₂Hom k a) (MvPolynomial.X i)
        (by simpa -congrConsts only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R))))) :
    Function.Surjective (eval₂Hom k a) := by
  intro r
  obtain ⟨x, hx⟩ := h r
  obtain ⟨n, q, hq, rfl⟩ := Away.mk_surjective (homogeneousSubmodule σ K)
    (isHomogeneous_X K i) x
  refine ⟨q, ?_⟩
  have he := evalAway_mk_clear (eval₂Hom k a) (isHomogeneous_X K i)
    (by simpa -congrConsts only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : R))) n q hq
  simpa -congrConsts only [hx, eval₂Hom_X', hi, one_pow, mul_one] using he.symm

lemma affine_evaluation_surjective {Y : Scheme.{u}} (f : R →+* Γ(Y, ⊤))
    [IsClosedImmersion (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f))] :
    Function.Surjective f := by
  let g := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hg := (IsClosedImmersion.isAffine_surjective_of_isAffine g).2
  have hEq : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop = CommRingCat.ofHom f := by
    simp -congrConsts only [g, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hh := hg.comp (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective
  change Function.Surjective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom at hh
  simpa -congrConsts only [hEq, CommRingCat.hom_ofHom] using hh

theorem sectionsMorphism_chart_generators {X : Scheme.{u}} {M : X.Modules}
    (k : K →+* Γ(X, ⊤)) (s : σ → (O X ⟶ M))
    (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] (i : σ) :
    IsAffine (SectionOpens.isoOpen (s i)).toScheme ∧ Function.Surjective
      (eval₂Hom ((SectionOpens.isoOpen (s i)).ι.appTop.hom.comp k)
        (fun j => coefficient (sectionFrame (s i))
          (restrictSection (SectionOpens.isoOpen (s i)).ι (s j)))) := by
  let V := reindexCoordinateCover (K := K) (σ := σ)
  let U := SectionOpens.isoOpen (s i)
  let k' := U.ι.appTop.hom.comp k
  let a : σ → Γ(U.toScheme, ⊤) := fun j => coefficient (sectionFrame (s i)) (restrictSection U.ι (s j))
  have hi : a i = 1 := sectionFrame_normalized (s i)
  let f := evalAway (𝒜 := homogeneousSubmodule σ K) (eval₂Hom k' a) (MvPolynomial.X i)
    (by simpa -congrConsts only [eval₂Hom_X', hi] using (isUnit_one : IsUnit (1 : Γ(U.toScheme, ⊤))))
  let g : U.toScheme ⟶ Spec (CommRingCat.of
      (HomogeneousLocalization.Away (homogeneousSubmodule σ K) (MvPolynomial.X i))) :=
    U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hV : IsOpenImmersion (V.f i) := by
    exact inferInstanceAs (IsOpenImmersion
      (Proj.awayι (PolyGrade K σ) (MvPolynomial.X i) (poly_X_mem i) (by decide)))
  have H : IsPullback g U.ι (V.f i) (sectionsMorphism k s hs) := by
    apply @IsOpenImmersion.isPullback _ _ _ _ g U.ι (V.f i)
      (sectionsMorphism k s hs) (inferInstanceAs (IsOpenImmersion U.ι)) hV
    · exact (sectionsMorphism_local k s hs i).trans (Category.assoc _ _ _).symm
    · change _ ⁻¹ᵁ (Proj.awayι (homogeneousSubmodule σ K) (MvPolynomial.X i) _ _).opensRange = _
      erw [Proj.opensRange_awayι, sectionsMorphism_preimage, Scheme.Opens.opensRange_ι]
  have hg : IsClosedImmersion g :=
    MorphismProperty.of_isPullback H.flip
      (inferInstanceAs (IsClosedImmersion (sectionsMorphism k s hs)))
  refine ⟨(IsClosedImmersion.isAffine_surjective_of_isAffine g).1, ?_⟩
  exact normalized_eval₂_of_evalAway k' a i hi (@affine_evaluation_surjective _ _ U.toScheme f hg)

end

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open PiExponentSeshadri.Frames
open scoped AlgebraicGeometry
variable {K σ τ : Type u} [CommRing K] {X : Scheme.{u}} {M : X.Modules}
attribute [local instance] MvPolynomial.gradedAlgebra

lemma eval₂_surjective_reindex {R : Type u} [CommRing R] (k : K →+* R)
    (a : σ → R) (e : τ ≃ σ) (h : Function.Surjective (eval₂Hom k a)) :
    Function.Surjective (eval₂Hom k (a ∘ e)) := by
  intro r
  obtain ⟨p, hp⟩ := h r
  refine ⟨rename e.symm p, ?_⟩
  change eval₂ k (a ∘ e) (rename e.symm p) = r
  rw [MvPolynomial.eval₂_rename]
  change eval₂ k a p = r at hp
  simpa -congrConsts only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hp

theorem sectionsMorphism_reindex_closed (k : K →+* Γ(X, ⊤))
    (s : σ → (O X ⟶ M)) (hs : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    [IsClosedImmersion (sectionsMorphism k s hs)] (e : τ ≃ σ)
    (ht : (⨆ i, SectionOpens.isoOpen (s (e i))) = ⊤) :
    IsClosedImmersion (sectionsMorphism k (s ∘ e) ht) := by
  apply sectionsMorphism_isClosedImmersion
  · intro i
    exact (sectionsMorphism_chart_generators k s hs (e i)).1
  · intro i
    let U := SectionOpens.isoOpen (s (e i))
    let k' : K →+* Γ(U.toScheme, ⊤) := U.ι.appTop.hom.comp k
    let a : σ → Γ(U.toScheme, ⊤) := fun j =>
      coefficient (sectionFrame (s (e i))) (restrictSection U.ι (s j))
    have h : Function.Surjective (eval₂Hom k' a) :=
      (sectionsMorphism_chart_generators k s hs (e i)).2
    change Function.Surjective (eval₂Hom k' (a ∘ e))
    exact eval₂_surjective_reindex k' a e h

end PiExponentSeshadri.Projective

end

end OAI

end Source040_012

-- Source: OAI.NumberTheory.PiExponent.Ampleness.AmpleFiniteProjectiveEmbedding
section Source040_013


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.ProjectiveO1
variable {X : Scheme.{0}}

theorem ample_finite_projective_embedding [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) :
    ∃ r : ℕ, ∃ i : X ⟶ projectiveSpace ℂ (Fin (r+1)),
      IsClosedImmersion i ∧ i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨n, _, σ, hσ, s, hs, hc⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype σ := hσ
  have hne : Nonempty σ := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have hx : x ∈ ⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i) := by
      rw [hs]
      trivial
    obtain ⟨i, _⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr hne
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  let e : Fin (r+1) ≃ σ := ((Fintype.equivFin σ).trans (finCongr hr)).symm
  let t : Fin (r+1) → GlobalSections X (modulePow X H.sheaf n) := s ∘ e
  have ht : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (t i)) = ⊤ :=
    (e.iSup_comp (g := fun j => PiExponentSeshadri.SectionOpens.isoOpen (s j))).trans hs
  let k := baseScalars p
  let : IsClosedImmersion (sectionsMorphism k s hs) := hc
  let i : X ⟶ projectiveSpace ℂ (Fin (r+1)) := sectionsMorphism k t ht
  have hclosed : IsClosedImmersion i := sectionsMorphism_reindex_closed k s hs e ht
  refine ⟨r, i, hclosed, ?_⟩
  rw [← AmpleCohomologyFinite.projectiveBase_eq_polynomialProjectiveProjection]
  exact (sectionsMorphism_over k t ht).trans (toSpec_scalarMap p)

end
end PiExponent.NumericalAmpleness

end OAI

end Source040_013

-- Source: OAI.NumberTheory.PiExponent.Approximation.AffineThickeningCriterion
section Source040_014


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

variable {X Y : Scheme}

theorem isUnit_of_basicOpen_eq_top (r : Γ(X,⊤)) (hr : X.basicOpen r = ⊤) :
    IsUnit r := by
  apply X.toRingedSpace.isUnit_of_isUnit_germ ⊤ r
  intro x hx
  exact (X.mem_basicOpen_top r x).mp (by rw [hr]; trivial)

theorem appTop_reflects_isUnit (f : Y ⟶ X) (hf : Function.Surjective f)
    (r : Γ(X,⊤)) (hr : IsUnit (f.appTop r)) : IsUnit r := by
  apply isUnit_of_basicOpen_eq_top r
  apply top_unique
  intro x hx
  obtain ⟨y, rfl⟩ := hf x
  have hy : y ∈ f ⁻¹ᵁ X.basicOpen r := by
    rw [Scheme.preimage_basicOpen_top, Y.basicOpen_of_isUnit hr]
    trivial
  exact hy

theorem isAffineOpen_basicOpen_of_le (r : Γ(X,⊤)) (U : X.Opens)
    (hU : IsAffineOpen U) (hr : X.basicOpen r ≤ U) :
    IsAffineOpen (X.basicOpen r) := by
  have h := hU.basicOpen (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r)
  rwa [Scheme.basicOpen_res, inf_eq_right.mpr hr] at h

theorem isAffine_of_surjective_appTop (f : Y ⟶ X) [IsAffine Y]
    (hf : Function.Surjective f) (hΓ : Function.Surjective f.appTop) : IsAffine X := by
  let S : Set Γ(X,⊤) := {r | IsAffineOpen (X.basicOpen r)}
  have hcover : (⊤ : Y.Opens) ≤ ⨆ a : (f.appTop '' S), Y.basicOpen a.1 := by
    intro y hy
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
      (show f y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨a, haU, hya⟩ := (isAffineOpen_top Y).exists_basicOpen_le
      (⟨y, hyU⟩ : f ⁻¹ᵁ U) (by trivial)
    obtain ⟨r, hr⟩ := hΓ a
    have hrU : X.basicOpen r ≤ U := by
      intro x hx
      obtain ⟨z, rfl⟩ := hf x
      apply haU
      have hz : z ∈ f ⁻¹ᵁ X.basicOpen r := hx
      rwa [Scheme.preimage_basicOpen_top, hr] at hz
    have hrS : r ∈ S := isAffineOpen_basicOpen_of_le r U hU hrU
    exact Opens.mem_iSup.mpr ⟨⟨a, r, hrS, hr⟩, hya⟩
  have hmap : Ideal.map f.appTop.hom (Ideal.span S) = ⊤ := by
    rw [Ideal.map_span]
    exact (isAffineOpen_top Y).self_le_iSup_basicOpen_iff.mp hcover
  obtain ⟨r, hrS, hr⟩ := (Ideal.mem_map_iff_of_surjective f.appTop.hom hΓ).mp
    (show (1 : Γ(Y,⊤)) ∈ Ideal.map f.appTop.hom (Ideal.span S) by rw [hmap]; trivial)
  have hunit : IsUnit r := appTop_reflects_isUnit f hf r (hr ▸ isUnit_one)
  exact isAffine_of_isAffineOpen_basicOpen S
    ((Ideal.span S).eq_top_of_isUnit_mem hrS hunit) (fun r hr => hr)

end
end PiExponentSeshadri.Geometry

end OAI

end Source040_014

-- Source: OAI.NumberTheory.PiExponent.Approximation.FullSupportNilpotence
section Source040_015


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme}

lemma idealSheaf_le_nilradical_of_fullSupport (I : X.IdealSheafData)
    (hI : I.support = ⊤) : I ≤ X.nilradical := by
  have h : (⊤ : Closeds X) ≤ I.support := by rw [hI]
  simpa -congrConsts only [Scheme.IdealSheafData.vanishingIdeal_top] using
    Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp h

lemma affineIdeal_isNilpotent_of_fullSupport [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : I.support = ⊤) (U : X.affineOpens) :
    IsNilpotent (I.ideal U) := by
  let := IsLocallyNoetherian.component_noetherian U
  apply (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr
  exact idealSheaf_le_nilradical_of_fullSupport I hI U

theorem exists_pos_pow_eq_bot_of_fullSupport [IsNoetherian X]
    (I : X.IdealSheafData) (hI : I.support = ⊤) :
    ∃ n : ℕ, 0 < n ∧ I ^ n = ⊥ := by
  classical
  have hlocal : ∀ U : X.affineOpens, ∃ n : ℕ, I.ideal U ^ n = ⊥ :=
    fun U => affineIdeal_isNilpotent_of_fullSupport I hI U
  choose n hn using hlocal
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => (U.1 : Set X)) (fun U => U.1.isOpen)
    (by
      intro x _
      have hx : x ∈ (⨆ U : X.affineOpens, U.1) := by
        rw [iSup_affineOpens_eq_top X]
        trivial
      obtain ⟨U, hU⟩ := Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  refine ⟨S.sup n + 1, Nat.succ_pos _, ?_⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : S => U.val)
  · apply top_unique
    intro x _
    obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hS (show x ∈ Set.univ from trivial))
    obtain ⟨hUS, hxU⟩ := Set.mem_iUnion.mp hU
    exact Opens.mem_iSup.mpr ⟨⟨U, hUS⟩, hxU⟩
  · intro U
    change I.ideal U.val ^ (S.sup n + 1) = ⊥
    apply le_bot_iff.mp
    calc
      I.ideal U.val ^ (S.sup n + 1) ≤ I.ideal U.val ^ n U.val :=
        Ideal.pow_le_pow_right ((Finset.le_sup U.property).trans (Nat.le_succ _))
      _ = ⊥ := hn U.val

theorem exists_pos_pow_eq_bot_of_support_univ [IsNoetherian X]
    (I : X.IdealSheafData) (hI : (I.support : Set X) = Set.univ) :
    ∃ n : ℕ, 0 < n ∧ I ^ n = ⊥ :=
  exists_pos_pow_eq_bot_of_fullSupport I (SetLike.coe_injective hI)

theorem exists_pos_nilradical_pow_eq_bot [IsNoetherian X] :
    ∃ n : ℕ, 0 < n ∧ X.nilradical ^ n = ⊥ :=
  exists_pos_pow_eq_bot_of_fullSupport X.nilradical X.support_nilradical

end
end PiExponentSeshadri.Geometry

end OAI

end Source040_015

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedThickeningSections
section Source041_000


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite
open PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}}
local instance (Z : Scheme.{0}) : HasExt.{1} Z.Modules := HasExt.standard _

theorem globalSections_surjective_of_ext_one_zero (S : ShortComplex X.Modules)
    (hS : S.ShortExact)
    (hzero : ∀ x : Abelian.Ext.{1} (structureSheaf X) S.X₁ 1, x = 0) :
    Function.Surjective (fun s : GlobalSections X S.X₂ => s ≫ S.g) := by
  intro s
  obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ (structureSheaf X) hS (Ext.mk₀ s)
    rfl (hzero _)
  refine ⟨Ext.homEquiv₀ a, ?_⟩
  apply (Ext.mk₀_bijective (structureSheaf X) S.X₃).injective
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact ha

theorem closed_appTop_surjective_of_ext_one_zero (i : Y ⟶ X) [IsClosedImmersion i]
    (hzero : ∀ x : Abelian.Ext.{1} (structureSheaf X) (IdealModule.idealModule i) 1, x = 0) :
    Function.Surjective i.appTop := by
  let P := (Scheme.Modules.pushforward i).obj (IdealModule.unit Y)
  let S := ShortComplex.mk (IdealModule.inclusion i) (IdealModule.structureMap i)
    (kernel.condition _)
  have hlift := globalSections_surjective_of_ext_one_zero S
    (IdealModule.closedSequence_exact i) hzero
  intro y
  let t : GlobalSections X P := (moduleSectionEquiv P).symm y
  obtain ⟨s, hs⟩ := hlift t
  refine ⟨s.app ⊤ (1 : Γ(X,⊤)), ?_⟩
  have he := congrArg (fun t : GlobalSections X P => t.app ⊤ (1 : Γ(X,⊤))) hs
  exact he.trans ((moduleSectionEquiv P).apply_symm_apply y)

theorem subscheme_surjective_of_fullSupport (I : X.IdealSheafData)
    (hI : I.support = ⊤) : Function.Surjective I.subschemeι := by
  apply Set.range_eq_univ.mp
  rw [I.range_subschemeι, hI]
  rfl

theorem isAffine_of_fullSupport_of_ideal_ext_one_zero (I : X.IdealSheafData)
    (hI : I.support = ⊤) [IsAffine I.subscheme]
    (hzero : ∀ x : Abelian.Ext.{1} (structureSheaf X) (IdealModule.closedModule I) 1, x = 0) :
    IsAffine X :=
  isAffine_of_surjective_appTop I.subschemeι (subscheme_surjective_of_fullSupport I hI)
    (closed_appTop_surjective_of_ext_one_zero I.subschemeι hzero)

end
end PiExponentSeshadri.Geometry

end OAI

end Source041_000

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedPowerSectionLifting
section Source041_001


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}}
local instance : HasExt.{1} X.Modules := HasExt.standard _

theorem pullbackPowerSection_surjective_of_ideal_ext_zero (i : Y ⟶ X)
    [IsClosedImmersion i] (L : LineBundle X) (n : ℕ)
    (hzero : ∀ x : Abelian.Ext.{1} (structureSheaf X)
      ((moduleTwistFunctor L n).obj (IdealModule.idealModule i)) 1, x = 0) :
    Function.Surjective (pullbackPowerSection L i n) := by
  let S := ShortComplex.mk (IdealModule.inclusion i) (IdealModule.structureMap i)
    (kernel.condition _)
  have hS := moduleTwistFunctor_shortExact L n S (IdealModule.closedSequence_exact i)
  have hsurj := globalSections_surjective_of_ext_one_zero (S.map (moduleTwistFunctor L n)) hS hzero
  intro σ
  let e := PiExponent.ClosedRestrictionTensor.powerProjectionIso i L n
  let b : GlobalSections X ((Scheme.Modules.pushforward i).obj ((L.pullback i).pow n).sheaf) :=
    IdealModule.structureMap i ≫ (Scheme.Modules.pushforward i).map σ
  obtain ⟨a,ha⟩ := hsurj (b ≫ e.inv)
  let t : GlobalSections X (L.pow n).sheaf := a ≫ (moduleTwistUnitIso L n).hom
  refine ⟨t, ?_⟩
  apply (PiExponent.ClosedImmersionSerreTransfer.globalHom_push_bijective i
    ((L.pullback i).pow n).sheaf).injective
  have ht := PiExponent.ClosedRestrictionTensor.section_restriction_eq i L n t
  change t ≫ (moduleTwistUnitIso L n).inv ≫
    (moduleTwistFunctor L n).map (IdealModule.structureMap i) ≫ e.hom =
      IdealModule.structureMap i ≫ (Scheme.Modules.pushforward i).map
        (pullbackPowerSection L i n t) at ht
  change IdealModule.structureMap i ≫ (Scheme.Modules.pushforward i).map
    (pullbackPowerSection L i n t) = b
  rw [← ht]
  dsimp only [t]
  erw [Category.assoc a (moduleTwistUnitIso L n).hom,
    (moduleTwistUnitIso L n).hom_inv_id_assoc]
  change (a ≫ (moduleTwistFunctor L n).map (IdealModule.structureMap i)) ≫ e.hom = b
  have ha' : a ≫ (moduleTwistFunctor L n).map (IdealModule.structureMap i) = b ≫ e.inv := ha
  exact (congrArg (fun z => z ≫ e.hom) ha').trans (by simp -congrConsts only [Category.assoc,
    Iso.inv_hom_id, Category.comp_id])

end
end PiExponentSeshadri.Geometry

end OAI

end Source041_001

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedSupportedSerre
section Source041_002


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
variable {X Y : Scheme.{0}}
local instance (Z : Scheme.{0}) : HasExt.{1} Z.Modules := HasExt.standard _

theorem ext_zero_of_moduleIso {M N : X.Modules} (e : M ≅ N) (q : ℕ)
    (h : ∀ x : Abelian.Ext.{1} (structureSheaf X) N q, x = 0)
    (x : Abelian.Ext.{1} (structureSheaf X) M q) : x = 0 := by
  let E := (extFunctorObj (structureSheaf X) q).mapIso e
  apply (ConcreteCategory.bijective_of_isIso E.hom).injective
  change E.hom x = E.hom 0
  rw [map_zero]
  exact h (E.hom x)

theorem affine_closed_pushforward_ext_zero (i : Y ⟶ X) [IsClosedImmersion i]
    [IsAffine Y] [IsNoetherian Y] (M : X.Modules) (N : Y.Modules)
    [N.IsQuasicoherent] (e : M ≅ (Scheme.Modules.pushforward i).obj N)
    (q : ℕ) (hq : 0 < q) (x : Abelian.Ext.{1} (structureSheaf X) M q) : x = 0 := by
  apply ext_zero_of_moduleIso e q _ x
  apply (PiExponent.ClosedImmersionSerreTransfer.ext_zero_iff i N q).mp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hq)
  exact AffineSchemeCohomology.affine_ext_zero Y N k

theorem eventual_twist_ext_zero_of_closed_pushforward
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (i : Y ⟶ X) [IsClosedImmersion i]
    (L : LineBundle X) (hL : (L.pullback i).IsAmple)
    (M : X.Modules) (N : Y.Modules) [N.IsFinitePresentation]
    (e : M ≅ (Scheme.Modules.pushforward i).obj N) :
    ∃ B, ∀ n, B ≤ n → ∀ q, 0 < q →
      ∀ x : Abelian.Ext.{1} (structureSheaf X) ((moduleTwistFunctor L n).obj M) q, x = 0 := by
  obtain ⟨B,hB⟩ := PiExponent.GeometrySupport.NoetherianAmpleSerreVanishing.ample_serre_vanishing
    (i ≫ p) (L.pullback i) hL N
  refine ⟨B, fun n hn q hq x => ?_⟩
  let E := (moduleTwistFunctor L n).mapIso e ≪≫
    (PiExponent.ProjectionFormula.twistIso i N L n).symm
  apply ext_zero_of_moduleIso E q _ x
  exact (PiExponent.ClosedImmersionSerreTransfer.ext_zero_iff i
    ((moduleTwistFunctor (L.pullback i) n).obj N) q).mp (hB n hn q hq)

end
end PiExponentSeshadri.Geometry

end OAI

end Source041_002

-- Source: OAI.NumberTheory.PiExponent.Approximation.CoherentCokernels
section Source041_003


namespace OAI

namespace PiExponent.CoherentCokernels
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponent.FiniteGlobalPresentation PiExponent.CoherentAffineFinite
universe u

private def opPacked_Source041_003_presentationOfIso (X : Scheme.{u})
    {M N : SheafOfModules.{u} X.ringCatSheaf} (e : M ≅ N)
    (P : M.Presentation) : N.Presentation := by
  let : IsIso e.hom := e.isIso_hom
  exact P.ofIsIso e.hom

def specCokernelIso {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    let g := (tilde.functor R).preimage
      ((asIso M.fromTildeΓ).hom ≫ f ≫ (asIso N.fromTildeΓ).inv)
    (tilde.functor R).obj (cokernel g) ≅ cokernel f := by
  intro g
  let hm := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  let hn := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let em := @asIso _ _ _ _ M.fromTildeΓ hm
  let en := @asIso _ _ _ _ N.fromTildeΓ hn
  exact PreservesCokernel.iso (tilde.functor R) g ≪≫
    cokernel.mapIso ((tilde.functor R).map g) f em en (by
        change (tilde.functor R).map ((tilde.functor R).preimage _) ≫ _ = _
        erw [Functor.map_preimage]
        exact (Category.assoc em.hom (f ≫ en.inv) en.hom).trans
          (congrArg (fun q => em.hom ≫ q)
            ((Category.assoc f en.inv en.hom).trans
              ((congrArg (fun q => f ≫ q) en.inv_hom_id).trans (Category.comp_id f)))))

theorem spec_cokernel_exists_finitePresentation {R : CommRingCat.{u}} [IsNoetherianRing R]
    {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    [Module.Finite R ((modulesSpecToSheaf.obj N).obj.obj (op ⊤))] (f : M ⟶ N) :
    ∃ P : (cokernel f).Presentation, P.IsFinite := by
  let g := (tilde.functor R).preimage
    ((asIso M.fromTildeΓ).hom ≫ f ≫ (asIso N.fromTildeΓ).inv)
  have : Module.Finite R (moduleSpecΓFunctor.obj N) := inferInstanceAs
    (Module.Finite R ((modulesSpecToSheaf.obj N).obj.obj (op ⊤)))
  have : Module.Finite R (cokernel (C := ModuleCat R) g) :=
    Module.Finite.of_surjective (cokernel.π g).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  obtain ⟨P,hP⟩ := tilde_exists_finitePresentation (cokernel g)
  exact ⟨opPacked_Source041_003_presentationOfIso (Spec R) (specCokernelIso f) P,
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

theorem affine_cokernel_exists_finitePresentation {X : Scheme.{u}}
    [IsAffine X] [IsLocallyNoetherian X] {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    (hN : LocallyFinitelyGenerated N) :
    ∃ P : (cokernel f).Presentation, P.IsFinite := by
  let a := X.isoSpec.inv
  let F := Scheme.Modules.restrictFunctor a
  have : IsNoetherianRing Γ(X,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have : Module.Finite Γ(X,⊤) ((modulesSpecToSheaf.obj (N.restrict a)).obj.obj (op ⊤)) :=
    spec_sections_finite_of_localGenerators (N.restrict a) (hN.restrict a)
  obtain ⟨P,hP⟩ := spec_cokernel_exists_finitePresentation (F.map f)
  let e := PreservesCokernel.iso F f
  let P' := opPacked_Source041_003_presentationOfIso (Spec Γ(X,⊤)) e.symm P
  let b := X.isoSpec.hom
  let G : SheafOfModules (Spec Γ(X,⊤)).ringCatSheaf ⥤ SheafOfModules X.ringCatSheaf :=
    Scheme.Modules.restrictFunctor b
  let : PreservesColimitsOfSize.{u,u} G :=
    (Scheme.Modules.restrictAdjunction b).leftAdjoint_preservesColimits
  let Q := P'.map G (Scheme.Modules.restrictUnitIso b).symm
  let e₁ := (Scheme.Modules.restrictFunctorComp b a).app (cokernel f)
  have e₂ : (cokernel f).restrict (𝟙 X) ≅ ((cokernel f).restrict a).restrict b := by
    change (cokernel f).restrict (b ≫ a) ≅ ((cokernel f).restrict a).restrict b at e₁
    simpa -congrConsts only [b, a, Iso.hom_inv_id] using e₁
  let e₃ := e₂.symm ≪≫ Scheme.Modules.restrictFunctorId.app (cokernel f)
  exact ⟨opPacked_Source041_003_presentationOfIso X e₃ Q,
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

theorem cokernel_isFinitePresentation {X : Scheme.{u}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsFinitePresentation] (f : M ⟶ N) :
    (cokernel f).IsFinitePresentation := by
  apply isFinitePresentation_of_affine_presentations
  intro U
  have : IsAffine U.1.toScheme := U.2
  let F := Scheme.Modules.restrictFunctor U.1.ι
  let : N.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData N).choose.isQuasicoherent
  obtain ⟨P,hP⟩ := affine_cokernel_exists_finitePresentation (F.map f)
    ((locallyFinitelyGenerated_of_finitePresentation N).restrict U.1.ι)
  let e := PreservesCokernel.iso F f
  exact ⟨opPacked_Source041_003_presentationOfIso U.1.toScheme e.symm P,
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩
end
end PiExponent.CoherentCokernels

end OAI

end Source041_003

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.IdealPowerFiltration
section Source041_004


namespace OAI

namespace PiExponentSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X : Scheme.{0}}

instance closedInclusion_mono (I : X.IdealSheafData) : Mono (closedInclusion I) :=
  inferInstanceAs (Mono (inclusion I.subschemeι))

lemma closedInclusion_structureMap_eq_zero {I J : X.IdealSheafData} (h : I ≤ J) :
    closedInclusion I ≫ structureMap J.subschemeι = 0 := by
  ext U x
  change J.subschemeι.app U ((closedInclusion I).app U x) = 0
  have hi : I.subschemeι.app U ((closedInclusion I).app U x) = 0 :=
    congrArg (fun f => f.app U x) (kernel.condition (structureMap I.subschemeι))
  rw [Scheme.Hom.congr_app (Scheme.IdealSheafData.inclusion_subschemeι h).symm U,
    Scheme.Hom.comp_app]
  change J.subscheme.presheaf.map _
    ((Scheme.IdealSheafData.inclusion h).app _
      (I.subschemeι.app U ((closedInclusion I).app U x))) = 0
  rw [hi, map_zero, map_zero]

def closedMap {I J : X.IdealSheafData} (h : I ≤ J) : closedModule I ⟶ closedModule J :=
  kernel.lift (structureMap J.subschemeι) (closedInclusion I)
    (closedInclusion_structureMap_eq_zero h)

@[reassoc (attr := simp)] lemma closedMap_inclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    closedMap h ≫ closedInclusion J = closedInclusion I := kernel.lift_ι _ _ _

instance closedMap_mono {I J : X.IdealSheafData} (h : I ≤ J) : Mono (closedMap h) := by
  have : Mono (closedMap h ≫ closedInclusion J) := by rw [closedMap_inclusion]; infer_instance
  exact mono_of_mono (closedMap h) (closedInclusion J)

@[simp] lemma closedMap_refl (I : X.IdealSheafData) : closedMap (le_refl I) = 𝟙 _ := by
  apply (cancel_mono (closedInclusion I)).mp
  simp -congrConsts

@[reassoc (attr := simp)] lemma closedMap_comp {I J K : X.IdealSheafData}
    (hIJ : I ≤ J) (hJK : J ≤ K) : closedMap hIJ ≫ closedMap hJK = closedMap (hIJ.trans hJK) := by
  apply (cancel_mono (closedInclusion K)).mp
  simp -congrConsts

def powerMap (I : X.IdealSheafData) (n : ℕ) : closedModule (I^(n+1)) ⟶ closedModule (I^n) :=
  closedMap (fun _U => Ideal.pow_le_pow_right (Nat.le_succ n))

instance powerMap_mono (I : X.IdealSheafData) (n : ℕ) : Mono (powerMap I n) :=
  closedMap_mono _

def powerLayer (I : X.IdealSheafData) (n : ℕ) : X.Modules := cokernel (powerMap I n)

def powerSequence (I : X.IdealSheafData) (n : ℕ) : ShortComplex X.Modules :=
  ShortComplex.mk (powerMap I n) (cokernel.π (powerMap I n)) (cokernel.condition _)

theorem powerSequence_shortExact (I : X.IdealSheafData) (n : ℕ) :
    (powerSequence I n).ShortExact := by
  change (ShortComplex.mk (powerMap I n) (cokernel.π (powerMap I n)) _).ShortExact
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (powerMap I n)) }

theorem closedModule_bot_isZero : IsZero (closedModule (⊥ : X.IdealSheafData)) := by
  have hmono : Mono (structureMap (Scheme.IdealSheafData.subschemeι (⊥ : X.IdealSheafData))) := by
    let F := Scheme.Modules.toPresheafOfModules X
    apply F.mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro U
    exact (ConcreteCategory.bijective_of_isIso
      ((⊥ : X.IdealSheafData).subschemeι.app U.unop)).injective
  exact isZero_kernel_of_mono _

theorem closedModule_isFinitePresentation [IsLocallyNoetherian X] (I : X.IdealSheafData) :
    (closedModule I).IsFinitePresentation := by
  have : (unit X).IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  have : (unit I.subscheme).IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  let : ((Scheme.Modules.pushforward I.subschemeι).obj (unit I.subscheme)).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.pushforward I.subschemeι).obj (unit I.subscheme))).choose.isQuasicoherent
  exact PiExponent.FiniteGlobalPresentation.kernel_isFinitePresentation (structureMap I.subschemeι)

theorem powerLayer_isFinitePresentation [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (n : ℕ) : (powerLayer I n).IsFinitePresentation := by
  have := closedModule_isFinitePresentation (I^n)
  have := closedModule_isFinitePresentation (I^(n+1))
  let : (closedModule (I^(n+1))).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (closedModule (I^(n+1)))).choose.isQuasicoherent
  exact PiExponent.CoherentCokernels.cokernel_isFinitePresentation (powerMap I n)

theorem powerModule_eventually_isZero [IsNoetherian X] (I : X.IdealSheafData)
    (hI : I.support = ⊤) : ∃ n : ℕ, 0 < n ∧ IsZero (closedModule (I^n)) := by
  obtain ⟨n, hn, he⟩ := Geometry.exists_pos_pow_eq_bot_of_fullSupport I hI
  exact ⟨n,hn,he ▸ closedModule_bot_isZero⟩

end
end PiExponentSeshadri.IdealModule

end OAI

end Source041_004

-- Source: OAI.NumberTheory.PiExponent.Cohomology.IdealPowerCohomology
section Source041_005


namespace OAI

namespace PiExponentSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
local instance : HasExt.{1} X.Modules := HasExt.standard _

theorem ext_eq_zero_of_isZero (A M : X.Modules) (hM : IsZero M) (q : ℕ)
    (x : Abelian.Ext.{1} A M q) : x = 0 := by
  have hz := (extFunctorObj A q).map_isZero hM
  exact @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero hz) x 0

theorem powerModule_twist_ext_zero_of_layers (I : X.IdealSheafData) (L : LineBundle X)
    (N n q : ℕ) (hN : IsZero (closedModule (I^N)))
    (hLayer : ∀ k < N, ∀ x : Abelian.Ext.{1} (structureSheaf X)
      ((moduleTwistFunctor L n).obj (powerLayer I k)) q, x = 0)
    (k : ℕ) (hk : k ≤ N)
    (x : Abelian.Ext.{1} (structureSheaf X)
      ((moduleTwistFunctor L n).obj (closedModule (I^k))) q) : x = 0 := by
  have hzero : ∀ k ≤ N, ∀ x : Abelian.Ext.{1} (structureSheaf X)
      ((moduleTwistFunctor L n).obj (closedModule (I^k))) q, x = 0 := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      exact ext_eq_zero_of_isZero _ _ ((moduleTwistFunctor L n).map_isZero hN) q
    | @of_succ k hk ih =>
      intro x
      let S := (powerSequence I k).map (moduleTwistFunctor L n)
      have hS : S.ShortExact := moduleTwistFunctor_shortExact L n _ (powerSequence_shortExact I k)
      obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₂ (structureSheaf X) hS x
        (hLayer k hk _)
      have hiy : y = 0 := ih y
      exact hy.symm.trans
        ((congrArg (fun z : Abelian.Ext.{1} (structureSheaf X) S.X₁ q =>
          z.comp (Ext.mk₀ S.f) (add_zero q)) hiy).trans
            (Ext.zero_comp (structureSheaf X) q (Ext.mk₀ S.f) q (add_zero q)))
  exact hzero k hk x

theorem powerModule_ext_zero_of_layers (I : X.IdealSheafData)
    (N q : ℕ) (hN : IsZero (closedModule (I^N)))
    (hLayer : ∀ k < N, ∀ x : Abelian.Ext.{1} (structureSheaf X) (powerLayer I k) q, x = 0)
    (k : ℕ) (hk : k ≤ N)
    (x : Abelian.Ext.{1} (structureSheaf X) (closedModule (I^k)) q) : x = 0 := by
  let L : LineBundle X := {
    sheaf := structureSheaf X
    locallyRankOne := fun x => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩ }
  exact powerModule_twist_ext_zero_of_layers I L N 0 q hN hLayer k hk x

attribute [local irreducible] closedModule moduleTwistFunctor powerLayer

theorem eventual_ideal_twist_vanishing_of_layers [IsNoetherian X]
    (I : X.IdealSheafData) (hI : I.support = ⊤) (L : LineBundle X)
    (hLayer : ∀ k, ∃ B, ∀ n, B ≤ n → ∀ q, 0 < q →
      ∀ x : Abelian.Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor L n).obj (powerLayer I k)) q, x = 0) :
    ∃ B, ∀ n, B ≤ n → ∀ q, 0 < q →
      ∀ x : Abelian.Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor L n).obj (closedModule I)) q, x = 0 := by
  classical
  obtain ⟨N,hNpos,hN⟩ := powerModule_eventually_isZero I hI
  choose B hB using hLayer
  refine ⟨(Finset.range N).sup B, fun n hn q hq x => ?_⟩
  have hL (k : ℕ) (hk : k < N) := hB k n
    ((Finset.le_sup (Finset.mem_range.mpr hk)).trans hn) q hq
  have h := powerModule_twist_ext_zero_of_layers I L N n q hN hL 1 hNpos
  have h' : ∀ z : Abelian.Ext.{1} (structureSheaf X)
      ((moduleTwistFunctor L n).obj (closedModule I)) q, z = 0 := by
    exact (congrArg (fun J : X.IdealSheafData =>
      ∀ z : Abelian.Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor L n).obj (closedModule J)) q, z = 0) (pow_one I)).mp h
  exact h' x
end
end PiExponentSeshadri.IdealModule

end OAI

end Source041_005

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedAnnihilatedDescent
section Source041_006


namespace OAI

namespace PiExponentSeshadri.ClosedAnnihilatedDescent
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {R S : CommRingCat.{0}}

def specPushforwardSectionsIso (φ : R ⟶ S) (N : (Spec S).Modules) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj N) ≅
      (ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj N) := by
  let E : TopCat.Sheaf (ModuleCat R) (Spec R) ⥤ ModuleCat R :=
    TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤)
  exact E.mapIso ((pushforwardCompModulesSpecToSheafIso φ).app N)

def specPushforwardTildeIso (φ : R ⟶ S) (N : ModuleCat S) :
    (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N) ≅
      tilde ((ModuleCat.restrictScalars φ.hom).obj N) := by
  let P := (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N)
  let : IsIso P.fromTildeΓ := isIso_fromTildeΓ_pushforward φ (tilde N)
  exact (asIso P.fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso
    (specPushforwardSectionsIso φ (tilde N) ≪≫
      (ModuleCat.restrictScalars φ.hom).mapIso (tilde.isoTop N).symm)

def quotientModule (I : Ideal R) (M : ModuleCat R)
    (h : I ≤ Module.annihilator R M) : ModuleCat (CommRingCat.of (R ⧸ I)) := by
  let ht : Module.IsTorsionBySet R M I := fun {x} {a} =>
    Module.mem_annihilator.mp (h a.property) x
  letI := ht.module
  exact ModuleCat.of _ M

def quotientModuleRestrictIso (I : Ideal R) (M : ModuleCat R)
    (h : I ≤ Module.annihilator R M) :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (quotientModule I M h) ≅ M :=
  Iso.refl M

def affineDescent (I : Ideal R) (M : (Spec R).Modules)
    (h : I ≤ Module.annihilator R (moduleSpecΓFunctor.obj M)) :
    (Spec (CommRingCat.of (R ⧸ I))).Modules :=
  tilde (quotientModule I (moduleSpecΓFunctor.obj M) h)

instance affineDescent_isQuasicoherent (I : Ideal R) (M : (Spec R).Modules)
    (h : I ≤ Module.annihilator R (moduleSpecΓFunctor.obj M)) :
    (affineDescent I M h).IsQuasicoherent := by
  unfold affineDescent
  infer_instance

def affineDescentPushforwardIso (I : Ideal R) (M : (Spec R).Modules) [M.IsQuasicoherent]
    (h : I ≤ Module.annihilator R (moduleSpecΓFunctor.obj M)) :
    (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj
      (affineDescent I M h) ≅ M :=
  specPushforwardTildeIso _ _ ≪≫
    (tilde.functor R).mapIso (quotientModuleRestrictIso I (moduleSpecΓFunctor.obj M) h) ≪≫
      @asIso _ _ _ _ M.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)

instance quotientModule_finite (I : Ideal R) (M : ModuleCat R) [Module.Finite R M]
    (h : I ≤ Module.annihilator R M) :
    Module.Finite (CommRingCat.of (R ⧸ I)) (quotientModule I M h) := by
  let ht : Module.IsTorsionBySet R M I := fun {x} {a} =>
    Module.mem_annihilator.mp (h a.property) x
  let := ht.module
  let : IsScalarTower R (R ⧸ I) M := ht.isScalarTower
  change Module.Finite (R ⧸ I) M
  exact Module.Finite.of_restrictScalars_finite R (R ⧸ I) M

lemma affineDescent_finitePresentation [IsNoetherianRing R] (I : Ideal R)
    (M : (Spec R).Modules) [Module.Finite R (moduleSpecΓFunctor.obj M)]
    (h : I ≤ Module.annihilator R (moduleSpecΓFunctor.obj M)) :
    (affineDescent I M h).IsFinitePresentation :=
  PiExponent.FiniteGlobalPresentation.tilde_finitePresentation _

theorem exists_affine_coherent_descent [IsNoetherianRing R] (I : Ideal R)
    (M : (Spec R).Modules) [M.IsFinitePresentation]
    (h : I ≤ Module.annihilator R (moduleSpecΓFunctor.obj M)) :
    ∃ N : (Spec (CommRingCat.of (R ⧸ I))).Modules,
      N.IsFinitePresentation ∧ Nonempty
        ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj N ≅ M) := by
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  have : Module.Finite R (moduleSpecΓFunctor.obj M) :=
    PiExponent.CoherentAffineFinite.spec_sections_finite_of_localGenerators M
      (PiExponent.CoherentAffineFinite.locallyFinitelyGenerated_of_finitePresentation M)
  exact ⟨affineDescent I M h, affineDescent_finitePresentation I M h,
    ⟨affineDescentPushforwardIso I M h⟩⟩

end
end PiExponentSeshadri.ClosedAnnihilatedDescent

end OAI

end Source041_006

-- Source: OAI.NumberTheory.PiExponent.Approximation.AffineClosedAnnihilatedDescent
section Source041_007


namespace OAI

namespace PiExponentSeshadri.ClosedAnnihilatedDescent
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
variable {R S : CommRingCat.{0}}

def surjectiveModule (φ : R ⟶ S) (hφ : Function.Surjective φ) (M : ModuleCat R)
    (h : RingHom.ker φ.hom ≤ Module.annihilator R M) : ModuleCat S :=
  (ModuleCat.restrictScalars (φ.hom.quotientKerEquivOfSurjective hφ).symm.toRingHom).obj
    (quotientModule (RingHom.ker φ.hom) M h)

def surjectiveModuleRestrictIso (φ : R ⟶ S) (hφ : Function.Surjective φ)
    (M : ModuleCat R) (h : RingHom.ker φ.hom ≤ Module.annihilator R M) :
    (ModuleCat.restrictScalars φ.hom).obj (surjectiveModule φ hφ M h) ≅ M :=
  (ModuleCat.restrictScalarsComp'App φ.hom
    (φ.hom.quotientKerEquivOfSurjective hφ).symm.toRingHom
    (Ideal.Quotient.mk (RingHom.ker φ.hom))
    (RingHom.quotientKerEquivOfSurjective_symm_comp hφ).symm
    (quotientModule (RingHom.ker φ.hom) M h)).symm ≪≫ quotientModuleRestrictIso _ M h

def specSurjectiveDescent (φ : R ⟶ S) (hφ : Function.Surjective φ)
    (M : (Spec R).Modules)
    (h : RingHom.ker φ.hom ≤ Module.annihilator R (moduleSpecΓFunctor.obj M)) :
    (Spec S).Modules := tilde (surjectiveModule φ hφ (moduleSpecΓFunctor.obj M) h)

def specSurjectiveDescentPushforwardIso (φ : R ⟶ S) (hφ : Function.Surjective φ)
    (M : (Spec R).Modules) [M.IsQuasicoherent]
    (h : RingHom.ker φ.hom ≤ Module.annihilator R (moduleSpecΓFunctor.obj M)) :
    (Scheme.Modules.pushforward (Spec.map φ)).obj (specSurjectiveDescent φ hφ M h) ≅ M :=
  specPushforwardTildeIso _ _ ≪≫
    (tilde.functor R).mapIso (surjectiveModuleRestrictIso φ hφ (moduleSpecΓFunctor.obj M) h) ≪≫
      @asIso _ _ _ _ M.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)

variable {X Y : Scheme.{0}}

def affineSpecTopSections [IsAffine X] (M : X.Modules) :
    moduleSpecΓFunctor.obj (PiExponent.GlobalSectionClearing.affineToSpecModule M) ≃ₗ[Γ(X,⊤)]
      Γ(M,⊤) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    change @SMul.smul Γ(X,⊤) Γ(M,⊤) (M.val.obj (op ⊤)).isModule.toSMul
      ((X.toSpecΓ.app ⊤)
        ((Spec Γ(X,⊤)).presheaf.map (homOfLE (show (⊤ : (Spec Γ(X,⊤)).Opens) ≤ ⊤ from le_top)).op
          ((Scheme.ΓSpecIso Γ(X,⊤)).inv r))) m =
      @SMul.smul Γ(X,⊤) Γ(M,⊤) (M.val.obj (op ⊤)).isModule.toSMul r m
    apply congrArg (fun a : Γ(X,⊤) =>
      @SMul.smul Γ(X,⊤) Γ(M,⊤) (M.val.obj (op ⊤)).isModule.toSMul a m)
    have hi : (homOfLE (show (⊤ : (Spec Γ(X,⊤)).Opens) ≤ ⊤ from le_top)).op = 𝟙 _ := rfl
    rw [hi, CategoryTheory.Functor.map_id]
    change X.toSpecΓ.appTop ((Scheme.ΓSpecIso Γ(X,⊤)).inv r) = r
    rw [Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso Γ(X,⊤)).inv_hom_id_apply r

lemma affineSpecTopSections_annihilator [IsAffine X] (M : X.Modules) (I : Ideal Γ(X,⊤))
    (h : I ≤ Module.annihilator Γ(X,⊤) Γ(M,⊤)) :
    I ≤ Module.annihilator Γ(X,⊤)
      (moduleSpecΓFunctor.obj (PiExponent.GlobalSectionClearing.affineToSpecModule M)) := by
  intro r hr
  rw [Module.mem_annihilator] at *
  intro m
  apply (affineSpecTopSections M).injective
  rw [map_smul, map_zero]
  exact Module.mem_annihilator.mp (h hr) _

def affineDescentAlong [IsAffine X] [IsAffine Y] (f : Y ⟶ X)
    (hf : Function.Surjective f.appTop) (M : X.Modules)
    (h : RingHom.ker f.appTop.hom ≤ Module.annihilator Γ(X,⊤) Γ(M,⊤)) : Y.Modules :=
  (Scheme.Modules.pushforward Y.isoSpec.inv).obj
    (specSurjectiveDescent f.appTop hf
      (PiExponent.GlobalSectionClearing.affineToSpecModule M)
      (affineSpecTopSections_annihilator M _ h))

def affineDescentAlongPushforwardIso [IsAffine X] [IsAffine Y] (f : Y ⟶ X)
    (hf : Function.Surjective f.appTop) (M : X.Modules) [M.IsQuasicoherent]
    (h : RingHom.ker f.appTop.hom ≤ Module.annihilator Γ(X,⊤) Γ(M,⊤)) :
    (Scheme.Modules.pushforward f).obj (affineDescentAlong f hf M h) ≅ M := by
  let A := specSurjectiveDescent f.appTop hf
    (PiExponent.GlobalSectionClearing.affineToSpecModule M)
    (affineSpecTopSections_annihilator M _ h)
  exact (Scheme.Modules.pushforwardComp Y.isoSpec.inv f).app A ≪≫
    (Scheme.Modules.pushforwardCongr (Scheme.isoSpec_inv_naturality f).symm).app A ≪≫
    ((Scheme.Modules.pushforwardComp (Spec.map f.appTop) X.isoSpec.inv).app A).symm ≪≫
    (Scheme.Modules.pushforward X.isoSpec.inv).mapIso
      (specSurjectiveDescentPushforwardIso f.appTop hf
        (PiExponent.GlobalSectionClearing.affineToSpecModule M)
        (affineSpecTopSections_annihilator M _ h)) ≪≫
    (Scheme.Modules.pushforwardComp X.isoSpec.hom X.isoSpec.inv).app M ≪≫
    (Scheme.Modules.pushforwardCongr X.isoSpec.hom_inv_id).app M ≪≫
    (Scheme.Modules.pushforwardId X).app M

theorem exists_affine_closed_descent [IsAffine X] (f : Y ⟶ X) [IsClosedImmersion f]
    (M : X.Modules) [M.IsQuasicoherent]
    (h : RingHom.ker f.appTop.hom ≤ Module.annihilator Γ(X,⊤) Γ(M,⊤)) :
    ∃ N : Y.Modules, Nonempty ((Scheme.Modules.pushforward f).obj N ≅ M) := by
  obtain ⟨hY, hf⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine f
  exact ⟨affineDescentAlong f hf M h, ⟨affineDescentAlongPushforwardIso f hf M h⟩⟩

end
end PiExponentSeshadri.ClosedAnnihilatedDescent

end OAI

end Source041_007

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedPullbackUnit
section Source041_008


namespace OAI

namespace PiExponentSeshadri.ClosedPullbackUnit
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

def opensEquivalence [IsIso f.base] : X.Opens ≌ Y.Opens :=
  Opens.mapMapIso (asIso f.base)

lemma preimage_surjective [IsIso f.base] :
    Function.Surjective (fun U : X.Opens => f ⁻¹ᵁ U) := by
  intro V
  refine ⟨(opensEquivalence f).inverse.obj V, ?_⟩
  exact le_antisymm (leOfHom ((opensEquivalence f).counitIso.app V).hom)
    (leOfHom ((opensEquivalence f).counitIso.app V).inv)

def additivePreimage [IsIso f.base] {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N) :
    M.presheaf ⟶ N.presheaf := by
  let : (Opens.map f.base).IsEquivalence := (opensEquivalence f).isEquivalence_functor
  exact ((Functor.whiskeringLeft _ _ AddCommGrpCat).obj (Opens.map f.base).op).preimage a.mapPresheaf

lemma additivePreimage_app [IsIso f.base] {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N)
    (U : X.Opens) : (additivePreimage f a).app (op (f ⁻¹ᵁ U)) = a.app U := by
  let : (Opens.map f.base).IsEquivalence := (opensEquivalence f).isEquivalence_functor
  exact congrArg (fun b : (Opens.map f.base).op ⋙ M.presheaf ⟶
      (Opens.map f.base).op ⋙ N.presheaf => b.app (op U))
    (((Functor.whiskeringLeft _ _ AddCommGrpCat).obj (Opens.map f.base).op).map_preimage (X := M.presheaf) (Y := N.presheaf) a.mapPresheaf)

lemma additivePreimage_smul [IsClosedImmersion f] [IsIso f.base]
    {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N)
    (V : Y.Opens) (r : Γ(Y,V)) (m : Γ(M,V)) :
    (additivePreimage f a).app (op V) (r • m) =
      r • (additivePreimage f a).app (op V) m := by
  obtain ⟨U, rfl⟩ := preimage_surjective f V
  apply N.isSheaf.section_ext
  intro y hy
  obtain ⟨W, hW, hyW, hWU⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := f y) (U := U) hy
  let j : W ⟶ U := homOfLE hWU
  let k : f ⁻¹ᵁ W ⟶ f ⁻¹ᵁ U := (Opens.map f.base).map j
  refine ⟨f ⁻¹ᵁ W, leOfHom k, hyW, ?_⟩
  have hn (z : Γ(M,f ⁻¹ᵁ U)) :
      (additivePreimage f a).app (op (f ⁻¹ᵁ W)) (M.presheaf.map k.op z) =
        N.presheaf.map k.op ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) z) :=
    CategoryTheory.congr_fun ((additivePreimage f a).naturality k.op) z
  have hs : N.presheaf.map k.op (r • (additivePreimage f a).app (op (f ⁻¹ᵁ U)) m) =
      Y.presheaf.map k.op r • N.presheaf.map k.op ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) m) :=
    N.val.map_smul k.op r ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) m)
  change N.presheaf.map k.op ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) (r • m)) =
    N.presheaf.map k.op (r • (additivePreimage f a).app (op (f ⁻¹ᵁ U)) m)
  rw [← hn, hs, ← hn, additivePreimage_app]
  obtain ⟨c, hc⟩ := f.app_surjective W hW (Y.presheaf.map k.op r)
  have hm := M.val.map_smul k.op r m
  change M.presheaf.map k.op (r • m) = Y.presheaf.map k.op r • M.presheaf.map k.op m at hm
  rw [hm, ← hc]
  exact a.app_smul (r := c) (x := M.presheaf.map k.op m)

def modulePreimage [IsClosedImmersion f] [IsIso f.base] {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N) :
    M ⟶ N where
  val.app V := ModuleCat.ofHom (X := M.val.obj V) (Y := N.val.obj V)
    { toAddHom := ((additivePreimage f a).app V).hom.toAddHom
      map_smul' := fun r m => additivePreimage_smul f a V.unop r m }
  val.naturality {V W} j := by
    ext m
    exact CategoryTheory.congr_fun ((additivePreimage f a).naturality j) m

def pushforwardFullyFaithful [IsClosedImmersion f] [IsIso f.base] :
    (Scheme.Modules.pushforward f).FullyFaithful where
  preimage a := modulePreimage f a
  map_preimage a := by
    ext U m
    exact CategoryTheory.congr_fun (additivePreimage_app f a U) m
  preimage_map a := by
    apply Scheme.Modules.hom_ext
    intro V
    obtain ⟨U, rfl⟩ := preimage_surjective f V
    exact additivePreimage_app f ((Scheme.Modules.pushforward f).map a) U

theorem counit_isIso [IsClosedImmersion f] (hf : Function.Surjective f) :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction f).counit := by
  let : IsIso f.base := (TopCat.isIso_iff_isHomeomorph f.base).mpr
    (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨f.isClosedEmbedding.isEmbedding, hf⟩)
  let := (pushforwardFullyFaithful f).full
  let := (pushforwardFullyFaithful f).faithful
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).counit_isIso_of_R_fully_faithful

theorem unit_isIso_of_pushforward [IsClosedImmersion f] (hf : Function.Surjective f)
    {M : X.Modules} {N : Y.Modules}
    (e : M ≅ (Scheme.Modules.pushforward f).obj N) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  let : IsIso (Scheme.Modules.pullbackPushforwardAdjunction f).counit := counit_isIso f hf
  let := (Scheme.Modules.pullbackPushforwardAdjunction f).fullyFaithfulROfIsIsoCounit.full
  let := (Scheme.Modules.pullbackPushforwardAdjunction f).fullyFaithfulROfIsIsoCounit.faithful
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).isIso_unit_app_of_iso e

lemma subscheme_surjective_of_support_top (I : X.IdealSheafData) (hI : I.support = ⊤) :
    Function.Surjective I.subschemeι := by
  rw [← Set.range_eq_univ, I.range_subschemeι, hI]
  rfl

theorem subscheme_counit_isIso (I : X.IdealSheafData) (hI : I.support = ⊤) :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).counit :=
  counit_isIso I.subschemeι (subscheme_surjective_of_support_top I hI)

theorem subscheme_unit_isIso_of_pushforward (I : X.IdealSheafData) (hI : I.support = ⊤)
    {M : X.Modules} {N : I.subscheme.Modules}
    (e : M ≅ (Scheme.Modules.pushforward I.subschemeι).obj N) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app M) :=
  unit_isIso_of_pushforward I.subschemeι (subscheme_surjective_of_support_top I hI) e

end
end PiExponentSeshadri.ClosedPullbackUnit

end OAI

end Source041_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedImmersionModules
section Source041_009


namespace OAI

namespace PiExponentSeshadri.ClosedImmersionModules
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

def additiveFullyFaithful [IsClosedImmersion f] :
    ((Functor.whiskeringLeft _ _ AddCommGrpCat).obj (Opens.map f.base).op).FullyFaithful := by
  let h := f.isClosedEmbedding.isEmbedding.isInducing
  let adj := h.adjunction
  have hc (V : Y.Opens) : IsIso (adj.counit.app V) := by
    have he : adj.counit.app V = eqToHom (h.map_functorObj V) := Subsingleton.elim _ _
    exact he.symm ▸ (eqToIso (h.map_functorObj V)).isIso_hom
  let : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  let := adj.fullyFaithfulROfIsIsoCounit.full
  let := adj.fullyFaithfulROfIsIsoCounit.faithful
  let W := (MorphismProperty.isomorphisms Y.Opens).inverseImage (Opens.map f.base)
  let : (Opens.map f.base).IsLocalization W := adj.isLocalization
  let : (Opens.map f.base).op.IsLocalization W.op :=
    (Functor.IsLocalization.op_iff (Opens.map f.base) W).mpr inferInstance
  exact Localization.fullyFaithfulWhiskeringLeft (Opens.map f.base).op W.op AddCommGrpCat

lemma preimage_surjective [IsClosedImmersion f] :
    Function.Surjective (fun U : X.Opens => f ⁻¹ᵁ U) := by
  intro V
  let h := f.isClosedEmbedding.isEmbedding.isInducing
  exact ⟨h.functorObj V, h.map_functorObj V⟩

def additivePreimage [IsClosedImmersion f] {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N) :
    M.presheaf ⟶ N.presheaf :=
  (additiveFullyFaithful f).preimage a.mapPresheaf

lemma additivePreimage_app [IsClosedImmersion f] {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N)
    (U : X.Opens) : (additivePreimage f a).app (op (f ⁻¹ᵁ U)) = a.app U := by
  exact congrArg (fun b : (Opens.map f.base).op ⋙ M.presheaf ⟶
      (Opens.map f.base).op ⋙ N.presheaf => b.app (op U))
    ((additiveFullyFaithful f).map_preimage (X := M.presheaf) (Y := N.presheaf) a.mapPresheaf)

lemma additivePreimage_smul [IsClosedImmersion f]
    {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N)
    (V : Y.Opens) (r : Γ(Y,V)) (m : Γ(M,V)) :
    (additivePreimage f a).app (op V) (r • m) =
      r • (additivePreimage f a).app (op V) m := by
  obtain ⟨U, rfl⟩ := preimage_surjective f V
  apply N.isSheaf.section_ext
  intro y hy
  obtain ⟨W, hW, hyW, hWU⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := f y) (U := U) hy
  let j : W ⟶ U := homOfLE hWU
  let k : f ⁻¹ᵁ W ⟶ f ⁻¹ᵁ U := (Opens.map f.base).map j
  refine ⟨f ⁻¹ᵁ W, leOfHom k, hyW, ?_⟩
  have hn (z : Γ(M,f ⁻¹ᵁ U)) :
      (additivePreimage f a).app (op (f ⁻¹ᵁ W)) (M.presheaf.map k.op z) =
        N.presheaf.map k.op ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) z) :=
    CategoryTheory.congr_fun ((additivePreimage f a).naturality k.op) z
  have hs : N.presheaf.map k.op (r • (additivePreimage f a).app (op (f ⁻¹ᵁ U)) m) =
      Y.presheaf.map k.op r • N.presheaf.map k.op ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) m) :=
    N.val.map_smul k.op r ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) m)
  change N.presheaf.map k.op ((additivePreimage f a).app (op (f ⁻¹ᵁ U)) (r • m)) =
    N.presheaf.map k.op (r • (additivePreimage f a).app (op (f ⁻¹ᵁ U)) m)
  rw [← hn, hs, ← hn, additivePreimage_app]
  obtain ⟨c, hc⟩ := f.app_surjective W hW (Y.presheaf.map k.op r)
  have hm := M.val.map_smul k.op r m
  change M.presheaf.map k.op (r • m) = Y.presheaf.map k.op r • M.presheaf.map k.op m at hm
  rw [hm, ← hc]
  exact a.app_smul (r := c) (x := M.presheaf.map k.op m)

def modulePreimage [IsClosedImmersion f] {M N : Y.Modules}
    (a : (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward f).obj N) :
    M ⟶ N where
  val.app V := ModuleCat.ofHom (X := M.val.obj V) (Y := N.val.obj V)
    { toAddHom := ((additivePreimage f a).app V).hom.toAddHom
      map_smul' := fun r m => additivePreimage_smul f a V.unop r m }
  val.naturality {V W} j := by
    ext m
    exact CategoryTheory.congr_fun ((additivePreimage f a).naturality j) m

def pushforwardFullyFaithful [IsClosedImmersion f] :
    (Scheme.Modules.pushforward f).FullyFaithful where
  preimage a := modulePreimage f a
  map_preimage a := by
    ext U m
    exact CategoryTheory.congr_fun (additivePreimage_app f a U) m
  preimage_map a := by
    apply Scheme.Modules.hom_ext
    intro V
    obtain ⟨U, rfl⟩ := preimage_surjective f V
    exact additivePreimage_app f ((Scheme.Modules.pushforward f).map a) U

theorem counit_isIso [IsClosedImmersion f]  :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction f).counit := by
  let := (pushforwardFullyFaithful f).full
  let := (pushforwardFullyFaithful f).faithful
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).counit_isIso_of_R_fully_faithful

theorem unit_isIso_of_pushforward [IsClosedImmersion f]
    {M : X.Modules} {N : Y.Modules}
    (e : M ≅ (Scheme.Modules.pushforward f).obj N) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  let : IsIso (Scheme.Modules.pullbackPushforwardAdjunction f).counit := counit_isIso f
  let := (Scheme.Modules.pullbackPushforwardAdjunction f).fullyFaithfulROfIsIsoCounit.full
  let := (Scheme.Modules.pullbackPushforwardAdjunction f).fullyFaithfulROfIsIsoCounit.faithful
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).isIso_unit_app_of_iso e

end
end PiExponentSeshadri.ClosedImmersionModules

end OAI

end Source041_009

-- Source: OAI.NumberTheory.PiExponent.Approximation.OpenPullbackUnit
section Source041_010


end Source041_010

-- Source: OAI.NumberTheory.PiExponent.Approximation.ClosedPullbackUnitRestriction
section Source041_011


namespace OAI

namespace PiExponentSeshadri.ClosedPullbackUnitRestriction
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

lemma restrict_unit_isIso_iff (U : X.Opens) (M : X.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)) ↔
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app
      (M.restrict U.ι)) := by
  let g := (Scheme.Modules.restrictFunctor U.ι).map
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
  let e := OpenBaseChange.iso f U ((Scheme.Modules.pullback f).obj M)
  let k := (Scheme.Modules.pushforward (f ∣_ U)).map
    ((OpenBaseChange.leftSquare f U).hom.app M)
  calc
    IsIso g ↔ IsIso (g ≫ e.hom) := (isIso_comp_right_iff g e.hom).symm
    _ ↔ IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app
        (M.restrict U.ι)) ≫ k) := by rw [OpenBaseChange.unit_compatibility]
    _ ↔ _ := isIso_comp_right_iff _ k

theorem unit_isIso_of_affine (M : X.Modules)
    (h : ∀ U : X.affineOpens,
      IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U.1)).unit.app
        (M.restrict U.1.ι))) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  apply IdealModule.isIso_of_affine_app
  intro U
  have hr := (restrict_unit_isIso_iff f U.1 M).mpr (h U)
  have ht := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hr ⊤
  change IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app
    (U.1.ι ''ᵁ ⊤)) at ht
  have he : U.1.ι ''ᵁ ⊤ = U.1 :=
    (Scheme.Hom.image_top_eq_opensRange U.1.ι).trans (Scheme.Opens.opensRange_ι U.1)
  rw [he] at ht
  exact ht

lemma morphismRestrict_surjective (hf : Function.Surjective f) (U : X.Opens) :
    Function.Surjective (f ∣_ U) := by
  intro x
  obtain ⟨y, hy⟩ := hf x.1
  refine ⟨⟨y, ?_⟩, ?_⟩
  · change f y ∈ U
    simpa -congrConsts only [hy] using x.2
  · apply Subtype.ext
    exact (morphismRestrict_base_coe f U _).trans hy

theorem unit_isIso_of_affine_pushforward [IsClosedImmersion f]
    (hf : Function.Surjective f) (M : X.Modules)
    (h : ∀ U : X.affineOpens, ∃ N : (f ⁻¹ᵁ U.1).toScheme.Modules,
      Nonempty (M.restrict U.1.ι ≅ (Scheme.Modules.pushforward (f ∣_ U.1)).obj N)) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  apply unit_isIso_of_affine f M
  intro U
  obtain ⟨N, ⟨e⟩⟩ := h U
  exact ClosedPullbackUnit.unit_isIso_of_pushforward (f ∣_ U.1)
    (morphismRestrict_surjective f hf U.1) e

end
end PiExponentSeshadri.ClosedPullbackUnitRestriction

end OAI

end Source041_011

-- Source: OAI.NumberTheory.PiExponent.Approximation.ModulePullbackCoherent
section Source041_012


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponent.FiniteGlobalPresentation

private def opPacked_Source041_012_opPrivate041_012_presentationOfIso (X : Scheme.{0})
    {M N : SheafOfModules X.ringCatSheaf} (e : M ≅ N)
    (P : M.Presentation) : N.Presentation := by
  let : IsIso e.hom := e.isIso_hom
  exact P.ofIsIso e.hom

theorem pullback_isFinitePresentation {X Y : Scheme.{0}} (f : Y ⟶ X)
    (M : X.Modules) [M.IsFinitePresentation] :
    ((Scheme.Modules.pullback f).obj M).IsFinitePresentation := by
  apply isFinitePresentation_of_localPresentations
  intro y
  obtain ⟨U, hy, P, hP⟩ := exists_local_finitePresentation M (f y)
  let F : SheafOfModules U.toScheme.ringCatSheaf ⥤
      SheafOfModules (f ⁻¹ᵁ U).toScheme.ringCatSheaf :=
    Scheme.Modules.pullback (f ∣_ U)
  let : PreservesColimitsOfSize.{0,0} F :=
    (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).leftAdjoint_preservesColimits
  let Q := P.map F (pullbackUnitIso (f ∣_ U)).symm
  let e := (pullbackRestrictNatIso f U).app M
  exact ⟨f ⁻¹ᵁ U, hy, opPacked_Source041_012_opPrivate041_012_presentationOfIso (f ⁻¹ᵁ U).toScheme e.symm Q,
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

end
end PiExponentSeshadri.Geometry

end OAI

end Source041_012

-- Source: OAI.NumberTheory.PiExponent.Approximation.GlobalClosedAnnihilatedDescent
section Source041_013


namespace OAI

namespace PiExponentSeshadri.ClosedAnnihilatedDescent
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

def LocallyAnnihilated (M : X.Modules) : Prop :=
  ∀ U : X.affineOpens,
    RingHom.ker (f ∣_ U.1).appTop.hom ≤
      Module.annihilator Γ(U.1.toScheme,⊤) Γ(M.restrict U.1.ι,⊤)

theorem unit_isIso_of_locallyAnnihilated [IsClosedImmersion f]
    (M : X.Modules) [M.IsQuasicoherent] (h : LocallyAnnihilated f M) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  apply ClosedPullbackUnitRestriction.unit_isIso_of_affine f M
  intro U
  let : IsAffine U.1.toScheme := U.2
  obtain ⟨N, ⟨e⟩⟩ := exists_affine_closed_descent (f ∣_ U.1) (M.restrict U.1.ι) (h U)
  exact ClosedImmersionModules.unit_isIso_of_pushforward (f ∣_ U.1) e.symm

def closedDescentPushforwardIso [IsClosedImmersion f]
    (M : X.Modules) [M.IsQuasicoherent] (h : LocallyAnnihilated f M) :
    (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M) ≅ M := by
  let := unit_isIso_of_locallyAnnihilated f M h
  exact (asIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)).symm

theorem exists_closed_descent [IsClosedImmersion f]
    (M : X.Modules) [M.IsQuasicoherent] (h : LocallyAnnihilated f M) :
    ∃ N : Y.Modules, Nonempty ((Scheme.Modules.pushforward f).obj N ≅ M) :=
  ⟨(Scheme.Modules.pullback f).obj M, ⟨closedDescentPushforwardIso f M h⟩⟩

theorem exists_closed_coherent_descent [IsClosedImmersion f]
    (M : X.Modules) [M.IsFinitePresentation] (h : LocallyAnnihilated f M) :
    ∃ N : Y.Modules, N.IsFinitePresentation ∧
      Nonempty ((Scheme.Modules.pushforward f).obj N ≅ M) := by
  let : M.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose.isQuasicoherent
  exact ⟨(Scheme.Modules.pullback f).obj M, Geometry.pullback_isFinitePresentation f M,
    ⟨closedDescentPushforwardIso f M h⟩⟩

end
end PiExponentSeshadri.ClosedAnnihilatedDescent

end OAI

end Source041_013

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.IdealPowerAnnihilator
section Source041_014


namespace OAI

namespace PiExponentSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

theorem hom_ext_affine {M N : X.Modules} {f g : M ⟶ N}
    (h : ∀ U : X.affineOpens, f.app U.1 = g.app U.1) : f = g := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  apply F.map_injective
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (show Opens.IsBasis
    (Set.range (fun U : X.affineOpens => U.1)) by simpa -congrConsts using X.isBasis_affineOpens)
  intro U
  ext x
  exact ConcreteCategory.congr_hom (h U) x

lemma restriction_mem_ideal (I : X.IdealSheafData) (r : Γ(X,⊤))
    (hr : I.subschemeι.appTop r = 0) (U : X.affineOpens) :
    restrictScalar X U.1 r ∈ I.ideal U := by
  rw [← I.ker_subschemeι_app U, RingHom.mem_ker]
  unfold restrictScalar
  have h := congrArg (fun f => f r) (I.subschemeι.naturality
    (homOfLE (show U.1 ≤ ⊤ from le_top)).op)
  change I.subschemeι.app U.1 (X.presheaf.map (homOfLE le_top).op r) = _ at h
  rw [CommRingCat.comp_apply] at h
  exact h.trans ((congrArg _ hr).trans (map_zero _))

lemma smul_closedInclusion_structureMap_eq_zero (I : X.IdealSheafData) (n : ℕ)
    (r : Γ(X,⊤)) (hr : I.subschemeι.appTop r = 0) :
    (r • closedInclusion (I^n)) ≫ structureMap (I^(n+1)).subschemeι = 0 := by
  apply hom_ext_affine
  intro U
  ext x
  change (I^(n+1)).subschemeι.app U.1
    (restrictScalar X U.1 r * (show Γ(X,U.1) from (closedInclusion (I^n)).app U.1 x)) = 0
  apply RingHom.mem_ker.mp
  rw [(I^(n+1)).ker_subschemeι_app U]
  change restrictScalar X U.1 r * (show Γ(X,U.1) from (closedInclusion (I^n)).app U.1 x) ∈
    I.ideal U ^ (n+1)
  rw [pow_succ']
  apply Ideal.mul_mem_mul (restriction_mem_ideal I r hr U)
  change (closedInclusion (I^n)).app U.1 x ∈ (I^n).ideal U
  rw [← closed_image (I^n) U]
  exact ⟨x,rfl⟩

def multiplyToNextPower (I : X.IdealSheafData) (n : ℕ)
    (r : Γ(X,⊤)) (hr : I.subschemeι.appTop r = 0) :
    closedModule (I^n) ⟶ closedModule (I^(n+1)) :=
  kernel.lift (structureMap (I^(n+1)).subschemeι) (r • closedInclusion (I^n))
    (smul_closedInclusion_structureMap_eq_zero I n r hr)

@[reassoc (attr := simp)] lemma multiplyToNextPower_inclusion (I : X.IdealSheafData) (n : ℕ)
    (r : Γ(X,⊤)) (hr : I.subschemeι.appTop r = 0) :
    multiplyToNextPower I n r hr ≫ closedInclusion (I^(n+1)) = r • closedInclusion (I^n) :=
  kernel.lift_ι _ _ _

lemma multiplyToNextPower_powerMap (I : X.IdealSheafData) (n : ℕ)
    (r : Γ(X,⊤)) (hr : I.subschemeι.appTop r = 0) :
    multiplyToNextPower I n r hr ≫ powerMap I n = r • 𝟙 (closedModule (I^n)) := by
  apply (cancel_mono (closedInclusion (I^n))).mp
  rw [Category.assoc, show powerMap I n ≫ closedInclusion (I^n) =
    closedInclusion (I^(n+1)) from closedMap_inclusion _]
  rw [multiplyToNextPower_inclusion]
  ext U x
  change restrictScalar X U r * (show Γ(X,U) from (closedInclusion (I^n)).app U x) =
    (closedInclusion (I^n)).app U (restrictScalar X U r • x)
  exact ((closedInclusion (I^n)).app_smul _ x).symm

theorem powerLayer_smul_id_eq_zero (I : X.IdealSheafData) (n : ℕ)
    (r : Γ(X,⊤)) (hr : I.subschemeι.appTop r = 0) :
    r • 𝟙 (powerLayer I n) = 0 := by
  apply (cancel_epi (cokernel.π (powerMap I n))).mp
  have h : (r • 𝟙 (closedModule (I^n))) ≫ cokernel.π (powerMap I n) = 0 := by
    rw [← multiplyToNextPower_powerMap I n r hr, Category.assoc, cokernel.condition,
      Limits.comp_zero]
  calc
    _ = (r • 𝟙 (closedModule (I^n))) ≫ cokernel.π (powerMap I n) := by
      ext U x
      exact ((cokernel.π (powerMap I n)).app_smul _ x).symm
    _ = 0 := h
    _ = _ := Limits.comp_zero.symm
end
end PiExponentSeshadri.IdealModule

end OAI

end Source041_014

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.IdealModuleRestriction
section Source041_015


namespace OAI

namespace PiExponentSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {X Y : Scheme.{0}}

lemma restrictedInclusion_structureMap_eq_zero (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    restrictedInclusion I f ≫ structureMap (I.comap f).subschemeι = 0 := by
  apply hom_ext_affine
  intro U
  ext x
  change (I.comap f).subschemeι.app U.1 ((restrictedInclusion I f).app U.1 x) = 0
  apply RingHom.mem_ker.mp
  rw [(I.comap f).ker_subschemeι_app U, ← restricted_image I f U]
  exact ⟨x,rfl⟩

def restrictedToClosed (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f] :
    (closedModule I).restrict f ⟶ closedModule (I.comap f) :=
  kernel.lift (structureMap (I.comap f).subschemeι) (restrictedInclusion I f)
    (restrictedInclusion_structureMap_eq_zero I f)

@[reassoc (attr := simp)] lemma restrictedToClosed_inclusion (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    restrictedToClosed I f ≫ closedInclusion (I.comap f) = restrictedInclusion I f :=
  kernel.lift_ι _ _ _

instance restrictedToClosed_isIso (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f] :
    IsIso (restrictedToClosed I f) := by
  apply isIso_of_affine_app
  intro U
  let : Mono (closedInclusion (I.comap f)).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules X).map (closedInclusion (I.comap f))))
  let : Mono (restrictedInclusion I f).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules X).map (restrictedInclusion I f)))
  have ht : Function.Injective ((closedInclusion (I.comap f)).app U.1) := by
    exact PresheafOfModules.injective_of_mono (closedInclusion (I.comap f)).val (op U.1)
  have hs : Function.Injective ((restrictedInclusion I f).app U.1) := by
    exact PresheafOfModules.injective_of_mono (restrictedInclusion I f).val (op U.1)
  have he (x : Γ((closedModule I).restrict f,U.1)) :
      (closedInclusion (I.comap f)).app U.1 ((restrictedToClosed I f).app U.1 x) =
        (restrictedInclusion I f).app U.1 x :=
    congrArg (fun g => g.app U.1 x) (restrictedToClosed_inclusion I f)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    apply hs
    rw [← he x, ← he y, h]
  · intro x
    have hx : (closedInclusion (I.comap f)).app U.1 x ∈ (I.comap f).ideal U := by
      rw [← closed_image (I.comap f) U]
      exact ⟨x,rfl⟩
    rw [← restricted_image I f U] at hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y, ht ((he y).trans hy)⟩

def closedModuleRestrictIso (I : Y.IdealSheafData) (f : X ⟶ Y) [IsOpenImmersion f] :
    (closedModule I).restrict f ≅ closedModule (I.comap f) := asIso (restrictedToClosed I f)

lemma closedModuleRestrictIso_naturality {I J : Y.IdealSheafData} (h : I ≤ J)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctor f).map (closedMap h) ≫ (closedModuleRestrictIso J f).hom =
      (closedModuleRestrictIso I f).hom ≫ closedMap (Scheme.IdealSheafData.comap_mono f h) := by
  apply (cancel_mono (closedInclusion (J.comap f))).mp
  simp -congrConsts only [Category.assoc, closedMap_inclusion]
  change (Scheme.Modules.restrictFunctor f).map (closedMap h) ≫
    restrictedToClosed J f ≫ closedInclusion (J.comap f) =
    restrictedToClosed I f ≫ closedInclusion (I.comap f)
  rw [restrictedToClosed_inclusion, restrictedToClosed_inclusion]
  unfold restrictedInclusion
  let F : Y.Modules ⥤ X.Modules := Scheme.Modules.restrictFunctor f
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g : F.obj (closedModule I) ⟶ F.obj (unit Y) =>
      g ≫ (Scheme.Modules.restrictUnitIso f).hom)
      (F.map_comp (closedMap h) (closedInclusion J)).symm).trans
      (congrArg (fun g : closedModule I ⟶ unit Y =>
        F.map g ≫ (Scheme.Modules.restrictUnitIso f).hom) (closedMap_inclusion h)))

end
end PiExponentSeshadri.IdealModule

end OAI

end Source041_015

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.IdealPowerRestriction
section Source041_016


namespace OAI

namespace PiExponentSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}

def closedQuotientRestrictIso {I J : Y.IdealSheafData} (h : I ≤ J)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    (cokernel (closedMap h)).restrict f ≅
      cokernel (closedMap (Scheme.IdealSheafData.comap_mono f h)) :=
  PreservesCokernel.iso (Scheme.Modules.restrictFunctor f) (closedMap h) ≪≫
    cokernel.mapIso _ _ (closedModuleRestrictIso I f) (closedModuleRestrictIso J f)
      (closedModuleRestrictIso_naturality h f)

def closedQuotientCongr {I J I' J' : X.IdealSheafData} (h : I ≤ J) (h' : I' ≤ J')
    (hI : I = I') (hJ : J = J') : cokernel (closedMap h) ≅ cokernel (closedMap h') := by
  subst I'
  subst J'
  exact Iso.refl _

def powerLayerRestrictIso (I : Y.IdealSheafData) (n : ℕ)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    (powerLayer I n).restrict f ≅ powerLayer (I.comap f) n :=
  closedQuotientRestrictIso (fun _U => Ideal.pow_le_pow_right (Nat.le_succ n)) f ≪≫
    closedQuotientCongr _ _ (IdealPullback.comap_pow I f (n+1)) (IdealPullback.comap_pow I f n)

theorem powerLayer_restrict_smul_eq_zero (I : Y.IdealSheafData) (n : ℕ)
    (f : X ⟶ Y) [IsOpenImmersion f] (r : Γ(X,⊤))
    (hr : (I.comap f).subschemeι.appTop r = 0)
    (x : Γ((powerLayer I n).restrict f,⊤)) : r • x = 0 := by
  let e := powerLayerRestrictIso I n f
  have hz : r • e.hom.app ⊤ x = 0 := by
    have h := congrArg (fun a : powerLayer (I.comap f) n ⟶ powerLayer (I.comap f) n =>
      a.app ⊤ (e.hom.app ⊤ x)) (powerLayer_smul_id_eq_zero (I.comap f) n r hr)
    change (X.presheaf.map (𝟙 (op ⊤)) r) • e.hom.app ⊤ x = 0 at h
    have hid : X.presheaf.map (𝟙 (op ⊤)) r = r :=
      congrArg (fun g : Γ(X,⊤) ⟶ Γ(X,⊤) => g r) (X.presheaf.map_id (op ⊤))
    exact (congrArg (fun a : Γ(X,⊤) => a • e.hom.app ⊤ x) hid).symm.trans h
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
  exact (e.hom.app_smul r x).trans (hz.trans (map_zero _).symm)

theorem ker_subscheme_morphismRestrict (I : Y.IdealSheafData) (U : Y.Opens) :
    (I.subschemeι ∣_ U).ker = I.comap U.ι := by
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion I.subschemeι
    (I.subschemeι ∣_ U) (I.subschemeι ⁻¹ᵁ U).ι U.ι
    (isPullback_morphismRestrict I.subschemeι U), I.ker_subschemeι,
    I.ideal_comap_of_isOpenImmersion]

theorem ker_appTop_subscheme_morphismRestrict (I : Y.IdealSheafData) (U : Y.affineOpens) :
    RingHom.ker (I.subschemeι ∣_ U.1).appTop.hom =
      RingHom.ker (I.comap U.1.ι).subschemeι.appTop.hom := by
  let : IsAffine U.1.toScheme := U.2
  exact (Scheme.Hom.ker_apply (I.subschemeι ∣_ U.1) ⟨⊤,isAffineOpen_top _⟩).symm.trans
    ((congrArg (fun J : U.1.toScheme.IdealSheafData => J.ideal ⟨⊤,isAffineOpen_top _⟩)
      (ker_subscheme_morphismRestrict I U.1)).trans
      ((I.comap U.1.ι).ker_subschemeι_app ⟨⊤,isAffineOpen_top _⟩).symm)

theorem powerLayer_restrict_kernel_smul_eq_zero (I : Y.IdealSheafData) (n : ℕ)
    (U : Y.affineOpens) (r : Γ(U.1.toScheme,⊤))
    (hr : (I.subschemeι ∣_ U.1).appTop r = 0)
    (x : Γ((powerLayer I n).restrict U.1.ι,⊤)) : r • x = 0 := by
  apply powerLayer_restrict_smul_eq_zero I n U.1.ι r _ x
  apply RingHom.mem_ker.mp
  rw [← ker_appTop_subscheme_morphismRestrict I U]
  exact hr

end
end PiExponentSeshadri.IdealModule

end OAI

end Source041_016

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.IdealPowerDescent
section Source041_017


namespace OAI

namespace PiExponentSeshadri.IdealModule
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.ClosedAnnihilatedDescent
variable {X : Scheme.{0}}

theorem powerLayer_locallyAnnihilated (I : X.IdealSheafData) (n : ℕ) :
    LocallyAnnihilated I.subschemeι (powerLayer I n) := by
  intro U r hr
  apply Module.mem_annihilator.mpr
  intro x
  exact powerLayer_restrict_kernel_smul_eq_zero I n U r hr x

def descendedPowerLayer (I : X.IdealSheafData) (n : ℕ) : I.subscheme.Modules :=
  (Scheme.Modules.pullback I.subschemeι).obj (powerLayer I n)

instance descendedPowerLayer_isFinitePresentation [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (n : ℕ) : (descendedPowerLayer I n).IsFinitePresentation := by
  have := powerLayer_isFinitePresentation I n
  exact pullback_isFinitePresentation I.subschemeι (powerLayer I n)

def powerLayerPushforwardIso [IsLocallyNoetherian X] (I : X.IdealSheafData) (n : ℕ) :
    (Scheme.Modules.pushforward I.subschemeι).obj (descendedPowerLayer I n) ≅ powerLayer I n := by
  have := powerLayer_isFinitePresentation I n
  let : (powerLayer I n).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (powerLayer I n)).choose.isQuasicoherent
  exact closedDescentPushforwardIso I.subschemeι (powerLayer I n)
    (powerLayer_locallyAnnihilated I n)

end
end PiExponentSeshadri.IdealModule

end OAI

end Source041_017

-- Source: OAI.NumberTheory.PiExponent.Cohomology.NilpotentIdealVanishing
section Source042_000


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.IdealModule
variable {X : Scheme.{0}}
local instance : HasExt.{1} X.Modules := HasExt.standard _
attribute [local irreducible] closedModule powerLayer moduleTwistFunctor

theorem fullSupport_ideal_ext_zero_of_isAffine [IsNoetherian X]
    (I : X.IdealSheafData) (hI : I.support = ⊤) [IsAffine I.subscheme]
    (q : ℕ) (hq : 0 < q) (x : Abelian.Ext.{1} (structureSheaf X) (closedModule I) q) : x = 0 := by
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  let : IsNoetherian I.subscheme := {}
  obtain ⟨N,hNpos,hN⟩ := powerModule_eventually_isZero I hI
  have hLayer (k : ℕ) (_hk : k < N)
      (z : Abelian.Ext.{1} (structureSheaf X) (powerLayer I k) q) : z = 0 := by
    let : (descendedPowerLayer I k).IsQuasicoherent :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
        (descendedPowerLayer I k)).choose.isQuasicoherent
    exact affine_closed_pushforward_ext_zero I.subschemeι (powerLayer I k)
      (descendedPowerLayer I k) (powerLayerPushforwardIso I k).symm q hq z
  have h := powerModule_ext_zero_of_layers I N q hN hLayer 1 hNpos
  have h' : ∀ z : Abelian.Ext.{1} (structureSheaf X) (closedModule I) q, z = 0 :=
    (congrArg (fun J : X.IdealSheafData =>
      ∀ z : Abelian.Ext.{1} (structureSheaf X) (closedModule J) q, z = 0) (pow_one I)).mp h
  exact h' x

theorem isAffine_of_fullSupport [IsNoetherian X] (I : X.IdealSheafData)
    (hI : I.support = ⊤) [IsAffine I.subscheme] : IsAffine X :=
  isAffine_of_fullSupport_of_ideal_ext_one_zero I hI
    (fullSupport_ideal_ext_zero_of_isAffine I hI 1 (by decide))

theorem fullSupport_eventual_ideal_twist_ext_zero [IsNoetherian X]
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (hI : I.support = ⊤)
    (L : LineBundle X) (hL : (L.pullback I.subschemeι).IsAmple) :
    ∃ B, ∀ n, B ≤ n → ∀ q, 0 < q →
      ∀ x : Abelian.Ext.{1} (structureSheaf X)
        ((moduleTwistFunctor L n).obj (closedModule I)) q, x = 0 := by
  apply eventual_ideal_twist_vanishing_of_layers I hI L
  intro k
  exact eventual_twist_ext_zero_of_closed_pushforward p I.subschemeι L hL
    (powerLayer I k) (descendedPowerLayer I k) (powerLayerPushforwardIso I k).symm

end
end PiExponentSeshadri.Geometry

end OAI

end Source042_000

-- Source: OAI.NumberTheory.PiExponent.Ampleness.NilpotentAmpleDescent
section Source042_001


namespace OAI

namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

theorem isAffineOpen_of_fullSupport_preimage [IsNoetherian X]
    (I : X.IdealSheafData) (hI : I.support = ⊤) (U : X.Opens)
    (hU : IsAffineOpen (I.subschemeι ⁻¹ᵁ U)) : IsAffineOpen U := by
  let : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  let : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  let : CompactSpace U.toScheme := NoetherianSpace.compactSpace U.toScheme
  let : IsNoetherian U.toScheme := {}
  let J := I.comap U.ι
  have hJ : J.support = ⊤ := by
    dsimp only [J]
    rw [Scheme.IdealSheafData.support_comap, hI]
    rfl
  let e : J.subscheme ≅ (I.subschemeι ⁻¹ᵁ U).toScheme :=
    I.comapIso U.ι ≪≫ pullbackSymmetry _ _ ≪≫ pullbackRestrictIsoRestrict I.subschemeι U
  let : IsAffine (I.subschemeι ⁻¹ᵁ U).toScheme := hU
  let : IsAffine J.subscheme := IsAffine.of_isIso e.hom
  exact isAffine_of_fullSupport J hJ

theorem fullSupport_eventual_powerSection_surjective [IsNoetherian X]
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (hI : I.support = ⊤)
    (L : LineBundle X) (hL : (L.pullback I.subschemeι).IsAmple) :
    ∃ B, ∀ n, B ≤ n → Function.Surjective (pullbackPowerSection L I.subschemeι n) := by
  obtain ⟨B,hB⟩ := fullSupport_eventual_ideal_twist_ext_zero p I hI L hL
  exact ⟨B, fun n hn => pullbackPowerSection_surjective_of_ideal_ext_zero I.subschemeι L n
    (hB n hn 1 (by decide))⟩

theorem LineBundle.isAmple_of_fullSupport [IsNoetherian X]
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (hI : I.support = ⊤)
    (L : LineBundle X) (hL : (L.pullback I.subschemeι).IsAmple) : L.IsAmple := by
  obtain ⟨B,hB⟩ := fullSupport_eventual_powerSection_surjective p I hI L hL
  intro x V hx
  obtain ⟨y,hy⟩ := subscheme_surjective_of_fullSupport I hI x
  have hyV : y ∈ I.subschemeι ⁻¹ᵁ V := by change I.subschemeι y ∈ V; rwa [hy]
  obtain ⟨d,hd,s,hys,hsV,hsa⟩ := hL y (I.subschemeι ⁻¹ᵁ V) hyV
  let m := B+1
  have hm : 0 < m := Nat.succ_pos B
  let σ : GlobalSections I.subscheme ((L.pullback I.subschemeι).pow (d*m)).sheaf :=
    powerSection s m ≫ (linePowerMul (L.pullback I.subschemeι) d m).hom
  have hσ : sectionOpen I.subscheme σ = sectionOpen I.subscheme s := by
    exact (PiExponent.AmpleIso.sectionOpen_postcomp_iso
      (powerSection s m) (linePowerMul (L.pullback I.subschemeι) d m)).trans
      (((L.pullback I.subschemeι).pow d).sectionOpen_power s hm)
  have hBd : B ≤ d*m := (Nat.le_succ B).trans (Nat.le_mul_of_pos_left m hd)
  obtain ⟨t,ht⟩ := hB (d*m) hBd σ
  have hpre : I.subschemeι ⁻¹ᵁ sectionOpen X t = sectionOpen I.subscheme s := by
    exact (sectionOpen_pullbackPowerSection L I.subschemeι (d*m) t).symm.trans
      ((congrArg (fun u : GlobalSections I.subscheme
        ((L.pullback I.subschemeι).pow (d*m)).sheaf => sectionOpen I.subscheme u) ht).trans hσ)
  refine ⟨d*m, Nat.mul_pos hd hm, t, ?_, ?_, ?_⟩
  · have hyT : y ∈ I.subschemeι ⁻¹ᵁ sectionOpen X t := by rw [hpre]; exact hys
    change I.subschemeι y ∈ sectionOpen X t at hyT
    rwa [hy] at hyT
  · intro z hz
    obtain ⟨w,hw⟩ := subscheme_surjective_of_fullSupport I hI z
    have hwT : w ∈ I.subschemeι ⁻¹ᵁ sectionOpen X t := by change I.subschemeι w ∈ sectionOpen X t; rwa [hw]
    rw [hpre] at hwT
    have hwV := hsV hwT
    change I.subschemeι w ∈ V at hwV
    rwa [hw] at hwV
  · apply isAffineOpen_of_fullSupport_preimage I hI
    rw [hpre]
    exact hsa

end
end PiExponentSeshadri.Geometry

end OAI

end Source042_001

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ClosedAmpleBaseChange
section Source042_002


namespace OAI

noncomputable section
namespace PiExponent.ReducedComponentAmple
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PiExponentSeshadri.Geometry

variable {X Y : Scheme.{0}}

def closedBaseChange (I : X.IdealSheafData) (f : Y ⟶ X) :
    (I.comap f).subscheme ⟶ I.subscheme :=
  (I.comapIso f).hom ≫ pullback.snd f I.subschemeι

instance closedBaseChange_isClosedImmersion (I : X.IdealSheafData)
    (f : Y ⟶ X) [IsClosedImmersion f] : IsClosedImmersion (closedBaseChange I f) := by
  unfold closedBaseChange
  infer_instance

@[reassoc]
theorem closedBaseChange_condition (I : X.IdealSheafData) (f : Y ⟶ X) :
    closedBaseChange I f ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  simp -congrConsts only [closedBaseChange, Category.assoc, ← pullback.condition,
    Scheme.IdealSheafData.comapIso_hom_fst_assoc]

def closedBaseChangeLineIso (I : X.IdealSheafData) (f : Y ⟶ X) (L : LineBundle X) :
    ((L.pullback I.subschemeι).pullback (closedBaseChange I f)).sheaf ≅
      ((L.pullback f).pullback (I.comap f).subschemeι).sheaf :=
  (Scheme.Modules.pullbackComp (closedBaseChange I f) I.subschemeι).app L.sheaf ≪≫
    (Scheme.Modules.pullbackCongr (closedBaseChange_condition I f)).app L.sheaf ≪≫
    ((Scheme.Modules.pullbackComp (I.comap f).subschemeι f).app L.sheaf).symm

theorem isAmple_comap_restriction (I : X.IdealSheafData) (f : Y ⟶ X)
    [IsClosedImmersion f] (L : LineBundle X) (hL : (L.pullback I.subschemeι).IsAmple) :
    ((L.pullback f).pullback (I.comap f).subschemeι).IsAmple :=
  PiExponent.AmpleIso.isAmple_of_sheaf_iso _ _ (closedBaseChangeLineIso I f L)
    (LineBundle.IsAmple.pullback_closedImmersion _ hL (closedBaseChange I f))

end PiExponent.ReducedComponentAmple

end

end OAI

end Source042_002

-- Source: OAI.NumberTheory.PiExponent.Ampleness.FinitePullbackAmple
section Source042_003


namespace OAI

noncomputable section
namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X Y : Scheme.{0}}

theorem LineBundle.IsAmple.of_pow (L : LineBundle X) {d : ℕ} (hd : 0 < d)
    (hL : (L.pow d).IsAmple) : L.IsAmple := by
  intro x V hx
  obtain ⟨n, hn, s, hxs, hsV, hsa⟩ := hL x V hx
  have he := PiExponent.AmpleIso.sectionOpen_postcomp_iso s (linePowerMul L d n)
  exact ⟨d*n, Nat.mul_pos hd hn, s ≫ (linePowerMul L d n).hom,
    he.symm ▸ hxs, he.le.trans hsV, he.symm ▸ hsa⟩

theorem LineBundle.IsAmple.pullback_finite [CompactSpace X] [IsIntegral Y] [CompactSpace Y]
    (L : LineBundle X) (hL : L.IsAmple) (f : Y ⟶ X) [IsFinite f] :
    (L.pullback f).IsAmple := by
  obtain ⟨d, hd, l, s, hc, ha, _⟩ := L.ample_common_degree_cover hL
  let t (i : Fin l) := pullbackPowerSection L f d (s i)
  have ht (i : Fin l) : sectionOpen Y (t i) = f ⁻¹ᵁ sectionOpen X (s i) :=
    sectionOpen_pullbackPowerSection L f d (s i)
  have htc : (⨆ i, sectionOpen Y (t i)) = ⊤ := by
    apply top_le_iff.mp
    intro y _
    have hy : f y ∈ ⨆ i, sectionOpen X (s i) := by rw [hc]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨i, by rw [ht]; exact hi⟩
  have hta (i : Fin l) : IsAffineOpen (sectionOpen Y (t i)) := by
    rw [ht]
    exact (ha i).preimage f
  exact LineBundle.IsAmple.of_pow (L.pullback f) hd
    (((L.pullback f).pow d).ample_of_affine_section_cover t htc hta)

end PiExponentSeshadri.Geometry

end

end OAI

end Source042_003

-- Source: OAI.NumberTheory.PiExponent.Ampleness.LineAmpleOperations
section Source042_004


namespace OAI

noncomputable section
namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure
variable {X : Scheme.{0}}

-- Explicit recursor for the local declaration rules.
noncomputable def lineTensorPow (L M : LineBundle X) : ∀ n : ℕ,
    ((L.tensor M).pow n).sheaf ≅ ((L.pow n).tensor (M.pow n)).sheaf :=
  Nat.rec (moduleTensorUnit (structureSheaf X)).symm (fun n ih =>
    moduleTensorIso (Iso.refl _) ih ≪≫
    lineTensorAssoc L M ((L.pow n).tensor (M.pow n)) ≪≫
    moduleTensorIso (Iso.refl L.sheaf)
      ((lineTensorAssoc M (L.pow n) (M.pow n)).symm ≪≫
        moduleTensorIso (moduleTensorComm M.sheaf (L.pow n).sheaf) (Iso.refl _) ≪≫
        lineTensorAssoc (L.pow n) M (M.pow n)) ≪≫
    (lineTensorAssoc L (L.pow n) (M.pow (n+1))).symm)

theorem LineBundle.IsAmple.pow {L : LineBundle X} (hL : L.IsAmple) (d : ℕ) (hd : 0 < d) :
    (L.pow d).IsAmple := by
  intro x V hx
  obtain ⟨n,hn,s,hs,hsub,ha⟩ := hL x V hx
  let e : ((L.pow n).pow d).sheaf ≅ ((L.pow d).pow n).sheaf :=
    linePowerMul L n d ≪≫ eqToIso (congrArg (fun j => (L.pow j).sheaf) (Nat.mul_comm n d)) ≪≫
      (linePowerMul L d n).symm
  let t := powerSection s d ≫ e.hom
  have ht : sectionOpen X t = sectionOpen X s := by
    exact (PiExponent.AmpleIso.sectionOpen_postcomp_iso (powerSection s d) e).trans
      ((L.pow n).sectionOpen_power s hd)
  exact ⟨n, hn, t, ht.symm ▸ hs, ht.le.trans hsub, ht.symm ▸ ha⟩

theorem LineBundle.IsAmple.tensor {L M : LineBundle X}
    (hL : L.IsAmple) (hM : M.IsAmple) : (L.tensor M).IsAmple := by
  intro x V hx
  obtain ⟨n, hn, s, hxs, hsV, _⟩ := hL x V hx
  obtain ⟨m, hm, t, hxt, hts, hta⟩ := hM x (sectionOpen X s) hxs
  let e : ((M.pow m).pow n).sheaf ≅ (M.pow (n*m)).sheaf :=
    linePowerMul M m n ≪≫ eqToIso (congrArg (fun j => (M.pow j).sheaf) (Nat.mul_comm m n))
  let a : structureSheaf X ⟶ (L.pow (n*m)).sheaf :=
    powerSection s m ≫ (linePowerMul L n m).hom
  let b : structureSheaf X ⟶ (M.pow (n*m)).sheaf := powerSection t n ≫ e.hom
  have ha : sectionOpen X a = sectionOpen X s := by
    exact (PiExponent.AmpleIso.sectionOpen_postcomp_iso
      (powerSection s m) (linePowerMul L n m)).trans ((L.pow n).sectionOpen_power s hm)
  have hb : sectionOpen X b = sectionOpen X t := by
    exact (PiExponent.AmpleIso.sectionOpen_postcomp_iso (powerSection t n) e).trans
      ((M.pow m).sectionOpen_power t hn)
  let q := tensorSection a b ≫ (lineTensorPow L M (n*m)).inv
  have hq : sectionOpen X q = sectionOpen X t := by
    exact (PiExponent.AmpleIso.sectionOpen_postcomp_iso
      (tensorSection a b) (lineTensorPow L M (n*m)).symm).trans
        ((section_open (L.pow (n*m)) (M.pow (n*m)) a b).trans
          ((congrArg₂ (fun U V : X.Opens => U ⊓ V) ha hb).trans (inf_eq_right.mpr hts)))
  exact ⟨n*m, Nat.mul_pos hn hm, q, hq.symm ▸ hxt,
    hq.le.trans (hts.trans hsV), hq.symm ▸ hta⟩

end PiExponentSeshadri.Geometry

end

end OAI

end Source042_004

-- Source: OAI.NumberTheory.PiExponent.Ampleness.AmpleAllPowersGeneration
section Source042_005


namespace OAI

namespace PiExponent.AmpleGlobalGeneration
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}

theorem ample_eventual_global_generators [NoetherianSpace X]
    (L : LineBundle X) (hL : L.IsAmple) (M : X.Modules) [M.IsFinitePresentation] :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : ((moduleTwistFunctor L n).obj M).GeneratingSections, G.IsFiniteType := by
  classical
  obtain ⟨d, hd, l, s, hcover, haffine, _⟩ := L.ample_common_degree_cover hL
  have hresidue (r : Fin d) : ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : ((moduleTwistFunctor (L.pow d) n).obj
        ((moduleTwistFunctor L r.val).obj M)).GeneratingSections, G.IsFiniteType := by
    let := PiExponent.FiniteGlobalPresentation.moduleTwist_isFinitePresentation L r.val M
    exact eventual_global_generators_of_section_cover (L.pow d)
      ((moduleTwistFunctor L r.val).obj M) s hcover haffine
  choose N hN using hresidue
  let B := Finset.univ.sup N
  refine ⟨d * B, fun n hn => ?_⟩
  let r : Fin d := ⟨n % d, Nat.mod_lt n hd⟩
  have hB : B ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by
    simpa -congrConsts only [Nat.mul_comm] using hn)
  have hr : N r ≤ n / d := (Finset.le_sup (f := N) (Finset.mem_univ r)).trans hB
  obtain ⟨G, hG⟩ := hN r (n / d) hr
  let : G.IsFiniteType := hG
  let e : ((moduleTwistFunctor (L.pow d) (n / d)).obj
      ((moduleTwistFunctor L r.val).obj M)) ≅ (moduleTwistFunctor L n).obj M :=
    moduleTwistPowerMulIso L ((moduleTwistFunctor L r.val).obj M) d (n / d) ≪≫
      eqToIso (by
        change (moduleTwistFunctor L (n % d) ⋙
          moduleTwistFunctor L (d * (n / d))).obj M = _
        rw [← moduleTwistFunctor_add, Nat.mod_add_div])
  exact ⟨SheafOfModules.GeneratingSections.equivOfIso e G, ⟨hG.finite⟩⟩

theorem ample_eventual_power_global_generators [NoetherianSpace X]
    (L : LineBundle X) (hL : L.IsAmple) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ G : (modulePow X L.sheaf n).GeneratingSections, G.IsFiniteType := by
  let : (structureSheaf X).IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.structureSheaf_isFinitePresentation
  obtain ⟨N, hN⟩ := ample_eventual_global_generators L hL (structureSheaf X)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨G, hG⟩ := hN n hn
  let : G.IsFiniteType := hG
  exact ⟨SheafOfModules.GeneratingSections.equivOfIso (moduleTwistUnitIso L n) G,
    ⟨hG.finite⟩⟩

end
end PiExponent.AmpleGlobalGeneration

end OAI

end Source042_005

-- Source: OAI.NumberTheory.PiExponent.Approximation.GeneratorsSectionCover
section Source042_006


namespace OAI

namespace PiExponent.GeneratorsSectionCover
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}}

private lemma opPacked_Source042_006_epi_iso_comp {C : Type*} [Category C] {A B D E : C}
    (i : A ≅ B) (f : B ⟶ D) (e : D ≅ E) [Epi f] :
    Epi (i.hom ≫ f ≫ e.hom) := inferInstance

private abbrev opPacked_Source042_006_schemeFree (X : Scheme.{0}) (ι : Type) : X.Modules :=
  SheafOfModules.free ι

private abbrev opPacked_Source042_006_schemeInclusion {X : Scheme.{0}} {ι : Type} (i : ι) :
    O X ⟶ opPacked_Source042_006_schemeFree X ι := SheafOfModules.ιFree i

def freeProjection {ι : Type} [DecidableEq ι] (i : ι) :
    opPacked_Source042_006_schemeFree X ι ⟶ O X :=
  Sigma.desc (C := X.Modules) (f := fun _ : ι => O X) (fun j => if j = i then 𝟙 _ else 0)

@[simp] theorem free_inclusion_projection {ι : Type} [DecidableEq ι] (i j : ι) :
    opPacked_Source042_006_schemeInclusion j ≫ freeProjection (X := X) i = if j = i then 𝟙 _ else 0 := by
  exact Sigma.ι_desc (C := X.Modules) (f := fun _ : ι => O X) _ _

theorem free_sum_projection_inclusion {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, freeProjection (X := X) i ≫ opPacked_Source042_006_schemeInclusion i) =
      𝟙 (opPacked_Source042_006_schemeFree X ι) := by
  apply (SheafOfModules.isColimitFreeCofan ι).hom_ext
  intro j
  change opPacked_Source042_006_schemeInclusion j.as ≫ _ = opPacked_Source042_006_schemeInclusion j.as ≫ _
  simp -congrConsts only [Preadditive.comp_sum, ← Category.assoc, free_inclusion_projection]
  simp -congrConsts only [ite_comp, Category.id_comp, zero_comp, Fintype.sum_ite_eq, Category.comp_id]

lemma hom_sum_app {M N : X.Modules} {ι : Type} (S : Finset ι)
    (f : ι → (M ⟶ N)) (V : X.Opens) (z : Γ(M,V)) :
    (∑ i ∈ S, f i).app V z = ∑ i ∈ S, (f i).app V z := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih =>
    simp -congrConsts only [Finset.sum_insert ha, Scheme.Modules.Hom.add_app]
    change (f a).app V z + (∑ i ∈ S, f i).app V z = _
    rw [ih]

theorem unit_epimorphism_cover {ι : Type} [Finite ι]
    (f : opPacked_Source042_006_schemeFree X ι ⟶ O X) [Epi f] :
    (⨆ i : ι, isoOpen (opPacked_Source042_006_schemeInclusion i ≫ f)) = ⊤ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  apply top_unique
  intro x _
  let F : X.Modules ⥤ _ := SheafOfModules.toSheaf X.ringCatSheaf
  have : F.PreservesEpimorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).PreservesEpimorphisms
  have hFf : Epi (F.map f) := F.map_epi f
  have hloc : TopCat.Presheaf.IsLocallySurjective (F.map f).hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr hFf
  obtain ⟨V, hV, ⟨z, hz⟩, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).mp hloc ⊤ (1 : Γ(X,⊤)) x trivial
  change Scheme.Modules.Hom.app f V z = X.presheaf.map (homOfLE hV).op (1 : Γ(X,⊤)) at hz
  rw [map_one] at hz
  have he : (∑ i : ι, freeProjection (X := X) i ≫ (opPacked_Source042_006_schemeInclusion i ≫ f)) = f := by
    simp -congrConsts only [← Category.assoc]
    rw [← Preadditive.sum_comp, free_sum_projection_inclusion, Category.id_comp]
  have hsum : (∑ i : ι, Scheme.Modules.Hom.app (opPacked_Source042_006_schemeInclusion i ≫ f) V
      (Scheme.Modules.Hom.app (freeProjection (X := X) i) V z)) = (1 : Γ(X,V)) := by
    exact (hom_sum_app Finset.univ
      (fun i => freeProjection (X := X) i ≫ (opPacked_Source042_006_schemeInclusion i ≫ f)) V z).symm.trans
      ((congrArg (fun q : (opPacked_Source042_006_schemeFree X ι : X.Modules) ⟶ O X =>
        Scheme.Modules.Hom.app q V z) he).trans hz)
  have hsum' : (∑ i : ι, X.presheaf.germ V x hxV
      (Scheme.Modules.Hom.app (opPacked_Source042_006_schemeInclusion i ≫ f) V (Scheme.Modules.Hom.app (freeProjection (X := X) i) V z))) = 1 := by
    exact (map_sum (X.presheaf.germ V x hxV).hom _ _).symm.trans
      ((congrArg (X.presheaf.germ V x hxV) hsum).trans (X.presheaf.germ V x hxV).hom.map_one)
  obtain ⟨i, _, hi⟩ := IsLocalRing.exists_of_isUnit_sum (hsum' ▸ isUnit_one)
  have hc : IsUnit (X.presheaf.germ ⊤ x trivial
      (endValue (opPacked_Source042_006_schemeInclusion i ≫ f))) := by
    let si : O X ⟶ O X := opPacked_Source042_006_schemeInclusion i ≫ f
    let a : Γ(X,V) := Scheme.Modules.Hom.app (freeProjection (X := X) i) V z
    have ht := end_apply si V a
    have hi' : IsUnit (X.presheaf.germ V x hxV
        (a * (show Γ(X,V) from si.app V (1 : Γ(X,V))))) := ht ▸ hi
    have hc' : IsUnit (X.presheaf.germ V x hxV
        (show Γ(X,V) from si.app V (1 : Γ(X,V)))) := by
      rw [map_mul] at hi'
      exact isUnit_of_mul_isUnit_right hi'
    have hcoeff := congrArg (fun z : Γ(X,V) => X.presheaf.germ V x hxV z)
      (end_naturality si V)
    rw [X.presheaf.germ_res_apply] at hcoeff
    exact hcoeff ▸ hc'
  apply Opens.mem_iSup.mpr
  refine ⟨i, ?_⟩
  erw [isoOpen_eq_basicOpen (Iso.refl (O X))]
  change x ∈ X.basicOpen (endValue (opPacked_Source042_006_schemeInclusion i ≫ f))
  exact (X.mem_basicOpen (endValue (opPacked_Source042_006_schemeInclusion i ≫ f)) x (show x ∈ (⊤ : X.Opens) from trivial)).mpr hc

def generatorSection (L : LineBundle X) (G : L.sheaf.GeneratingSections) (i : G.I) :
    GlobalSections X L.sheaf := opPacked_Source042_006_schemeInclusion i ≫ G.π

theorem generators_sectionOpen_cover (L : LineBundle X)
    (G : L.sheaf.GeneratingSections) [G.IsFiniteType] :
    (⨆ i : G.I, sectionOpen X (generatorSection L G i)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
  let F : SheafOfModules X.ringCatSheaf ⥤ SheafOfModules U.toScheme.ringCatSheaf :=
    Scheme.Modules.restrictFunctor U.ι
  have : PreservesColimitsOfSize.{0,0} F :=
    inferInstanceAs (PreservesColimitsOfSize.{0,0} (Scheme.Modules.restrictFunctor U.ι))
  let η := (Scheme.Modules.restrictUnitIso U.ι).symm
  let f : opPacked_Source042_006_schemeFree U.toScheme G.I ⟶ O U.toScheme :=
    (SheafOfModules.mapFreeIso F G.I η).hom ≫ F.map G.π ≫ e.hom
  have hπ : Epi (F.map G.π) := @Functor.map_epi _ _ _ _ F _ _ _ G.π G.epi
  have : Epi f := @opPacked_Source042_006_epi_iso_comp _ _ _ _ _ _
    (SheafOfModules.mapFreeIso F G.I η) (F.map G.π) e hπ
  let : Finite G.I := (inferInstance : G.IsFiniteType).finite
  have hf := unit_epimorphism_cover f
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (show (⟨x,hx⟩ : U.toScheme) ∈ ⨆ i : G.I, isoOpen (opPacked_Source042_006_schemeInclusion i ≫ f) by
      rw [hf]; trivial)
  have he : opPacked_Source042_006_schemeInclusion i ≫ f =
      restrictSection U.ι (generatorSection L G i) ≫ e.hom := by
    dsimp only [f, generatorSection, restrictSection]
    erw [← Category.assoc, ← Category.assoc, SheafOfModules.ιFree_mapFreeIso_hom]
    erw [F.map_comp]
    exact Category.assoc _ _ _
  erw [he, isoOpen_postcomp, isoOpen_restrictSection] at hi
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

theorem exists_fin_section_cover (L : LineBundle X)
    (G : L.sheaf.GeneratingSections) [G.IsFiniteType] :
    ∃ k : ℕ, ∃ s : Fin k → GlobalSections X L.sheaf,
      (⨆ i, sectionOpen X (s i)) = ⊤ := by
  let : Finite G.I := (inferInstance : G.IsFiniteType).finite
  let : Fintype G.I := Fintype.ofFinite G.I
  let e := (Fintype.equivFin G.I).symm
  exact ⟨Fintype.card G.I, fun i => generatorSection L G (e i),
    (e.iSup_comp (g := fun i => sectionOpen X (generatorSection L G i))).trans
      (generators_sectionOpen_cover L G)⟩

theorem ample_eventual_fin_section_cover [NoetherianSpace X]
    (L : LineBundle X) (hL : L.IsAmple) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ k : ℕ,
      ∃ s : Fin k → GlobalSections X (modulePow X L.sheaf n),
        (⨆ i, sectionOpen X (s i)) = ⊤ := by
  obtain ⟨N, hN⟩ := AmpleGlobalGeneration.ample_eventual_power_global_generators L hL
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨G, hG⟩ := hN n hn
  let : G.IsFiniteType := hG
  exact @exists_fin_section_cover X (L.pow n) G hG

end
end PiExponent.GeneratorsSectionCover

end OAI

end Source042_006

-- Source: OAI.NumberTheory.PiExponent.Ampleness.AmpleGeneratedTensor
section Source042_007


namespace OAI

noncomputable section
namespace PiExponentSeshadri.Geometry

open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Frames PiExponentSeshadri.TensorPure


variable {X : Scheme.{0}}

theorem LineBundle.IsAmple.tensor_of_section_cover {H M : LineBundle X}
    (hH : H.IsAmple) {ι : Type} (s : ι → GlobalSections X M.sheaf)
    (hc : (⨆ i, sectionOpen X (s i)) = ⊤) : (H.tensor M).IsAmple := by
  intro x V hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ i, sectionOpen X (s i) by rw [hc]; trivial)
  obtain ⟨n, hn, a, hxa, haV, haa⟩ :=
    hH x (V ⊓ sectionOpen X (s i)) ⟨hx, hi⟩
  let b : GlobalSections X (M.pow n).sheaf := powerSection (s i) n
  have hb : sectionOpen X b = sectionOpen X (s i) := M.sectionOpen_power (s i) hn
  let q : GlobalSections X ((H.tensor M).pow n).sheaf :=
    tensorSection a b ≫ (lineTensorPow H M n).inv
  have hq : sectionOpen X q = sectionOpen X a := by
    change SectionOpens.isoOpen
      (tensorSection a b ≫ (lineTensorPow H M n).symm.hom) = _
    erw [SectionOpens.isoOpen_postcomp]
    calc
      SectionOpens.isoOpen (tensorSection a b) =
          sectionOpen X a ⊓ sectionOpen X b := section_open (H.pow n) (M.pow n) a b
      _ = sectionOpen X a := by
        rw [hb, inf_eq_left.mpr (haV.trans inf_le_right)]
  exact ⟨n, hn, q, hq.symm ▸ hxa, hq.le.trans (haV.trans inf_le_left), hq.symm ▸ haa⟩

theorem LineBundle.IsAmple.tensor_of_generatingSections {H M : LineBundle X}
    (hH : H.IsAmple) (G : M.sheaf.GeneratingSections) [G.IsFiniteType] :
    (H.tensor M).IsAmple :=
  hH.tensor_of_section_cover (PiExponent.GeneratorsSectionCover.generatorSection M G)
    (PiExponent.GeneratorsSectionCover.generators_sectionOpen_cover M G)

theorem LineBundle.isAmple_of_generated_factor (L H M : LineBundle X)
    (hH : H.IsAmple) {n : ℕ} (hn : 0 < n)
    (e : (H.tensor M).sheaf ≅ (L.pow n).sheaf)
    (G : M.sheaf.GeneratingSections) [G.IsFiniteType] : L.IsAmple :=
  LineBundle.IsAmple.of_pow L hn
    (PiExponent.AmpleIso.isAmple_of_sheaf_iso (H.tensor M) (L.pow n) e
      (hH.tensor_of_generatingSections G))

def ampleInverseTwistCancel (H L : LineBundle X) (n : ℕ) :
    (H.tensor (H.inverse.tensor (L.pow n))).sheaf ≅ (L.pow n).sheaf :=
  (lineTensorAssoc H H.inverse (L.pow n)).symm ≪≫
    moduleTensorIso (lineTensorInverseIso H) (Iso.refl (L.pow n).sheaf) ≪≫
    moduleTensorUnit (L.pow n).sheaf

theorem LineBundle.isAmple_of_inverse_twist_section_cover (L H : LineBundle X)
    (hH : H.IsAmple) {n : ℕ} (hn : 0 < n) {ι : Type}
    (s : ι → GlobalSections X (H.inverse.tensor (L.pow n)).sheaf)
    (hc : (⨆ i, sectionOpen X (s i)) = ⊤) : L.IsAmple :=
  LineBundle.IsAmple.of_pow L hn
    (PiExponent.AmpleIso.isAmple_of_sheaf_iso
      (H.tensor (H.inverse.tensor (L.pow n))) (L.pow n)
      (ampleInverseTwistCancel H L n) (hH.tensor_of_section_cover s hc))

theorem LineBundle.isAmple_of_inverse_twist_generatingSections (L H : LineBundle X)
    (hH : H.IsAmple) {n : ℕ} (hn : 0 < n)
    (G : (H.inverse.tensor (L.pow n)).sheaf.GeneratingSections) [G.IsFiniteType] :
    L.IsAmple :=
  L.isAmple_of_generated_factor H (H.inverse.tensor (L.pow n)) hH hn
    (ampleInverseTwistCancel H L n) G

theorem LineBundle.isAmple_of_inverse_moduleTwist_generatingSections (L H : LineBundle X)
    (hH : H.IsAmple) {n : ℕ} (hn : 0 < n)
    (G : ((moduleTwistFunctor L n).obj H.inverse.sheaf).GeneratingSections)
    [G.IsFiniteType] : L.IsAmple := by
  let e := moduleTwistPowerIso L H.inverse.sheaf n
  let G' := SheafOfModules.GeneratingSections.equivOfIso e G
  exact @LineBundle.isAmple_of_inverse_twist_generatingSections X L H hH n hn G'
    ⟨(inferInstance : G.IsFiniteType).finite⟩

end PiExponentSeshadri.Geometry

end

end OAI

end Source042_007

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ComponentAmpleDescentCover
section Source042_008


namespace OAI

namespace PiExponentSeshadri.ComponentAmpleDescent
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open _root_.OpenProofs.Lib.PiExponentImported.OAI.PiExponentSeshadri.Geometry
variable {X Y Z : Scheme.{0}}

def pullbackTwistIso (f : Y ⟶ X) (K L : LineBundle X) (n : ℕ) :
    ((K.tensor (L.pow n)).pullback f).sheaf ≅
      (moduleTwistFunctor (L.pullback f) n).obj (K.pullback f).sheaf :=
  PullbackTensor.iso f K (L.pow n) ≪≫
    moduleTensorIso (Iso.refl _) (PullbackTensor.powIso f L n) ≪≫
    (moduleTwistPowerIso (L.pullback f) (K.pullback f).sheaf n).symm

theorem eventual_pullback_twist_sections [NoetherianSpace Y]
    (f : Y ⟶ X) (K L : LineBundle X) (hL : (L.pullback f).IsAmple) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y : Y,
      ∃ s : GlobalSections Y ((K.tensor (L.pow n)).pullback f).sheaf,
        y ∈ sectionOpen Y s := by
  have : (K.pullback f).sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation _
  obtain ⟨N,hN⟩ := PiExponent.AmpleGlobalGeneration.ample_eventual_global_generators
    (L.pullback f) hL (K.pullback f).sheaf
  refine ⟨N, fun n hn y => ?_⟩
  obtain ⟨G,hG⟩ := hN n hn
  let : G.IsFiniteType := hG
  let D := SheafOfModules.GeneratingSections.equivOfIso (pullbackTwistIso f K L n).symm G
  have hc := @PiExponent.GeneratorsSectionCover.generators_sectionOpen_cover Y
    ((K.tensor (L.pow n)).pullback f) D ⟨hG.finite⟩
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp
    (show y ∈ ⨆ i, sectionOpen Y
      (PiExponent.GeneratorsSectionCover.generatorSection _ D i) by rw [hc]; trivial)
  exact ⟨_,hi⟩

theorem section_cover_of_jointly_surjective
    (f : Y ⟶ X) (g : Z ⟶ X) (M : LineBundle X)
    (hcover : Set.range f ∪ Set.range g = Set.univ)
    (hf : Function.Surjective (fun s : GlobalSections X M.sheaf => pullbackSection f s))
    (hg : Function.Surjective (fun s : GlobalSections X M.sheaf => pullbackSection g s))
    (hY : ∀ y : Y, ∃ s : GlobalSections Y (M.pullback f).sheaf, y ∈ sectionOpen Y s)
    (hZ : ∀ z : Z, ∃ s : GlobalSections Z (M.pullback g).sheaf, z ∈ sectionOpen Z s) :
    (⨆ s : GlobalSections X M.sheaf, sectionOpen X s) = ⊤ := by
  apply top_unique
  intro x _
  have hx : x ∈ Set.range f ∪ Set.range g := by rw [hcover]; trivial
  rcases hx with ⟨y,rfl⟩ | ⟨z,rfl⟩
  · obtain ⟨s,hs⟩ := hY y
    obtain ⟨t,rfl⟩ := hf s
    apply Opens.mem_iSup.mpr
    refine ⟨t,?_⟩
    change y ∈ f ⁻¹ᵁ SectionOpens.isoOpen t
    exact (pullback_isoOpen_eq M t f).le hs
  · obtain ⟨s,hs⟩ := hZ z
    obtain ⟨t,rfl⟩ := hg s
    apply Opens.mem_iSup.mpr
    refine ⟨t,?_⟩
    change z ∈ g ⁻¹ᵁ SectionOpens.isoOpen t
    exact (pullback_isoOpen_eq M t g).le hs

theorem isAmple_of_eventual_restriction_surjective
    [NoetherianSpace Y] [NoetherianSpace Z]
    (f : Y ⟶ X) (g : Z ⟶ X) (L H : LineBundle X) (hH : H.IsAmple)
    (hcover : Set.range f ∪ Set.range g = Set.univ)
    (hY : (L.pullback f).IsAmple) (hZ : (L.pullback g).IsAmple)
    (hf : ∃ N : ℕ, ∀ n ≥ N, Function.Surjective
      (fun s : GlobalSections X (H.inverse.tensor (L.pow n)).sheaf => pullbackSection f s))
    (hg : ∃ N : ℕ, ∀ n ≥ N, Function.Surjective
      (fun s : GlobalSections X (H.inverse.tensor (L.pow n)).sheaf => pullbackSection g s)) :
    L.IsAmple := by
  obtain ⟨A,hA⟩ := eventual_pullback_twist_sections f H.inverse L hY
  obtain ⟨B,hB⟩ := eventual_pullback_twist_sections g H.inverse L hZ
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  let n := A+B+C+D+1
  have hn : 0 < n := by omega
  have hAn : A ≤ n := by omega
  have hBn : B ≤ n := by omega
  have hCn : C ≤ n := by omega
  have hDn : D ≤ n := by omega
  exact L.isAmple_of_inverse_twist_section_cover H hH hn (fun s => s)
    (section_cover_of_jointly_surjective f g (H.inverse.tensor (L.pow n)) hcover
      (hC n hCn) (hD n hDn) (hA n hAn) (hB n hBn))

end
end PiExponentSeshadri.ComponentAmpleDescent

end OAI

end Source042_008

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ComponentAmpleDescentIdeal
section Source042_009


namespace OAI

namespace PiExponentSeshadri.ComponentAmpleDescent
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IdealModule
variable {X : Scheme.{0}}

theorem ideal_le_annihilator_closedModule {I J : X.IdealSheafData}
    (h : I * J = ⊥) (U : X.affineOpens) :
    J.ideal U ≤ Module.annihilator Γ(X,U.1) Γ(closedModule I,U.1) := by
  intro a ha
  apply Module.mem_annihilator.mpr
  intro m
  have hinj : Function.Injective ((closedInclusion I).val.app (op U.1)) := by
    let : Mono (closedInclusion I).val :=
      inferInstanceAs (Mono ((Scheme.Modules.toPresheafOfModules X).map (closedInclusion I)))
    exact PresheafOfModules.injective_of_mono (closedInclusion I).val (op U.1)
  apply hinj
  have hm : (closedInclusion I).app U.1 m ∈ I.ideal U := by
    rw [← closed_image I U]
    exact ⟨m,rfl⟩
  have hp := Ideal.mul_mem_mul_rev (R := Γ(X,U.1)) hm ha
  let b : Γ(X,U.1) := (closedInclusion I).app U.1 m
  have hz : a * b = 0 := by
    have hh : I.ideal U * J.ideal U = ⊥ := congrArg (fun K : X.IdealSheafData => K.ideal U) h
    simpa -congrConsts only [hh,Ideal.mem_bot] using hp
  exact (((closedInclusion I).app_smul (r := a) (x := m)).trans hz).trans
    ((closedInclusion I).app U.1).hom.map_zero.symm

theorem ideal_mul_eq_bot_of_reduced_cover [IsReduced X]
    {I J : X.IdealSheafData} (h : I.support ⊔ J.support = ⊤) : I * J = ⊥ := by
  apply Scheme.IdealSheafData.support_eq_top_iff.mp
  simpa -congrConsts only [Scheme.IdealSheafData.support_mul] using h

theorem ideal_le_annihilator_closedModule_of_reduced_cover [IsReduced X]
    {I J : X.IdealSheafData} (h : I.support ⊔ J.support = ⊤) (U : X.affineOpens) :
    J.ideal U ≤ Module.annihilator Γ(X,U.1) Γ(closedModule I,U.1) :=
  ideal_le_annihilator_closedModule (ideal_mul_eq_bot_of_reduced_cover h) U

end
end PiExponentSeshadri.ComponentAmpleDescent

end OAI

end Source042_009

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ComponentAmpleDescentLocal
section Source042_010


namespace OAI

namespace PiExponentSeshadri.ComponentAmpleDescent
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule
variable {X : Scheme.{0}}

theorem closedModule_restrict_annihilated [IsReduced X]
    {I J : X.IdealSheafData} (h : I.support ⊔ J.support = ⊤) (U : X.affineOpens) :
    RingHom.ker (J.subschemeι ∣_ U.1).appTop.hom ≤
      Module.annihilator Γ(U.1.toScheme,⊤) Γ((closedModule I).restrict U.1.ι,⊤) := by
  let : IsAffine U.1.toScheme := U.2
  have hcover : (I.comap U.1.ι).support ⊔ (J.comap U.1.ι).support = ⊤ := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    ext x
    change U.1.ι x ∈ (I.support : Set X) ∪ (J.support : Set X) ↔ True
    have hx : U.1.ι x ∈ (I.support ⊔ J.support : Closeds X) := by rw [h]; trivial
    exact iff_true_intro hx
  intro a ha
  apply Module.mem_annihilator.mpr
  intro m
  let e := closedModuleRestrictIso I U.1.ι
  have hj : a ∈ (J.comap U.1.ι).ideal ⟨⊤,isAffineOpen_top _⟩ := by
    erw [← (J.comap U.1.ι).ker_subschemeι_app ⟨⊤,isAffineOpen_top _⟩,
      ← ker_appTop_subscheme_morphismRestrict J U]
    exact ha
  have hz := Module.mem_annihilator.mp
    (ideal_le_annihilator_closedModule_of_reduced_cover hcover
      ⟨⊤,isAffineOpen_top _⟩ hj) (e.hom.app ⊤ m)
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
  exact (e.hom.app_smul a m).trans (hz.trans (map_zero _).symm)

end
end PiExponentSeshadri.ComponentAmpleDescent

end OAI

end Source042_010

-- Source: OAI.NumberTheory.PiExponent.Ampleness.ComponentAmpleDescentSupported
section Source042_011


namespace OAI

namespace PiExponentSeshadri.ComponentAmpleDescent
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_tensor_cohomology_zero_of_closed_pushforward
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (f : Y ⟶ X) [IsClosedImmersion f]
    (M : X.Modules) (N : Y.Modules) [N.IsFinitePresentation]
    (e : (Scheme.Modules.pushforward f).obj N ≅ M)
    (K L : LineBundle X) (hL : (L.pullback f).IsAmple) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ q, 0 < q →
      ∀ x : cohomology (moduleTensor X M (K.tensor (L.pow n)).sheaf) q, x = 0 := by
  let D : Y.Modules := moduleTensor Y N (K.pullback f).sheaf
  have : D.IsFinitePresentation :=
    PiExponent.FiniteGlobalPresentation.moduleTwist_isFinitePresentation (K.pullback f) 1 N
  obtain ⟨B,hB⟩ :=
    PiExponent.GeometrySupport.NoetherianAmpleSerreVanishing.ample_serre_vanishing
      (f ≫ p) (L.pullback f) hL D
  let e₀ : (Scheme.Modules.pushforward f).obj D ≅ moduleTensor X M K.sheaf :=
    (PiExponent.ProjectionFormula.iso f N K).symm ≪≫
      moduleTensorIso e (Iso.refl K.sheaf)
  refine ⟨B,fun n hn q hq => ?_⟩
  have hz := (PiExponent.ClosedImmersionSerreTransfer.twist_ext_zero_iff f D L n q).mp
    (hB n hn q hq)
  let eₙ : (moduleTwistFunctor L n).obj ((Scheme.Modules.pushforward f).obj D) ≅
      moduleTensor X M (K.tensor (L.pow n)).sheaf :=
    (moduleTwistFunctor L n).mapIso e₀ ≪≫
      moduleTwistPowerIso L (moduleTensor X M K.sheaf) n ≪≫
      moduleLineTensorAssoc M K (L.pow n)
  exact PiExponent.GeometrySupport.SerrePowerDescent.ext_zero_of_iso eₙ q hz

end
end PiExponentSeshadri.ComponentAmpleDescent

end OAI

end Source042_011

-- Source: OAI.NumberTheory.PiExponent.Ampleness.NumericalAmpleness
section Source042_012


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open scoped AlgebraicGeometry

theorem open_eq_top_of_subsingleton {X : Scheme} [Subsingleton X]
    (U : X.Opens) (x : X) (hx : x ∈ U) : U = ⊤ := by
  apply top_unique
  intro y _
  simpa -congrConsts only [Subsingleton.elim y x] using hx

theorem exists_global_frame_of_top_frame {X : Scheme} (M : X.Modules)
    (e : M.restrict (⊤ : X.Opens).ι ≅ O (⊤ : X.Opens).toScheme) :
    ∃ s : GlobalSections X M, sectionOpen X s = ⊤ := by
  let s := (moduleSectionEquiv M).symm (openSectionEquiv M ⊤ e.inv)
  have hs : restrictSection (⊤ : X.Opens).ι s = e.inv := by
    apply (openSectionEquiv M ⊤).injective
    rw [openSectionEquiv_restrict]
    exact (moduleSectionEquiv M).apply_symm_apply _
  have hi : IsIso (restrictSection (⊤ : X.Opens).ι s) := by rw [hs]; infer_instance
  let := (Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι).isIso_inv
  have hi' : IsIso ((Scheme.Modules.restrictFunctor (⊤ : X.Opens).ι).map s) := by
    exact (isIso_comp_left_iff (Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι).inv _).mp hi
  refine ⟨s, top_unique ?_⟩
  exact le_iSup_of_le ⊤ (le_iSup_of_le hi' le_rfl)

theorem isAmple_of_subsingleton {X : Scheme} [Subsingleton X]
    (L : LineBundle X) : L.IsAmple := by
  intro x V hx
  have hV : V = ⊤ := open_eq_top_of_subsingleton V x hx
  obtain ⟨U, hxU, ⟨e⟩⟩ := (L.pow 1).locallyRankOne x
  have hU : U = ⊤ := open_eq_top_of_subsingleton U x hxU
  subst U
  obtain ⟨s, hs⟩ := exists_global_frame_of_top_frame (L.pow 1).sheaf e
  change GlobalSections X (modulePow X L.sheaf 1) at s
  change sectionOpen X s = ⊤ at hs
  obtain ⟨W, hWa, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hW : W = ⊤ := open_eq_top_of_subsingleton W x hxW
  refine ⟨1, by decide, s, ?_, ?_, ?_⟩
  · rw [hs]; trivial
  · rw [hs, hV]
  · rw [hs, ← hW]; exact hWa

theorem isAmple_of_integral_dimension_zero {X : Scheme}
    [IsIntegral X] [IsLocallyNoetherian X] (hdim : topologicalKrullDim X ≤ 0)
    (L : LineBundle X) : L.IsAmple := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : Subsingleton X := ⟨fun x y =>
    (PreirreducibleSpace.isPreirreducible_univ (X := X)).subsingleton
      (Set.mem_univ x) (Set.mem_univ y)⟩
  exact isAmple_of_subsingleton L

structure IntegralCurve (X : Scheme) where
  scheme : Scheme
  embedding : scheme ⟶ X
  closedImmersion : IsClosedImmersion embedding
  integral : IsIntegral scheme
  dimension : topologicalKrullDim scheme = 1

attribute [instance] IntegralCurve.closedImmersion IntegralCurve.integral

theorem no_integralCurve_of_dimension_zero {X : Scheme}
    (hdim : topologicalKrullDim X ≤ 0) : IsEmpty (IntegralCurve X) := by
  refine ⟨fun C => ?_⟩
  have hh := C.embedding.isClosedEmbedding.isEmbedding.topologicalKrullDim_le
  rw [C.dimension] at hh
  have : (1 : WithBot ℕ∞) ≤ 0 := hh.trans hdim
  norm_num at this

end
end PiExponent.NumericalAmpleness

end OAI

end Source042_012

-- Source: OAI.NumberTheory.PiExponent.Approximation.NumericalMarginRestriction
section Source042_013


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry

def curveDegree {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (C : IntegralCurve X) : ℤ :=
  eulerCharacteristic (C.embedding ≫ p) 1
    ((Scheme.Modules.pullback C.embedding).obj L.sheaf) -
  eulerCharacteristic (C.embedding ≫ p) 1 (structureSheaf C.scheme)

def IntegralCurve.mapClosed {X Y : Scheme.{0}} (C : IntegralCurve Y)
    (i : Y ⟶ X) [IsClosedImmersion i] : IntegralCurve X where
  scheme := C.scheme
  embedding := C.embedding ≫ i
  closedImmersion := inferInstance
  integral := C.integral
  dimension := C.dimension

theorem curveDegree_mapClosed {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (i : Y ⟶ X) [IsClosedImmersion i] (C : IntegralCurve Y) :
    curveDegree p L (C.mapClosed i) = curveDegree (i ≫ p) (L.pullback i) C := by
  unfold curveDegree IntegralCurve.mapClosed LineBundle.pullback
  simp -congrConsts only [Category.assoc]
  congr 1
  exact eulerCharacteristic_iso (C.embedding ≫ i ≫ p)
    ((Scheme.Modules.pullbackComp C.embedding i).app L.sheaf).symm 1

theorem uniform_curve_margin_restrict {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L H : LineBundle X) (ε : ℝ)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (i : Y ⟶ X) [IsClosedImmersion i] :
    ∀ C : IntegralCurve Y,
      ε * (curveDegree (i ≫ p) (H.pullback i) C : ℝ) ≤
        (curveDegree (i ≫ p) (L.pullback i) C : ℝ) := by
  intro C
  simpa -congrConsts only [curveDegree_mapClosed] using hmargin (C.mapClosed i)

theorem proper_closed_dimension_succ_le {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IrreducibleSpace X] [Nonempty Y]
    (f : Y → X) (hf : Topology.IsClosedEmbedding f)
    (hproper : Set.range f ≠ Set.univ) :
    topologicalKrullDim Y + 1 ≤ topologicalKrullDim X := by
  let T : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  let g := IrreducibleCloseds.map f hf.continuous
  have hg : StrictMono g := IrreducibleCloseds.map_strictMono_of_isInducing hf.isEmbedding.isInducing
  have hlt (Z : IrreducibleCloseds Y) : g Z < T := by
    apply lt_of_le_of_ne
    · intro x hx; trivial
    · intro he
      apply hproper
      apply Set.eq_univ_of_forall
      intro x
      have hx : x ∈ (g Z : Set X) := by rw [he]; trivial
      exact closure_minimal (Set.image_subset_range f _) hf.isClosed_range hx
  let k : WithTop (IrreducibleCloseds Y) → IrreducibleCloseds X := WithTop.recTopCoe T g
  have hk : StrictMono k := WithTop.strictMono_iff.mpr ⟨hg, hlt⟩
  have : Nonempty (IrreducibleCloseds Y) := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hh := Order.krullDim_le_of_strictMono k hk
  simpa -congrConsts only [Order.krullDim_WithTop, topologicalKrullDim] using hh

theorem proper_closed_subscheme_dimension_succ_le {X Y : Scheme.{0}}
    [IsIntegral X] [Nonempty Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hproper : ¬ Function.Surjective i) :
    topologicalKrullDim Y + 1 ≤ topologicalKrullDim X :=
  proper_closed_dimension_succ_le i i.isClosedEmbedding
    (fun h => hproper (Set.range_eq_univ.mp h))

end
end PiExponent.NumericalAmpleness

end OAI

end Source042_013

-- Source: OAI.NumberTheory.PiExponent.Approximation.LineClosedUnit
section Source042_014


namespace OAI


namespace PiExponentSeshadri.LineClosedUnit
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

def map (L : LineBundle Y) : L.sheaf ⟶
    (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L.sheaf) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.sheaf

def frame (L : LineBundle Y) (U : Y.Opens) (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L.sheaf)).restrict U.ι ≅
      (Scheme.Modules.pushforward (f ∣_ U)).obj (O (f ⁻¹ᵁ U).toScheme) :=
  OpenBaseChange.iso f U _ ≪≫
    (Scheme.Modules.pushforward (f ∣_ U)).mapIso
      ((OpenBaseChange.leftSquare f U).app L.sheaf).symm ≪≫
    (Scheme.Modules.pushforward (f ∣_ U)).mapIso (pullbackFrame (f ∣_ U) e)

lemma framed_map (L : LineBundle Y) (U : Y.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (map f L) ≫
      (frame f L U e).hom = IdealModule.structureMap (f ∣_ U) := by
  dsimp only [map, IdealModule.structureMap]
  have hu := OpenBaseChange.unit_compatibility f U L.sheaf
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit_naturality e.hom
  have hb := pullbackUnit_adjunction (f ∣_ U)
  rw [Adjunction.homEquiv_unit] at hb
  dsimp only [frame, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp -congrConsts only [← Category.assoc]
  rw [Category.assoc e.inv, hu]
  simp -congrConsts only [Category.assoc]
  have hec : (OpenBaseChange.leftSquare f U).hom.app L.sheaf ≫
      ((OpenBaseChange.leftSquare f U).app L.sheaf).inv = 𝟙 _ :=
    ((OpenBaseChange.leftSquare f U).app L.sheaf).hom_inv_id
  rw [← Functor.map_comp_assoc, hec]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  change e.inv ≫ (Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ U)).unit.app _ ≫
    (Scheme.Modules.pushforward (f ∣_ U)).map
      ((Scheme.Modules.pullback (f ∣_ U)).map e.hom ≫ (pullbackUnitIso (f ∣_ U)).hom) = _
  rw [Functor.map_comp]
  have hn' := congrArg (fun t => e.inv ≫ t ≫
    (Scheme.Modules.pushforward (f ∣_ U)).map (pullbackUnitIso (f ∣_ U)).hom) hn
  simp -congrConsts only [Category.assoc, hb] at hn'
  exact hn'.trans (e.inv_hom_id_assoc _)

theorem epi [IsClosedImmersion f] (L : LineBundle Y) : Epi (map f L) := by
  apply PiExponent.CoherentTwist.epi_of_local
  intro y
  obtain ⟨U,hy,⟨e⟩⟩ := L.locallyRankOne y
  refine ⟨U,hy,?_⟩
  have hg : Epi (IdealModule.structureMap (f ∣_ U)) := IdealModule.structureMap_epi _
  have he := framed_map f L U e
  have : Epi (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map (map f L) ≫
    (frame f L U e).hom) := he.symm ▸ hg
  have h1 : Epi ((Scheme.Modules.restrictFunctor U.ι).map (map f L) ≫
      (frame f L U e).hom) := epi_of_epi e.inv _
  exact (epi_comp_iff_of_isIso _ _).mp h1

end
end PiExponentSeshadri.LineClosedUnit

end OAI

end Source042_014

-- Source: OAI.NumberTheory.PiExponent.Geometry.PrincipalCartierSequence
section Source042_015


namespace OAI

namespace PiExponentSeshadri.PrincipalSequence
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}}

lemma scalarEnd_eq_multiply (r : Γ(X,⊤)) : scalarEnd r = IdealModule.multiply r := rfl

lemma end_regular_of_mono (a : O X ⟶ O X) [Mono a] : IsLeftRegular (endValue a) := by
  have hinj : Function.Injective (a.val.app (op ⊤)) :=
    PresheafOfModules.injective_of_mono
      ((Scheme.Modules.toPresheafOfModules X).map a) (op ⊤)
  intro r s hrs
  apply hinj
  change a.app ⊤ r = a.app ⊤ s
  rw [end_apply a ⊤ r, end_apply a ⊤ s]
  change r * endValue a = s * endValue a
  simpa -congrConsts only [mul_comm] using hrs

theorem exact [IsAffine Y] (f : X ⟶ Y) [IsClosedImmersion f]
    (a : O Y ⟶ O Y) [Mono a]
    (h : f.ker.ideal ⟨⊤,isAffineOpen_top Y⟩ = Ideal.span {endValue a}) :
    ∃ hz : a ≫ IdealModule.structureMap f = 0,
      (ShortComplex.mk a (IdealModule.structureMap f) hz).ShortExact := by
  let r := endValue a
  have hr : f.appTop r = 0 := by
    change r ∈ RingHom.ker f.appTop.hom
    erw [← Scheme.Hom.ker_apply f ⟨⊤,isAffineOpen_top Y⟩, h]
    exact Ideal.subset_span (Set.mem_singleton r)
  have hreg : IsLeftRegular r := end_regular_of_mono a
  have hprincipal (U : Y.affineOpens) : f.ker.ideal U =
      Ideal.span {Y.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op r} := by
    rw [← f.ker.map_ideal (U := U) (V := ⟨⊤,isAffineOpen_top Y⟩) (by change U.1 ≤ ⊤; exact le_top), h]
    simp -congrConsts only [Ideal.map_span, Set.image_singleton]
    rfl
  have hi : IsIso (IdealModule.equationToIdeal f r hr) :=
    IdealModule.isIso_equationToIdeal f r hr hprincipal
      (IdealModule.restriction_regular r hreg)
  have he : a = IdealModule.multiply r := by
    rw [← scalarEnd_eq_multiply]
    apply endValue_injective
    simp -congrConsts [r]
  have hz : a ≫ IdealModule.structureMap f = 0 := by
    rw [he]
    exact IdealModule.multiply_structure_zero f r hr
  refine ⟨hz,?_⟩
  let S := ShortComplex.mk a (IdealModule.structureMap f) hz
  let T := ShortComplex.mk (IdealModule.inclusion f) (IdealModule.structureMap f)
    (kernel.condition (IdealModule.structureMap f))
  let e : S ≅ T := ShortComplex.isoMk (@asIso Y.Modules _ _ _ (IdealModule.equationToIdeal f r hr) hi)
    (Iso.refl _) (Iso.refl _) (by
      change IdealModule.equationToIdeal f r hr ≫ IdealModule.inclusion f = a ≫ 𝟙 _
      exact (IdealModule.equationToIdeal_inclusion f r hr).trans
        (he.symm.trans (Category.comp_id a).symm)) (by exact (Category.id_comp _).trans (Category.comp_id _).symm)
  have hg : Epi (IdealModule.structureMap f) := IdealModule.structureMap_epi f
  exact { exact := ShortComplex.exact_of_iso e.symm (ShortComplex.exact_kernel _), epi_g := hg }

end
end PiExponentSeshadri.PrincipalSequence

end OAI

end Source042_015

-- Source: OAI.NumberTheory.PiExponent.Geometry.CartierSequence
section Source042_016


namespace OAI


namespace PiExponentSeshadri.CartierSequence
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

lemma chart_topIso_naturality {Y : Scheme.{0}} (j : Y ⟶ X) (U : X.Opens) :
    U.topIso.hom ≫ j.app U ≫ (j ⁻¹ᵁ U).topIso.inv = (j ∣_ U).appTop := by
  have H := (arrowResLEAppIso j U (j ⁻¹ᵁ U) le_rfl).hom.w
  change U.topIso.hom ≫ j.appLE U (j ⁻¹ᵁ U) le_rfl =
    (j.resLE U (j ⁻¹ᵁ U) le_rfl).appTop ≫ (j ⁻¹ᵁ U).topIso.hom at H
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at H
  apply (cancel_mono (j ⁻¹ᵁ U).topIso.hom).mp
  simpa -congrConsts only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using H

lemma restriction_principal (_p : X ⟶ Spec (CommRingCat.of ℂ))
    (I : X.IdealSheafData) (U : X.affineOpens) (r : Γ(U.1.toScheme,⊤))
    (hI : I.ideal U = Ideal.span {U.1.topIso.hom r}) :
    (I.subschemeι ∣_ U.1).ker.ideal ⟨⊤,isAffineOpen_top U.1.toScheme⟩ =
      Ideal.span {r} := by
  ext z
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  change (I.subschemeι ∣_ U.1).appTop z = 0 ↔ z ∈ Ideal.span {r}
  have hz : (I.subschemeι ∣_ U.1).appTop z = 0 ↔
      U.1.topIso.hom z ∈ I.ideal U := by
    rw [← chart_topIso_naturality]
    simp -congrConsts only [CommRingCat.comp_apply]
    rw [← I.ker_subschemeι_app U]
    change (I.subschemeι ⁻¹ᵁ U.1).topIso.inv
      (I.subschemeι.app U.1 (U.1.topIso.hom z)) = 0 ↔
      I.subschemeι.app U.1 (U.1.topIso.hom z) = 0
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (I.subschemeι ⁻¹ᵁ U.1).topIso.inv).injective
  rw [hz,hI,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.inv a,?_⟩
    have h := congrArg U.1.topIso.inv ha
    simpa -congrConsts only [map_mul,U.1.topIso.hom_inv_id_apply] using h
  · rintro ⟨a,ha⟩
    refine ⟨U.1.topIso.hom a,?_⟩
    simpa -congrConsts only [map_mul] using congrArg U.1.topIso.hom ha

theorem exact (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :
    ∃ hz : φ ≫ LineClosedUnit.map I.subschemeι N = 0,
      (ShortComplex.mk φ (LineClosedUnit.map I.subschemeι N) hz).ShortExact := by
  have local_exact (U : X.affineOpens)
      (e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
      (hI : I.ideal U = Ideal.span {U.1.topIso.hom
        (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))}) :=
    PrincipalSequence.exact (I.subschemeι ∣_ U.1)
      (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
      (restriction_principal p I U _ hI)
  have hz : φ ≫ LineClosedUnit.map I.subschemeι N = 0 := by
    apply PiExponent.CoherentTwist.eq_zero_of_local
    intro x
    obtain ⟨U,hx,e,d,hI⟩ := heq x
    obtain ⟨hzero,hex⟩ := local_exact U e d hI
    refine ⟨U.1,hx,?_⟩
    apply (cancel_epi e.inv).mp
    apply (cancel_mono (LineClosedUnit.frame I.subschemeι N U.1 d).hom).mp
    rw [Functor.map_comp,comp_zero,zero_comp]
    rw [Category.assoc,Category.assoc]
    rw [← d.hom_inv_id_assoc ((Scheme.Modules.restrictFunctor U.1.ι).map
      (LineClosedUnit.map I.subschemeι N))]
    simp -congrConsts only [Category.assoc]
    rw [LineClosedUnit.framed_map]
    simpa -congrConsts only [Category.assoc] using! hzero
  refine ⟨hz,{ exact := ?_, epi_g := LineClosedUnit.epi _ _ }⟩
  apply PiExponent.CoherentTwist.exact_of_local
  intro x
  obtain ⟨U,hx,e,d,hI⟩ := heq x
  obtain ⟨hzero,hex⟩ := local_exact U e d hI
  refine ⟨U.1,hx,?_⟩
  let S := (ShortComplex.mk φ (LineClosedUnit.map I.subschemeι N) hz).map
    (Scheme.Modules.restrictFunctor U.1.ι)
  let T := ShortComplex.mk (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom)
    (IdealModule.structureMap (I.subschemeι ∣_ U.1)) hzero
  let ee : S ≅ T := ShortComplex.isoMk e d (LineClosedUnit.frame I.subschemeι N U.1 d)
    (by
      change e.hom ≫ e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom = _
      exact e.hom_inv_id_assoc _) (by
      change d.hom ≫ IdealModule.structureMap (I.subschemeι ∣_ U.1) =
        (Scheme.Modules.restrictFunctor U.1.ι).map (LineClosedUnit.map I.subschemeι N) ≫ _
      rw [← LineClosedUnit.framed_map I.subschemeι N U.1 d]
      exact d.hom_inv_id_assoc _)
  exact ShortComplex.exact_of_iso ee.symm hex.exact

end
end PiExponentSeshadri.CartierSequence

end OAI

end Source042_016

-- Source: OAI.NumberTheory.PiExponent.Cohomology.CartierEulerDifference
section Source042_017


namespace OAI

namespace PiExponent.NumericalAmpleness

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames


variable {X : Scheme.{0}}

theorem eulerCharacteristic_eq_pred_of_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d : ℕ)
    (hzero : ∀ z : cohomology M d, z = 0) :
    eulerCharacteristic p d M = eulerCharacteristic p (d-1) M := by
  have : Subsingleton (cohomology M d) :=
    ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  have hdim : cohomologyDimension p M d = 0 := by
    let := Module.compHom (cohomology M d) (baseScalars p)
    exact Module.finrank_zero_of_subsingleton
  cases d with
  | zero => rfl
  | succ d =>
    simp -congrConsts only [Nat.add_sub_cancel, eulerCharacteristic, Finset.sum_range_succ,
      hdim, Nat.cast_zero, mul_zero, add_zero]

theorem cartier_euler_difference
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e' : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ e'.hom))})
    (d : ℕ)
    (hfiniteM : ∀ q ≤ d, letI := Module.compHom (cohomology M.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology M.sheaf q))
    (hfiniteN : ∀ q ≤ d, letI := Module.compHom (cohomology N.sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q)
        (baseScalars (I.subschemeι ≫ p))
      FiniteDimensional ℂ (cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q))
    (hzeroM : ∀ z : cohomology M.sheaf (d+1), z = 0)
    (hzeroRestricted : ∀ z : cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) d,
      z = 0) :
    eulerCharacteristic p d N.sheaf - eulerCharacteristic p d M.sheaf =
      eulerCharacteristic (I.subschemeι ≫ p) (d-1)
        ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) := by
  obtain ⟨hz,hS⟩ := PiExponentSeshadri.CartierSequence.exact p M N φ I heq
  have : Subsingleton (cohomology M.sheaf (d+1)) :=
    ⟨fun a b => (hzeroM a).trans (hzeroM b).symm⟩
  have hfinitePushforward (q : ℕ) (hq : q ≤ d) :
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) q) (baseScalars p)
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) q) := by
    let := Module.compHom
      (cohomology ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q)
      (baseScalars (I.subschemeι ≫ p))
    let := Module.compHom
      (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj
        ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) q) (baseScalars p)
    have := hfiniteRestricted q hq
    let e := ClosedImmersionSerreTransfer.cohomologyLinearEquiv I.subschemeι p
      ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) q
    exact FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hEuler := eulerCharacteristic_add p hS d hfiniteM hfiniteN hfinitePushforward
  change eulerCharacteristic p d N.sheaf = eulerCharacteristic p d M.sheaf +
    eulerCharacteristic p d ((Scheme.Modules.pushforward I.subschemeι).obj
      ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) at hEuler
  rw [ClosedImmersionSerreTransfer.euler_pushforward,
    eulerCharacteristic_eq_pred_of_cohomology_zero (I.subschemeι ≫ p)
      ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf) d hzeroRestricted] at hEuler
  exact sub_eq_iff_eq_add.mpr (by simpa -congrConsts only [add_comm] using hEuler)

end
end PiExponent.NumericalAmpleness

end OAI

end Source042_017

end OpenProofs.Lib.PiExponentImported
