import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import OpenProofs.Lib.KoetheCommonZero

/-! Elementary ingredients of the graded hyperplane argument. -/

namespace OpenProofs.Lib.KoetheHyperplane

section Relation

open MvPolynomial
variable {F ι : Type*} [Field F]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A nonzero homogeneous relation can be chosen whenever the homogeneous
ideal of relations is nonzero. -/
theorem homogeneous_relation {I : Ideal (MvPolynomial ι F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule ι F)) (hne : I ≠ ⊥) :
    ∃ d : ℕ, ∃ g ∈ I, g ≠ 0 ∧ g.IsHomogeneous d := by
  classical
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_contra! h
  apply hf0
  rw [← sum_homogeneousComponent f]
  apply Finset.sum_eq_zero
  intro n _
  by_contra hh
  exact h n _ (homogeneousComponent_mem_of_mem hI hf n) hh (homogeneousComponent_isHomogeneous _ _)

/-- Pick a direction for the linear change of generators, with a prescribed
coordinate invertible. The product with that variable is a nonzero polynomial. -/
theorem regular_direction [Infinite F] {g : MvPolynomial ι F} (hg : g ≠ 0) (i : ι) :
    ∃ c : ι → F, c i ≠ 0 ∧ eval c g ≠ 0 := by
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := F) i) hg
  apply MvPolynomial.funext
  intro c
  by_cases hc : c i = 0 <;> simp [hc, h]

end Relation

section LinearChange

open MvPolynomial
open scoped Polynomial
variable {F A ι : Type*} [Field F] [CommRing A] [Algebra F A]

private theorem bounded_product (u : Finset ι) (p : ι → A[X]) (d : ι → ℕ)
    (h : ∀ i ∈ u, (p i).natDegree ≤ d i) :
    (∏ i ∈ u, p i).natDegree ≤ ∑ i ∈ u, d i ∧
      (∏ i ∈ u, p i).coeff (∑ i ∈ u, d i) = ∏ i ∈ u, (p i).coeff (d i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hd,hc⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hp := h i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hd),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hp hd).trans (by rw [hc])⟩

/-- Restrict a homogeneous polynomial of degree d to an affine line. Its
coefficient of degree d is its value on the direction of the line. -/
theorem top_coefficient_on_line {g : MvPolynomial ι F} {d : ℕ} (hg : g.IsHomogeneous d)
    (p : ι → A[X]) (c : ι → F) (hp : ∀ i, (p i).natDegree ≤ 1)
    (hc : ∀ i, (p i).coeff 1 = algebraMap F A (c i)) :
    (aeval p g).natDegree ≤ d ∧ (aeval p g).coeff d = algebraMap F A (eval c g) := by
  classical
  have piece (w : ι →₀ ℕ) (hw : w ∈ g.support) :
      (∏ i ∈ w.support, p i ^ w i).natDegree ≤ d ∧
      (∏ i ∈ w.support, p i ^ w i).coeff d =
        ∏ i ∈ w.support, algebraMap F A (c i) ^ w i := by
    rw [hg.degree_eq_sum_deg_support hw]
    obtain ⟨hd,he⟩ := bounded_product w.support (fun i => p i ^ w i) (fun i => w i)
      (fun i _ => by simpa using Polynomial.natDegree_pow_le_of_le (w i) (hp i))
    refine ⟨hd,he.trans (Finset.prod_congr rfl fun i _ => ?_)⟩
    simpa [hc] using (Polynomial.coeff_pow_of_natDegree_le (m := w i) (hp i))
  conv_lhs => rw [← g.support_sum_monomial_coeff]
  constructor
  · rw [map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro w hw
    rw [aeval_monomial]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (piece w hw).1
  · conv in aeval p g => rw [← g.support_sum_monomial_coeff]
    conv in eval c g => rw [← g.support_sum_monomial_coeff]
    simp only [map_sum, Polynomial.finsetSum_coeff, aeval_monomial, eval_monomial,
      Finsupp.prod, map_mul, map_prod, map_pow]
    apply Finset.sum_congr rfl
    intro w hw
    change (Polynomial.C _ * _).coeff d = _
    rw [Polynomial.coeff_C_mul, (piece w hw).2]

/-- The line relation at a regular direction gives integrality of its parameter
over the algebra containing the constant terms of the line. -/
theorem integral_line_parameter {S B : Type*} [CommRing S] [CommRing B]
    [Algebra F B] [Algebra B S] [Algebra F S] [IsScalarTower F B S]
    {g : MvPolynomial ι F} {d : ℕ} (hg : g.IsHomogeneous d)
    (b : ι → B) (c : ι → F) (z : S) (hc : eval c g ≠ 0)
    (hrel : aeval (fun i => algebraMap B S (b i) + algebraMap F S (c i) * z) g = 0) :
    IsIntegral B z := by
  let p (i : ι) : B[X] := Polynomial.C (b i) + Polynomial.C (algebraMap F B (c i)) * Polynomial.X
  have hp (i : ι) : (p i).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  have hcoeff (i : ι) : (p i).coeff 1 = algebraMap F B (c i) := by
    simp [p]
  obtain ⟨hd,hl⟩ := top_coefficient_on_line hg p c hp hcoeff
  let a := eval c g
  let u := Polynomial.C (algebraMap F B a⁻¹) * aeval p g
  have hm : u.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
      ((Polynomial.natDegree_C_mul_le _ _).trans hd)
    rw [Polynomial.coeff_C_mul,hl,← map_mul,inv_mul_cancel₀ hc,map_one]
  refine ⟨u,hm,?_⟩
  have eqn : ((Polynomial.aeval z).restrictScalars F).comp (aeval p) =
      aeval (fun i => algebraMap B S (b i) + algebraMap F S (c i) * z) := by
    ext i
    simp [p,← IsScalarTower.algebraMap_apply F B S]
  have he := DFunLike.congr_fun eqn g
  change Polynomial.aeval z (aeval p g) = _ at he
  change Polynomial.aeval z (Polynomial.C _ * aeval p g) = 0
  rw [map_mul,he,hrel,mul_zero]

end LinearChange

section Normalize

open MvPolynomial
variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
variable (𝒜 : ℕ → Submodule F A) [GradedAlgebra 𝒜]

private theorem eval_in_degree {ι : Type*} {d : ℕ} {g : MvPolynomial ι F}
    (hg : g.IsHomogeneous d) {x : ι → A} (hx : ∀ i, x i ∈ 𝒜 1) :
    aeval x g ∈ 𝒜 d := by
  classical
  rw [← g.support_sum_monomial_coeff,map_sum]
  apply (𝒜 d).sum_mem
  intro w hw
  rw [aeval_monomial,← Algebra.smul_def]
  apply (𝒜 d).smul_mem
  rw [hg.degree_eq_sum_deg_support hw]
  simpa [Finsupp.prod] using SetLike.prod_pow_mem_graded 𝒜 (fun _ => 1) x w
    (F := w.support) (fun i _ => hx i)

private theorem graded_relation {ι : Type*} {x : ι → A} (hx : ∀ i, x i ∈ 𝒜 1)
    (hdep : ¬ AlgebraicIndependent F x) :
    ∃ d : ℕ, ∃ g : MvPolynomial ι F, g.IsHomogeneous d ∧ g ≠ 0 ∧ aeval x g = 0 := by
  classical
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨f,hf,hne⟩ := hdep
  let z := fun i => aeval x (homogeneousComponent i f)
  have hz (i : ℕ) : z i ∈ 𝒜 i :=
    eval_in_degree 𝒜 (homogeneousComponent_isHomogeneous i f) hx
  have hsum : ∑ i ∈ Finset.range (f.totalDegree+1), z i = 0 := by
    simpa only [z,← map_sum,sum_homogeneousComponent] using hf
  obtain ⟨d,hd,hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i ∈ Finset.range (f.totalDegree+1), homogeneousComponent i f ≠ 0 by
      simpa only [sum_homogeneousComponent] using hne)
  refine ⟨d,homogeneousComponent d f,homogeneousComponent_isHomogeneous _ _,hg,?_⟩
  have he := congrArg (GradedRing.proj 𝒜 d) hsum
  rw [map_sum,map_zero, Finset.sum_eq_single_of_mem d hd] at he
  · simpa only [GradedRing.proj_apply,DirectSum.decompose_of_mem_same 𝒜 (hz d)] using he
  · intro j _ hj
    exact DirectSum.decompose_of_mem_ne 𝒜 (hz j) hj

private theorem switch_generators {ι : Type*} (x : ι → A) (B : Subalgebra F A)
    (hx : ∀ i, IsIntegral B (x i))
    (hall : Algebra.IsIntegral (Algebra.adjoin F (Set.range x)) A) : Algebra.IsIntegral B A := by
  let C := Algebra.adjoin F (Set.range x)
  let T := Algebra.adjoin B (Set.range x)
  have hCT : C ≤ T.restrictScalars F := by
    apply Algebra.adjoin_le
    intro a ha
    change a ∈ Algebra.adjoin B (Set.range x)
    exact Algebra.subset_adjoin ha
  let : Algebra C T := (Subalgebra.inclusion hCT).toRingHom.toAlgebra
  have : IsScalarTower C T A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral C A := hall
  have : Algebra.IsIntegral T A := Algebra.IsIntegral.tower_top (R := C) (S := T) (T := A)
  have : Algebra.IsIntegral B T := Algebra.IsIntegral.adjoin (by rintro _ ⟨i,rfl⟩; exact hx i)
  exact Algebra.IsIntegral.trans T

/-- Graded Noether normalization over an infinite field, with normalizing
parameters in degree one. It suffices that the algebra is integral over
the finitely many degree-one elements initially supplied. -/
theorem normalize_linear [Nontrivial A] [Infinite F] {n : ℕ} (x : Fin n → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (hall : Algebra.IsIntegral (Algebra.adjoin F (Set.range x)) A) :
    ∃ t : ℕ, ∃ y : Fin t → A, (∀ i, y i ∈ 𝒜 1) ∧ AlgebraicIndependent F y ∧
      Algebra.IsIntegral (Algebra.adjoin F (Set.range y)) A := by
  classical
  induction n with
  | zero => exact ⟨0,x,hx,algebraicIndependent_empty_type_iff.mpr (algebraMap F A).injective, hall⟩
  | succ n ih =>
    by_cases hi : AlgebraicIndependent F x
    · exact ⟨n+1,x,hx,hi,hall⟩
    obtain ⟨d,g,hg,hne,hr⟩ := graded_relation 𝒜 hx hi
    obtain ⟨c,hc0,hc⟩ := regular_direction hne 0
    let z := (c 0)⁻¹ • x 0
    let y := fun i : Fin n => x i.succ - c i.succ • z
    have hy (i : Fin n) : y i ∈ 𝒜 1 :=
      (𝒜 1).sub_mem (hx i.succ) ((𝒜 1).smul_mem _ ((𝒜 1).smul_mem _ (hx 0)))
    let B := Algebra.adjoin F (Set.range y)
    let b : Fin (n+1) → B := Fin.cons 0 (fun i => ⟨y i,Algebra.subset_adjoin ⟨i,rfl⟩⟩)
    have he (i : Fin (n+1)) : algebraMap B A (b i) + algebraMap F A (c i) * z = x i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · change 0 + algebraMap F A (c 0) * ((c 0)⁻¹ • x 0) = _
        rw [zero_add,← Algebra.smul_def,smul_smul,mul_inv_cancel₀ hc0,one_smul]
      · change (x j.succ - c j.succ • z) + algebraMap F A (c j.succ) * z = _
        rw [← Algebra.smul_def,sub_add_cancel]
    have hz : IsIntegral B z := integral_line_parameter hg b c z hc (by simpa only [he] using hr)
    apply ih y hy (switch_generators x B (fun i => ?_) hall)
    rw [← he i]
    apply isIntegral_algebraMap.add
    apply IsIntegral.mul _ hz
    rw [IsScalarTower.algebraMap_apply F B A]
    exact isIntegral_algebraMap

private theorem regular_relation {n : ℕ} {x : Fin (n+1) → A} [IsDomain A]
    (hx : ∀ i, x i ∈ 𝒜 1) (h0 : x 0 ≠ 0) (hdep : ¬ AlgebraicIndependent F x) :
    ∃ d : ℕ, ∃ g : MvPolynomial (Fin (n+1)) F, g.IsHomogeneous d ∧
      aeval x g = 0 ∧ ((finSuccEquiv F n) g).coeff 0 ≠ 0 := by
  classical
  let rel (d : ℕ) := ∃ g : MvPolynomial (Fin (n+1)) F, g.IsHomogeneous d ∧ g ≠ 0 ∧ aeval x g = 0
  have ex : ∃ d, rel d := graded_relation 𝒜 hx hdep
  obtain ⟨g,hg,hn,hr⟩ := Nat.find_spec ex
  refine ⟨_,g,hg,hr,?_⟩
  intro he
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr he
  let v := (finSuccEquiv F n).symm q
  have hv : g = X 0 * v := (finSuccEquiv F n).injective (by
    simpa only [map_mul,finSuccEquiv_X_zero, v, AlgEquiv.apply_symm_apply] using hq)
  have hvn : v ≠ 0 := fun hz => hn (by simp [hv,hz])
  have hvr : aeval x v = 0 := by simpa only [hv,map_mul,aeval_X,mul_eq_zero,h0,false_or] using hr
  have hvdeg : ∀ w ∈ v.support, Finsupp.weight (1 : Fin (n+1) → ℕ) w + 1 = Nat.find ex := by
    intro w hw
    have coeffn : (X 0 * v).coeff (Finsupp.single 0 1 + w) ≠ 0 := by
      simpa using mem_support_iff.mp hw
    have h := hg (hv.symm ▸ coeffn)
    simpa [Finsupp.weight_single,add_comm] using h
  obtain ⟨w,hw⟩ := (MvPolynomial.support_nonempty.mpr hvn)
  have hp := hvdeg w hw
  apply Nat.find_min ex (m := Nat.find ex - 1) (by omega)
  refine ⟨v,fun m hm => ?_,hvn,hvr⟩
  have hh := hvdeg m (mem_support_iff.mpr hm)
  omega

/-- Keep one nonzero linear form as the first normalizing parameter.
A least-degree relation cannot have that variable as a factor. -/
theorem normalize_with_parameter [IsDomain A] [Infinite F] {n : ℕ}
    (x : Fin (n+1) → A) (hx : ∀ i, x i ∈ 𝒜 1) (hx0 : x 0 ≠ 0)
    (hall : Algebra.IsIntegral (Algebra.adjoin F (Set.range x)) A) :
    ∃ t : ℕ, ∃ y : Fin (t+1) → A, y 0 = x 0 ∧ (∀ i, y i ∈ 𝒜 1) ∧
      AlgebraicIndependent F y ∧ Algebra.IsIntegral (Algebra.adjoin F (Set.range y)) A := by
  classical
  induction n with
  | zero =>
    refine ⟨0,x,rfl,hx,?_,hall⟩
    by_contra h
    obtain ⟨d,g,hg,hr,hc⟩ := regular_relation 𝒜 hx hx0 h
    have hcoeff : g.coeff 0 ≠ 0 := by
      let a := ((finSuccEquiv F 0) g).coeff 0
      have h₀ : a.coeff 0 ≠ 0 := fun hz => hc (by change a = 0; exact (eq_C_of_isEmpty a).trans (by rw [hz,map_zero]))
      simpa [a,finSuccEquiv_coeff_coeff,show Finsupp.cons 0 (0 : Fin 0 →₀ ℕ) = 0 by ext i; fin_cases i; rfl] using h₀
    have hd : d = 0 := by simpa using (hg hcoeff).symm
    have hC := totalDegree_eq_zero_iff_eq_C.mp
      (le_zero_iff.mp (hd ▸ hg.totalDegree_le))
    rw [hC,aeval_C] at hr
    exact hcoeff ((algebraMap F A).injective (hr.trans (map_zero _).symm))
  | succ n ih =>
    by_cases hi : AlgebraicIndependent F x
    · exact ⟨n+1,x,rfl,hx,hi,hall⟩
    obtain ⟨d,g,hg,hr,hn⟩ := regular_relation 𝒜 hx hx0 hi
    obtain ⟨c,hc0,hc⟩ := regular_direction hn 0
    let v : Fin ((n+1)+1) → F := Fin.cons 0 c
    have hd : eval v g ≠ 0 := by
      have he := eval_polynomial_eval_finSuccEquiv (x := c) g 0
      have e : (fun i => Fin.cases 0 c i) = v := funext (Fin.cases rfl (fun _ => rfl))
      simpa only [map_zero,e] using (show eval (Fin.cases (eval c 0) c) g ≠ 0 from
        he ▸ (by simpa only [← Polynomial.coeff_zero_eq_eval_zero] using hc))
    let z := (c 0)⁻¹ • x (Fin.succ 0)
    let y : Fin (n+1) → A := Fin.cons (x 0)
      (fun i : Fin n => x i.succ.succ - c i.succ • z)
    have hy (i : Fin (n+1)) : y i ∈ 𝒜 1 := by
      refine Fin.cases (hx 0) (fun j => ?_) i
      exact (𝒜 1).sub_mem (hx _) ((𝒜 1).smul_mem _ ((𝒜 1).smul_mem _ (hx _)))
    let B := Algebra.adjoin F (Set.range y)
    let incl (i : Fin (n+1)) : B := ⟨y i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
    let b : Fin ((n+1)+1) → B := Fin.cons (incl 0) (Fin.cons 0 (fun i => incl i.succ))
    have he (i : Fin ((n+1)+1)) : algebraMap B A (b i) + algebraMap F A (v i) * z = x i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · change x 0 + algebraMap F A 0 * z = x 0
        simp
      · refine Fin.cases ?_ (fun k => ?_) j
        · change 0 + algebraMap F A (c 0) * ((c 0)⁻¹ • x (Fin.succ 0)) = _
          rw [zero_add,← Algebra.smul_def,smul_smul,mul_inv_cancel₀ hc0,one_smul]
        · change (x k.succ.succ - c k.succ • z) + algebraMap F A (c k.succ) * z = _
          rw [← Algebra.smul_def,sub_add_cancel]
    have hz : IsIntegral B z := integral_line_parameter hg b v z hd (by simpa only [he] using hr)
    apply ih y hy hx0 (switch_generators x B (fun i => ?_) hall)
    rw [← he i]
    apply isIntegral_algebraMap.add
    apply IsIntegral.mul _ hz
    rw [IsScalarTower.algebraMap_apply F B A]
    exact isIntegral_algebraMap

end Normalize

section Grading

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Graded Nakayama for a single degree-one element. A homogeneous additive
subgroup stable under multiplication by g equals the ring if it surjects
modulo g. This applies to the span of lifted module generators. -/
theorem lift_span_mod_linear (U : AddSubgroup A) {g : A} (hg : g ∈ 𝒜 1)
    (hstable : ∀ x ∈ U, x*g ∈ U)
    (hproj : ∀ n x, x ∈ U → GradedRing.proj 𝒜 n x ∈ U)
    (hmod : ∀ x, ∃ u ∈ U, ∃ z : A, x = u + z*g) : U = ⊤ := by
  classical
  have homogeneous (n : ℕ) : ∀ x ∈ 𝒜 n, x ∈ U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      obtain ⟨u,hu,z,he⟩ := hmod x
      have hr := congrArg (GradedRing.proj 𝒜 n) he
      rw [map_add, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx] at hr
      rw [hr]
      apply U.add_mem (hproj n u hu)
      rw [← DirectSum.sum_support_decompose 𝒜 z, Finset.sum_mul, map_sum]
      apply U.sum_mem
      intro k _
      let v : A := DirectSum.decompose 𝒜 z k
      have hv : v ∈ 𝒜 k := SetLike.coe_mem _
      have hvg : v*g ∈ 𝒜 (k+1) := SetLike.GradedMul.mul_mem hv hg
      change (DirectSum.decompose 𝒜 (v*g) n : A) ∈ U
      by_cases hk : k+1 = n
      · subst n
        rw [DirectSum.decompose_of_mem_same 𝒜 hvg]
        exact hstable v (ih k (by omega) v hv)
      · rw [DirectSum.decompose_of_mem_ne 𝒜 hvg hk]
        exact U.zero_mem
  apply top_unique
  intro x _
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  exact U.sum_mem fun n _ => homogeneous n _ (SetLike.coe_mem _)

/-- Lying over followed by taking the homogeneous core gives a homogeneous
prime which contracts to zero on the normalizing subring. -/
theorem homogeneous_prime_over_zero {B : Type*} [CommRing B] [IsDomain B]
    [Algebra B A] [Algebra.IsIntegral B A] (hinj : Function.Injective (algebraMap B A)) :
    ∃ P : Ideal A, P.IsHomogeneous 𝒜 ∧ P.IsPrime ∧ P.comap (algebraMap B A) = ⊥ := by
  obtain ⟨J,_,hJ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal B) (⊥ : Ideal A) (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj])
  refine ⟨(J.homogeneousCore 𝒜).toIdeal, (J.homogeneousCore 𝒜).isHomogeneous,
    hJ.homogeneousCore, le_antisymm ?_ bot_le⟩
  exact (Ideal.comap_mono (J.toIdeal_homogeneousCore_le 𝒜)).trans hc.le

end Grading

section Cut

open MvPolynomial
variable {F A : Type} [Field F] [Infinite F] [CommRing A] [IsDomain A] [Algebra F A]
variable (𝒜 : ℕ → Submodule F A) [GradedAlgebra 𝒜]

/-- Cutting by a prescribed nonzero linear form costs at most one parameter.
The surviving independent elements are linear and the output prime is homogeneous. -/
theorem linear_cut {n : ℕ} (x : Fin (n+1) → A) (hx : ∀ i, x i ∈ 𝒜 1) (hx0 : x 0 ≠ 0)
    (hall : Algebra.IsIntegral (Algebra.adjoin F (Set.range x)) A) :
    ∃ (P : Ideal A) (t : ℕ) (z : Fin t → A), P.IsPrime ∧ P.IsHomogeneous 𝒜 ∧ x 0 ∈ P ∧
      (∀ i, z i ∈ 𝒜 1) ∧ AlgebraicIndependent F (fun i => Ideal.Quotient.mk P (z i)) ∧
      Algebra.trdeg F A ≤ (t+1 : ℕ) := by
  classical
  obtain ⟨t,y,hy0,hy,hi,hint⟩ := normalize_with_parameter 𝒜 x hx hx0 hall
  let B := Algebra.adjoin F (Set.range y)
  let cut : MvPolynomial (Fin (t+1)) F →ₐ[F] MvPolynomial (Fin t) F := aeval (Fin.cons 0 X)
  let φ := cut.comp hi.aevalEquiv.symm.toAlgHom
  let T := RingHom.ker φ.toRingHom
  have : T.IsPrime := RingHom.ker_isPrime _
  have : Algebra.IsIntegral B A := hint
  obtain ⟨J,hJ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := A) T (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (Subtype.val_injective)]; exact bot_le)
  let P := (J.homogeneousCore 𝒜).toIdeal
  have hmem (p : MvPolynomial (Fin (t+1)) F) : aeval y p ∈ J ↔ cut p = 0 := by
    change hi.aevalEquiv p ∈ J.comap (algebraMap B A) ↔ _
    rw [hc]
    change cut (hi.aevalEquiv.symm (hi.aevalEquiv p)) = 0 ↔ _
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨P,t,fun i => y i.succ,hJ.homogeneousCore, (J.homogeneousCore 𝒜).isHomogeneous,
    ?_,fun i => hy _,?_,?_⟩
  · rw [← hy0]
    apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨1,hy 0⟩
    simpa only [aeval_X] using (hmem (X 0)).mpr (by simp [cut])
  · rw [algebraicIndependent_iff]
    intro p hp
    let q := rename Fin.succ p
    have ha : aeval y q = aeval (fun i => y i.succ) p := aeval_rename _ _ _
    have hP : aeval y q ∈ P := by
      rw [ha,← Ideal.Quotient.eq_zero_iff_mem]
      exact (comp_aeval_apply (fun i : Fin t => y i.succ) (Ideal.Quotient.mkₐ F P) p).trans hp
    have he := (hmem q).mp (J.toIdeal_homogeneousCore_le 𝒜 hP)
    change aeval (Fin.cons 0 X) (rename Fin.succ p) = 0 at he
    rw [aeval_rename] at he
    change aeval X p = 0 at he
    rwa [aeval_X_left_apply] at he
  · have hcard := (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (Set.range y)).trans
      (Cardinal.mk_range_le (f := y))
    simpa using hcard

end Cut

end OpenProofs.Lib.KoetheHyperplane
