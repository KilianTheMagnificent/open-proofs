import Mathlib
import FormalConjectures.Arxiv.«1102.4662».AtiyahSutcliffe

/-!
# The first Atiyah–Sutcliffe conjecture is false

Clean-room disproof of `AtiyahSutcliffe.conjecture_one`: an explicit one-parameter family of
`92` coplanar points (`60 + 30` points on an axis and two off-axis points) contains a
configuration whose Atiyah polynomials are linearly dependent.  The mathematical idea
(two clusters on an axis plus two off-axis points, reduction to a `2 × 2` determinant, sign
change) follows J. Eickhoff, *Singular Atiyah Configurations*, arXiv:2610.33090 (case `m = 1`);
the concrete all-rational endpoint, the functional/dimension-count reduction and the exact
kernel computation are specific to this file.
-/

set_option autoImplicit false

namespace OpenProofs.AtiyahSingular

open Polynomial AtiyahSutcliffe

noncomputable section

/-- Half-angle slope of the planar direction `(w, δ)` (transverse `w`, height `δ`). -/
def halfSlope (δ w : ℝ) : ℝ := w / (δ + Real.sqrt (δ ^ 2 + w ^ 2))

lemma slope_zero (δ : ℝ) : halfSlope δ 0 = 0 := by simp [halfSlope]

lemma slope_neg (δ w : ℝ) : halfSlope δ (-w) = -halfSlope δ w := by simp [halfSlope, neg_div]

/-- Coefficients `(c₀, c₁)` of the normalised factor `c₀ + c₁ X`. -/
def coef (δ w : ℝ) : ℝ × ℝ := if 0 < δ then (-halfSlope δ w, 1) else (1, halfSlope (-δ) (-w))

/-- Normalised linear factor attached to a displacement `(w, δ)`. -/
def fac (δ w : ℝ) : ℝ[X] := C (coef δ w).1 + C (coef δ w).2 * X

/-- Planar point: transverse coordinate `w` (axis `e₀`), height `h` (axis `e₂`). -/
def pt (w h : ℝ) : Point := !₂[w, 0, h]

lemma norm_planar (v : Point) (h1 : v 1 = 0) : ‖v‖ = Real.sqrt (v 2 ^ 2 + v 0 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [h1, add_comm]

/-- The nonzero scalar relating the upstream factor to the normalised one. -/
def kap (v : Point) : ℂ :=
  if 0 < v 2 then (if v 0 = 0 then 1 else ((v 0 / (‖v‖ - v 2) : ℝ) : ℂ)) else -1

lemma hom_fac (c0 c1 : ℝ) :
    ((C c0 + C c1 * X : ℝ[X]).map (algebraMap ℝ ℂ)).homogenize 1 =
      MvPolynomial.C (c0 : ℂ) * MvPolynomial.X 1 + MvPolynomial.C (c1 : ℂ) * MvPolynomial.X 0 := by
  simp [homogenize_X]

lemma lf_eq (p q κ c0 c1 : ℂ) (h0 : κ * c1 = p) (h1 : κ * c0 = -q) :
    linearFactor (p, q) =
      MvPolynomial.C κ * (MvPolynomial.C c0 * MvPolynomial.X 1 + MvPolynomial.C c1 * MvPolynomial.X 0) := by
  have hq : q = -(κ * c0) := by rw [h1, neg_neg]
  rw [linearFactor, ← h0, hq]
  simp only [map_mul, map_neg]
  ring

lemma lift_fac (v : Point) (h1 : v 1 = 0) (h2 : v 2 ≠ 0) :
    kap v ≠ 0 ∧ linearFactor (directionLift v) =
      MvPolynomial.C (kap v) * ((fac (v 2) (v 0)).map (algebraMap ℝ ℂ)).homogenize 1 := by
  have hn := norm_planar v h1
  have hsq : Real.sqrt (v 2 ^ 2 + v 0 ^ 2) ^ 2 = v 2 ^ 2 + v 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (v 2 ^ 2 + v 0 ^ 2) := Real.sqrt_nonneg _
  rw [fac, hom_fac]
  by_cases hpos : 0 < v 2
  · by_cases hw : v 0 = 0
    · have hz : ‖v‖ - v 2 = 0 := by
        rw [hn, hw]; simp [Real.sqrt_sq hpos.le]
      have hk : kap v = 1 := by simp [kap, hpos, hw]
      refine ⟨by rw [hk]; exact one_ne_zero, ?_⟩
      rw [hk, directionLift, if_pos hz]
      exact lf_eq _ _ _ _ _ (by simp [coef, hpos]) (by simp [coef, hpos, hw, slope_zero])
    · have hlt : v 2 < Real.sqrt (v 2 ^ 2 + v 0 ^ 2) := by
        rw [Real.lt_sqrt hpos.le]
        have : 0 < v 0 ^ 2 := by positivity
        linarith
      have h3 : Real.sqrt (v 2 ^ 2 + v 0 ^ 2) - v 2 ≠ 0 := (sub_pos.mpr hlt).ne'
      have hz : ‖v‖ - v 2 ≠ 0 := by rw [hn]; exact h3
      have hkv : kap v = ((v 0 / (‖v‖ - v 2) : ℝ) : ℂ) := by simp [kap, hpos, hw]
      have hks : (v 0 / (‖v‖ - v 2)) * halfSlope (v 2) (v 0) = 1 := by
        rw [hn, halfSlope]
        have h4 : v 2 + Real.sqrt (v 2 ^ 2 + v 0 ^ 2) ≠ 0 := by positivity
        field_simp
        nlinarith [hsq]
      refine ⟨by rw [hkv]; exact Complex.ofReal_ne_zero.mpr (div_ne_zero hw hz), ?_⟩
      rw [hkv, directionLift, if_neg hz]
      refine lf_eq _ _ _ _ _ ?_ ?_
      · simp [coef, hpos, h1]
      · simp only [coef, hpos, if_true]
        rw [← Complex.ofReal_mul, mul_neg, hks]
        simp
  · have hneg : v 2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h2
    have h3 : 0 < Real.sqrt (v 2 ^ 2 + v 0 ^ 2) - v 2 := by linarith
    have hz : ‖v‖ - v 2 ≠ 0 := by rw [hn]; exact h3.ne'
    have hkv : kap v = -1 := by simp [kap, hpos]
    refine ⟨by rw [hkv]; simp, ?_⟩
    rw [hkv, directionLift, if_neg hz]
    refine lf_eq _ _ _ _ _ ?_ ?_
    · have hs : halfSlope (-v 2) (-v 0) = -(v 0 / (‖v‖ - v 2)) := by
        rw [halfSlope, hn, neg_sq, neg_sq, neg_div]
        congr 2
        ring
      simp only [coef, hpos, if_false, hs, h1]
      push_cast
      ring
    · simp [coef, hpos]

section planar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w h : ι → ℝ)

/-- Normalised row polynomial of the point `i` (the factor for `l = i` is `1`). -/
def row (i : ι) : ℝ[X] := ∏ l, fac (h l - h i) (w l - w i)

lemma fac_self : fac 0 0 = 1 := by simp [fac, coef, halfSlope]

lemma natDegree_fac_le (δ W : ℝ) : (fac δ W).natDegree ≤ 1 := by
  unfold fac
  compute_degree

lemma row_eq_erase (i : ι) :
    row w h i = ∏ l ∈ Finset.univ.erase i, fac (h l - h i) (w l - w i) := by
  rw [row, Finset.prod_erase]
  simp [fac_self]

lemma natDegree_row_le (i : ι) : (row w h i).natDegree ≤ Fintype.card ι - 1 := by
  rw [row_eq_erase]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ l ∈ Finset.univ.erase i, (fac (h l - h i) (w l - w i)).natDegree
      ≤ ∑ l ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum (fun l _ => natDegree_fac_le _ _)
    _ = Fintype.card ι - 1 := by simp

/-- The upstream row of point `i`, indexed by an arbitrary finite type. -/
def upRow (i : ι) : MvPolynomial (Fin 2) ℂ :=
  ∏ l ∈ Finset.univ.erase i, linearFactor (directionLift (pt (w l) (h l) - pt (w i) (h i)))

lemma upRow_eq (hh : Function.Injective h) (i : ι) :
    ∃ K : ℂ, K ≠ 0 ∧ upRow w h i =
      MvPolynomial.C K * ((row w h i).map (algebraMap ℝ ℂ)).homogenize (Fintype.card ι - 1) := by
  have key : ∀ l ∈ Finset.univ.erase i,
      kap (pt (w l) (h l) - pt (w i) (h i)) ≠ 0 ∧
      linearFactor (directionLift (pt (w l) (h l) - pt (w i) (h i))) =
        MvPolynomial.C (kap (pt (w l) (h l) - pt (w i) (h i))) *
          ((fac (h l - h i) (w l - w i)).map (algebraMap ℝ ℂ)).homogenize 1 := by
    intro l hl
    have hne : h l - h i ≠ 0 := sub_ne_zero.mpr fun e => Finset.ne_of_mem_erase hl (hh e)
    have := lift_fac (pt (w l) (h l) - pt (w i) (h i)) (by simp [pt]) (by simpa [pt] using hne)
    simpa [pt] using this
  refine ⟨∏ l ∈ Finset.univ.erase i, kap (pt (w l) (h l) - pt (w i) (h i)),
    Finset.prod_ne_zero_iff.mpr fun l hl => (key l hl).1, ?_⟩
  have hcard : Fintype.card ι - 1 = ∑ _l ∈ Finset.univ.erase i, 1 := by simp
  rw [row_eq_erase, Polynomial.map_prod, hcard,
    homogenize_finsetProd (fun l _ => natDegree_map_le.trans (natDegree_fac_le _ _)),
    map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l hl => (key l hl).2

theorem not_li_upRow (hh : Function.Injective h) (hdep : ¬ LinearIndependent ℝ (row w h)) :
    ¬ LinearIndependent ℂ (upRow w h) := by
  rw [Fintype.not_linearIndependent_iff] at hdep ⊢
  obtain ⟨g, hg, i0, hi0⟩ := hdep
  choose K hK0 hK using upRow_eq w h hh
  refine ⟨fun i => (g i : ℂ) / K i, ?_, i0, div_ne_zero (Complex.ofReal_ne_zero.mpr hi0) (hK0 i0)⟩
  have h1 : ∀ i, ((g i : ℂ) / K i) • upRow w h i =
      ((g i • row w h i).map (algebraMap ℝ ℂ)).homogenize (Fintype.card ι - 1) := by
    intro i
    rw [hK i, Polynomial.map_smul, homogenize_smul, MvPolynomial.C_mul', smul_smul,
      div_mul_cancel₀ _ (hK0 i)]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← homogenize_finsetSum, ← Polynomial.map_sum, hg]
  simp

theorem exists_counterexample_of_dep (hh : Function.Injective h)
    (hdep : ¬ LinearIndependent ℝ (row w h)) :
    ∃ (n : ℕ) (x : Fin n → Point), Function.Injective x ∧
      ¬ LinearIndependent ℂ (pointPolynomial x) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => pt (w (e.symm k)) (h (e.symm k)), ?_, ?_⟩
  · intro k k' hkk
    have h2 := congrArg (fun v : Point => v 2) hkk
    simp only [pt] at h2
    exact e.symm.injective (hh (by simpa using h2))
  · have key : pointPolynomial (fun k => pt (w (e.symm k)) (h (e.symm k))) = upRow w h ∘ e.symm := by
      funext k
      simp only [pointPolynomial, upRow, Function.comp]
      exact Finset.prod_equiv e.symm (by simp) (fun _ _ => rfl)
    rw [key, linearIndependent_equiv]
    exact not_li_upRow w h hh hdep

end planar

/- ## Generic (ring-polymorphic) shift calculus -/

section generic

variable {K : Type*} [CommRing K]

/-- The adjoint of multiplication by `c₀ + c₁ X` on coefficient functionals. -/
def opT (c0 c1 : K) (v : ℕ → K) : ℕ → K := fun e => c0 * v e + c1 * v (e + 1)

def iterT (c0 c1 : ℕ → K) (m : ℕ) (v : ℕ → K) : ℕ → K :=
  Nat.rec (motive := fun _ => (ℕ → K) → (ℕ → K))
    (fun w => w) (fun k ih w => opT (c0 k) (c1 k) (ih w)) m v

@[simp] lemma iterT_zero (c0 c1 : ℕ → K) (v : ℕ → K) : iterT c0 c1 0 v = v := rfl

@[simp] lemma iterT_succ (c0 c1 : ℕ → K) (m : ℕ) (v : ℕ → K) :
    iterT c0 c1 (m + 1) v = opT (c0 m) (c1 m) (iterT c0 c1 m v) := rfl

/-- Two-step linear recursion state `(s k, s (k+1))`. -/
def rec2Pair (p q : ℕ → K) (s0 s1 : K) (k : ℕ) : K × K :=
  Nat.rec (motive := fun _ => K × K) (s0, s1)
    (fun j prev => (prev.2, p j * prev.2 - q j * prev.1)) k

/-- Two-step linear recursion `s (k+2) = p k * s (k+1) - q k * s k`. -/
def rec2 (p q : ℕ → K) (s0 s1 : K) (k : ℕ) : K := (rec2Pair p q s0 s1 k).1

@[simp] lemma rec2_zero (p q : ℕ → K) (s0 s1 : K) : rec2 p q s0 s1 0 = s0 := rfl

@[simp] lemma rec2_one (p q : ℕ → K) (s0 s1 : K) : rec2 p q s0 s1 1 = s1 := rfl

@[simp] lemma rec2_succ_succ (p q : ℕ → K) (s0 s1 : K) (k : ℕ) :
    rec2 p q s0 s1 (k + 2) = p k * rec2 p q s0 s1 (k + 1) - q k * rec2 p q s0 s1 k := rfl

/-- The functional sequence with `v a = c1`, `v (a+1) = c2`. -/
def vseq (a : ℕ) (al x y z : ℕ → K) (c1 c2 : K) (e : ℕ) : K :=
  if e < a then rec2 (fun k => al k + x k) (fun k => al k * x k) c2 c1 (a + 1 - e)
  else rec2 (fun k => y k + z k) (fun k => y k * z k) c1 c2 (e - a)

def valA (a b : ℕ) (al y : ℕ → K) (tau : K) (v : ℕ → K) : K :=
  opT 1 (-tau) (iterT (fun _ => 1) y b (iterT al (fun _ => 1) a v)) 0

def valB (a b : ℕ) (x z : ℕ → K) (tau : K) (v : ℕ → K) : K :=
  opT tau 1 (iterT (fun _ => 1) z b (iterT x (fun _ => 1) a v)) 0

def detAB (a b : ℕ) (al x y z : ℕ → K) (tau : K) : K :=
  valA a b al y tau (vseq a al x y z 1 0) * valB a b x z tau (vseq a al x y z 0 1)
    - valA a b al y tau (vseq a al x y z 0 1) * valB a b x z tau (vseq a al x y z 1 0)

/- ### list model (for kernel evaluation) -/

def opL (c0 c1 : K) (l : List K) : List K :=
  List.zipWith (fun p q => c0 * p + c1 * q) l l.tail

def iterL (c0 c1 : K) (m : ℕ) (l : List K) : List K :=
  Nat.rec (motive := fun _ => List K → List K)
    (fun x => x) (fun _ ih x => opL c0 c1 (ih x)) m l

@[simp] lemma iterL_zero (c0 c1 : K) (l : List K) : iterL c0 c1 0 l = l := rfl

@[simp] lemma iterL_succ (c0 c1 : K) (m : ℕ) (l : List K) :
    iterL c0 c1 (m + 1) l = opL c0 c1 (iterL c0 c1 m l) := rfl

lemma opL_map (c0 c1 : K) (f : ℕ → K) (m : ℕ) :
    opL c0 c1 ((List.range (m + 1)).map f) = (List.range m).map (opT c0 c1 f) := by
  apply List.ext_getElem
  · simp [opL]
  · intro i h1 h2
    simp [opL, opT]

lemma iterL_map (c0 c1 : K) (k m : ℕ) (f : ℕ → K) :
    iterL c0 c1 k ((List.range (m + k)).map f) =
      (List.range m).map (iterT (fun _ => c0) (fun _ => c1) k f) := by
  induction k generalizing m with
  | zero => simp [iterL_zero, iterT_zero]
  | succ k ih =>
    have h : m + (k + 1) = (m + 1) + k := by omega
    rw [iterL_succ, h, ih (m + 1), opL_map]
    rfl

def valAL (a b : ℕ) (al y tau : K) (l : List K) : K :=
  (opL 1 (-tau) (iterL 1 y b (iterL al 1 a l))).headD 0

def valBL (a b : ℕ) (x z tau : K) (l : List K) : K :=
  (opL tau 1 (iterL 1 z b (iterL x 1 a l))).headD 0

lemma valAL_eq (a b : ℕ) (al y tau : K) (v : ℕ → K) :
    valAL a b al y tau ((List.range (a + b + 2)).map v) =
      valA a b (fun _ => al) (fun _ => y) tau v := by
  have h : a + b + 2 = ((0 + 1) + 1 + b) + a := by omega
  rw [valAL, h, iterL_map, iterL_map, opL_map]
  simp [valA]

lemma valBL_eq (a b : ℕ) (x z tau : K) (v : ℕ → K) :
    valBL a b x z tau ((List.range (a + b + 2)).map v) =
      valB a b (fun _ => x) (fun _ => z) tau v := by
  have h : a + b + 2 = ((0 + 1) + 1 + b) + a := by omega
  rw [valBL, h, iterL_map, iterL_map, opL_map]
  simp [valB]

def detL (a b : ℕ) (al x y z tau : K) : K :=
  valAL a b al y tau ((List.range (a + b + 2)).map
      (vseq a (fun _ => al) (fun _ => x) (fun _ => y) (fun _ => z) 1 0)) *
    valBL a b x z tau ((List.range (a + b + 2)).map
      (vseq a (fun _ => al) (fun _ => x) (fun _ => y) (fun _ => z) 0 1))
  - valAL a b al y tau ((List.range (a + b + 2)).map
      (vseq a (fun _ => al) (fun _ => x) (fun _ => y) (fun _ => z) 0 1)) *
    valBL a b x z tau ((List.range (a + b + 2)).map
      (vseq a (fun _ => al) (fun _ => x) (fun _ => y) (fun _ => z) 1 0))

lemma detL_eq (a b : ℕ) (al x y z tau : K) :
    detL a b al x y z tau =
      detAB a b (fun _ => al) (fun _ => x) (fun _ => y) (fun _ => z) tau := by
  simp only [detL, detAB, valAL_eq, valBL_eq]

end generic

/-- The exact endpoint computation (kernel arithmetic over `ℚ`). -/
theorem detL_neg : detL 60 30 (1/15 : ℚ) (3/11) (3/5) 1 (13/15) < 0 := by decide +kernel


/- ## The coefficient functional and the dimension count -/

section functional

/-- The functional with `Phi v (X ^ e) = v e`. -/
def Phi (v : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (Polynomial.basisMonomials ℝ).constr ℝ v

lemma Phi_monomial (v : ℕ → ℝ) (e : ℕ) (c : ℝ) : Phi v (monomial e c) = c * v e := by
  have h : (monomial e c : ℝ[X]) = c • Polynomial.basisMonomials ℝ e := by
    rw [Polynomial.coe_basisMonomials]; simp [smul_monomial]
  rw [h, map_smul, Phi, Module.Basis.constr_basis, smul_eq_mul]

lemma Phi_one (v : ℕ → ℝ) : Phi v 1 = v 0 := by
  have := Phi_monomial v 0 1
  simpa using this

lemma Phi_comb (c1 c2 : ℝ) (v1 v2 : ℕ → ℝ) (p : ℝ[X]) :
    Phi (fun e => c1 * v1 e + c2 * v2 e) p = c1 * Phi v1 p + c2 * Phi v2 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial e c => simp only [Phi_monomial]; ring

lemma Phi_lin_mul (v : ℕ → ℝ) (c0 c1 : ℝ) (p : ℝ[X]) :
    Phi v ((C c0 + C c1 * X) * p) = Phi (opT c0 c1 v) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial e c =>
    have h : (C c0 + C c1 * X) * monomial e c =
        monomial e (c0 * c) + monomial (e + 1) (c1 * c) := by
      rw [add_mul, C_mul_monomial, C_mul_X_eq_monomial, monomial_mul_monomial, add_comm 1 e]
    rw [h, map_add, Phi_monomial, Phi_monomial, Phi_monomial, opT]; ring

lemma Phi_prod_mul (c0 c1 : ℕ → ℝ) (m : ℕ) (v : ℕ → ℝ) (p : ℝ[X]) :
    Phi v ((∏ k ∈ Finset.range m, (C (c0 k) + C (c1 k) * X)) * p) =
      Phi (iterT c0 c1 m v) p := by
  induction m generalizing p with
  | zero => simp [iterT_zero]
  | succ m ih => rw [Finset.prod_range_succ, mul_assoc, ih, Phi_lin_mul]; rfl

lemma Phi_quad (v : ℕ → ℝ) (m : ℕ) (c0 c1 d0 d1 : ℝ) :
    Phi v (X ^ m * ((C c0 + C c1 * X) * (C d0 + C d1 * X))) =
      c0 * d0 * v m + (c0 * d1 + c1 * d0) * v (m + 1) + c1 * d1 * v (m + 2) := by
  have h : (X ^ m * ((C c0 + C c1 * X) * (C d0 + C d1 * X)) : ℝ[X]) =
      monomial m (c0 * d0) + monomial (m + 1) (c0 * d1 + c1 * d0) +
        monomial (m + 2) (c1 * d1) := by
    simp only [← C_mul_X_pow_eq_monomial, map_add, map_mul]; ring
  rw [h, map_add, map_add, Phi_monomial, Phi_monomial, Phi_monomial]

/-- `N + 1` polynomials of degree `≤ N` killed by a functional that is nonzero on degree `≤ N`
are linearly dependent. -/
lemma dep_of_functional {ι : Type*} [Fintype ι] (q : ι → ℝ[X]) (N : ℕ)
    (hcard : Fintype.card ι = N + 1) (hdeg : ∀ i, (q i).natDegree ≤ N)
    (Φ : ℝ[X] →ₗ[ℝ] ℝ) (hΦ : ∀ i, Φ (q i) = 0)
    (p0 : ℝ[X]) (hp0 : p0.natDegree ≤ N) (h0 : Φ p0 ≠ 0) : ¬ LinearIndependent ℝ q := by
  intro hli
  have hmem : ∀ p : ℝ[X], p.natDegree ≤ N → p ∈ Polynomial.degreeLT ℝ (N + 1) := fun p hp =>
    Polynomial.mem_degreeLT.mpr
      ((Polynomial.degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self N))
  have : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (N + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv ℝ (N + 1)).symm
  have hW : Module.finrank ℝ (Polynomial.degreeLT ℝ (N + 1)) = N + 1 := by
    rw [(Polynomial.degreeLTEquiv ℝ (N + 1)).finrank_eq, Module.finrank_fin_fun]
  have hsub : Submodule.span ℝ (Set.range q) ≤
      Polynomial.degreeLT ℝ (N + 1) ⊓ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨hmem _ (hdeg i), hΦ i⟩
  have hlt : Polynomial.degreeLT ℝ (N + 1) ⊓ LinearMap.ker Φ < Polynomial.degreeLT ℝ (N + 1) := by
    refine lt_of_le_of_ne inf_le_left fun heq => h0 ?_
    have : p0 ∈ Polynomial.degreeLT ℝ (N + 1) ⊓ LinearMap.ker Φ := by
      rw [heq]; exact hmem p0 hp0
    exact this.2
  have : FiniteDimensional ℝ ↥(Polynomial.degreeLT ℝ (N + 1) ⊓ LinearMap.ker Φ) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range q)) = N + 1 := by
    rw [finrank_span_eq_card hli, hcard]
  have h2 := Submodule.finrank_mono hsub
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  omega

lemma exists_ker2 (A1 A2 B1 B2 : ℝ) (h : A1 * B2 - A2 * B1 = 0) :
    ∃ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ c1 * A1 + c2 * A2 = 0 ∧ c1 * B1 + c2 * B2 = 0 := by
  by_cases hA : A1 = 0 ∧ A2 = 0
  · by_cases hB : B1 = 0 ∧ B2 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA.1], by simp [hB.1]⟩
    · refine ⟨B2, -B1, ?_, by simp [hA.1, hA.2], by ring⟩
      by_contra hc
      simp only [not_or, not_not] at hc
      exact hB ⟨neg_eq_zero.mp hc.2, hc.1⟩
  · refine ⟨A2, -A1, ?_, by ring, by linarith⟩
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hA ⟨neg_eq_zero.mp hc.2, hc.1⟩

/- ### the four kinds of rows -/

def rowH (a : ℕ) (al x : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  X ^ (a - 1 - k) * ((C 1 + C (-al k) * X) * (C 1 + C (-x k) * X))

def rowG (a : ℕ) (y z : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  X ^ (a + k) * ((C (-y k) + C 1 * X) * (C (-z k) + C 1 * X))

def rowA (a b : ℕ) (al y : ℕ → ℝ) (tau : ℝ) : ℝ[X] :=
  (∏ k ∈ Finset.range a, (C (al k) + C 1 * X)) *
    ((∏ k ∈ Finset.range b, (C 1 + C (y k) * X)) * ((C 1 + C (-tau) * X) * 1))

def rowB (a b : ℕ) (x z : ℕ → ℝ) (tau : ℝ) : ℝ[X] :=
  (∏ k ∈ Finset.range a, (C (x k) + C 1 * X)) *
    ((∏ k ∈ Finset.range b, (C 1 + C (z k) * X)) * ((C tau + C 1 * X) * 1))

lemma Phi_rowA (a b : ℕ) (al y : ℕ → ℝ) (tau : ℝ) (v : ℕ → ℝ) :
    Phi v (rowA a b al y tau) = valA a b al y tau v := by
  rw [rowA, Phi_prod_mul al (fun _ => 1) a, Phi_prod_mul (fun _ => 1) y b, Phi_lin_mul, Phi_one]
  rfl

lemma Phi_rowB (a b : ℕ) (x z : ℕ → ℝ) (tau : ℝ) (v : ℕ → ℝ) :
    Phi v (rowB a b x z tau) = valB a b x z tau v := by
  rw [rowB, Phi_prod_mul x (fun _ => 1) a, Phi_prod_mul (fun _ => 1) z b, Phi_lin_mul, Phi_one]
  rfl

lemma vseq_low (a : ℕ) (al x y z : ℕ → ℝ) (c1 c2 : ℝ) (j : ℕ) (hj : j ≤ a + 1) :
    vseq a al x y z c1 c2 (a + 1 - j) =
      rec2 (fun k => al k + x k) (fun k => al k * x k) c2 c1 j := by
  unfold vseq
  split_ifs with h
  · congr 1; omega
  · have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> simp [rec2_zero, rec2_one]

lemma vseq_high (a : ℕ) (al x y z : ℕ → ℝ) (c1 c2 : ℝ) (j : ℕ) :
    vseq a al x y z c1 c2 (a + j) = rec2 (fun k => y k + z k) (fun k => y k * z k) c1 c2 j := by
  simp [vseq]

lemma Phi_rowH (a : ℕ) (al x y z : ℕ → ℝ) (c1 c2 : ℝ) (k : ℕ) (hk : k < a) :
    Phi (vseq a al x y z c1 c2) (rowH a al x k) = 0 := by
  have e0 : a - 1 - k = a + 1 - (k + 2) := by omega
  have e1 : a - 1 - k + 1 = a + 1 - (k + 1) := by omega
  have e2 : a - 1 - k + 2 = a + 1 - k := by omega
  rw [rowH, Phi_quad, e2, e1, e0, vseq_low a al x y z c1 c2 (k + 2) (by omega),
    vseq_low a al x y z c1 c2 (k + 1) (by omega), vseq_low a al x y z c1 c2 k (by omega)]
  simp only [rec2_succ_succ]
  ring

lemma Phi_rowG (a : ℕ) (al x y z : ℕ → ℝ) (c1 c2 : ℝ) (k : ℕ) :
    Phi (vseq a al x y z c1 c2) (rowG a y z k) = 0 := by
  rw [rowG, Phi_quad, add_assoc a k 1, add_assoc a k 2, vseq_high, vseq_high, vseq_high]
  simp only [rec2_succ_succ]
  ring

/-- The algebraic core: if the `2 × 2` determinant vanishes, the `a + b + 2` rows are dependent. -/
theorem core_dep {ι : Type*} [Fintype ι] (q : ι → ℝ[X]) (a b : ℕ)
    (hcard : Fintype.card ι = a + b + 2) (hdeg : ∀ i, (q i).natDegree ≤ a + b + 1)
    (al x y z : ℕ → ℝ) (tau : ℝ)
    (hrows : ∀ i, (∃ k, k < a ∧ q i = rowH a al x k) ∨ (∃ k, q i = rowG a y z k) ∨
      q i = rowA a b al y tau ∨ q i = rowB a b x z tau)
    (hdet : detAB a b al x y z tau = 0) : ¬ LinearIndependent ℝ q := by
  obtain ⟨c1, c2, hne, hA, hB⟩ := exists_ker2 _ _ _ _ hdet
  set v1 := vseq a al x y z 1 0 with hv1
  set v2 := vseq a al x y z 0 1 with hv2
  have hΦ : ∀ i, Phi (fun e => c1 * v1 e + c2 * v2 e) (q i) = 0 := by
    intro i
    rw [Phi_comb]
    rcases hrows i with ⟨k, hk, h⟩ | ⟨k, h⟩ | h | h
    · rw [h, hv1, hv2, Phi_rowH _ _ _ _ _ _ _ _ hk, Phi_rowH _ _ _ _ _ _ _ _ hk]; ring
    · rw [h, hv1, hv2, Phi_rowG, Phi_rowG]; ring
    · rw [h, Phi_rowA, Phi_rowA]; exact hA
    · rw [h, Phi_rowB, Phi_rowB]; exact hB
  have hva : ∀ c1' c2' : ℝ, vseq a al x y z c1' c2' a = c1' ∧
      vseq a al x y z c1' c2' (a + 1) = c2' := fun c1' c2' => by simp [vseq, rec2_zero, rec2_one]
  have hXa : Phi (fun e => c1 * v1 e + c2 * v2 e) (X ^ a) = c1 := by
    rw [X_pow_eq_monomial, Phi_monomial, hv1, hv2, (hva 1 0).1, (hva 0 1).1]; ring
  have hXa1 : Phi (fun e => c1 * v1 e + c2 * v2 e) (X ^ (a + 1)) = c2 := by
    rw [X_pow_eq_monomial, Phi_monomial, hv1, hv2, (hva 1 0).2, (hva 0 1).2]; ring
  rcases hne with h | h
  · exact dep_of_functional q (a + b + 1) hcard hdeg _ hΦ (X ^ a)
      (by rw [natDegree_X_pow]; omega) (by rw [hXa]; exact h)
  · exact dep_of_functional q (a + b + 1) hcard hdeg _ hΦ (X ^ (a + 1))
      (by rw [natDegree_X_pow]; omega) (by rw [hXa1]; exact h)

end functional

/- ## The explicit one-parameter family -/

section family

variable (a b : ℕ)

/-- transverse coordinates: `a` upper axial points, `b` lower axial points, `A` (`true`), `B` (`false`) -/
def fw (t : ℝ) : Fin a ⊕ Fin b ⊕ Bool → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr true) => 105 * t
  | .inr (.inr false) => 495 * t

/-- heights -/
def fh (t : ℝ) : Fin a ⊕ Fin b ⊕ Bool → ℝ
  | .inl k => ((k : ℕ) : ℝ) * (1 - t)
  | .inr (.inl k) => -840 - (((k : ℕ) : ℝ) + 1) * (1 - t)
  | .inr (.inr true) => -784
  | .inr (.inr false) => -840

def sal (t : ℝ) (k : ℕ) : ℝ := halfSlope (784 + (k : ℝ) * (1 - t)) (105 * t)
def sx (t : ℝ) (k : ℕ) : ℝ := halfSlope (840 + (k : ℝ) * (1 - t)) (495 * t)
def sy (t : ℝ) (k : ℕ) : ℝ := halfSlope (56 + ((k : ℝ) + 1) * (1 - t)) (105 * t)
def sz (t : ℝ) (k : ℕ) : ℝ := halfSlope (((k : ℝ) + 1) * (1 - t)) (495 * t)
def stau (t : ℝ) : ℝ := halfSlope 56 (390 * t)

lemma fac_pos {δ W : ℝ} (h : 0 < δ) : fac δ W = C (-halfSlope δ W) + C 1 * X := by
  simp [fac, coef, h]

lemma fac_neg {δ W : ℝ} (h : δ < 0) : fac δ W = C 1 + C (halfSlope (-δ) (-W)) * X := by
  simp [fac, coef, not_lt.mpr h.le]

lemma fac_vert_pos {δ : ℝ} (h : 0 < δ) : fac δ 0 = X := by
  rw [fac_pos h, slope_zero]; simp

lemma fac_vert_nonpos {δ : ℝ} (h : δ ≤ 0) : fac δ 0 = 1 := by
  simp [fac, coef, not_lt.mpr h, slope_zero]

lemma prod_ite_gt (k : Fin a) :
    ∏ k' : Fin a, (if k < k' then (X : ℝ[X]) else 1) = X ^ (a - 1 - (k : ℕ)) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_lt_eq_Ioi, Fin.card_Ioi]

lemma prod_ite_lt (k : Fin b) :
    ∏ k' : Fin b, (if k' < k then (X : ℝ[X]) else 1) = X ^ (k : ℕ) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_gt_eq_Iio, Fin.card_Iio]

lemma row_H {t : ℝ} (ht1 : t < 1) (k : Fin a) :
    row (fw a b t) (fh a b t) (Sum.inl k) = rowH a (sal t) (sx t) k := by
  have h1 : 0 < 1 - t := by linarith
  have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg _) h1.le
  rw [row, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [fw, fh, sub_zero, sub_self]
  have e1 : ∀ k' : Fin a, fac (((k' : ℕ) : ℝ) * (1 - t) - ((k : ℕ) : ℝ) * (1 - t)) 0 =
      if k < k' then X else 1 := by
    intro k'
    split_ifs with hlt
    · have : ((k : ℕ) : ℝ) < ((k' : ℕ) : ℝ) := by exact_mod_cast hlt
      exact fac_vert_pos (by nlinarith)
    · have : ((k' : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hlt
      exact fac_vert_nonpos (by nlinarith)
  have e2 : ∀ k' : Fin b,
      fac (-840 - (((k' : ℕ) : ℝ) + 1) * (1 - t) - ((k : ℕ) : ℝ) * (1 - t)) 0 = 1 := by
    intro k'
    have : (0 : ℝ) < (((k' : ℕ) : ℝ) + 1) * (1 - t) := mul_pos (by positivity) h1
    exact fac_vert_nonpos (by linarith)
  have e3 : fac (-784 - ((k : ℕ) : ℝ) * (1 - t)) (105 * t) = C 1 + C (-sal t k) * X := by
    have hd : -(-784 - ((k : ℕ) : ℝ) * (1 - t)) = 784 + ((k : ℕ) : ℝ) * (1 - t) := by ring
    rw [fac_neg (by linarith), slope_neg, hd]
    rfl
  have e4 : fac (-840 - ((k : ℕ) : ℝ) * (1 - t)) (495 * t) = C 1 + C (-sx t k) * X := by
    have hd : -(-840 - ((k : ℕ) : ℝ) * (1 - t)) = 840 + ((k : ℕ) : ℝ) * (1 - t) := by ring
    rw [fac_neg (by linarith), slope_neg, hd]
    rfl
  simp only [e1, e2, e3, e4, prod_ite_gt, Finset.prod_const_one, one_mul, rowH]

lemma row_G {t : ℝ} (ht1 : t < 1) (k : Fin b) :
    row (fw a b t) (fh a b t) (Sum.inr (Sum.inl k)) = rowG a (sy t) (sz t) k := by
  have h1 : 0 < 1 - t := by linarith
  have hk : (0 : ℝ) < (((k : ℕ) : ℝ) + 1) * (1 - t) := mul_pos (by positivity) h1
  rw [row, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [fw, fh, sub_zero, sub_self]
  have e1 : ∀ k' : Fin a,
      fac (((k' : ℕ) : ℝ) * (1 - t) - (-840 - (((k : ℕ) : ℝ) + 1) * (1 - t))) 0 = X := by
    intro k'
    have : (0 : ℝ) ≤ ((k' : ℕ) : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg _) h1.le
    exact fac_vert_pos (by linarith)
  have e2 : ∀ k' : Fin b,
      fac (-840 - (((k' : ℕ) : ℝ) + 1) * (1 - t) - (-840 - (((k : ℕ) : ℝ) + 1) * (1 - t))) 0 =
        if k' < k then X else 1 := by
    intro k'
    split_ifs with hlt
    · have : ((k' : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast hlt
      exact fac_vert_pos (by nlinarith)
    · have : ((k : ℕ) : ℝ) ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hlt
      exact fac_vert_nonpos (by nlinarith)
  have e3 : fac (-784 - (-840 - (((k : ℕ) : ℝ) + 1) * (1 - t))) (105 * t) =
      C (-sy t k) + C 1 * X := by
    have hd : -784 - (-840 - (((k : ℕ) : ℝ) + 1) * (1 - t)) =
        56 + (((k : ℕ) : ℝ) + 1) * (1 - t) := by ring
    rw [fac_pos (by linarith), hd]
    rfl
  have e4 : fac (-840 - (-840 - (((k : ℕ) : ℝ) + 1) * (1 - t))) (495 * t) =
      C (-sz t k) + C 1 * X := by
    have hd : -840 - (-840 - (((k : ℕ) : ℝ) + 1) * (1 - t)) =
        (((k : ℕ) : ℝ) + 1) * (1 - t) := by ring
    rw [fac_pos (by linarith), hd]
    rfl
  simp only [e1, e2, e3, e4, prod_ite_lt, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    rowG, pow_add, mul_assoc]

lemma row_A {t : ℝ} (ht1 : t < 1) :
    row (fw a b t) (fh a b t) (Sum.inr (Sum.inr true)) = rowA a b (sal t) (sy t) (stau t) := by
  have h1 : 0 < 1 - t := by linarith
  rw [row, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [fw, fh, sub_self, zero_sub, fac_self]
  have e1 : ∀ k' : Fin a, fac (((k' : ℕ) : ℝ) * (1 - t) - -784) (-(105 * t)) =
      C (sal t k') + C 1 * X := by
    intro k'
    have : (0 : ℝ) ≤ ((k' : ℕ) : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg _) h1.le
    have hd : ((k' : ℕ) : ℝ) * (1 - t) - -784 = 784 + ((k' : ℕ) : ℝ) * (1 - t) := by ring
    rw [fac_pos (by linarith), slope_neg, neg_neg, hd]
    rfl
  have e2 : ∀ k' : Fin b, fac (-840 - (((k' : ℕ) : ℝ) + 1) * (1 - t) - -784) (-(105 * t)) =
      C 1 + C (sy t k') * X := by
    intro k'
    have : (0 : ℝ) < (((k' : ℕ) : ℝ) + 1) * (1 - t) := mul_pos (by positivity) h1
    have hd : -(-840 - (((k' : ℕ) : ℝ) + 1) * (1 - t) - -784) =
        56 + (((k' : ℕ) : ℝ) + 1) * (1 - t) := by ring
    rw [fac_neg (by linarith), neg_neg, hd]
    rfl
  have e3 : fac (-840 - -784) (495 * t - 105 * t) = C 1 + C (-stau t) * X := by
    have hd : (-(-840 - -784) : ℝ) = 56 := by norm_num
    have hw : -(495 * t - 105 * t) = -(390 * t) := by ring
    rw [fac_neg (by norm_num), hd, hw, slope_neg]
    rfl
  simp only [e1, e2, e3, one_mul, mul_one, rowA]
  rw [Fin.prod_univ_eq_prod_range (fun k => C (sal t k) + C 1 * X) a,
    Fin.prod_univ_eq_prod_range (fun k => C 1 + C (sy t k) * X) b]

lemma row_B {t : ℝ} (ht1 : t < 1) :
    row (fw a b t) (fh a b t) (Sum.inr (Sum.inr false)) = rowB a b (sx t) (sz t) (stau t) := by
  have h1 : 0 < 1 - t := by linarith
  rw [row, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [fw, fh, sub_self, zero_sub, fac_self]
  have e1 : ∀ k' : Fin a, fac (((k' : ℕ) : ℝ) * (1 - t) - -840) (-(495 * t)) =
      C (sx t k') + C 1 * X := by
    intro k'
    have : (0 : ℝ) ≤ ((k' : ℕ) : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg _) h1.le
    have hd : ((k' : ℕ) : ℝ) * (1 - t) - -840 = 840 + ((k' : ℕ) : ℝ) * (1 - t) := by ring
    rw [fac_pos (by linarith), slope_neg, neg_neg, hd]
    rfl
  have e2 : ∀ k' : Fin b, fac (-840 - (((k' : ℕ) : ℝ) + 1) * (1 - t) - -840) (-(495 * t)) =
      C 1 + C (sz t k') * X := by
    intro k'
    have : (0 : ℝ) < (((k' : ℕ) : ℝ) + 1) * (1 - t) := mul_pos (by positivity) h1
    have hd : -(-840 - (((k' : ℕ) : ℝ) + 1) * (1 - t) - -840) =
        (((k' : ℕ) : ℝ) + 1) * (1 - t) := by ring
    rw [fac_neg (by linarith), neg_neg, hd]
    rfl
  have e3 : fac (-784 - -840) (105 * t - 495 * t) = C (stau t) + C 1 * X := by
    have hd : (-784 - -840 : ℝ) = 56 := by norm_num
    have hw : 105 * t - 495 * t = -(390 * t) := by ring
    rw [fac_pos (by norm_num), hd, hw, slope_neg, neg_neg]
    rfl
  simp only [e1, e2, e3, rowB]
  rw [Fin.prod_univ_eq_prod_range (fun k => C (sx t k) + C 1 * X) a,
    Fin.prod_univ_eq_prod_range (fun k => C 1 + C (sz t k) * X) b]

lemma fh_injective {t : ℝ} (ht1 : t < 1) : Function.Injective (fh a b t) := by
  have h1 : 0 < 1 - t := by linarith
  have hc : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) * (1 - t) := fun k => mul_nonneg (Nat.cast_nonneg k) h1.le
  have hp : ∀ k : ℕ, (0 : ℝ) < ((k : ℝ) + 1) * (1 - t) := fun k => mul_pos (by positivity) h1
  intro i j h
  rcases i with k | k | bi <;> rcases j with k' | k' | bj
  · simp only [fh] at h
    have h2 := mul_right_cancel₀ h1.ne' h
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast h2))
  · simp only [fh] at h
    exfalso; linarith [hc k, hp k']
  · cases bj <;> simp only [fh] at h <;> (exfalso; linarith [hc k])
  · simp only [fh] at h
    exfalso; linarith [hc k', hp k]
  · simp only [fh] at h
    have h2 : (((k : ℕ) : ℝ) + 1) * (1 - t) = (((k' : ℕ) : ℝ) + 1) * (1 - t) := by linarith
    have h3 := mul_right_cancel₀ h1.ne' h2
    have h4 : ((k : ℕ) : ℝ) = ((k' : ℕ) : ℝ) := by linarith
    exact congrArg (fun u => Sum.inr (Sum.inl u)) (Fin.ext (by exact_mod_cast h4))
  · cases bj <;> simp only [fh] at h <;> (exfalso; linarith [hp k])
  · cases bi <;> simp only [fh] at h <;> (exfalso; linarith [hc k'])
  · cases bi <;> simp only [fh] at h <;> (exfalso; linarith [hp k'])
  · cases bi <;> cases bj <;> simp only [fh] at h <;> first | rfl | (exfalso; linarith)

theorem dep_at {t : ℝ} (ht1 : t < 1)
    (hdet : detAB a b (sal t) (sx t) (sy t) (sz t) (stau t) = 0) :
    ¬ LinearIndependent ℝ (row (fw a b t) (fh a b t)) := by
  have hcard : Fintype.card (Fin a ⊕ Fin b ⊕ Bool) = a + b + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; omega
  refine core_dep _ a b hcard (fun i => ?_) (sal t) (sx t) (sy t) (sz t) (stau t) ?_ hdet
  · have h := natDegree_row_le (fw a b t) (fh a b t) i
    rw [hcard] at h
    exact h
  · rintro (k | k | _ | _)
    · exact Or.inl ⟨k, k.isLt, row_H a b ht1 k⟩
    · exact Or.inr (Or.inl ⟨k, row_G a b ht1 k⟩)
    · exact Or.inr (Or.inr (Or.inr (row_B a b ht1)))
    · exact Or.inr (Or.inr (Or.inl (row_A a b ht1)))

/- ### continuity of the reduced determinant -/

lemma cont_slope {S : Set ℝ} {δ W : ℝ → ℝ} (hδ : ContinuousOn δ S) (hW : ContinuousOn W S)
    (hpos : ∀ t ∈ S, 0 < δ t + Real.sqrt (δ t ^ 2 + W t ^ 2)) :
    ContinuousOn (fun t => halfSlope (δ t) (W t)) S :=
  hW.div (hδ.add ((hδ.pow 2).add (hW.pow 2)).sqrt) fun t ht => (hpos t ht).ne'

lemma cont_iterT {S : Set ℝ} (c0 c1 : ℝ → ℕ → ℝ)
    (h0 : ∀ k, ContinuousOn (fun t => c0 t k) S) (h1 : ∀ k, ContinuousOn (fun t => c1 t k) S)
    (m : ℕ) (v : ℝ → ℕ → ℝ) (hv : ∀ e, ContinuousOn (fun t => v t e) S) :
    ∀ e, ContinuousOn (fun t => iterT (c0 t) (c1 t) m (v t) e) S := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    intro e
    simp only [iterT_succ, opT]
    exact ((h0 m).mul (ih e)).add ((h1 m).mul (ih (e + 1)))

lemma cont_rec2 {S : Set ℝ} (p q : ℝ → ℕ → ℝ)
    (hp : ∀ k, ContinuousOn (fun t => p t k) S) (hq : ∀ k, ContinuousOn (fun t => q t k) S)
    (s0 s1 : ℝ) (k : ℕ) : ContinuousOn (fun t => rec2 (p t) (q t) s0 s1 k) S := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [rec2_zero]; exact continuousOn_const
  | one => simp only [rec2_one]; exact continuousOn_const
  | more k ih0 ih1 =>
    simp only [rec2_succ_succ]
    exact ((hp k).mul ih1).sub ((hq k).mul ih0)

lemma cont_vseq {S : Set ℝ} (a : ℕ) (al x y z : ℝ → ℕ → ℝ)
    (hal : ∀ k, ContinuousOn (fun t => al t k) S) (hx : ∀ k, ContinuousOn (fun t => x t k) S)
    (hy : ∀ k, ContinuousOn (fun t => y t k) S) (hz : ∀ k, ContinuousOn (fun t => z t k) S)
    (c1 c2 : ℝ) (e : ℕ) :
    ContinuousOn (fun t => vseq a (al t) (x t) (y t) (z t) c1 c2 e) S := by
  unfold vseq
  split_ifs
  · exact cont_rec2 (fun t k => al t k + x t k) (fun t k => al t k * x t k)
      (fun k => (hal k).add (hx k)) (fun k => (hal k).mul (hx k)) c2 c1 _
  · exact cont_rec2 (fun t k => y t k + z t k) (fun t k => y t k * z t k)
      (fun k => (hy k).add (hz k)) (fun k => (hy k).mul (hz k)) c1 c2 _

lemma cont_detAB {S : Set ℝ} (a b : ℕ) (al x y z : ℝ → ℕ → ℝ) (tau : ℝ → ℝ)
    (hal : ∀ k, ContinuousOn (fun t => al t k) S) (hx : ∀ k, ContinuousOn (fun t => x t k) S)
    (hy : ∀ k, ContinuousOn (fun t => y t k) S) (hz : ∀ k, ContinuousOn (fun t => z t k) S)
    (htau : ContinuousOn tau S) :
    ContinuousOn (fun t => detAB a b (al t) (x t) (y t) (z t) (tau t)) S := by
  have hone : ∀ k : ℕ, ContinuousOn (fun _ : ℝ => (1 : ℝ)) S := fun _ => continuousOn_const
  have hA : ∀ (c1 c2 : ℝ) (e : ℕ), ContinuousOn (fun t => iterT (fun _ => 1) (y t) b
      (iterT (al t) (fun _ => 1) a (vseq a (al t) (x t) (y t) (z t) c1 c2)) e) S :=
    fun c1 c2 => cont_iterT (fun _ _ => 1) y hone hy b _
      (cont_iterT al (fun _ _ => 1) hal hone a _ (cont_vseq a al x y z hal hx hy hz c1 c2))
  have hB : ∀ (c1 c2 : ℝ) (e : ℕ), ContinuousOn (fun t => iterT (fun _ => 1) (z t) b
      (iterT (x t) (fun _ => 1) a (vseq a (al t) (x t) (y t) (z t) c1 c2)) e) S :=
    fun c1 c2 => cont_iterT (fun _ _ => 1) z hone hz b _
      (cont_iterT x (fun _ _ => 1) hx hone a _ (cont_vseq a al x y z hal hx hy hz c1 c2))
  have vA : ∀ c1 c2 : ℝ, ContinuousOn
      (fun t => valA a b (al t) (y t) (tau t) (vseq a (al t) (x t) (y t) (z t) c1 c2)) S := by
    intro c1 c2
    simp only [valA, opT]
    exact (continuousOn_const.mul (hA c1 c2 0)).add (htau.neg.mul (hA c1 c2 1))
  have vB : ∀ c1 c2 : ℝ, ContinuousOn
      (fun t => valB a b (x t) (z t) (tau t) (vseq a (al t) (x t) (y t) (z t) c1 c2)) S := by
    intro c1 c2
    simp only [valB, opT]
    exact (htau.mul (hB c1 c2 0)).add (continuousOn_const.mul (hB c1 c2 1))
  simp only [detAB]
  exact ((vA 1 0).mul (vB 0 1)).sub ((vA 0 1).mul (vB 1 0))

lemma cont_sal (k : ℕ) : ContinuousOn (fun t => sal t k) (Set.Icc 0 1) := by
  refine cont_slope (by fun_prop) (by fun_prop) fun t ht => ?_
  have : (0 : ℝ) ≤ (k : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg k) (by linarith [ht.2])
  exact add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

lemma cont_sx (k : ℕ) : ContinuousOn (fun t => sx t k) (Set.Icc 0 1) := by
  refine cont_slope (by fun_prop) (by fun_prop) fun t ht => ?_
  have : (0 : ℝ) ≤ (k : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg k) (by linarith [ht.2])
  exact add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

lemma cont_sy (k : ℕ) : ContinuousOn (fun t => sy t k) (Set.Icc 0 1) := by
  refine cont_slope (by fun_prop) (by fun_prop) fun t ht => ?_
  have : (0 : ℝ) ≤ ((k : ℝ) + 1) * (1 - t) := mul_nonneg (by positivity) (by linarith [ht.2])
  exact add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

lemma cont_sz (k : ℕ) : ContinuousOn (fun t => sz t k) (Set.Icc 0 1) := by
  refine cont_slope (by fun_prop) (by fun_prop) fun t ht => ?_
  have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1) * (1 - t) := mul_nonneg (by positivity) (by linarith [ht.2])
  have h2 : (0 : ℝ) < (((k : ℝ) + 1) * (1 - t)) ^ 2 + (495 * t) ^ 2 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · have : (0 : ℝ) < ((k : ℝ) + 1) * (1 - t) := by rw [← h]; positivity
      positivity
    · positivity
  exact add_pos_of_nonneg_of_pos h1 (Real.sqrt_pos.mpr h2)

lemma cont_stau : ContinuousOn stau (Set.Icc 0 1) := by
  refine cont_slope continuousOn_const (by fun_prop) fun t _ => ?_
  exact add_pos_of_pos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)

/- ### the two endpoints -/

section endpoints

variable {K : Type*} [CommRing K]

lemma iterT_shift (m : ℕ) (v : ℕ → K) (e : ℕ) :
    iterT (fun _ => (0 : K)) (fun _ => 1) m v e = v (e + m) := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih =>
    simp only [iterT_succ, opT, zero_mul, one_mul, zero_add]
    rw [ih]
    congr 1
    omega

lemma iterT_id (m : ℕ) (v : ℕ → K) : iterT (fun _ => (1 : K)) (fun _ => 0) m v = v := by
  induction m with
  | zero => rfl
  | succ m ih => funext e; simp [iterT_succ, opT, ih]

lemma detAB_zero (a b : ℕ) :
    detAB a b (fun _ => (0 : K)) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 = 1 := by
  simp [detAB, valA, valB, opT, iterT_shift, iterT_id, vseq, rec2_zero, rec2_one]

variable {L : Type*} [CommRing L] (f : K →+* L)

lemma map_iterT (c0 c1 : ℕ → K) (m : ℕ) (v : ℕ → K) (e : ℕ) :
    f (iterT c0 c1 m v e) =
      iterT (fun k => f (c0 k)) (fun k => f (c1 k)) m (fun e => f (v e)) e := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih => simp [iterT_succ, opT, ih]

lemma map_rec2 (p q : ℕ → K) (s0 s1 : K) (k : ℕ) :
    f (rec2 p q s0 s1 k) = rec2 (fun k => f (p k)) (fun k => f (q k)) (f s0) (f s1) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 => simp [rec2_succ_succ, ih0, ih1]

lemma map_vseq (a : ℕ) (al x y z : ℕ → K) (c1 c2 : K) (e : ℕ) :
    f (vseq a al x y z c1 c2 e) =
      vseq a (fun k => f (al k)) (fun k => f (x k)) (fun k => f (y k)) (fun k => f (z k))
        (f c1) (f c2) e := by
  unfold vseq
  split_ifs <;> simp [map_rec2]

lemma map_detAB (a b : ℕ) (al x y z : ℕ → K) (tau : K) :
    f (detAB a b al x y z tau) =
      detAB a b (fun k => f (al k)) (fun k => f (x k)) (fun k => f (y k)) (fun k => f (z k))
        (f tau) := by
  simp [detAB, valA, valB, opT, map_iterT, map_vseq]

end endpoints

lemma slope_py {δ W r : ℝ} (hr : 0 ≤ r) (h : δ ^ 2 + W ^ 2 = r ^ 2) : halfSlope δ W = W / (δ + r) := by
  rw [halfSlope, h, Real.sqrt_sq hr]

lemma sal_zero : sal 0 = fun _ => 0 := by funext k; simp [sal, slope_zero]
lemma sx_zero : sx 0 = fun _ => 0 := by funext k; simp [sx, slope_zero]
lemma sy_zero : sy 0 = fun _ => 0 := by funext k; simp [sy, slope_zero]
lemma sz_zero : sz 0 = fun _ => 0 := by funext k; simp [sz, slope_zero]
lemma stau_zero : stau 0 = 0 := by simp [stau, slope_zero]

lemma sal_one : sal 1 = fun _ => 1 / 15 := by
  funext k
  simp only [sal, sub_self, mul_zero, add_zero, mul_one]
  rw [slope_py (r := 791) (by norm_num) (by norm_num)]; norm_num

lemma sx_one : sx 1 = fun _ => 3 / 11 := by
  funext k
  simp only [sx, sub_self, mul_zero, add_zero, mul_one]
  rw [slope_py (r := 975) (by norm_num) (by norm_num)]; norm_num

lemma sy_one : sy 1 = fun _ => 3 / 5 := by
  funext k
  simp only [sy, sub_self, mul_zero, add_zero, mul_one]
  rw [slope_py (r := 119) (by norm_num) (by norm_num)]; norm_num

lemma sz_one : sz 1 = fun _ => 1 := by
  funext k
  simp only [sz, sub_self, mul_zero, mul_one]
  rw [slope_py (r := 495) (by norm_num) (by norm_num)]; norm_num

lemma stau_one : stau 1 = 13 / 15 := by
  simp only [stau, mul_one]
  rw [slope_py (r := 394) (by norm_num) (by norm_num)]; norm_num

lemma delta_one_neg : detAB 60 30 (sal 1) (sx 1) (sy 1) (sz 1) (stau 1) < 0 := by
  rw [sal_one, sx_one, sy_one, sz_one, stau_one]
  have h := detL_neg
  rw [detL_eq] at h
  have key := map_detAB (Rat.castHom ℝ) 60 30 (fun _ => (1 / 15 : ℚ)) (fun _ => 3 / 11)
    (fun _ => 3 / 5) (fun _ => 1) (13 / 15)
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at key
  rw [← key]
  exact_mod_cast h

/-- A counterexample to the first Atiyah–Sutcliffe conjecture with `92` coplanar points. -/
theorem exists_singular_configuration :
    ∃ (n : ℕ) (x : Fin n → Point), Function.Injective x ∧
      ¬ LinearIndependent ℂ (pointPolynomial x) := by
  have hc : ContinuousOn (fun t => detAB 60 30 (sal t) (sx t) (sy t) (sz t) (stau t))
      (Set.Icc 0 1) :=
    cont_detAB 60 30 sal sx sy sz stau cont_sal cont_sx cont_sy cont_sz cont_stau
  have h0 : detAB 60 30 (sal 0) (sx 0) (sy 0) (sz 0) (stau 0) = 1 := by
    rw [sal_zero, sx_zero, sy_zero, sz_zero, stau_zero, detAB_zero]
  have h1 := delta_one_neg
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc
    ⟨h1.le, by rw [h0]; norm_num⟩
  have hzero' : detAB 60 30 (sal t) (sx t) (sy t) (sz t) (stau t) = 0 := hzero
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht.2 fun h => ?_
    rw [h] at hzero'
    exact h1.ne hzero'
  exact exists_counterexample_of_dep _ _ (fh_injective 60 30 ht1) (dep_at 60 30 ht1 hzero')

end family

end

end OpenProofs.AtiyahSingular

namespace OpenProofs.AtiyahSutcliffeNeg

/-- The first Atiyah–Sutcliffe conjecture (as formalised upstream) is false. -/
theorem conjecture_one_false : ¬ (type_of% @AtiyahSutcliffe.conjecture_one) := by
  intro H
  obtain ⟨n, x, hx, hnl⟩ := OpenProofs.AtiyahSingular.exists_singular_configuration
  exact hnl (H x hx)

end OpenProofs.AtiyahSutcliffeNeg
