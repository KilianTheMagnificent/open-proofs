import FormalConjectures.Arxiv.«2602.05192».FirstProof4
import OpenProofs.Results.Arxiv.P2602_05192_FirstProof4_finiteAdditiveConvolution_degree

/-!
# Degree-three finite additive convolution inequality

Upstream: `Arxiv.«2602.05192».four_3`.

For a monic cubic with elementary root sums S, P, Q, set
E = S^2 - 3*P and J = 2*S^3 - 9*S*P + 27*Q. Its reciprocal energy is
ofReal ((4*E^3-J^2)/(54*E^2)). The root-gap expression proves this
quantity nonnegative and includes repeated roots. If E vanishes, J does too.
Convolution adds E and J; after clearing positive denominators, the
required inequality follows from a sum of squares. Cubics with at most
one real root are handled directly using the extended-real definition.
-/
open Polynomial Finset ENNReal
open Arxiv.«2602.05192»
namespace OpenProofs.Arxiv.«2602.05192»

noncomputable def fc3Poly (a b c : ℝ) : ℝ[X] := (X-C a)*(X-C b)*(X-C c)
noncomputable def fc3E (a b c : ℝ) : ℝ := (a+b+c)^2 - 3*(a*b+a*c+b*c)
noncomputable def fc3J (a b c : ℝ) : ℝ :=
  2*(a+b+c)^3 - 9*(a+b+c)*(a*b+a*c+b*c) + 27*(a*b*c)
noncomputable def fc3Response (e j : ℝ) : ℝ := (4*e^3-j^2)/(54*e^2)

theorem fc3Roots (a b c : ℝ) : (fc3Poly a b c).roots = {a,b,c} := by
  rw [fc3Poly, roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b))
    (X_sub_C_ne_zero c)), roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  rfl

theorem fc3Factor (p : ℝ[X]) (hd : p.degree = 3) (hr : p.roots.card = 3) (hm : p.Monic) :
    ∃ a b c, p = fc3Poly a b c := by
  obtain ⟨a,b,c,habc⟩ := Multiset.card_eq_three.mp hr
  have hn : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hd
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hr.trans hn.symm)
  refine ⟨a,b,c,?_⟩
  simpa [habc, fc3Poly, mul_assoc] using h.symm

theorem fc3E_squares (a b c : ℝ) :
    2*fc3E a b c = (a-b)^2+(a-c)^2+(b-c)^2 := by unfold fc3E; ring

theorem fc3E_nonneg (a b c : ℝ) : 0 ≤ fc3E a b c := by
  nlinarith [fc3E_squares a b c, sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem fc3J_of_E_zero (a b c : ℝ) (h : fc3E a b c = 0) : fc3J a b c = 0 := by
  have hab : a=b := by
    have := fc3E_squares a b c
    nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  have hac : a=c := by
    have := fc3E_squares a b c
    nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  subst b; subst c
  simp [fc3J]
  ring

theorem fc3Response_gaps (a b c : ℝ) : fc3Response (fc3E a b c) (fc3J a b c) =
    (a-b)^2*(a-c)^2*(b-c)^2 / (2*(fc3E a b c)^2) := by
  have h : 4*(fc3E a b c)^3-(fc3J a b c)^2 = 27*((a-b)^2*(a-c)^2*(b-c)^2) := by
    unfold fc3E fc3J
    ring
  rw [fc3Response,h]
  ring

theorem fc3Response_nonneg (a b c : ℝ) : 0 ≤ fc3Response (fc3E a b c) (fc3J a b c) := by
  rw [fc3Response_gaps]
  positivity

theorem fc3InvPhi (a b c : ℝ) : 1 / Φ (fc3Poly a b c) =
    ENNReal.ofReal (fc3Response (fc3E a b c) (fc3J a b c)) := by
  classical
  rw [fc3Response_gaps]
  by_cases hab : a=b
  · subst b; simp [Φ, fc3Roots]
  by_cases hac : a=c
  · subst c; simp [Φ, fc3Roots]
  by_cases hbc : b=c
  · subst c; simp [Φ, fc3Roots]
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hcb := Ne.symm hbc
  have he : 0 < fc3E a b c := by
    nlinarith [fc3E_squares a b c, sq_pos_of_ne_zero (sub_ne_zero.mpr hab),
      sq_nonneg (a-c), sq_nonneg (b-c)]
  have hphi : Φ (fc3Poly a b c) =
      ENNReal.ofReal (2*(fc3E a b c)^2 / ((a-b)^2*(a-c)^2*(b-c)^2)) := by
    have hreal : (1/(a-b)+1/(a-c))^2 + (1/(b-a)+1/(b-c))^2 +
        (1/(c-a)+1/(c-b))^2 =
        2*(fc3E a b c)^2 / ((a-b)^2*(a-c)^2*(b-c)^2) := by
      unfold fc3E
      field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc,
        sub_ne_zero.mpr hba, sub_ne_zero.mpr hca, sub_ne_zero.mpr hcb]
      ring
    simpa [Φ, fc3Roots, hab, hac, hbc, hba, hca, hcb, ENNReal.ofReal, add_assoc] using
      congrArg ENNReal.ofReal hreal
  rw [hphi, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  simp

theorem fc3CardRoots (p : ℝ[X]) (hd : p.degree = 3) (hm : p.Monic) :
    p.roots.card ≤ 1 ∨ p.roots.card = 3 := by
  have hn : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hd
  have hle := card_roots' p
  by_cases hsmall : p.roots.card ≤ 1
  · exact Or.inl hsmall
  right
  by_contra hthree
  have htwo : p.roots.card = 2 := by omega
  obtain ⟨q,hq,hdeg,hroots⟩ := exists_prod_multiset_X_sub_C_mul p
  have hqm : q.Monic := (monic_multisetProd_X_sub_C p.roots).of_mul_monic_left (by rwa [hq])
  have hqone : q.natDegree = 1 := by omega
  have hsplit := Splits.of_natDegree_le_one_of_monic hqone.le hqm
  have hcard := hsplit.natDegree_eq_card_roots
  rw [hroots, Multiset.card_zero, hqone] at hcard
  omega

theorem fc3Phi_small (p : ℝ[X]) (h : p.roots.card ≤ 1) : 1 / Φ p = ⊤ := by
  classical
  rcases Nat.eq_zero_or_pos p.roots.card with hzero | hpos
  · have hr := Multiset.card_eq_zero.mp hzero
    simp [Φ, hr]
  · obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (show p.roots.card = 1 by omega)
    simp [Φ, ha]

theorem fc3Superadditive (x y s t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxs : x = 0 → s = 0) (hyt : y = 0 → t = 0) :
    fc3Response x s + fc3Response y t ≤ fc3Response (x+y) (s+t) := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · have hs := hxs hx0.symm
    simp [← hx0, hs, fc3Response]
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · have ht := hyt hy0.symm
    simp [← hy0, ht, fc3Response]
  have hsum : 0 < x+y := add_pos hxpos hypos
  unfold fc3Response
  field_simp
  nlinarith [sq_nonneg (s*y^2-t*x^2),
    mul_nonneg (show 0 ≤ 2*x*y by positivity)
      (show 0 ≤ s^2*y^2+t^2*x^2 by positivity)]

theorem fc3PolyExpand (a b c : ℝ) : fc3Poly a b c =
    X^3 - C (a+b+c)*X^2 + C (a*b+a*c+b*c)*X - C (a*b*c) := by
  unfold fc3Poly
  simp only [map_add, map_mul]
  ring

theorem fc3Convolution (a b c d e f : ℝ) :
    finiteAdditiveConvolution 3 (fc3Poly a b c) (fc3Poly d e f) =
      X^3 - C ((a+b+c)+(d+e+f))*X^2 +
      C ((a*b+a*c+b*c)+(d*e+d*f+e*f)+2*(a+b+c)*(d+e+f)/3)*X -
      C ((a*b*c)+(d*e*f)+((a+b+c)*(d*e+d*f+e*f)+(d+e+f)*(a*b+a*c+b*c))/3) := by
  norm_num [finiteAdditiveConvolution, Finset.sum_range_succ, Finset.Nat.antidiagonal_succ,
    fc3Poly, Polynomial.coeff_mul, Polynomial.coeff_X, Polynomial.smul_eq_C_mul,
    map_add, map_mul, map_neg, map_sub]
  ring_nf
  simp only [map_add,map_mul]
  ring

theorem fc3Parameters (a b c d e f u v w : ℝ)
    (h : finiteAdditiveConvolution 3 (fc3Poly a b c) (fc3Poly d e f) = fc3Poly u v w) :
    fc3E u v w = fc3E a b c + fc3E d e f ∧
      fc3J u v w = fc3J a b c + fc3J d e f := by
  rw [fc3Convolution, fc3PolyExpand] at h
  have h2 := congrArg (fun p : ℝ[X] => p.coeff 2) h
  have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  have hs : u+v+w = (a+b+c)+(d+e+f) := by linarith
  have hp : u*v+u*w+v*w = (a*b+a*c+b*c)+(d*e+d*f+e*f)+2*(a+b+c)*(d+e+f)/3 := by linarith
  have hq : u*v*w = (a*b*c)+(d*e*f)+
      ((a+b+c)*(d*e+d*f+e*f)+(d+e+f)*(a*b+a*c+b*c))/3 := by linarith
  constructor
  · unfold fc3E
    rw [hs,hp]
    ring
  · unfold fc3J
    rw [hs,hp,hq]
    ring

theorem four_3 : ∀ (p q : ℝ[X]), FourProp p q 3 := by
  intro p q hpdeg hproots hqdeg hqroots hpmonic hqmonic
  have hodeg := OpenProofs.Arxiv.«2602.05192».finiteAdditiveConvolution_degree
    3 p q hpdeg hqdeg
  have homonic := finiteAdditiveConvolution_monic' 3 p q (by decide)
    hpdeg hqdeg hpmonic hqmonic
  rcases fc3CardRoots (finiteAdditiveConvolution 3 p q) hodeg homonic with hsmall | hthree
  · rw [fc3Phi_small _ hsmall]
    exact le_top
  · obtain ⟨a,b,c,rfl⟩ := fc3Factor p hpdeg hproots hpmonic
    obtain ⟨d,e,f,rfl⟩ := fc3Factor q hqdeg hqroots hqmonic
    obtain ⟨u,v,w,hout⟩ := fc3Factor _ hodeg hthree homonic
    have hparams := fc3Parameters a b c d e f u v w hout
    rw [hout, fc3InvPhi, fc3InvPhi, fc3InvPhi,
      ← ENNReal.ofReal_add (fc3Response_nonneg a b c) (fc3Response_nonneg d e f)]
    apply ENNReal.ofReal_le_ofReal
    rw [hparams.1,hparams.2]
    exact fc3Superadditive _ _ _ _ (fc3E_nonneg a b c) (fc3E_nonneg d e f)
      (fc3J_of_E_zero a b c) (fc3J_of_E_zero d e f)

end OpenProofs.Arxiv.«2602.05192»
