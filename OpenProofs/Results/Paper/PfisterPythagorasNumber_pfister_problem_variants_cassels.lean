import FormalConjectures.Paper.PfisterPythagorasNumber
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# `PfisterPythagorasNumber.pfister_problem.variants.cassels`

Upstream: `PfisterPythagorasNumber.pfister_problem.variants.cassels` (category research solved), `FormalConjectures/Paper/PfisterPythagorasNumber.lean` line 120.
Proof idea: Following Cassels (1964), we first show that `ℝ`, polynomial rings over formally real
commutative semirings, fraction rings of formally real integral domains, and hence `MvRatFunc (Fin n) ℝ`
are all formally real (no nontrivial sum of squares vanishes). Next we prove Cassels' univariate
polynomial theorem by strong induction on denominator degree: if a polynomial over a formally real
field is a sum of `m` squares of rational functions, then it is a sum of `m` squares of polynomials.
Applying this to `C a + X * X` over a formally real field forces all summands to have degree at most
`1`, and evaluating at a root `t` of `s * g₀(t) = t` (with `s ∈ {1, -1}` chosen so `1 - s * c₀ ≠ 0`)
reduces a representation of `a + X^2` as `n + 1` squares to a representation of `a` as `n` squares.
Finally, induction on `n` uses the field homomorphism from `MvRatFunc (Fin (n + 1)) ℝ` into
`FractionRing (Polynomial (MvRatFunc (Fin n) ℝ))` lifted from `MvPolynomial.finSuccEquiv`.
-/

open PfisterPythagorasNumber

namespace OpenProofs.PfisterPythagorasNumber

private def FormallyReal (R : Type*) [Semiring R] : Prop :=
  ∀ (m : ℕ) (f : Fin m → R), (∑ i, f i * f i) = 0 → ∀ i, f i = 0

private lemma formallyReal_two_ne_zero {R : Type*} [Ring R] [Nontrivial R]
    (hR : FormallyReal R) : (2 : R) ≠ 0 := by
  intro h2
  have hsum : (∑ _i : Fin 2, (1 : R) * (1 : R)) = 0 := by
    simp [h2]
  exact one_ne_zero (hR 2 (fun _ => (1 : R)) hsum 0)

private lemma formallyReal_of_ringEquiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (hS : FormallyReal S) : FormallyReal R := by
  intro m f hf i
  have hsum : (∑ j : Fin m, e (f j) * e (f j)) = 0 := by
    calc (∑ j : Fin m, e (f j) * e (f j))
        = ∑ j : Fin m, e (f j * f j) := by simp [map_mul]
      _ = e (∑ j : Fin m, f j * f j) := (map_sum e _ _).symm
      _ = e 0 := by rw [hf]
      _ = 0 := map_zero e
  exact e.injective (by simpa [map_zero] using hS m (fun j => e (f j)) hsum i)

private lemma formallyReal_real : FormallyReal ℝ := by
  intro m f hf i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ f j * f j := fun j _ =>
    mul_self_nonneg (f j)
  have hi : f i * f i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hf i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma coeff_mul_self_two_mul {K : Type*} [CommSemiring K]
    (p : Polynomial K) {d : ℕ} (hd : p.natDegree ≤ d) :
    (p * p).coeff (2 * d) = p.coeff d * p.coeff d := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d, d)]
  · intro x hx hne
    have hsum : x.1 + x.2 = 2 * d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : d < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd h1), zero_mul]
    · have h2 : d < x.2 := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd h2), mul_zero]
  · intro hmem
    exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim

private lemma coeff_sum_sq_two_mul {K : Type*} [CommSemiring K]
    {m : ℕ} (f : Fin m → Polynomial K) {d : ℕ} (hd : ∀ i, (f i).natDegree ≤ d) :
    (∑ i, f i * f i).coeff (2 * d) = ∑ i, (f i).coeff d * (f i).coeff d := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact coeff_mul_self_two_mul (f i) (hd i)

private lemma formallyReal_polynomial {K : Type*} [CommSemiring K]
    (hK : FormallyReal K) : FormallyReal (Polynomial K) := by
  intro m f hf i0
  by_contra hi0
  let d : ℕ := Finset.univ.sup fun i : Fin m => (f i).natDegree
  have hle : ∀ i : Fin m, (f i).natDegree ≤ d := fun i =>
    Finset.le_sup (f := fun j : Fin m => (f j).natDegree) (Finset.mem_univ i)
  have hcoeff_sum : (∑ i : Fin m, (f i).coeff d * (f i).coeff d) = 0 := by
    rw [← coeff_sum_sq_two_mul f hle, hf, Polynomial.coeff_zero]
  have hcoeff_zero : ∀ i : Fin m, (f i).coeff d = 0 :=
    hK m (fun i => (f i).coeff d) hcoeff_sum
  by_cases hd0 : d = 0
  · have hdeg : (f i0).natDegree = d := Nat.le_antisymm (hle i0) (by omega)
    have hlc : (f i0).coeff d ≠ 0 := by
      rw [← hdeg, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hi0
    exact hlc (hcoeff_zero i0)
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin m)))
      ⟨i0, Finset.mem_univ i0⟩ (fun i : Fin m => (f i).natDegree)
    have hj_eq : (f j).natDegree = d := hj.symm
    have hj_ne : f j ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hj_eq
      exact hd0 hj_eq.symm
    have hlc : (f j).coeff d ≠ 0 := by
      rw [← hj_eq, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hj_ne
    exact hlc (hcoeff_zero j)

private lemma exists_common_denom {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (f : Fin m → FractionRing R) :
    ∃ (D : R) (g : Fin m → R),
      D ≠ 0 ∧ ∀ i, algebraMap R (FractionRing R) D * f i = algebraMap R (FractionRing R) (g i) := by
  have hex : ∀ i : Fin m, ∃ ab : R × R,
      ab.2 ≠ 0 ∧ algebraMap R (FractionRing R) ab.2 * f i = algebraMap R (FractionRing R) ab.1 := by
    intro i
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (f i)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbm : algebraMap R (FractionRing R) b ≠ 0 :=
      (map_ne_zero_iff (algebraMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))).mpr hb0
    refine ⟨(a, b), hb0, ?_⟩
    rw [← hab, mul_div_cancel₀ _ hbm]
  choose ab hab0 hab_eq using hex
  refine ⟨∏ i : Fin m, (ab i).2, fun i => (∏ j ∈ Finset.univ.erase i, (ab j).2) * (ab i).1, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => hab0 i
  · intro i
    have hprod : (∏ j : Fin m, (ab j).2) =
        (∏ j ∈ Finset.univ.erase i, (ab j).2) * (ab i).2 :=
      (Finset.prod_erase_mul Finset.univ (fun j => (ab j).2) (Finset.mem_univ i)).symm
    rw [hprod, map_mul, mul_assoc, hab_eq i, ← map_mul]

private lemma formallyReal_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    (hR : FormallyReal R) : FormallyReal (FractionRing R) := by
  intro m f hf i
  obtain ⟨D, g, hD, hfg⟩ := exists_common_denom f
  have hsum : algebraMap R (FractionRing R) (∑ j : Fin m, g j * g j) = 0 := by
    calc algebraMap R (FractionRing R) (∑ j : Fin m, g j * g j)
        = ∑ j : Fin m, algebraMap R (FractionRing R) (g j) * algebraMap R (FractionRing R) (g j) := by
          simp [map_sum, map_mul]
      _ = ∑ j : Fin m, (algebraMap R (FractionRing R) D * f j) *
            (algebraMap R (FractionRing R) D * f j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hfg j]
      _ = algebraMap R (FractionRing R) D * algebraMap R (FractionRing R) D *
            (∑ j : Fin m, f j * f j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hf, mul_zero]
  have hg_sum : (∑ j : Fin m, g j * g j) = 0 :=
    IsFractionRing.injective R (FractionRing R) (by simpa [map_zero] using hsum)
  have hgi : g i = 0 := hR m g hg_sum i
  have hmul : algebraMap R (FractionRing R) D * f i = 0 := by
    rw [hfg i, hgi, map_zero]
  have hDm : algebraMap R (FractionRing R) D ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr hD
  exact (mul_eq_zero.mp hmul).resolve_left hDm

private lemma formallyReal_mvPolynomial (n : ℕ) : FormallyReal (MvPolynomial (Fin n) ℝ) := by
  induction n with
  | zero =>
    exact formallyReal_of_ringEquiv (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)) formallyReal_real
  | succ k ih =>
    exact formallyReal_of_ringEquiv (MvPolynomial.finSuccEquiv ℝ k).toRingEquiv
      (formallyReal_polynomial ih)

private lemma formallyReal_mvRatFunc (n : ℕ) : FormallyReal (MvRatFunc (Fin n) ℝ) :=
  formallyReal_fractionRing (formallyReal_mvPolynomial n)

private lemma cassels_poly {K : Type*} [Field K] (hK : FormallyReal K)
    (p : Polynomial K) (m : ℕ)
    (h : ∃ (f0 : Polynomial K) (f : Fin m → Polynomial K),
      f0 ≠ 0 ∧ f0 * f0 * p = ∑ i, f i * f i) :
    ∃ g : Fin m → Polynomial K, p = ∑ i, g i * g i := by
  suffices hstrong : ∀ d : ℕ, ∀ (f0 : Polynomial K) (f : Fin m → Polynomial K),
      f0.natDegree = d → f0 ≠ 0 → f0 * f0 * p = ∑ i, f i * f i →
      ∃ g : Fin m → Polynomial K, p = ∑ i, g i * g i by
    obtain ⟨f0, f, hf0, hf⟩ := h
    exact hstrong f0.natDegree f0 f rfl hf0 hf
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f0 f hd hf0 hf
    by_cases hd0 : d = 0
    · have hf0_deg : f0.natDegree = 0 := hd.trans hd0
      have hf0_C : f0 = Polynomial.C (f0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0_deg
      set c : K := f0.coeff 0
      have hc : c ≠ 0 := by
        intro hc0
        apply hf0
        rw [hf0_C, hc0, map_zero]
      refine ⟨fun i => Polynomial.C c⁻¹ * f i, ?_⟩
      have hscale : (∑ i : Fin m, (Polynomial.C c⁻¹ * f i) * (Polynomial.C c⁻¹ * f i)) =
          Polynomial.C c⁻¹ * Polynomial.C c⁻¹ * (∑ i : Fin m, f i * f i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hscale, ← hf, hf0_C]
      have hcc : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial K) := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      calc p = (1 : Polynomial K) * (1 : Polynomial K) * p := by ring
        _ = (Polynomial.C c⁻¹ * Polynomial.C c) * (Polynomial.C c⁻¹ * Polynomial.C c) * p := by
            rw [hcc]
        _ = Polynomial.C c⁻¹ * Polynomial.C c⁻¹ * (Polynomial.C c * Polynomial.C c * p) := by ring
    · have hd_pos : 0 < f0.natDegree := by omega
      let q : Fin m → Polynomial K := fun i => f i / f0
      let r : Fin m → Polynomial K := fun i => f i % f0
      have hqr : ∀ i : Fin m, f i = f0 * q i + r i := fun i =>
        (EuclideanDomain.div_add_mod (f i) f0).symm
      have hr_eq : ∀ i : Fin m, r i = f i - f0 * q i := fun i =>
        eq_sub_of_add_eq' (hqr i).symm
      have hr_deg : ∀ i : Fin m, (r i).natDegree < f0.natDegree := by
        intro i
        by_cases hri : r i = 0
        · rw [hri, Polynomial.natDegree_zero]
          exact hd_pos
        · have hlt : (r i).degree < f0.degree := Polynomial.degree_mod_lt (f i) hf0
          rw [Polynomial.degree_eq_natDegree hri, Polynomial.degree_eq_natDegree hf0] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      let Qu : Polynomial K := (∑ i : Fin m, q i * q i) - p
      let Buw : Polynomial K := (∑ i : Fin m, q i * f i) - p * f0
      let g0 : Polynomial K := Qu * f0 - 2 * Buw
      let g : Fin m → Polynomial K := fun i => Qu * f i - 2 * Buw * q i
      have hsq_q : (∑ i : Fin m, q i * q i) = Qu + p := by
        dsimp only [Qu]; ring
      have hmul_qf : (∑ i : Fin m, q i * f i) = Buw + p * f0 := by
        dsimp only [Buw]; ring
      have hid1 : g0 * g0 * p = ∑ i : Fin m, g i * g i := by
        have hexp : (∑ i : Fin m, g i * g i) =
            Qu * Qu * (∑ i : Fin m, f i * f i) -
            4 * Qu * Buw * (∑ i : Fin m, q i * f i) +
            4 * Buw * Buw * (∑ i : Fin m, q i * q i) := by
          have hterm : ∀ i : Fin m, g i * g i =
              Qu * Qu * (f i * f i) - 4 * Qu * Buw * (q i * f i) + 4 * Buw * Buw * (q i * q i) := by
            intro i; dsimp only [g]; ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hexp, ← hf, hmul_qf, hsq_q]
        dsimp only [g0]
        ring
      have hid2 : f0 * g0 = ∑ i : Fin m, r i * r i := by
        have hexp : (∑ i : Fin m, r i * r i) =
            (∑ i : Fin m, f i * f i) -
            2 * f0 * (∑ i : Fin m, q i * f i) +
            f0 * f0 * (∑ i : Fin m, q i * q i) := by
          have hterm : ∀ i : Fin m, r i * r i =
              f i * f i - 2 * f0 * (q i * f i) + f0 * f0 * (q i * q i) := by
            intro i; rw [hr_eq i]; ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hexp, ← hf, hmul_qf, hsq_q]
        dsimp only [g0]
        ring
      by_cases hsum : (∑ i : Fin m, r i * r i) = 0
      · have hr0 : ∀ i : Fin m, r i = 0 := formallyReal_polynomial hK m r hsum
        have hfq : ∀ i : Fin m, f i = f0 * q i := fun i => by
          rw [hqr i, hr0 i, add_zero]
        have hmul : f0 * f0 * p = f0 * f0 * (∑ i : Fin m, q i * q i) := by
          rw [hf, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hfq i]
          ring
        exact ⟨q, mul_left_cancel₀ (mul_ne_zero hf0 hf0) hmul⟩
      · have hg0 : g0 ≠ 0 := by
          intro h0
          apply hsum
          rw [← hid2, h0, mul_zero]
        have hrr_deg : ∀ i : Fin m, (r i * r i).natDegree < 2 * f0.natDegree := by
          intro i
          by_cases hri : r i = 0
          · rw [hri, zero_mul, Polynomial.natDegree_zero]
            omega
          · rw [Polynomial.natDegree_mul hri hri]
            have := hr_deg i
            omega
        have hsum_deg : (∑ i : Fin m, r i * r i).natDegree < 2 * f0.natDegree := by
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ (fun i => r i * r i)) ?_
          exact (Finset.sup_lt_iff (by omega : 0 < 2 * f0.natDegree)).mpr fun i _ => hrr_deg i
        have hfg_deg : f0.natDegree + g0.natDegree < 2 * f0.natDegree := by
          rw [← Polynomial.natDegree_mul hf0 hg0, hid2]
          exact hsum_deg
        have hg0_lt : g0.natDegree < d := by omega
        exact ih g0.natDegree hg0_lt g0 g rfl hg0 hid1

private lemma poly_eq_linear_of_natDegree_le_one {K : Type*} [CommRing K]
    (p : Polynomial K) (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext k
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have hlt : p.natDegree < k + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp

private lemma cassels_step {K : Type*} [Field K] (hK : FormallyReal K)
    (a : K) (n : ℕ)
    (h : IsSumSqOfLength (n + 1)
      (algebraMap (Polynomial K) (FractionRing (Polynomial K))
        (Polynomial.C a + Polynomial.X * Polynomial.X))) :
    IsSumSqOfLength n a := by
  change ∃ F : Fin (n + 1) → FractionRing (Polynomial K),
    algebraMap (Polynomial K) (FractionRing (Polynomial K))
      (Polynomial.C a + Polynomial.X * Polynomial.X) = ∑ i, F i * F i at h
  obtain ⟨F, hF⟩ := h
  obtain ⟨f0, f, hf0, hFf⟩ := exists_common_denom F
  have hpoly_alg : algebraMap (Polynomial K) (FractionRing (Polynomial K))
      (f0 * f0 * (Polynomial.C a + Polynomial.X * Polynomial.X)) =
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (∑ i : Fin (n + 1), f i * f i) := by
    calc algebraMap (Polynomial K) (FractionRing (Polynomial K))
          (f0 * f0 * (Polynomial.C a + Polynomial.X * Polynomial.X))
        = algebraMap (Polynomial K) (FractionRing (Polynomial K)) f0 *
          algebraMap (Polynomial K) (FractionRing (Polynomial K)) f0 *
          (∑ i : Fin (n + 1), F i * F i) := by
          rw [map_mul, map_mul, hF]
      _ = ∑ i : Fin (n + 1),
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) f0 * F i) *
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) f0 * F i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = algebraMap (Polynomial K) (FractionRing (Polynomial K))
          (∑ i : Fin (n + 1), f i * f i) := by
          simp_rw [hFf]
          simp [map_sum, map_mul]
  have hpoly : f0 * f0 * (Polynomial.C a + Polynomial.X * Polynomial.X) =
      ∑ i : Fin (n + 1), f i * f i :=
    IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)) hpoly_alg
  obtain ⟨g, hg⟩ := cassels_poly hK (Polynomial.C a + Polynomial.X * Polynomial.X) (n + 1)
    ⟨f0, f, hf0, hpoly⟩
  have hdeg : ∀ i : Fin (n + 1), (g i).natDegree ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    let d : ℕ := Finset.univ.sup fun i : Fin (n + 1) => (g i).natDegree
    have hle : ∀ i : Fin (n + 1), (g i).natDegree ≤ d := fun i =>
      Finset.le_sup (f := fun j : Fin (n + 1) => (g j).natDegree) (Finset.mem_univ i)
    have hd_ge : 2 ≤ d := by
      have := hle i0
      omega
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (n + 1))))
      ⟨i0, Finset.mem_univ i0⟩ (fun i : Fin (n + 1) => (g i).natDegree)
    have hj_eq : (g j).natDegree = d := hj.symm
    have hj_ne : g j ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hj_eq
      omega
    have hcoeff_lhs : (Polynomial.C a + Polynomial.X * Polynomial.X).coeff (2 * d) = 0 := by
      have hxx : Polynomial.X * Polynomial.X = (Polynomial.X : Polynomial K) ^ 2 := by ring
      rw [hxx, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow]
      have hne0 : 2 * d ≠ 0 := by omega
      have hne2 : 2 * d ≠ 2 := by omega
      simp [hne0, hne2]
    have hcoeff_sum : (∑ i : Fin (n + 1), (g i).coeff d * (g i).coeff d) = 0 := by
      rw [← coeff_sum_sq_two_mul g hle, ← hg, hcoeff_lhs]
    have hj_zero : (g j).coeff d = 0 := hK (n + 1) (fun i => (g i).coeff d) hcoeff_sum j
    have hj_lc : (g j).coeff d ≠ 0 := by
      rw [← hj_eq, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hj_ne
    exact hj_lc hj_zero
  have hg0_lin : g 0 = Polynomial.C ((g 0).coeff 1) * Polynomial.X + Polynomial.C ((g 0).coeff 0) :=
    poly_eq_linear_of_natDegree_le_one (g 0) (hdeg 0)
  classical
  set c0 : K := (g 0).coeff 1
  set d0 : K := (g 0).coeff 0
  set s : K := if c0 = 1 then -1 else 1
  have hs_sq : s * s = 1 := by
    dsimp only [s]
    split_ifs <;> ring
  have h1_sub_ne : 1 - s * c0 ≠ 0 := by
    dsimp only [s]
    split_ifs with hc
    · rw [hc]
      have h2 : (2 : K) ≠ 0 := formallyReal_two_ne_zero hK
      have heq : (1 : K) - (-1 : K) * 1 = 2 := by ring
      rw [heq]
      exact h2
    · rw [one_mul]
      exact sub_ne_zero.mpr (Ne.symm hc)
  set t : K := (s * d0) / (1 - s * c0)
  have hg0_eval : (g 0).eval t = c0 * t + d0 := by
    rw [hg0_lin]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hs_eval : s * (g 0).eval t = t := by
    rw [hg0_eval]
    have hmul : t * (1 - s * c0) = s * d0 := div_mul_cancel₀ (s * d0) h1_sub_ne
    linear_combination -hmul
  have hg0_sq : (g 0).eval t * (g 0).eval t = t * t := by
    calc (g 0).eval t * (g 0).eval t
        = (s * s) * ((g 0).eval t * (g 0).eval t) := by rw [hs_sq, one_mul]
      _ = (s * (g 0).eval t) * (s * (g 0).eval t) := by ring
      _ = t * t := by rw [hs_eval]
  have heval := congrArg (Polynomial.eval t) hg
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum] at heval
  rw [Fin.sum_univ_succ, hg0_sq] at heval
  refine ⟨fun i => (g i.succ).eval t, ?_⟩
  linear_combination heval

private lemma map_isSumSqOfLength {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) {n : ℕ} {a : R} (h : IsSumSqOfLength n a) :
    IsSumSqOfLength n (φ a) := by
  change ∃ f : Fin n → R, a = ∑ i, f i * f i at h
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => φ (f i), ?_⟩
  rw [hf, map_sum]
  refine Finset.sum_congr rfl fun i _ => map_mul φ (f i) (f i)

private noncomputable def stepPolyHom (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℝ →+* FractionRing (Polynomial (MvRatFunc (Fin n) ℝ)) :=
  ((algebraMap (Polynomial (MvRatFunc (Fin n) ℝ))
      (FractionRing (Polynomial (MvRatFunc (Fin n) ℝ)))).comp
    (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)))).comp
    (MvPolynomial.finSuccEquiv ℝ n).toRingHom

private lemma stepPolyHom_injective (n : ℕ) : Function.Injective (stepPolyHom n) := by
  have he : Function.Injective (MvPolynomial.finSuccEquiv ℝ n).toRingHom :=
    (MvPolynomial.finSuccEquiv ℝ n).injective
  have hm1 : Function.Injective
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ))) :=
    Polynomial.map_injective _
      (IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ))
  have hm2 : Function.Injective
      (algebraMap (Polynomial (MvRatFunc (Fin n) ℝ))
        (FractionRing (Polynomial (MvRatFunc (Fin n) ℝ)))) :=
    IsFractionRing.injective (Polynomial (MvRatFunc (Fin n) ℝ))
      (FractionRing (Polynomial (MvRatFunc (Fin n) ℝ)))
  exact hm2.comp (hm1.comp he)

private noncomputable def stepHom (n : ℕ) :
    MvRatFunc (Fin (n + 1)) ℝ →+* FractionRing (Polynomial (MvRatFunc (Fin n) ℝ)) :=
  IsFractionRing.lift (A := MvPolynomial (Fin (n + 1)) ℝ) (stepPolyHom_injective n)

private lemma stepHom_sum_sq (n : ℕ) :
    stepHom n (algebraMap (MvPolynomial (Fin (n + 1)) ℝ) (MvRatFunc (Fin (n + 1)) ℝ)
      (1 + ∑ i : Fin (n + 1), MvPolynomial.X i * MvPolynomial.X i)) =
    algebraMap (Polynomial (MvRatFunc (Fin n) ℝ)) (FractionRing (Polynomial (MvRatFunc (Fin n) ℝ)))
      (Polynomial.C (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
        (1 + ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.X i)) +
        Polynomial.X * Polynomial.X) := by
  rw [stepHom, IsFractionRing.lift_algebraMap]
  dsimp only [stepPolyHom]
  simp only [RingHom.comp_apply]
  congr 1
  rw [Fin.sum_univ_succ]
  have hX0 : (MvPolynomial.finSuccEquiv ℝ n).toRingHom (MvPolynomial.X 0) = Polynomial.X :=
    MvPolynomial.finSuccEquiv_X_zero
  have hXs : ∀ j : Fin n,
      (MvPolynomial.finSuccEquiv ℝ n).toRingHom (MvPolynomial.X j.succ) =
        Polynomial.C (MvPolynomial.X j) :=
    fun _ => MvPolynomial.finSuccEquiv_X_succ
  simp only [map_add, map_one, map_sum, map_mul, hX0, hXs,
    Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C]
  ring

theorem pfister_problem.variants.cassels (n : ℕ) :
    ¬IsSumSqOfLength n (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
      (1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i)) := by
  induction n with
  | zero =>
    intro h
    change ∃ f : Fin 0 → MvRatFunc (Fin 0) ℝ, _ at h
    obtain ⟨f, hf⟩ := h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, map_one] at hf
    exact one_ne_zero hf
  | succ k ih =>
    intro h
    have hmap := map_isSumSqOfLength (stepHom k) h
    rw [stepHom_sum_sq k] at hmap
    exact ih (cassels_step (formallyReal_mvRatFunc k) _ k hmap)

end OpenProofs.PfisterPythagorasNumber
