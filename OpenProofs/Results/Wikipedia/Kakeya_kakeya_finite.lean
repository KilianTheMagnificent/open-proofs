import FormalConjectures.Wikipedia.Kakeya

/-!
# `Kakeya.kakeya_finite`

Upstream: `Kakeya.kakeya_finite` (category research solved), `FormalConjectures/Wikipedia/Kakeya.lean` line 107.
Proof idea: We implement the Bukh–Chao (2021) high-multiplicity polynomial method with Hasse
derivatives. Write `n = k + 1` and `q = |F|`. For any integer parameter `m ≥ 1`, consider the
space of polynomials in `F[X_0, ..., X_k]` supported on exponents `α` satisfying the weighted
degree bound `|α| + (q - 1) * ∑_{i : Fin k} ⌊α(i + 1) / q⌋ < m * q`. If such a nonzero polynomial
`P` vanishes to multiplicity `≥ m` at every point of the Kakeya set `K`, then letting `D = deg(P)`
and `r = min(m, (m * q - D - 1) / (q - 1) + 1)`, every Hasse derivative `D_β P` with `|β| < r`
vanishes along every line in `K` to multiplicity `≥ m - |β|` while having degree `< (m - |β|) * q`,
so its top homogeneous part `D_β P_D` vanishes on `F^{k+1} \ {0}`. Dehomogenizing `P_D` at
`X_0 = 1` yields a nonzero polynomial `Q` in `k` variables with `∑ ⌊α_i / q⌋ < r` vanishing to
multiplicity `≥ r` on all of `F^k`, contradicting a clean inductive vanishing lemma via division
by `X^q - X`. Comparing finite cardinalities over `F` gives `|A_m| ≤ |K| * |B_m|` for all `m`,
and choosing `m = t * (2 * q - 1) + k` for large `t` yields `q^{2k+1} ≤ |K| * (2q - 1)^k`, i.e.
`q^n / (2 - 1/q)^{n-1} ≤ |K|`.
-/

open AffineMap MeasureTheory Metric
open scoped EuclideanGeometry
open Kakeya Fintype

namespace OpenProofs.Kakeya

section Helpers

/- ### Section 1: Finite field Frobenius and Finsupp degree helpers -/

private lemma add_pow_card_mvPoly {F : Type*} [Field F] [Fintype F] {σ : Type*}
    (x y : MvPolynomial σ F) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  obtain ⟨p, hp_char, m, hp_prime, hcard⟩ := FiniteField.card' F
  have : CharP F p := hp_char
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP (MvPolynomial σ F) p :=
    charP_of_injective_ringHom (MvPolynomial.C_injective σ F) p
  rw [hcard]
  exact add_pow_char_pow (R := MvPolynomial σ F) (p := p) (n := (m : ℕ)) (x := x) (y := y)

private lemma finsupp_degree_zero {σ : Type*} : (0 : σ →₀ ℕ).degree = 0 := by
  simp [Finsupp.degree_apply]

private lemma finsupp_degree_add {σ : Type*} [Fintype σ] (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  simp only [Finsupp.degree_eq_sum, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]

private lemma degree_tsub_of_le {σ : Type*} [Fintype σ] {α β : σ →₀ ℕ} (h : β ≤ α) :
    (α - β).degree = α.degree - β.degree := by
  simp only [Finsupp.degree_eq_sum, Finsupp.coe_tsub, Pi.sub_apply]
  apply Nat.eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)

/- ### Section 2: Hasse derivatives and Taylor shift -/

private noncomputable def taylorShift {σ R : Type*} [CommRing R] :
    MvPolynomial σ R →+* MvPolynomial σ (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i)

private noncomputable def shiftAt {σ R : Type*} [CommRing R] (a : σ → R) :
    MvPolynomial σ R →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (a i) + MvPolynomial.X i)

private noncomputable def hasseDeriv {σ R : Type*} [CommRing R]
    (β : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  MvPolynomial.coeff β (taylorShift P)

private lemma hasseDeriv_zero {σ R : Type*} [CommRing R] (β : σ →₀ ℕ) :
    hasseDeriv β (0 : MvPolynomial σ R) = 0 := by
  simp [hasseDeriv]

private lemma hasseDeriv_add {σ R : Type*} [CommRing R] (β : σ →₀ ℕ)
    (P Q : MvPolynomial σ R) :
    hasseDeriv β (P + Q) = hasseDeriv β P + hasseDeriv β Q := by
  simp [hasseDeriv]

private lemma hasseDeriv_sub {σ R : Type*} [CommRing R] (β : σ →₀ ℕ)
    (P Q : MvPolynomial σ R) :
    hasseDeriv β (P - Q) = hasseDeriv β P - hasseDeriv β Q := by
  simp [hasseDeriv]

private lemma hasseDeriv_C_mul {σ R : Type*} [CommRing R] (β : σ →₀ ℕ)
    (r : R) (P : MvPolynomial σ R) :
    hasseDeriv β (MvPolynomial.C r * P) = MvPolynomial.C r * hasseDeriv β P := by
  simp only [hasseDeriv, map_mul, taylorShift, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    MvPolynomial.coeff_C_mul]

private lemma hasseDeriv_C {σ R : Type*} [CommRing R] [DecidableEq σ] (β : σ →₀ ℕ) (r : R) :
    hasseDeriv β (MvPolynomial.C r : MvPolynomial σ R) = if β = 0 then MvPolynomial.C r else 0 := by
  simp only [hasseDeriv, taylorShift, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    MvPolynomial.coeff_C]
  by_cases h : β = 0
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma hasseDeriv_X_mul {σ R : Type*} [CommRing R] [DecidableEq σ]
    (β : σ →₀ ℕ) (i : σ) (P : MvPolynomial σ R) :
    hasseDeriv β (MvPolynomial.X i * P) =
      MvPolynomial.X i * hasseDeriv β P +
        if i ∈ β.support then hasseDeriv (β - Finsupp.single i 1) P else 0 := by
  simp only [hasseDeriv, map_mul]
  have hX : taylorShift (MvPolynomial.X i : MvPolynomial σ R) =
      MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i := by
    simp [taylorShift]
  rw [hX, add_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']

private lemma eval_hasseDeriv {σ R : Type*} [CommRing R]
    (a : σ → R) (β : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.eval a (hasseDeriv β P) = MvPolynomial.coeff β (shiftAt a P) := by
  unfold hasseDeriv
  rw [← MvPolynomial.coeff_map]
  congr 1
  have hhom : (MvPolynomial.map (MvPolynomial.eval a)).comp taylorShift = shiftAt a := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [taylorShift, shiftAt]
    · intro i; simp [taylorShift, shiftAt]
  exact RingHom.congr_fun hhom P

private lemma hasseDeriv_monomial {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (β α : σ →₀ ℕ) (r : R) :
    hasseDeriv β (MvPolynomial.monomial α r) =
      if β ≤ α then
        MvPolynomial.monomial (α - β) (r * ∏ i : σ, ((α i).choose (β i) : R))
      else 0 := by
  induction α using Finsupp.induction generalizing β with
  | zero =>
    rw [MvPolynomial.monomial_zero', hasseDeriv_C]
    by_cases h : β = 0
    · subst h; simp
    · have hle : ¬ β ≤ 0 := fun hle => h (le_antisymm hle (fun j => Nat.zero_le (β j)))
      simp [h, hle]
  | single_add i a f hi ha ih =>
    clear ha
    induction a generalizing β with
    | zero =>
      simp only [Finsupp.single_zero, zero_add]
      exact ih β
    | succ a iha =>
      set g : σ →₀ ℕ := Finsupp.single i a + f with hg_def
      set g' : σ →₀ ℕ := Finsupp.single i 1 + g with hg'_def
      have hsplit : Finsupp.single i (a + 1) + f = g' := by
        ext j
        simp only [g', g, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]
      rw [hsplit]
      have hmon : MvPolynomial.monomial g' r = MvPolynomial.X i * MvPolynomial.monomial g r := by
        rw [hg'_def, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      rw [hmon, hasseDeriv_X_mul, iha β]
      have hgi : g i = a := by
        simp [g, Finsupp.notMem_support_iff.mp hi]
      have hgi' : g' i = a + 1 := by
        simp [g', hgi]; omega
      have hgj : ∀ j, j ≠ i → g' j = g j := fun j hj => by
        simp [g', Ne.symm hj]
      by_cases hmem : i ∈ β.support
      · have hβi_pos : 0 < β i := (Finsupp.mem_support_iff.mp hmem).bot_lt
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hβi_pos.ne'
        set β' : σ →₀ ℕ := β - Finsupp.single i 1 with hβ'_def
        rw [if_pos hmem, iha β']
        have hsub_i : β' i = k := by
          simp [β', hk]
        have hsub_j : ∀ j, j ≠ i → β' j = β j := fun j hj => by
          simp [β', Ne.symm hj]
        by_cases hle_other : ∀ j, j ≠ i → β j ≤ g j
        · by_cases hk_le : k + 1 ≤ a
          · have h1 : β ≤ g := fun j => by
              by_cases hj : j = i
              · subst hj; rw [hk, hgi]; exact hk_le
              · exact hle_other j hj
            have h2 : β' ≤ g := fun j => by
              by_cases hj : j = i
              · subst hj; rw [hsub_i, hgi]; omega
              · rw [hsub_j j hj]; exact hle_other j hj
            have h3 : β ≤ g' := fun j => by
              by_cases hj : j = i
              · subst hj; rw [hk, hgi']; omega
              · rw [hgj j hj]; exact hle_other j hj
            rw [if_pos h1, if_pos h2, if_pos h3]
            have hexp1 : Finsupp.single i 1 + (g - β) = g' - β := by
              ext j
              by_cases hj : j = i
              · subst hj; simp [g', hgi, hk]; omega
              · simp [g', Ne.symm hj]
            have hexp2 : g - β' = g' - β := by
              ext j
              by_cases hj : j = i
              · subst hj; simp [β', g', hgi, hk]; omega
              · simp [β', g', Ne.symm hj]
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hexp1, hexp2,
              ← map_add (MvPolynomial.monomial (g' - β))]
            congr 1
            rw [← mul_add]
            congr 1
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            have hprod1 : ∏ x ∈ Finset.univ.erase i, ((g x).choose (β' x) : R) =
                ∏ x ∈ Finset.univ.erase i, ((g x).choose (β x) : R) := by
              refine Finset.prod_congr rfl fun x hx => ?_
              rw [hsub_j x (Finset.ne_of_mem_erase hx)]
            have hprod2 : ∏ x ∈ Finset.univ.erase i, ((g' x).choose (β x) : R) =
                ∏ x ∈ Finset.univ.erase i, ((g x).choose (β x) : R) := by
              refine Finset.prod_congr rfl fun x hx => ?_
              rw [hgj x (Finset.ne_of_mem_erase hx)]
            rw [hprod1, hprod2, ← add_mul, hgi, hk, hsub_i, hgi']
            congr 1
            rw [← Nat.cast_add]
            congr 1
            exact (add_comm _ _).trans (Nat.choose_succ_succ a k).symm
          · by_cases hk_eq : k = a
            · have h1 : ¬ β ≤ g := fun h => by
                have := h i; rw [hk, hgi, hk_eq] at this; omega
              have h2 : β' ≤ g := fun j => by
                by_cases hj : j = i
                · subst hj; rw [hsub_i, hgi, hk_eq]
                · rw [hsub_j j hj]; exact hle_other j hj
              have h3 : β ≤ g' := fun j => by
                by_cases hj : j = i
                · subst hj; rw [hk, hgi', hk_eq]
                · rw [hgj j hj]; exact hle_other j hj
              rw [if_neg h1, if_pos h2, if_pos h3, mul_zero, zero_add]
              have hexp2 : g - β' = g' - β := by
                ext j
                by_cases hj : j = i
                · subst hj; simp [β', g', hgi, hk, hk_eq]; omega
                · simp [β', g', Ne.symm hj]
              rw [hexp2]
              congr 2
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              have hprod1 : ∏ x ∈ Finset.univ.erase i, ((g x).choose (β' x) : R) =
                  ∏ x ∈ Finset.univ.erase i, ((g' x).choose (β x) : R) := by
                refine Finset.prod_congr rfl fun x hx => ?_
                rw [hsub_j x (Finset.ne_of_mem_erase hx), hgj x (Finset.ne_of_mem_erase hx)]
              rw [hprod1, hgi, hsub_i, hgi', hk, hk_eq, Nat.choose_self, Nat.choose_self]
            · have h1 : ¬ β ≤ g := fun h => by
                have := h i; rw [hk, hgi] at this; omega
              have h2 : ¬ β' ≤ g := fun h => by
                have := h i; rw [hsub_i, hgi] at this; omega
              have h3 : ¬ β ≤ g' := fun h => by
                have := h i; rw [hk, hgi'] at this; omega
              simp [h1, h2, h3]
        · push Not at hle_other
          obtain ⟨j, hji, hgt⟩ := hle_other
          have h1 : ¬ β ≤ g := fun h => not_lt_of_ge (h j) hgt
          have h2 : ¬ β' ≤ g := fun h => by
            have := h j; rw [hsub_j j hji] at this; exact not_lt_of_ge this hgt
          have h3 : ¬ β ≤ g' := fun h => by
            have := h j; rw [hgj j hji] at this; exact not_lt_of_ge this hgt
          simp [h1, h2, h3]
      · have hβi_zero : β i = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [if_neg hmem, add_zero]
        have hiff : β ≤ g ↔ β ≤ g' := by
          constructor
          · intro h j
            by_cases hj : j = i
            · subst hj; rw [hβi_zero]; exact Nat.zero_le _
            · rw [hgj j hj]; exact h j
          · intro h j
            by_cases hj : j = i
            · subst hj; rw [hβi_zero]; exact Nat.zero_le _
            · have := h j; rwa [hgj j hj] at this
        by_cases h1 : β ≤ g
        · rw [if_pos h1, if_pos (hiff.mp h1)]
          have hexp : Finsupp.single i 1 + (g - β) = g' - β := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [g', hβi_zero]
            · simp [g', Ne.symm hj]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hexp]
          congr 2
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj; simp [hβi_zero]
          · rw [hgj j hj]
        · rw [if_neg h1, if_neg (mt hiff.mpr h1), mul_zero]

private lemma hasseDeriv_comp {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (γ β : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv γ (hasseDeriv β P) =
      MvPolynomial.C (∏ i : σ, (((β i + γ i).choose (β i)) : R)) * hasseDeriv (β + γ) P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [hasseDeriv_add, hp, hq, mul_add]
  | monomial α r =>
    rw [hasseDeriv_monomial β α r, hasseDeriv_monomial (β + γ) α r]
    by_cases h : β + γ ≤ α
    · have hβ : β ≤ α := le_trans le_self_add h
      have hγ : γ ≤ α - β := fun i => by
        have := h i; simp only [Finsupp.coe_add, Pi.add_apply] at this
        simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
      rw [if_pos hβ, hasseDeriv_monomial γ (α - β), if_pos hγ, if_pos h,
        MvPolynomial.C_mul_monomial]
      have hexp : α - β - γ = α - (β + γ) := by
        ext i; simp; omega
      rw [hexp]
      congr 1
      have hprod : (∏ i : σ, ((α i).choose (β i) : R)) *
          (∏ i : σ, (((α - β) i).choose (γ i) : R)) =
          (∏ i : σ, (((β i + γ i).choose (β i)) : R)) *
          (∏ i : σ, ((α i).choose ((β + γ) i) : R)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
        have hch := Nat.choose_mul (n := α i) (k := β i + γ i) (s := β i) (Nat.le_add_right _ _)
        rw [Nat.add_sub_cancel_left] at hch
        rw [← Nat.cast_mul, ← Nat.cast_mul]
        congr 1
        exact hch.symm.trans (mul_comm _ _)
      calc r * (∏ i : σ, ((α i).choose (β i) : R)) * (∏ i : σ, (((α - β) i).choose (γ i) : R))
          = r * ((∏ i : σ, ((α i).choose (β i) : R)) *
              (∏ i : σ, (((α - β) i).choose (γ i) : R))) := by ring
        _ = r * ((∏ i : σ, (((β i + γ i).choose (β i)) : R)) *
              (∏ i : σ, ((α i).choose ((β + γ) i) : R))) := by rw [hprod]
        _ = (∏ i : σ, (((β i + γ i).choose (β i)) : R)) *
              (r * ∏ i : σ, ((α i).choose ((β + γ) i) : R)) := by ring
    · rw [if_neg h, mul_zero]
      by_cases hβ : β ≤ α
      · rw [if_pos hβ, hasseDeriv_monomial γ (α - β)]
        have hγ : ¬ γ ≤ α - β := by
          intro hγ
          apply h
          intro i
          have h1 := hβ i
          have h2 := hγ i
          simp only [Finsupp.coe_tsub, Pi.sub_apply] at h2
          simp only [Finsupp.coe_add, Pi.add_apply]
          omega
        rw [if_neg hγ]
      · rw [if_neg hβ, hasseDeriv_zero]

private lemma hasseDeriv_zero_index {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ R) :
    hasseDeriv 0 P = P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hasseDeriv_add, hp, hq]
  | monomial α r =>
    rw [hasseDeriv_monomial]
    simp

private lemma hasseDeriv_homogeneousComponent_comm {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (D : ℕ) (β : σ →₀ ℕ) (hβ : β.degree ≤ D) (P : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent (D - β.degree) (hasseDeriv β P) =
      hasseDeriv β (MvPolynomial.homogeneousComponent D P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [hasseDeriv_add, map_add, hp, hq]
  | monomial α r =>
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, hasseDeriv_monomial]
    have hhom : MvPolynomial.homogeneousComponent D (MvPolynomial.monomial α r) =
        if α.degree = D then MvPolynomial.monomial α r else 0 := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : α.degree = D
      · rw [if_pos h1]
        by_cases h2 : d = α
        · subst h2; simp [h1]
        · simp [MvPolynomial.coeff_monomial, Ne.symm h2]
      · rw [if_neg h1, MvPolynomial.coeff_zero]
        by_cases h2 : d = α
        · subst h2; simp [h1]
        · simp [MvPolynomial.coeff_monomial, Ne.symm h2]
    rw [hhom]
    by_cases hα : α.degree = D
    · rw [if_pos hα, hasseDeriv_monomial]
      by_cases hle : β ≤ α
      · rw [if_pos hle]
        have hdeg : (α - β).degree = D - β.degree := by
          rw [degree_tsub_of_le hle, hα]
        by_cases hm : m = α - β
        · subst hm; simp [hdeg]
        · simp [MvPolynomial.coeff_monomial, Ne.symm hm]
      · simp [hle]
    · rw [if_neg hα, hasseDeriv_zero, MvPolynomial.coeff_zero]
      by_cases hle : β ≤ α
      · rw [if_pos hle]
        by_cases hm : m = α - β
        · subst hm
          have hdeg : (α - β).degree ≠ D - β.degree := by
            rw [degree_tsub_of_le hle]
            have hle_deg : β.degree ≤ α.degree := Finsupp.degree_mono hle
            omega
          simp [hdeg]
        · simp [MvPolynomial.coeff_monomial, Ne.symm hm]
      · simp [hle]

private lemma totalDegree_hasseDeriv_le {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (β : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv β P).totalDegree ≤ P.totalDegree - β.degree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  rw [← MvPolynomial.support_sum_monomial_coeff P] at hm
  have hsum : hasseDeriv β (∑ α ∈ P.support, MvPolynomial.monomial α (MvPolynomial.coeff α P)) =
      ∑ α ∈ P.support, hasseDeriv β (MvPolynomial.monomial α (MvPolynomial.coeff α P)) := by
    simp only [hasseDeriv, map_sum, MvPolynomial.coeff_sum]
  rw [hsum, MvPolynomial.coeff_sum] at hm
  obtain ⟨α, hα_supp, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [hasseDeriv_monomial] at hα_ne
  split_ifs at hα_ne with hle
  · rw [MvPolynomial.coeff_monomial] at hα_ne
    split_ifs at hα_ne with hm_eq
    · subst hm_eq
      change (α - β).degree ≤ P.totalDegree - β.degree
      rw [degree_tsub_of_le hle]
      have hα_le : α.degree ≤ P.totalDegree :=
        Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hα_supp
      exact Nat.sub_le_sub_right hα_le _
    · exact absurd rfl hα_ne
  · simp at hα_ne

private lemma hasseDeriv_eq_zero_of_totalDegree_lt {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (β : σ →₀ ℕ) (P : MvPolynomial σ R) (h : P.totalDegree < β.degree) :
    hasseDeriv β P = 0 := by
  rw [← MvPolynomial.support_sum_monomial_coeff P]
  have hsum : hasseDeriv β (∑ α ∈ P.support, MvPolynomial.monomial α (MvPolynomial.coeff α P)) =
      ∑ α ∈ P.support, hasseDeriv β (MvPolynomial.monomial α (MvPolynomial.coeff α P)) := by
    simp only [hasseDeriv, map_sum, MvPolynomial.coeff_sum]
  rw [hsum]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [hasseDeriv_monomial]
  have hle_deg : α.degree ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hα
  have hnot : ¬ β ≤ α := fun hle =>
    not_lt_of_ge (le_trans (Finsupp.degree_mono hle) hle_deg) h
  rw [if_neg hnot]

/- ### Section 3: Line restriction and vanishing along lines -/

private noncomputable def linePoly {σ F : Type*} [CommRing F] (a v : σ → F) :
    MvPolynomial σ F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)

private lemma linePoly_monomial_coeff {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (a v : σ → F) (α : σ →₀ ℕ) (r : F) :
    (∀ d > α.degree, (linePoly a v (MvPolynomial.monomial α r)).coeff d = 0) ∧
    (linePoly a v (MvPolynomial.monomial α r)).coeff α.degree =
      MvPolynomial.eval v (MvPolynomial.monomial α r) := by
  induction α using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero']
    simp only [linePoly, MvPolynomial.eval₂Hom_C, finsupp_degree_zero, MvPolynomial.eval_C]
    refine ⟨fun d hd => Polynomial.coeff_C_of_ne_zero hd.ne', by simp⟩
  | single_add i k f hi hk ih =>
    clear hk
    induction k with
    | zero => simpa using ih
    | succ k ihk =>
      set g : σ →₀ ℕ := Finsupp.single i k + f
      have hsplit : Finsupp.single i (k + 1) + f = Finsupp.single i 1 + g := by
        ext j
        simp only [g, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]
      rw [hsplit]
      have hdeg : (Finsupp.single i 1 + g).degree = g.degree + 1 := by
        rw [finsupp_degree_add, Finsupp.degree_single, add_comm]
      have hmon : MvPolynomial.monomial (Finsupp.single i 1 + g) r =
          MvPolynomial.X i * MvPolynomial.monomial g r := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      rw [hmon, map_mul, map_mul]
      have hX : linePoly a v (MvPolynomial.X i) =
          Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X := by
        simp [linePoly]
      rw [hX, add_mul, mul_assoc]
      set p := linePoly a v (MvPolynomial.monomial g r)
      refine ⟨?_, ?_⟩
      · intro d hd
        rw [hdeg] at hd
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        have hd1 : d > g.degree := by omega
        have hd0 : d ≠ 0 := by omega
        rw [ihk.1 d hd1, mul_zero, zero_add]
        cases d with
        | zero => exact absurd rfl hd0
        | succ d' =>
          rw [mul_comm Polynomial.X p, Polynomial.coeff_mul_X]
          have hd' : d' > g.degree := by omega
          rw [ihk.1 d' hd', mul_zero]
      · rw [hdeg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          ihk.1 (g.degree + 1) (Nat.lt_succ_self _), mul_zero, zero_add,
          mul_comm Polynomial.X p, Polynomial.coeff_mul_X, ihk.2, MvPolynomial.eval_X]

private lemma linePoly_natDegree_le {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (a v : σ → F) (E : ℕ) (Q : MvPolynomial σ F) (hE : Q.totalDegree ≤ E) :
    (linePoly a v Q).natDegree ≤ E := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [← MvPolynomial.support_sum_monomial_coeff Q, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun α hα => ?_
  have hα_le : α.degree ≤ Q.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hα
  exact (linePoly_monomial_coeff a v α (MvPolynomial.coeff α Q)).1 d
    (lt_of_le_of_lt (le_trans hα_le hE) hd)

private lemma linePoly_coeff_top {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (a v : σ → F) (E : ℕ) (Q : MvPolynomial σ F) (hE : Q.totalDegree ≤ E) :
    (linePoly a v Q).coeff E = MvPolynomial.eval v (MvPolynomial.homogeneousComponent E Q) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum]
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff Q]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα_le : α.degree ≤ E := le_trans
    (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hα) hE
  by_cases hdeg : α.degree = E
  · rw [if_pos hdeg, ← hdeg]
    exact (linePoly_monomial_coeff a v α (MvPolynomial.coeff α Q)).2
  · rw [if_neg hdeg]
    exact (linePoly_monomial_coeff a v α (MvPolynomial.coeff α Q)).1 E
      (lt_of_le_of_ne hα_le hdeg)

private lemma linePoly_comp_C_add_X {σ F : Type*} [CommRing F]
    (a v : σ → F) (t₀ : F) (Q : MvPolynomial σ F) :
    (linePoly a v Q).comp (Polynomial.C t₀ + Polynomial.X) =
      linePoly (a + t₀ • v) v Q := by
  have hhom : (Polynomial.compRingHom (Polynomial.C t₀ + Polynomial.X)).comp (linePoly a v) =
      linePoly (a + t₀ • v) v := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [linePoly]
    · intro i
      rw [RingHom.comp_apply]
      simp only [linePoly, MvPolynomial.eval₂Hom_X', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).comp
        (Polynomial.C t₀ + Polynomial.X) =
        Polynomial.C (a i + t₀ * v i) + Polynomial.C (v i) * Polynomial.X
      simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
      rw [mul_add, ← Polynomial.C_mul, ← add_assoc, ← Polynomial.C_add, mul_comm (v i) t₀]
  exact RingHom.congr_fun hhom Q

private lemma linePoly_eq_eval_shiftAt {σ F : Type*} [CommRing F]
    (p v : σ → F) (Q : MvPolynomial σ F) :
    linePoly p v Q =
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)
        (shiftAt p Q) := by
  have hhom : linePoly p v =
      (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)).comp
        (shiftAt p) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [linePoly, shiftAt]
    · intro i; simp [linePoly, shiftAt]
  exact RingHom.congr_fun hhom Q

private lemma pow_X_sub_C_dvd_linePoly {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (a v : σ → F) (t₀ : F) (s : ℕ) (Q : MvPolynomial σ F)
    (hvan : ∀ β : σ →₀ ℕ, β.degree < s →
      MvPolynomial.eval (a + t₀ • v) (hasseDeriv β Q) = 0) :
    (Polynomial.X - Polynomial.C t₀) ^ s ∣ linePoly a v Q := by
  set h := linePoly (a + t₀ • v) v Q
  have hdiv : Polynomial.X ^ s ∣ h := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    change (linePoly (a + t₀ • v) v Q).coeff d = 0
    rw [linePoly_eq_eval_shiftAt, ← MvPolynomial.support_sum_monomial_coeff (shiftAt (a + t₀ • v) Q),
      map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod : β.prod (fun i e => (Polynomial.C (v i) * Polynomial.X) ^ e) =
        Polynomial.C (β.prod fun i e => v i ^ e) * Polynomial.X ^ β.degree := by
      simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← Polynomial.C_pow,
        ← map_prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    rw [hprod, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hdeg
    · have hβlt : β.degree < s := hdeg ▸ hd
      have hzero := hvan β hβlt
      rw [eval_hasseDeriv] at hzero
      simp [hzero]
    · rfl
  obtain ⟨u, hu⟩ := hdiv
  refine ⟨u.comp (Polynomial.X - Polynomial.C t₀), ?_⟩
  have hcomp : h.comp (Polynomial.X - Polynomial.C t₀) = linePoly a v Q := by
    change (linePoly (a + t₀ • v) v Q).comp (Polynomial.X - Polynomial.C t₀) = linePoly a v Q
    rw [← linePoly_comp_C_add_X a v t₀ Q, Polynomial.comp_assoc]
    simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [← hcomp, hu, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

private lemma linePoly_eq_zero_of_vanish {σ F : Type*} [Field F] [Fintype F] [Fintype σ]
    [DecidableEq σ] (a v : σ → F) (E s : ℕ) (Q : MvPolynomial σ F)
    (hE : Q.totalDegree ≤ E) (hEs : E < s * Fintype.card F)
    (hvan : ∀ (t₀ : F) (β : σ →₀ ℕ), β.degree < s →
      MvPolynomial.eval (a + t₀ • v) (hasseDeriv β Q) = 0) :
    linePoly a v Q = 0 := by
  classical
  by_contra hne
  set g := linePoly a v Q
  have hdeg : g.natDegree ≤ E := linePoly_natDegree_le a v E Q hE
  have hcount : ∀ t₀ : F, s ≤ g.roots.count t₀ := fun t₀ => by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hne]
    exact pow_X_sub_C_dvd_linePoly a v t₀ s Q (hvan t₀)
  have hsum_le : ∑ t₀ : F, g.roots.count t₀ ≤ g.roots.card := by
    have hcard : g.roots.card = ∑ t₀ ∈ g.roots.toFinset, g.roots.count t₀ := by
      simpa using (Multiset.toFinset_sum_count_eq g.roots).symm
    rw [hcard]
    refine le_of_eq (Finset.sum_subset (Finset.subset_univ _) fun t₀ _ ht => ?_).symm
    exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ht)
  have hlow : Fintype.card F * s ≤ g.roots.card := by
    calc Fintype.card F * s = ∑ _ : F, s := by simp
      _ ≤ ∑ t₀ : F, g.roots.count t₀ := Finset.sum_le_sum fun t₀ _ => hcount t₀
      _ ≤ g.roots.card := hsum_le
  have hroots_le : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  have : s * Fintype.card F ≤ E := by
    rw [mul_comm]; exact le_trans hlow (le_trans hroots_le hdeg)
  omega

/- ### Section 4: Key multiplicity vanishing lemma on `F^k` -/

private lemma monic_X_pow_sub_X {F : Type*} [Field F] {q : ℕ} (hq : 1 < q) :
    (Polynomial.X ^ q - Polynomial.X : Polynomial F).Monic := by
  apply Polynomial.monic_X_pow_sub
  rw [Polynomial.degree_X]
  exact_mod_cast hq

private lemma natDegree_X_pow_sub_X {F : Type*} [Field F] {q : ℕ} (hq : 1 < q) :
    (Polynomial.X ^ q - Polynomial.X : Polynomial F).natDegree = q := by
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simp [hq]

private lemma coeff_subst_zero_succ {F : Type*} [CommRing F] (k : ℕ)
    (β' : Fin k →₀ ℕ) (M : MvPolynomial (Fin (k + 1)) F) :
    MvPolynomial.coeff β'
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.cons (0 : MvPolynomial (Fin k) F) MvPolynomial.X) M) =
    MvPolynomial.coeff (Finsupp.cons 0 β') M := by
  set g : Fin (k + 1) → MvPolynomial (Fin k) F := Fin.cons 0 MvPolynomial.X
  induction M using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial α r =>
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod : α.prod (fun i e => g i ^ e) =
        if α 0 = 0 then MvPolynomial.monomial α.tail 1 else 0 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
      simp only [g, Fin.cons_zero, Fin.cons_succ]
      by_cases h0 : α 0 = 0
      · rw [if_pos h0, h0, pow_zero, one_mul]
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      · rw [if_neg h0, zero_pow h0, zero_mul]
    rw [hprod]
    by_cases h0 : α 0 = 0
    · rw [if_pos h0, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : α.tail = β' ↔ α = Finsupp.cons 0 β' := by
        constructor
        · intro h
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; rw [← h]; rfl
        · intro h
          rw [h]; ext j; simp
      by_cases heq : α.tail = β'
      · rw [if_pos heq, if_pos (hiff.mp heq)]
      · rw [if_neg heq, if_neg (mt hiff.mpr heq)]
    · rw [if_neg h0, mul_zero, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : α ≠ Finsupp.cons 0 β' := fun h => by
        have := congr_arg (fun f : Fin (k + 1) →₀ ℕ => f 0) h
        simp at this
        exact h0 this
      rw [if_neg hne]

private lemma eval_finSuccEquiv_symm_C_mul_X_pow {F : Type*} [CommRing F] (k : ℕ)
    (t₀ : F) (p : MvPolynomial (Fin k) F) (j : ℕ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.cons (MvPolynomial.C t₀) MvPolynomial.X)
      ((MvPolynomial.finSuccEquiv F k).symm (Polynomial.C p * Polynomial.X ^ j)) =
    p * MvPolynomial.C t₀ ^ j := by
  have h1 : (MvPolynomial.finSuccEquiv F k).symm (Polynomial.C p * Polynomial.X ^ j) =
      MvPolynomial.rename Fin.succ p * MvPolynomial.X 0 ^ j := by
    apply (MvPolynomial.finSuccEquiv F k).injective
    simp only [AlgEquiv.apply_symm_apply, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero]
    congr 1
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp [MvPolynomial.finSuccEquiv_apply]
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, ha]
  rw [h1, map_mul, map_pow, MvPolynomial.eval₂Hom_X', Fin.cons_zero]
  congr 1
  have hcomp : (MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.cons (MvPolynomial.C t₀) MvPolynomial.X : Fin (k + 1) → MvPolynomial (Fin k) F)).comp
      (MvPolynomial.rename (Fin.succ : Fin k → Fin (k + 1))).toRingHom =
      RingHom.id (MvPolynomial (Fin k) F) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact RingHom.congr_fun hcomp p

private lemma vanish_on_univ_eq_zero {F : Type*} [Field F] [Fintype F] :
    ∀ (k r : ℕ) (Q : MvPolynomial (Fin k) F),
    (∀ α ∈ Q.support, (∑ i : Fin k, α i / Fintype.card F) < r) →
    (∀ (x : Fin k → F) (β : Fin k →₀ ℕ), β.degree < r →
      MvPolynomial.eval x (hasseDeriv β Q) = 0) →
    Q = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro r Q hsupp hvan
    cases r with
    | zero =>
      ext α
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      have hlt := hsupp α (MvPolynomial.mem_support_iff.mpr hne)
      omega
    | succ r =>
      have h0 := hvan Fin.elim0 0 (by simp [finsupp_degree_zero])
      rw [hasseDeriv_zero_index] at h0
      ext α
      have hα : α = 0 := Subsingleton.elim α 0
      subst hα
      rw [MvPolynomial.coeff_zero]
      have hQ : Q = MvPolynomial.C (MvPolynomial.coeff 0 Q) := by
        ext β
        have hβ : β = 0 := Subsingleton.elim β 0
        subst hβ
        simp
      rw [hQ, MvPolynomial.eval_C] at h0
      exact h0
  | succ k ih_k =>
    intro r
    induction r with
    | zero =>
      intro Q hsupp _
      ext α
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      have hlt := hsupp α (MvPolynomial.mem_support_iff.mpr hne)
      omega
    | succ r ih_r =>
      intro Q hsupp hvan
      set q := Fintype.card F with hq_def
      have hq : 1 < q := Fintype.one_lt_card
      have hq_pos : 0 < q := lt_trans Nat.zero_lt_one hq
      set uF : Polynomial F := Polynomial.X ^ q - Polynomial.X
      have huF_monic : uF.Monic := monic_X_pow_sub_X hq
      have huF_deg : uF.natDegree = q := natDegree_X_pow_sub_X hq
      have huF_ne_one : uF ≠ 1 := fun h => by
        have := congr_arg Polynomial.natDegree h
        rw [huF_deg, Polynomial.natDegree_one] at this
        omega
      set e := MvPolynomial.finSuccEquiv F k
      set P : Polynomial (MvPolynomial (Fin k) F) := e Q
      set Q₁_poly : Polynomial (MvPolynomial (Fin k) F) :=
        ∑ d ∈ P.support, Polynomial.C (P.coeff d) *
          (((Polynomial.X ^ d : Polynomial F) /ₘ uF).map MvPolynomial.C)
      set R₀_poly : Polynomial (MvPolynomial (Fin k) F) :=
        ∑ d ∈ P.support, Polynomial.C (P.coeff d) *
          (((Polynomial.X ^ d : Polynomial F) %ₘ uF).map MvPolynomial.C)
      set u : Polynomial (MvPolynomial (Fin k) F) := Polynomial.X ^ q - Polynomial.X
      have hu_map : uF.map MvPolynomial.C = u := by
        simp [uF, u]
      have hdecomp_poly : R₀_poly + u * Q₁_poly = P := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        calc ∑ d ∈ P.support,
              (Polynomial.C (P.coeff d) * (((Polynomial.X ^ d : Polynomial F) %ₘ uF).map MvPolynomial.C) +
               u * (Polynomial.C (P.coeff d) * (((Polynomial.X ^ d : Polynomial F) /ₘ uF).map MvPolynomial.C)))
            = ∑ d ∈ P.support, Polynomial.C (P.coeff d) *
                (((Polynomial.X ^ d : Polynomial F) %ₘ uF +
                  uF * ((Polynomial.X ^ d : Polynomial F) /ₘ uF)).map MvPolynomial.C) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Polynomial.map_add, Polynomial.map_mul, hu_map]
              ring
          _ = ∑ d ∈ P.support, Polynomial.C (P.coeff d) * Polynomial.X ^ d := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Polynomial.modByMonic_add_div, Polynomial.map_pow, Polynomial.map_X]
          _ = P := P.as_sum_support_C_mul_X_pow.symm
      set Q₁ : MvPolynomial (Fin (k + 1)) F := e.symm Q₁_poly
      set R₀ : MvPolynomial (Fin (k + 1)) F := e.symm R₀_poly
      have hu_symm : e.symm u = MvPolynomial.X 0 ^ q - MvPolynomial.X 0 := by
        apply e.injective
        simp [e, u, MvPolynomial.finSuccEquiv_X_zero]
      have hdecomp : Q = R₀ + (MvPolynomial.X 0 ^ q - MvPolynomial.X 0) * Q₁ := by
        apply e.injective
        simp [Q₁, R₀, ← hu_symm, hdecomp_poly, P]
      have hR₀_deg : ∀ j ≥ q, R₀_poly.coeff j = 0 := by
        intro j hj
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
        have hlt : ((Polynomial.X ^ d : Polynomial F) %ₘ uF).natDegree < q := by
          rw [← huF_deg]
          exact Polynomial.natDegree_modByMonic_lt _ huF_monic huF_ne_one
        have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hj)
        rw [hzero, map_zero, mul_zero]
      have hR₀_supp : ∀ j (α' : Fin k →₀ ℕ), α' ∈ (R₀_poly.coeff j).support →
          (∑ i : Fin k, α' i / q) < r + 1 := by
        intro j α' hα'
        rw [MvPolynomial.mem_support_iff, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum] at hα'
        obtain ⟨d, hd_supp, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα'
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul] at hd_ne
        have hP_ne : MvPolynomial.coeff α' (P.coeff d) ≠ 0 := right_ne_zero_of_mul hd_ne
        rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hP_ne
        have hmem : α'.cons d ∈ Q.support := MvPolynomial.mem_support_iff.mpr hP_ne
        have hlt := hsupp (α'.cons d) hmem
        rw [Fin.sum_univ_succ] at hlt
        simp only [Finsupp.cons_zero, Finsupp.cons_succ] at hlt
        exact lt_of_le_of_lt (Nat.le_add_left _ _) hlt
      -- Step B: show R₀ = 0
      have hR₀_eval_zero : ∀ t₀ : F, R₀_poly.eval (MvPolynomial.C t₀) = 0 := by
        intro t₀
        set R₀_t := R₀_poly.eval (MvPolynomial.C t₀)
        apply ih_k (r + 1) R₀_t
        · intro α' hα'
          rw [MvPolynomial.mem_support_iff] at hα'
          change MvPolynomial.coeff α' (R₀_poly.eval (MvPolynomial.C t₀)) ≠ 0 at hα'
          rw [Polynomial.eval_eq_sum_range, MvPolynomial.coeff_sum] at hα'
          obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα'
          rw [mul_comm, ← map_pow, MvPolynomial.coeff_C_mul] at hj_ne
          exact hR₀_supp j α' (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hj_ne))
        · intro x' β' hβ'
          rw [eval_hasseDeriv]
          set evalZero : MvPolynomial (Fin (k + 1)) F →+* MvPolynomial (Fin k) F :=
            MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C t₀) MvPolynomial.X)
          have hR₀_t_eq : R₀_t = evalZero R₀ := by
            change R₀_poly.eval (MvPolynomial.C t₀) = evalZero (e.symm R₀_poly)
            conv_rhs => rw [R₀_poly.as_sum_support_C_mul_X_pow]
            rw [map_sum, map_sum, Polynomial.eval_eq_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact (eval_finSuccEquiv_symm_C_mul_X_pow k t₀ (R₀_poly.coeff j) j).symm
          set subst0 : MvPolynomial (Fin (k + 1)) F →+* MvPolynomial (Fin k) F :=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (Fin.cons (0 : MvPolynomial (Fin k) F) MvPolynomial.X)
          have hhom_eq : (shiftAt x').comp evalZero = subst0.comp (shiftAt (Fin.cons t₀ x')) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [shiftAt, evalZero, subst0]
            · intro i
              refine Fin.cases ?_ ?_ i
              · simp [shiftAt, evalZero, subst0]
              · intro j; simp [shiftAt, evalZero, subst0]
          have hR₀_shift : shiftAt x' R₀_t = subst0 (shiftAt (Fin.cons t₀ x') Q) := by
            rw [hR₀_t_eq]
            change ((shiftAt x').comp evalZero) R₀ = (subst0.comp (shiftAt (Fin.cons t₀ x'))) Q
            rw [hhom_eq, hdecomp, map_add, map_mul]
            have hu_zero : (subst0.comp (shiftAt (Fin.cons t₀ x')))
                (MvPolynomial.X 0 ^ q - MvPolynomial.X 0) = 0 := by
              rw [RingHom.comp_apply, map_sub, map_pow, map_sub, map_pow]
              simp only [shiftAt, subst0, MvPolynomial.eval₂Hom_X', Fin.cons_zero, map_add,
                MvPolynomial.eval₂Hom_C, add_zero, ← map_pow]
              rw [hq_def, FiniteField.pow_card, sub_self]
            rw [hu_zero, zero_mul, add_zero]
          rw [hR₀_shift, coeff_subst_zero_succ, ← eval_hasseDeriv]
          apply hvan (Fin.cons t₀ x') (Finsupp.cons 0 β')
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
          simpa [Finsupp.degree_eq_sum] using hβ'
      have hR₀_poly_zero : R₀_poly = 0 := by
        refine Polynomial.ext fun j => MvPolynomial.ext _ _ fun α' => ?_
        rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
        set f : Polynomial F :=
          ∑ i ∈ R₀_poly.support, Polynomial.C (MvPolynomial.coeff α' (R₀_poly.coeff i)) *
            Polynomial.X ^ i
        have hf_coeff : ∀ i, f.coeff i = MvPolynomial.coeff α' (R₀_poly.coeff i) := by
          intro i
          simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          by_cases hi : i ∈ R₀_poly.support
          · rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hbi; simp [hbi.symm]
            · intro hni; exact absurd hi hni
          · rw [Finset.sum_eq_zero]
            · simp [Polynomial.notMem_support_iff.mp hi]
            · intro b hb
              have hbi : b ≠ i := fun h => hi (h ▸ hb)
              simp [hbi.symm]
        have hf_zero : f = 0 := by
          by_contra hf_ne
          have hf_deg : f.natDegree < q := by
            have hle : f.natDegree ≤ q - 1 := by
              rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro i hi
              rw [hf_coeff, hR₀_deg i (by omega), MvPolynomial.coeff_zero]
            omega
          have hf_eval : ∀ t₀ : F, f.eval t₀ = 0 := fun t₀ => by
            have h0 := congr_arg (MvPolynomial.coeff α') (hR₀_eval_zero t₀)
            rw [MvPolynomial.coeff_zero, Polynomial.eval_eq_sum, Polynomial.sum_def,
              MvPolynomial.coeff_sum] at h0
            rw [Polynomial.eval_finsetSum]
            convert h0 using 2 with i _
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
              mul_comm (R₀_poly.coeff i), ← map_pow, MvPolynomial.coeff_C_mul, mul_comm]
          have hmem : ∀ t₀ : F, t₀ ∈ f.roots := fun t₀ =>
            (Polynomial.mem_roots hf_ne).mpr (hf_eval t₀)
          have hcard : q ≤ f.roots.card := by
            calc q = (Finset.univ : Finset F).card := rfl
              _ ≤ f.roots.toFinset.card := Finset.card_le_card (fun t₀ _ =>
                  Multiset.mem_toFinset.mpr (hmem t₀))
              _ ≤ f.roots.card := Multiset.toFinset_card_le _
          have hle := Polynomial.card_roots' f
          omega
        have := congr_arg (fun p : Polynomial F => p.coeff j) hf_zero
        rw [hf_coeff, Polynomial.coeff_zero] at this
        exact this
      have hR₀_zero : R₀ = 0 := by simp [R₀, hR₀_poly_zero]
      rw [hR₀_zero, zero_add] at hdecomp
      -- Step C: show Q₁ = 0 using ih_r
      have hQ₁_zero : Q₁ = 0 := by
        apply ih_r Q₁
        · intro α hα
          rw [MvPolynomial.mem_support_iff] at hα
          have hα_cons : α = α.tail.cons (α 0) := (Finsupp.cons_tail α).symm
          rw [hα_cons, ← MvPolynomial.finSuccEquiv_coeff_coeff] at hα
          change MvPolynomial.coeff α.tail ((e (e.symm Q₁_poly)).coeff (α 0)) ≠ 0 at hα
          rw [AlgEquiv.apply_symm_apply, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum] at hα
          obtain ⟨d, hd_supp, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul] at hd_ne
          have hdiv_ne : ((Polynomial.X ^ d : Polynomial F) /ₘ uF).coeff (α 0) ≠ 0 :=
            left_ne_zero_of_mul hd_ne
          have hP_ne : MvPolynomial.coeff α.tail (P.coeff d) ≠ 0 :=
            right_ne_zero_of_mul hd_ne
          have hdiv_poly_ne : ((Polynomial.X ^ d : Polynomial F) /ₘ uF) ≠ 0 := fun h => by
            rw [h, Polynomial.coeff_zero] at hdiv_ne; exact hdiv_ne rfl
          have hd_ge_q : q ≤ d := by
            by_contra hlt
            push Not at hlt
            have hdeg_lt : (Polynomial.X ^ d : Polynomial F).degree < uF.degree := by
              rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree huF_monic.ne_zero, huF_deg]
              exact_mod_cast hlt
            have hmod := (Polynomial.modByMonic_eq_self_iff huF_monic).mpr hdeg_lt
            have hadd := Polynomial.modByMonic_add_div (Polynomial.X ^ d : Polynomial F) uF
            rw [hmod] at hadd
            have hmul0 : uF * ((Polynomial.X ^ d : Polynomial F) /ₘ uF) = 0 := by
              simpa using hadd
            rcases mul_eq_zero.mp hmul0 with h1 | h2
            · exact huF_monic.ne_zero h1
            · exact hdiv_poly_ne h2
          have hα0_le : α 0 ≤ d - q := by
            have h1 := Polynomial.le_natDegree_of_ne_zero hdiv_ne
            rw [Polynomial.natDegree_divByMonic _ huF_monic, Polynomial.natDegree_X_pow,
              huF_deg] at h1
            exact h1
          have hdiv_lt : α 0 / q + 1 ≤ d / q := by
            have h1 : α 0 / q ≤ (d - q) / q := Nat.div_le_div_right hα0_le
            have h2 : (d - q) / q + 1 = d / q := by
              rw [← Nat.sub_add_cancel hd_ge_q, Nat.add_div_right _ hq_pos, Nat.add_sub_cancel]
            omega
          rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hP_ne
          have hlt := hsupp (α.tail.cons d) (MvPolynomial.mem_support_iff.mpr hP_ne)
          rw [Fin.sum_univ_succ] at hlt ⊢
          simp only [Finsupp.cons_zero, Finsupp.cons_succ, Finsupp.tail_apply] at hlt
          omega
        · intro x β hβ
          rw [eval_hasseDeriv]
          set G := shiftAt x Q₁
          have hshift : shiftAt x Q = (MvPolynomial.X 0 ^ q - MvPolynomial.X 0) * G := by
            rw [hdecomp, map_mul, map_sub, map_pow]
            congr 1
            simp only [shiftAt, MvPolynomial.eval₂Hom_X']
            rw [add_pow_card_mvPoly, ← map_pow, FiniteField.pow_card]
            ring
          have hvanG : ∀ γ : Fin (k + 1) →₀ ℕ, γ.degree < r + 1 →
              MvPolynomial.coeff γ ((MvPolynomial.X 0 ^ q - MvPolynomial.X 0) * G) = 0 := by
            intro γ hγ
            rw [← hshift, ← eval_hasseDeriv]
            exact hvan x γ hγ
          suffices ∀ (b : ℕ) (γ : Fin (k + 1) →₀ ℕ), γ 0 = b → γ.degree < r →
              MvPolynomial.coeff γ G = 0 by
            exact this (β 0) β rfl hβ
          intro b
          induction b using Nat.strong_induction_on with
          | h b ih_b =>
            intro γ hγ0 hγdeg
            set δ : Fin (k + 1) →₀ ℕ := γ + Finsupp.single 0 1
            have hδ_deg_eq : δ.degree = γ.degree + 1 := by
              rw [finsupp_degree_add, Finsupp.degree_single]
            have hδdeg : δ.degree < r + 1 := by omega
            have h0 := hvanG δ hδdeg
            rw [sub_mul, MvPolynomial.coeff_sub] at h0
            have hX1 : MvPolynomial.coeff δ (MvPolynomial.X 0 * G) = MvPolynomial.coeff γ G := by
              rw [show δ = Finsupp.single 0 1 + γ from add_comm _ _, MvPolynomial.coeff_X_mul]
            have hXq : MvPolynomial.coeff δ (MvPolynomial.X 0 ^ q * G) = 0 := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
              split_ifs with hle
              · rw [one_mul]
                set γ' := δ - Finsupp.single 0 q
                have hδ0 : δ 0 = b + 1 := by simp [δ, hγ0]
                have hq_le : q ≤ b + 1 := by
                  have := hle 0; simp [hδ0] at this; exact this
                have hγ'0 : γ' 0 < b := by
                  simp only [γ', Finsupp.coe_tsub, Pi.sub_apply, hδ0, Finsupp.single_eq_same]
                  omega
                have hγ'deg : γ'.degree < r := by
                  rw [degree_tsub_of_le hle, Finsupp.degree_single, hδ_deg_eq]
                  omega
                exact ih_b (γ' 0) hγ'0 γ' rfl hγ'deg
              · rfl
            rw [hXq, hX1, zero_sub, neg_eq_zero] at h0
            exact h0
      rw [hdecomp, hQ₁_zero, mul_zero]

/- ### Section 5: Main Bukh–Chao polynomial vanishing lemma on Kakeya sets -/

private noncomputable def exponentWeight (k q : ℕ) (α : Fin (k + 1) →₀ ℕ) : ℕ :=
  α.degree + (q - 1) * ∑ i : Fin k, α i.succ / q

private lemma kakeya_poly_eq_zero {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (K : Finset (Fin (k + 1) → F)) (hK : IsKakeyaFinite K)
    (m : ℕ) (P : MvPolynomial (Fin (k + 1)) F)
    (hsupp : ∀ α ∈ P.support, exponentWeight k (Fintype.card F) α < m * Fintype.card F)
    (hvan : ∀ p ∈ K, ∀ β : Fin (k + 1) →₀ ℕ, β.degree < m →
      MvPolynomial.eval p (hasseDeriv β P) = 0) :
    P = 0 := by
  classical
  by_contra hP_ne
  set q := Fintype.card F with hq_def
  have hq : 1 < q := Fintype.one_lt_card
  set D := P.totalDegree
  set PD := MvPolynomial.homogeneousComponent D P
  have hPD_ne : PD ≠ 0 := by
    have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
    obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_mem_eq_sup P.support hne
      (fun s : Fin (k + 1) →₀ ℕ => s.sum fun _ e => e)
    intro h0
    have hc := congr_arg (MvPolynomial.coeff α₀) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent] at hc
    have hdeg : α₀.degree = D := hmax.symm
    rw [if_pos hdeg] at hc
    exact (MvPolynomial.mem_support_iff.mp hα₀) hc
  have hD_lt : D < m * q := by
    obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hPD_ne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα₀
    split_ifs at hα₀ with hdeg
    · have hlt := hsupp α₀ (MvPolynomial.mem_support_iff.mpr hα₀)
      unfold exponentWeight at hlt
      omega
    · exact absurd rfl hα₀
  set r := min m ((m * q - D - 1) / (q - 1) + 1)
  have hPD_van : ∀ (v : Fin (k + 1) → F), v ≠ 0 → ∀ β : Fin (k + 1) →₀ ℕ, β.degree < r →
      MvPolynomial.eval v (hasseDeriv β PD) = 0 := by
    intro v hv β hβr
    by_cases hβD : D < β.degree
    · have hPD_deg : PD.totalDegree ≤ D := by
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro α hα
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα with hdeg
        · exact le_of_eq hdeg
        · exact absurd rfl hα
      rw [hasseDeriv_eq_zero_of_totalDegree_lt β PD (lt_of_le_of_lt hPD_deg hβD), map_zero]
    · push Not at hβD
      obtain ⟨a, ha⟩ := hK v hv
      have hβ_lt_m : β.degree < m := lt_of_lt_of_le hβr (min_le_left _ _)
      have hβ_bound : D + (q - 1) * β.degree < m * q := by
        have h1 : β.degree ≤ (m * q - D - 1) / (q - 1) := by
          have := lt_of_lt_of_le hβr (min_le_right _ _)
          omega
        have h2 : β.degree * (q - 1) ≤ m * q - D - 1 :=
          (Nat.le_div_iff_mul_le (by omega)).mp h1
        rw [mul_comm] at h2
        omega
      have hEs : D - β.degree < (m - β.degree) * q := by
        have hsub : (m - β.degree) * q = m * q - β.degree * q := Nat.sub_mul m β.degree q
        have hmul : β.degree * q = β.degree + (q - 1) * β.degree := by
          have : q = 1 + (q - 1) := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hdeg_Q : (hasseDeriv β P).totalDegree ≤ D - β.degree :=
        totalDegree_hasseDeriv_le β P
      have hvan_Q : ∀ (t₀ : F) (γ : Fin (k + 1) →₀ ℕ), γ.degree < m - β.degree →
          MvPolynomial.eval (a + t₀ • v) (hasseDeriv γ (hasseDeriv β P)) = 0 := by
        intro t₀ γ hγ
        rw [hasseDeriv_comp, map_mul, MvPolynomial.eval_C]
        have hdeg_sum : (β + γ).degree < m := by
          rw [finsupp_degree_add]; omega
        rw [hvan (a + t₀ • v) (ha t₀) (β + γ) hdeg_sum, mul_zero]
      have hline0 : linePoly a v (hasseDeriv β P) = 0 :=
        linePoly_eq_zero_of_vanish a v (D - β.degree) (m - β.degree) (hasseDeriv β P)
          hdeg_Q hEs hvan_Q
      have htop := linePoly_coeff_top a v (D - β.degree) (hasseDeriv β P) hdeg_Q
      rw [hline0, Polynomial.coeff_zero, hasseDeriv_homogeneousComponent_comm D β hβD P] at htop
      exact htop.symm
  -- Dehomogenize PD at X 0 = 1
  set dehomFn : Fin (k + 1) → MvPolynomial (Fin k) F := Fin.cons 1 MvPolynomial.X
  set dehom : MvPolynomial (Fin (k + 1)) F →+* MvPolynomial (Fin k) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C dehomFn
  set Q : MvPolynomial (Fin k) F := dehom PD
  have hQ_coeff : ∀ α' : Fin k →₀ ℕ,
      MvPolynomial.coeff α' Q =
        if α'.degree ≤ D then MvPolynomial.coeff (α'.cons (D - α'.degree)) PD else 0 := by
    intro α'
    have hPD_sum : PD = ∑ α ∈ PD.support, MvPolynomial.monomial α (MvPolynomial.coeff α PD) :=
      (MvPolynomial.support_sum_monomial_coeff PD).symm
    change MvPolynomial.coeff α' (dehom PD) = _
    conv_lhs => rw [hPD_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ α ∈ PD.support,
        MvPolynomial.coeff α' (dehom (MvPolynomial.monomial α (MvPolynomial.coeff α PD))) =
        if α.tail = α' then MvPolynomial.coeff α PD else 0 := by
      intro α _
      rw [MvPolynomial.eval₂Hom_monomial]
      have hprod : α.prod (fun i e => dehomFn i ^ e) = MvPolynomial.monomial α.tail 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
        simp only [dehomFn, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul]
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hterm]
    by_cases hle : α'.degree ≤ D
    · rw [if_pos hle]
      set target := α'.cons (D - α'.degree)
      by_cases hmem : target ∈ PD.support
      · rw [Finset.sum_eq_single target]
        · have : target.tail = α' := by ext j; simp [target]
          rw [if_pos this]
        · intro α hα hne
          rw [if_neg]
          intro htail
          apply hne
          have hα_deg : α.degree = D := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
            split_ifs at hα with hd
            · exact hd
            · exact absurd rfl hα
          ext i
          refine Fin.cases ?_ ?_ i
          · simp only [target, Finsupp.cons_zero]
            have hsum : α.degree = α 0 + α.tail.degree := by
              simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply]
            rw [htail] at hsum
            omega
          · intro j
            simp only [target, Finsupp.cons_succ]
            rw [← htail]; rfl
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [if_neg]
        intro htail
        have hα_deg : α.degree = D := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
          split_ifs at hα with hd
          · exact hd
          · exact absurd rfl hα
        have heq : α = target := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp only [target, Finsupp.cons_zero]
            have hsum : α.degree = α 0 + α.tail.degree := by
              simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply]
            rw [htail] at hsum
            omega
          · intro j
            simp only [target, Finsupp.cons_succ]
            rw [← htail]; rfl
        exact hmem (heq ▸ hα)
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [if_neg]
      intro htail
      have hα_deg : α.degree = D := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα with hd
        · exact hd
        · exact absurd rfl hα
      have hsum : α.degree = α 0 + α.tail.degree := by
        simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply]
      rw [htail] at hsum
      omega
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hPD_ne
    have hα₀_deg : α₀.degree = D := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα₀
      split_ifs at hα₀ with hd
      · exact hd
      · exact absurd rfl hα₀
    have hsum : α₀.degree = α₀ 0 + α₀.tail.degree := by
      simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply]
    have htail_le : α₀.tail.degree ≤ D := by omega
    have hcons : α₀.tail.cons (D - α₀.tail.degree) = α₀ := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp; omega
      · intro j; simp [Finsupp.tail_apply]
    intro h0
    have hc := congr_arg (MvPolynomial.coeff α₀.tail) h0
    rw [MvPolynomial.coeff_zero, hQ_coeff, if_pos htail_le, hcons] at hc
    exact (MvPolynomial.mem_support_iff.mp hα₀) hc
  have hQ_supp : ∀ α' ∈ Q.support, (∑ i : Fin k, α' i / q) < r := by
    intro α' hα'
    rw [MvPolynomial.mem_support_iff, hQ_coeff] at hα'
    split_ifs at hα' with hle
    · set α := α'.cons (D - α'.degree)
      have hα_in_P : α ∈ P.support := by
        rw [MvPolynomial.coeff_homogeneousComponent] at hα'
        split_ifs at hα' with hd
        · exact MvPolynomial.mem_support_iff.mpr hα'
        · exact absurd rfl hα'
      have hα_deg : α.degree = D := by
        rw [MvPolynomial.coeff_homogeneousComponent] at hα'
        split_ifs at hα' with hd
        · exact hd
        · exact absurd rfl hα'
      have hwt := hsupp α hα_in_P
      unfold exponentWeight at hwt
      rw [hα_deg] at hwt
      have hsum_eq : (∑ i : Fin k, α i.succ / q) = ∑ i : Fin k, α' i / q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [α]
      rw [hsum_eq] at hwt
      set S := ∑ i : Fin k, α' i / q
      have hS_lt_m : S < m := by
        have hqS : q * S ≤ D := by
          calc q * S = ∑ i : Fin k, q * (α' i / q) := by rw [Finset.mul_sum]
            _ ≤ ∑ i : Fin k, α' i := Finset.sum_le_sum fun i _ => Nat.mul_div_le (α' i) q
            _ = α'.degree := (Finsupp.degree_eq_sum α').symm
            _ ≤ D := hle
        have : q * S < m * q := by omega
        rw [mul_comm] at this
        exact Nat.lt_of_mul_lt_mul_right this
      have hS_lt_div : S < (m * q - D - 1) / (q - 1) + 1 := by
        have hle1 : S * (q - 1) ≤ m * q - D - 1 := by
          rw [mul_comm]; omega
        have hle2 : S ≤ (m * q - D - 1) / (q - 1) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hle1
        omega
      exact lt_min hS_lt_m hS_lt_div
    · exact absurd rfl hα'
  have hQ_van : ∀ (x' : Fin k → F) (β' : Fin k →₀ ℕ), β'.degree < r →
      MvPolynomial.eval x' (hasseDeriv β' Q) = 0 := by
    intro x' β' hβ'
    rw [eval_hasseDeriv]
    set subst0 : MvPolynomial (Fin (k + 1)) F →+* MvPolynomial (Fin k) F :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (0 : MvPolynomial (Fin k) F) MvPolynomial.X)
    set v : Fin (k + 1) → F := Fin.cons (1 : F) x'
    have hhom : (shiftAt x').comp dehom = subst0.comp (shiftAt v) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [shiftAt, dehom, subst0]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [shiftAt, dehom, dehomFn, subst0, v]
        · intro j; simp [shiftAt, dehom, dehomFn, subst0, v]
    have hsh : shiftAt x' Q = subst0 (shiftAt v PD) :=
      RingHom.congr_fun hhom PD
    rw [hsh, coeff_subst_zero_succ, ← eval_hasseDeriv]
    have hv_ne : v ≠ 0 := fun h => by
      have := congr_fun h 0
      simp [v] at this
    apply hPD_van v hv_ne (Finsupp.cons 0 β')
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simpa [Finsupp.degree_eq_sum] using hβ'
  exact hQ_ne (vanish_on_univ_eq_zero k r Q hQ_supp hQ_van)

/- ### Section 6: Counting simplex tuples, cardinality bound, and final inequality -/

private def simplexFinset (k N : ℕ) : Finset (Fin (k + 1) → Fin N) :=
  Finset.univ.filter (fun u => ∑ j : Fin (k + 1), (u j : ℕ) < N)

private lemma card_simplexFinset (k : ℕ) :
    ∀ N : ℕ, (simplexFinset k N).card = (N + k).choose (k + 1) := by
  induction k with
  | zero =>
    intro N
    have h : simplexFinset 0 N = Finset.univ := by
      ext u
      simp [simplexFinset]
    rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      pow_one, add_zero, Nat.choose_one_right]
  | succ k ih =>
    intro N
    cases N with
    | zero =>
      have h : simplexFinset (k + 1) 0 = ∅ := by
        ext u; exact Fin.elim0 (u 0)
      rw [h, Finset.card_empty, zero_add]
      exact (Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)).symm
    | succ N =>
      have hpart : (simplexFinset (k + 1) (N + 1)).card =
          ∑ t : Fin (N + 1),
            ((simplexFinset (k + 1) (N + 1)).filter (fun u => u 0 = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; simp
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro u ha hb
          simp only [Finset.mem_filter] at ha hb
          exact hab (ha.2.symm.trans hb.2)
      rw [hpart]
      have hfiber : ∀ t : Fin (N + 1),
          ((simplexFinset (k + 1) (N + 1)).filter (fun u => u 0 = t)).card =
            (simplexFinset k (N + 1 - (t : ℕ))).card := by
        intro t
        refine Finset.card_bij
          (fun u hu => fun i : Fin (k + 1) =>
            ⟨(u i.succ : ℕ), by
              simp only [Finset.mem_filter, simplexFinset, Finset.mem_univ, true_and] at hu
              rw [Fin.sum_univ_succ, hu.2] at hu
              have hle : (u i.succ : ℕ) ≤ ∑ j : Fin (k + 1), (u j.succ : ℕ) :=
                Finset.single_le_sum (f := fun j : Fin (k + 1) => (u j.succ : ℕ))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩)
          ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, simplexFinset, Finset.mem_univ, true_and] at hu ⊢
          rw [Fin.sum_univ_succ, hu.2] at hu
          omega
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Finset.mem_filter] at hu₁ hu₂
          funext j
          refine Fin.cases ?_ ?_ j
          · exact hu₁.2.trans hu₂.2.symm
          · intro i
            have := congr_arg Fin.val (congr_fun heq i)
            exact Fin.ext this
        · intro v hv
          simp only [simplexFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨Fin.cons t (fun i => ⟨(v i : ℕ), by
            have := (v i).isLt; omega⟩), ?_, ?_⟩
          · simp only [Finset.mem_filter, simplexFinset, Finset.mem_univ, true_and]
            refine ⟨?_, rfl⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · funext i; simp
      simp_rw [hfiber, ih]
      rw [Fin.sum_univ_eq_sum_range (fun t => (N + 1 - t + k).choose (k + 1))]
      have hrev : ∑ t ∈ Finset.range (N + 1), (N + 1 - t + k).choose (k + 1) =
          ∑ s ∈ Finset.range (N + 1), (s + (k + 1)).choose (k + 1) := by
        rw [← Finset.sum_range_reflect (fun s => (s + (k + 1)).choose (k + 1)) (N + 1)]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < N + 1 := Finset.mem_range.mp ht
        congr 1
        omega
      rw [hrev, Nat.sum_range_add_choose]
      congr 1
      omega

private def weightedFinset (k q m : ℕ) : Finset (Fin (k + 1) → Fin (m * q)) :=
  Finset.univ.filter (fun α =>
    (∑ j : Fin (k + 1), (α j : ℕ)) + (q - 1) * (∑ i : Fin k, (α i.succ : ℕ) / q) < m * q)

private lemma card_weightedFinset_le {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (K : Finset (Fin (k + 1) → F)) (hK : IsKakeyaFinite K) (m : ℕ) :
    (weightedFinset k (Fintype.card F) m).card ≤ K.card * (simplexFinset k m).card := by
  classical
  set q := Fintype.card F with hq_def
  have hq : 1 < q := Fintype.one_lt_card
  set A := weightedFinset k q m
  set B := simplexFinset k m
  let toPoly : (A → F) → MvPolynomial (Fin (k + 1)) F := fun c =>
    ∑ α : A, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j => (α.1 j : ℕ))) (c α)
  let evalMap : (A → F) → (K × B → F) := fun c pb =>
    MvPolynomial.eval pb.1.1
      (hasseDeriv (Finsupp.equivFunOnFinite.symm (fun j => (pb.2.1 j : ℕ))) (toPoly c))
  have hinj : Function.Injective evalMap := by
    intro c₁ c₂ hEq
    set P := toPoly (c₁ - c₂)
    have hP_sub : P = toPoly c₁ - toPoly c₂ := by
      simp only [P, toPoly, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
    have hP_supp : ∀ α ∈ P.support, exponentWeight k q α < m * q := by
      intro α hα
      rw [MvPolynomial.mem_support_iff] at hα
      simp only [P, toPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hα
      obtain ⟨a, _, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
      split_ifs at ha_ne with hEqα
      · rw [← hEqα]
        have ha_mem := a.2
        simp only [A, weightedFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
        simpa [exponentWeight, Finsupp.degree_eq_sum] using ha_mem
      · exact absurd rfl ha_ne
    have hP_van : ∀ p ∈ K, ∀ β : Fin (k + 1) →₀ ℕ, β.degree < m →
        MvPolynomial.eval p (hasseDeriv β P) = 0 := by
      intro p hp β hβ
      have hβ_lt : ∀ j : Fin (k + 1), β j < m := fun j => by
        have hle : β j ≤ β.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      let b_fun : Fin (k + 1) → Fin m := fun j => ⟨β j, hβ_lt j⟩
      have hb_mem : b_fun ∈ B := by
        simp only [B, simplexFinset, Finset.mem_filter, Finset.mem_univ, true_and, b_fun]
        simpa [Finsupp.degree_eq_sum] using hβ
      have hβ_eq : Finsupp.equivFunOnFinite.symm (fun j => (b_fun j : ℕ)) = β := by
        ext j; rfl
      have hpb := congr_fun hEq (⟨p, hp⟩, ⟨b_fun, hb_mem⟩)
      simp only [evalMap, hβ_eq] at hpb
      rw [hP_sub, hasseDeriv_sub, map_sub, hpb, sub_self]
    have hP_zero : P = 0 := kakeya_poly_eq_zero K hK m P hP_supp hP_van
    funext a
    have hc := congr_arg
      (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun j => (a.1 j : ℕ)))) hP_zero
    rw [MvPolynomial.coeff_zero] at hc
    simp only [P, toPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single a] at hc
    · rw [if_pos rfl, Pi.sub_apply, sub_eq_zero] at hc
      exact hc
    · intro a' _ hne
      rw [if_neg]
      intro hfun
      apply hne
      apply Subtype.ext
      funext j
      have := congr_arg (fun f : Fin (k + 1) →₀ ℕ => f j) hfun
      exact Fin.ext this
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  have hcard := Fintype.card_le_of_injective evalMap hinj
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe] at hcard
  exact (Nat.pow_le_pow_iff_right hq).mp hcard

private lemma weightedFinset_card_lower (k q t : ℕ) (hq : 1 < q) :
    q ^ k * (2 * q - 1) * (simplexFinset k (t * q)).card ≤
      (weightedFinset k q (t * (2 * q - 1) + k)).card := by
  set m := t * (2 * q - 1) + k
  have hq_pos : 0 < q := lt_trans Nat.zero_lt_one hq
  have h2q_pos : 0 < 2 * q - 1 := by omega
  let f : ((Fin k → Fin q) × Fin (2 * q - 1) × {u // u ∈ simplexFinset k (t * q)}) →
      {α // α ∈ weightedFinset k q m} := fun ⟨b, c, ⟨u, hu⟩⟩ =>
    let raw : Fin (k + 1) → ℕ :=
      Fin.cons ((2 * q - 1) * (u 0 : ℕ) + (c : ℕ))
        (fun i => q * (u i.succ : ℕ) + (b i : ℕ))
    have hwt : (∑ j : Fin (k + 1), raw j) + (q - 1) * (∑ i : Fin k, raw i.succ / q) < m * q := by
      simp only [simplexFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hdiv : ∀ i : Fin k, raw i.succ / q = (u i.succ : ℕ) := fun i => by
        simp only [raw, Fin.cons_succ]
        rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (b i).isLt, add_zero]
      have hsum_raw : (∑ j : Fin (k + 1), raw j) + (q - 1) * (∑ i : Fin k, raw i.succ / q) =
          (2 * q - 1) * (∑ j : Fin (k + 1), (u j : ℕ)) + (c : ℕ) + ∑ i : Fin k, (b i : ℕ) := by
        simp_rw [hdiv]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => (u j : ℕ))]
        simp only [raw, Fin.cons_zero, Fin.cons_succ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hq2 : q + (q - 1) = 2 * q - 1 := by omega
        calc (2 * q - 1) * (u 0 : ℕ) + (c : ℕ) +
              (q * ∑ i : Fin k, (u i.succ : ℕ) + ∑ i : Fin k, (b i : ℕ)) +
              (q - 1) * ∑ i : Fin k, (u i.succ : ℕ)
            = (2 * q - 1) * (u 0 : ℕ) + (q + (q - 1)) * ∑ i : Fin k, (u i.succ : ℕ) +
              (c : ℕ) + ∑ i : Fin k, (b i : ℕ) := by ring
          _ = (2 * q - 1) * ((u 0 : ℕ) + ∑ i : Fin k, (u i.succ : ℕ)) +
              (c : ℕ) + ∑ i : Fin k, (b i : ℕ) := by rw [hq2]; ring
      rw [hsum_raw]
      have hb_le : ∑ i : Fin k, (b i : ℕ) ≤ k * q := by
        calc ∑ i : Fin k, (b i : ℕ)
            ≤ ∑ _ : Fin k, q := Finset.sum_le_sum fun i _ => le_of_lt (b i).isLt
          _ = k * q := by simp
      have hc_lt : (c : ℕ) + 1 ≤ 2 * q - 1 := c.isLt
      have hu_le : (∑ j : Fin (k + 1), (u j : ℕ)) + 1 ≤ t * q := hu
      have h1 : (2 * q - 1) * (∑ j : Fin (k + 1), (u j : ℕ)) + (c : ℕ) + 1 ≤
          (2 * q - 1) * (t * q) := by
        calc (2 * q - 1) * (∑ j : Fin (k + 1), (u j : ℕ)) + (c : ℕ) + 1
            = (2 * q - 1) * (∑ j : Fin (k + 1), (u j : ℕ)) + ((c : ℕ) + 1) := by ring
          _ ≤ (2 * q - 1) * (∑ j : Fin (k + 1), (u j : ℕ)) + (2 * q - 1) := by omega
          _ = (2 * q - 1) * ((∑ j : Fin (k + 1), (u j : ℕ)) + 1) := by ring
          _ ≤ (2 * q - 1) * (t * q) := Nat.mul_le_mul_left _ hu_le
      have hmq : m * q = (2 * q - 1) * (t * q) + k * q := by
        simp only [m]; ring
      omega
    have hraw_lt : ∀ j : Fin (k + 1), raw j < m * q := fun j => by
      have hle : raw j ≤ ∑ j' : Fin (k + 1), raw j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    ⟨fun j => ⟨raw j, hraw_lt j⟩, by
      simpa [weightedFinset] using hwt⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, c₁, ⟨u₁, hu₁⟩⟩ ⟨b₂, c₂, ⟨u₂, hu₂⟩⟩ hEq
    have hval : ∀ j : Fin (k + 1), (f ⟨b₁, c₁, ⟨u₁, hu₁⟩⟩).1 j = (f ⟨b₂, c₂, ⟨u₂, hu₂⟩⟩).1 j :=
      fun j => congr_fun (congr_arg Subtype.val hEq) j
    have h0 := congr_arg Fin.val (hval 0)
    simp only [f, Fin.cons_zero] at h0
    have hc_eq : c₁ = c₂ := by
      apply Fin.ext
      have := congr_arg (· % (2 * q - 1)) h0
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt] at this
      exact this
    have hu0_eq : u₁ 0 = u₂ 0 := by
      apply Fin.ext
      have := congr_arg (· / (2 * q - 1)) h0
      simp only [Nat.mul_add_div h2q_pos, Nat.div_eq_of_lt c₁.isLt, Nat.div_eq_of_lt c₂.isLt,
        add_zero] at this
      exact this
    have hi_eq : ∀ i : Fin k, b₁ i = b₂ i ∧ u₁ i.succ = u₂ i.succ := fun i => by
      have hi := congr_arg Fin.val (hval i.succ)
      simp only [f, Fin.cons_succ] at hi
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · have := congr_arg (· % q) hi
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (b₁ i).isLt,
          Nat.mod_eq_of_lt (b₂ i).isLt] at this
        exact this
      · have := congr_arg (· / q) hi
        simp only [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (b₁ i).isLt,
          Nat.div_eq_of_lt (b₂ i).isLt, add_zero] at this
        exact this
    have hb_eq : b₁ = b₂ := funext fun i => (hi_eq i).1
    have hu_eq : u₁ = u₂ := funext fun j => Fin.cases hu0_eq (fun i => (hi_eq i).2) j
    subst hb_eq; subst hc_eq; subst hu_eq; rfl
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  simpa [mul_assoc] using hcard

private lemma nat_le_of_pow_bound {A B C D d : ℕ} (hd : 0 < d)
    (h : ∀ t : ℕ, 0 < t → A * t ^ d ≤ B * (t * C + D) ^ d) :
    A ≤ B * C ^ d := by
  by_contra hlt
  push Not at hlt
  set t := B * (C + D) ^ d + 1
  have ht : 0 < t := Nat.succ_pos _
  have hstep := h t ht
  have hexp : (t * C + D) ^ d ≤ C ^ d * t ^ d + t ^ (d - 1) * (C + D) ^ d := by
    rw [add_pow]
    simp only [Nat.cast_id]
    have hsplit : ∑ j ∈ Finset.range (d + 1), (t * C) ^ j * D ^ (d - j) * d.choose j =
        (t * C) ^ d + ∑ j ∈ Finset.range d, (t * C) ^ j * D ^ (d - j) * d.choose j := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, mul_one,
        add_comm]
    rw [hsplit, mul_pow, mul_comm (t ^ d) (C ^ d)]
    refine Nat.add_le_add_left ?_ _
    calc ∑ j ∈ Finset.range d, (t * C) ^ j * D ^ (d - j) * d.choose j
        ≤ ∑ j ∈ Finset.range d, t ^ (d - 1) * (C ^ j * D ^ (d - j) * d.choose j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ d - 1 := by
            have := Finset.mem_range.mp hj; omega
          rw [mul_pow, mul_assoc, mul_assoc, ← mul_assoc (C ^ j)]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hj_le)
      _ = t ^ (d - 1) * ∑ j ∈ Finset.range d, C ^ j * D ^ (d - j) * d.choose j := by
          rw [Finset.mul_sum]
      _ ≤ t ^ (d - 1) * ∑ j ∈ Finset.range (d + 1), C ^ j * D ^ (d - j) * d.choose j := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Finset.sum_range_succ]
          exact Nat.le_add_right _ _
      _ = t ^ (d - 1) * (C + D) ^ d := by rw [add_pow C D d]; simp only [Nat.cast_id]
  have htd : t * t ^ (d - 1) = t ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
  have hstrict : B * (t * C + D) ^ d < (B * C ^ d + 1) * t ^ d := by
    calc B * (t * C + D) ^ d
        ≤ B * (C ^ d * t ^ d + t ^ (d - 1) * (C + D) ^ d) := Nat.mul_le_mul_left B hexp
      _ = B * C ^ d * t ^ d + (B * (C + D) ^ d) * t ^ (d - 1) := by ring
      _ < B * C ^ d * t ^ d + t * t ^ (d - 1) := by
          apply Nat.add_lt_add_left
          exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos ht)
      _ = (B * C ^ d + 1) * t ^ d := by rw [htd]; ring
  have hge : (B * C ^ d + 1) * t ^ d ≤ A * t ^ d :=
    Nat.mul_le_mul_right _ hlt
  omega

end Helpers

theorem kakeya_finite {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n)
    (K : Finset (Fin n → F)) (hK : IsKakeyaFinite K) :
    card F ^ n / (2 - 1 / card F : ℚ) ^ (n - 1) ≤ K.card := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    set q := Fintype.card F with hq_def
    have hq : 1 < q := Fintype.one_lt_card
    have hq_pos : 0 < q := lt_trans Nat.zero_lt_one hq
    have hnat : q ^ (2 * k + 1) ≤ K.card * (2 * q - 1) ^ k := by
      have hpow : ∀ t : ℕ, 0 < t →
          (q ^ (2 * k + 1) * (2 * q - 1)) * t ^ (k + 1) ≤
            K.card * (t * (2 * q - 1) + 2 * k) ^ (k + 1) := by
        intro t _
        have h1 := weightedFinset_card_lower k q t hq
        have h2 := card_weightedFinset_le K hK (t * (2 * q - 1) + k)
        have h12 := le_trans h1 h2
        rw [card_simplexFinset, card_simplexFinset] at h12
        have hfac := Nat.mul_le_mul_left (k + 1).factorial h12
        have hlow : (t * q) ^ (k + 1) ≤ (t * q + k).descFactorial (k + 1) := by
          rw [Nat.descFactorial_eq_prod_range]
          calc (t * q) ^ (k + 1) = ∏ _ ∈ Finset.range (k + 1), (t * q) := by simp
            _ ≤ ∏ i ∈ Finset.range (k + 1), (t * q + k - i) := by
              refine Finset.prod_le_prod' fun i hi => ?_
              have := Finset.mem_range.mp hi; omega
        have hhigh : (t * (2 * q - 1) + k + k).descFactorial (k + 1) ≤
            (t * (2 * q - 1) + 2 * k) ^ (k + 1) := by
          rw [Nat.descFactorial_eq_prod_range]
          calc ∏ i ∈ Finset.range (k + 1), (t * (2 * q - 1) + k + k - i)
              ≤ ∏ _ ∈ Finset.range (k + 1), (t * (2 * q - 1) + 2 * k) := by
                refine Finset.prod_le_prod' fun i _ => by omega
            _ = (t * (2 * q - 1) + 2 * k) ^ (k + 1) := by simp
        have hdesc1 : (k + 1).factorial * (t * q + k).choose (k + 1) =
            (t * q + k).descFactorial (k + 1) :=
          (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        have hdesc2 : (k + 1).factorial * (t * (2 * q - 1) + k + k).choose (k + 1) =
            (t * (2 * q - 1) + k + k).descFactorial (k + 1) :=
          (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        have hmid : q ^ k * (2 * q - 1) * (t * q + k).descFactorial (k + 1) ≤
            K.card * (t * (2 * q - 1) + k + k).descFactorial (k + 1) := by
          calc q ^ k * (2 * q - 1) * (t * q + k).descFactorial (k + 1)
              = (k + 1).factorial * (q ^ k * (2 * q - 1) * (t * q + k).choose (k + 1)) := by
                rw [← hdesc1]; ring
            _ ≤ (k + 1).factorial * (K.card * (t * (2 * q - 1) + k + k).choose (k + 1)) := hfac
            _ = K.card * (t * (2 * q - 1) + k + k).descFactorial (k + 1) := by
                rw [← hdesc2]; ring
        calc (q ^ (2 * k + 1) * (2 * q - 1)) * t ^ (k + 1)
            = q ^ k * (2 * q - 1) * (t * q) ^ (k + 1) := by
              rw [mul_pow, show 2 * k + 1 = k + (k + 1) by omega, pow_add]; ring
          _ ≤ q ^ k * (2 * q - 1) * (t * q + k).descFactorial (k + 1) :=
              Nat.mul_le_mul_left _ hlow
          _ ≤ K.card * (t * (2 * q - 1) + k + k).descFactorial (k + 1) := hmid
          _ ≤ K.card * (t * (2 * q - 1) + 2 * k) ^ (k + 1) :=
              Nat.mul_le_mul_left _ hhigh
      have hlim := nat_le_of_pow_bound (Nat.succ_pos k) hpow
      rw [pow_succ (2 * q - 1) k, ← mul_assoc] at hlim
      exact Nat.le_of_mul_le_mul_right hlim (by omega)
    have hq_rat : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    have h2q_rat : (0 : ℚ) < (2 * (q : ℚ) - 1) := by
      have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      linarith
    have hden_eq : (2 - 1 / (q : ℚ)) = (2 * (q : ℚ) - 1) / (q : ℚ) := by
      field_simp
    have hden_pos : (0 : ℚ) < (2 - 1 / (q : ℚ)) ^ k := by
      rw [hden_eq]
      exact pow_pos (div_pos h2q_rat hq_rat) k
    rw [Nat.add_sub_cancel, div_le_iff₀ hden_pos, hden_eq, div_pow, mul_div_assoc',
      le_div_iff₀ (pow_pos hq_rat k)]
    have hcast : ((q : ℚ) ^ (2 * k + 1)) ≤ (K.card : ℚ) * ((2 * q - 1 : ℕ) : ℚ) ^ k := by
      exact_mod_cast hnat
    have hsub_cast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * q), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub_cast] at hcast
    calc (q : ℚ) ^ (k + 1) * (q : ℚ) ^ k = (q : ℚ) ^ (2 * k + 1) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ (K.card : ℚ) * (2 * (q : ℚ) - 1) ^ k := hcast

end OpenProofs.Kakeya
