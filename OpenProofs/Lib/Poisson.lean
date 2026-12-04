import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture

/-! Renaming canonical pairs preserves the Poisson bracket. -/

open MvPolynomial
namespace OpenProofs.Lib

variable {R σ τ : Type*} [CommRing R]

lemma ppDerivRenameOutside (f : σ → τ) (p : MvPolynomial σ R) (i : τ)
    (hi : ∀ a, f a ≠ i) : pderiv i (rename f p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨a, _, ha⟩ := mem_vars_rename f p h
  exact hi a ha

lemma ppSumMapInjective (f : σ → τ) (hf : Function.Injective f) :
    Function.Injective (Sum.map f f) := by
  intro a b h
  cases a <;> cases b <;> simp_all [hf.eq_iff]

lemma ppBracketRename [Fintype σ] [Fintype τ] (f : σ → τ)
    (hf : Function.Injective f) (p q : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket (rename (Sum.map f f) p) (rename (Sum.map f f) q) =
      rename (Sum.map f f) (poissonBracket p q) := by
  classical
  let g := Sum.map f f
  have hg : Function.Injective g := ppSumMapInjective f hf
  let F : τ → MvPolynomial (τ ⊕ τ) R := fun j =>
    pderiv (Sum.inl j) (rename g p) * pderiv (Sum.inr j) (rename g q) -
    pderiv (Sum.inr j) (rename g p) * pderiv (Sum.inl j) (rename g q)
  have hout : ∀ j, j ∉ Finset.univ.image f → F j = 0 := by
    intro j hj
    have hj' : ∀ a, f a ≠ j := by
      intro a ha
      exact hj (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
    have hil : ∀ a, g a ≠ Sum.inl j := by
      rintro (a | a) h
      · exact hj' a (Sum.inl.inj h)
      · cases h
    have hir : ∀ a, g a ≠ Sum.inr j := by
      rintro (a | a) h
      · cases h
      · exact hj' a (Sum.inr.inj h)
    dsimp [F]
    rw [ppDerivRenameOutside g p (Sum.inl j) hil,
      ppDerivRenameOutside g p (Sum.inr j) hir]
    simp
  calc
    poissonBracket (rename g p) (rename g q) = ∑ j ∈ Finset.univ.image f, F j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hout j hj)
    _ = ∑ i : σ, F (f i) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hf hab
    _ = rename g (poissonBracket p q) := by
      rw [poissonBracket, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change pderiv (g (Sum.inl i)) (rename g p) *
          pderiv (g (Sum.inr i)) (rename g q) -
          pderiv (g (Sum.inr i)) (rename g p) *
          pderiv (g (Sum.inl i)) (rename g q) = _
      rw [pderiv_rename hg, pderiv_rename hg, pderiv_rename hg, pderiv_rename hg]
      simp only [map_sub, map_mul]

section Laws
variable [Fintype σ] (p q r : MvPolynomial (σ ⊕ σ) R)

lemma ppBracketAddLeft : poissonBracket (p + q) r =
    poissonBracket p r + poissonBracket q r := by
  simp only [poissonBracket, map_add, add_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma ppBracketMulLeft : poissonBracket (p * q) r =
    p * poissonBracket q r + q * poissonBracket p r := by
  simp only [poissonBracket, Derivation.leibniz, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma ppBracketNegLeft : poissonBracket (-p) q = -poissonBracket p q := by
  simp only [poissonBracket, map_neg]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma ppBracketPowLeft (n : ℕ) : poissonBracket (p ^ n) q =
    (n : MvPolynomial (σ ⊕ σ) R) * p ^ (n - 1) * poissonBracket p q := by
  simp only [poissonBracket, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma ppBracketAddRight : poissonBracket p (q + r) =
    poissonBracket p q + poissonBracket p r := by
  rw [poissonBracket_swap p (q + r), ppBracketAddLeft,
    poissonBracket_swap q p, poissonBracket_swap r p]
  ring

lemma ppBracketMulRight : poissonBracket p (q * r) =
    q * poissonBracket p r + r * poissonBracket p q := by
  rw [poissonBracket_swap p (q * r), ppBracketMulLeft,
    poissonBracket_swap r p, poissonBracket_swap q p]
  ring

lemma ppBracketNegRight : poissonBracket p (-q) = -poissonBracket p q := by
  rw [poissonBracket_swap p (-q), ppBracketNegLeft, poissonBracket_swap q p]
  ring

lemma ppBracketPowRight (n : ℕ) : poissonBracket p (q ^ n) =
    (n : MvPolynomial (σ ⊕ σ) R) * q ^ (n - 1) * poissonBracket p q := by
  rw [poissonBracket_swap p (q ^ n), ppBracketPowLeft, poissonBracket_swap q p]
  ring

lemma ppBracketCLeft (a : R) : poissonBracket (C a) p = 0 := by
  simp [poissonBracket]

lemma ppBracketCRight (a : R) : poissonBracket p (C a) = 0 := by
  rw [poissonBracket_swap, ppBracketCLeft, neg_zero]

omit [Fintype σ] in
lemma ppDerivOfNat (i : σ ⊕ σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : MvPolynomial (σ ⊕ σ) R) = 0 := by
  rw [← map_ofNat (C : R →+* MvPolynomial (σ ⊕ σ) R)]
  exact pderiv_C

lemma ppBracketOfNatLeft (n : ℕ) [n.AtLeastTwo] :
    poissonBracket (ofNat(n) : MvPolynomial (σ ⊕ σ) R) p = 0 := by
  simp [poissonBracket, ppDerivOfNat]

lemma ppBracketOfNatRight (n : ℕ) [n.AtLeastTwo] :
    poissonBracket p (ofNat(n) : MvPolynomial (σ ⊕ σ) R) = 0 := by
  simp [poissonBracket, ppDerivOfNat]

lemma ppBracketOneLeft : poissonBracket (1 : MvPolynomial (σ ⊕ σ) R) p = 0 := by
  simp [poissonBracket]

lemma ppBracketOneRight : poissonBracket p (1 : MvPolynomial (σ ⊕ σ) R) = 0 := by
  simp [poissonBracket]

lemma ppBracketXInl (j : σ) : poissonBracket p (X (Sum.inl j)) =
    -pderiv (Sum.inr j) p := by
  classical
  simp [poissonBracket, pderiv_X, Pi.single_apply, mul_ite]

lemma ppBracketXInr (j : σ) : poissonBracket p (X (Sum.inr j)) =
    pderiv (Sum.inl j) p := by
  classical
  simp [poissonBracket, pderiv_X, Pi.single_apply, mul_ite]

end Laws
end OpenProofs.Lib
