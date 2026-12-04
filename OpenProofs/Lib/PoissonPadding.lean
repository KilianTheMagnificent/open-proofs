import OpenProofs.Lib.Poisson

/-! Padding a Poisson endomorphism with identity pairs preserves non-surjectivity. -/

open MvPolynomial Arxiv.«math.0608009»
namespace OpenProofs.Lib

variable {K : Type*} [Field K] {m n : ℕ}

lemma ppBracketRenameXOutside (f : Fin m → Fin n)
    (p : MvPolynomial (Fin m ⊕ Fin m) K) (v : Fin n ⊕ Fin n)
    (hv : ¬ ∃ a, Sum.map f f a = v) :
    poissonBracket (rename (Sum.map f f) p) (X v) = 0 := by
  rcases v with j | j
  · rw [ppBracketXInl]
    have hout : ∀ a, Sum.map f f a ≠ Sum.inr j := by
      rintro (a | a) h
      · cases h
      · exact hv ⟨Sum.inl a, congrArg Sum.inl (Sum.inr.inj h)⟩
    rw [ppDerivRenameOutside _ _ _ hout, neg_zero]
  · rw [ppBracketXInr]
    have hout : ∀ a, Sum.map f f a ≠ Sum.inl j := by
      rintro (a | a) h
      · exact hv ⟨Sum.inr a, congrArg Sum.inr (Sum.inl.inj h)⟩
      · cases h
    exact ppDerivRenameOutside _ _ _ hout

noncomputable def ppPadImages (f : Fin m → Fin n)
    (φ : MvPolynomial (Fin m ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m ⊕ Fin m) K) :
    Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) K :=
  Function.extend (Sum.map f f) (fun a => rename (Sum.map f f) (φ (X a))) X

noncomputable def ppPadEnd (f : Fin m → Fin n)
    (φ : MvPolynomial (Fin m ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m ⊕ Fin m) K) :
    MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] MvPolynomial (Fin n ⊕ Fin n) K :=
  aeval (ppPadImages f φ)

lemma ppPadOnRange (f : Fin m → Fin n) (hf : Function.Injective f)
    (φ : MvPolynomial (Fin m ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m ⊕ Fin m) K)
    (a : Fin m ⊕ Fin m) :
    ppPadEnd f φ (X (Sum.map f f a)) = rename (Sum.map f f) (φ (X a)) := by
  simp only [ppPadEnd, aeval_X, ppPadImages, (ppSumMapInjective f hf).extend_apply]

lemma ppPadOutside (f : Fin m → Fin n)
    (φ : MvPolynomial (Fin m ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m ⊕ Fin m) K)
    (v : Fin n ⊕ Fin n) (hv : ¬ ∃ a, Sum.map f f a = v) :
    ppPadEnd f φ (X v) = X v := by
  simp only [ppPadEnd, aeval_X, ppPadImages, Function.extend_apply' _ _ _ hv]

lemma ppPadIsPoisson (f : Fin m → Fin n) (hf : Function.Injective f)
    (φ : MvPolynomial (Fin m ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m ⊕ Fin m) K)
    (hφ : IsPoissonEndomorphism φ) : IsPoissonEndomorphism (ppPadEnd f φ) := by
  classical
  intro v w
  by_cases hv : ∃ a, Sum.map f f a = v
  · obtain ⟨a, rfl⟩ := hv
    rw [ppPadOnRange f hf]
    by_cases hw : ∃ b, Sum.map f f b = w
    · obtain ⟨b, rfl⟩ := hw
      rw [ppPadOnRange f hf, ppBracketRename f hf, hφ]
      simpa only [rename_X] using (ppBracketRename f hf (X a) (X b)).symm
    · rw [ppPadOutside f φ w hw, ppBracketRenameXOutside f _ w hw]
      simpa only [rename_X] using (ppBracketRenameXOutside f (X a) w hw).symm
  · rw [ppPadOutside f φ v hv]
    by_cases hw : ∃ b, Sum.map f f b = w
    · obtain ⟨b, rfl⟩ := hw
      rw [ppPadOnRange f hf, poissonBracket_swap, ppBracketRenameXOutside f _ v hv]
      have h := ppBracketRenameXOutside f (X b : MvPolynomial (Fin m ⊕ Fin m) K) v hv
      simp only [rename_X] at h
      rw [poissonBracket_swap (X v), h, neg_zero]
    · rw [ppPadOutside f φ w hw]

lemma ppPadNotSurjective (f : Fin m → Fin n) (hf : Function.Injective f)
    (φ : MvPolynomial (Fin m ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m ⊕ Fin m) K)
    (hφ : ¬ Function.Surjective φ) : ¬ Function.Surjective (ppPadEnd f φ) := by
  classical
  let g := Sum.map f f
  have hg : Function.Injective g := ppSumMapInjective f hf
  have hr (a : Fin m ⊕ Fin m) : killCompl (R := K) hg (X (g a)) = X a := by
    rw [← rename_X]
    exact killCompl_rename_app hg (X a)
  have hz (v : Fin n ⊕ Fin n) (hv : ¬ ∃ a, g a = v) :
      killCompl (R := K) hg (X v) = 0 := by
    simp only [killCompl, aeval_X, Set.mem_range, dif_neg hv]
  have hc : (killCompl hg).comp (ppPadEnd f φ) = φ.comp (killCompl hg) := by
    apply algHom_ext
    intro v
    change killCompl hg (ppPadEnd f φ (X v)) = φ (killCompl hg (X v))
    by_cases hv : ∃ a, g a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [show g a = Sum.map f f a from rfl, ppPadOnRange f hf,
        killCompl_rename_app hg, hr]
    · rw [ppPadOutside f φ v hv, hz v hv, map_zero]
  intro hs
  apply hφ
  intro p
  obtain ⟨q, hq⟩ := hs (rename g p)
  refine ⟨killCompl hg q, ?_⟩
  have he := AlgHom.congr_fun hc q
  change killCompl hg (ppPadEnd f φ q) = φ (killCompl hg q) at he
  rw [hq, killCompl_rename_app] at he
  exact he.symm

end OpenProofs.Lib
