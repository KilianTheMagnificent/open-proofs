import OpenProofs.Lib.MonochromaticQuantumGraph6x3Slice

/-! Each edge of a hypothetical three-colour solution has at most one nonzero entry. -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

private theorem uniqueRootColumn (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (l : Fin 6) (hl : l ≠ 0) (a b r₁ r₂ : Fin 3)
    (ha : mqgs_orderedWeight W 0 l r₁ a ≠ 0) (hb : mqgs_orderedWeight W 0 l r₂ b ≠ 0) : a = b := by
  classical
  by_contra hab
  let M := mqgs_orderedWeight W
  choose n hn0 hn using fun i : Fin 3 =>
    mqgs_exists_fullColumnAtZero_domain (n := 4) (by decide) (by decide) W hW i
  have full (i d r : Fin 3) (hd : d ≠ i) : M 0 (n i) r d = 0 := by
    simpa [M, mqgs_orderedWeight_of_lt _ _ _ _ _ (Fin.pos_iff_ne_zero.mpr (hn0 i))] using (hn i).2 r d hd
  have seen (i : Fin 3) : ∃ r, M 0 (n i) r i ≠ 0 := by
    simpa [M, mqgs_orderedWeight_of_lt _ _ _ _ _ (Fin.pos_iff_ne_zero.mpr (hn0 i))] using (hn i).1
  have inj : Function.Injective n := by
    intro i j he
    by_contra hij
    obtain ⟨r, hr⟩ := seen i
    exact hr (he ▸ full j i r hij)
  have hnl (i : Fin 3) : n i ≠ l := by
    intro he
    by_cases hia : a = i
    · exact hb (he ▸ full i b r₂ (fun hbi => hab (hia.trans hbi.symm)))
    · exact ha (he ▸ full i a r₁ hia)
  let used : Fin 5 → Fin 6 := ![0,n 0,n 1,n 2,l]
  have missing : ¬ Function.Surjective used := by
    intro hs
    have hc := Fintype.card_le_of_surjective _ hs
    simp at hc
  obtain ⟨h, nh⟩ := not_forall.mp missing
  have h0 : (0 : Fin 6) ≠ h := fun eq => nh ⟨0, eq⟩
  have lh : l ≠ h := fun eq => nh ⟨4, eq⟩
  have hnh (i : Fin 3) : n i ≠ h := by
    fin_cases i
    · exact fun eq => nh ⟨1, eq⟩
    · exact fun eq => nh ⟨2, eq⟩
    · exact fun eq => nh ⟨3, eq⟩
  let col (p : Fin 6 × Fin 3) (r : Fin 3) := M 0 p.1 r p.2
  obtain ⟨x, hr, hx⟩ := genericRootTest col
  let s := starOf M x n l h
  have nonzero (v : Fin 6) (d r : Fin 3) (hnz : M 0 v r d ≠ 0) : rootColumn M x v d ≠ 0 :=
    hx (v,d) (fun eq => hnz (congrFun eq r))
  have hα (i : Fin 3) : s.alpha i ≠ 0 := by
    obtain ⟨r, hnz⟩ := seen i
    exact nonzero _ _ r hnz
  have eqs : s.equations := by
    apply starOfEquations W hW
    · intro i j k hij hik hjk
      apply List.nodup_ofFn.mp
      change [0,n i,n j,n k,l,h].Nodup
      simp [inj.eq_iff, fun c => (hn0 c).symm, hl.symm, h0, hnl, hnh, lh, hij, hik, hjk]
    · intro i d hd
      change (∑ r, x r * M 0 (n i) r d) = 0
      exact Finset.sum_eq_zero fun r _ => by rw [full i d r hd, mul_zero]
  let L := rootColumn M x l
  let R := rootColumn M x h
  have hLa : L a ≠ 0 := nonzero l a r₁ ha
  have hLb : L b ≠ 0 := nonzero l b r₂ hb
  obtain ⟨y, hy, hyc⟩ := fullSupportKernel L a b hab hLa hLb
  by_cases hz : ∀ k, R k = 0
  · apply s.zeroRightImpossible eqs hr hα y hy hyc
    intro z
    change evaluateAt z R = 0
    simp [evaluateAt, hz]
  obtain ⟨k, hk⟩ := not_forall.mp hz
  let i := k.succAbove 0
  let j := k.succAbove 1
  have hij : i ≠ j := Fin.succAbove_right_injective.ne (by decide)
  have hik : i ≠ k := Fin.succAbove_ne _ _
  have hjk : j ≠ k := Fin.succAbove_ne _ _
  obtain ⟨zi, hzi, hii, hiz⟩ := isolatedCoordinate R i j k hij hik hjk hk
  obtain ⟨zj, hzj, hjj, hjz⟩ := isolatedCoordinate R j i k hij.symm hjk hik hk
  apply s.nonzeroPairImpossible eqs hr y (Pi.single a 1) (Pi.single k 1) hy hyc _ _ i j k hij hik hjk
    (hα k) zi zj hzi hzj hii hiz hjz hjj
  · change dotProduct (Pi.single a 1) L ≠ 0
    simpa only [single_dotProduct, one_mul] using hLa
  · change dotProduct (Pi.single k 1) R ≠ 0
    simpa only [single_dotProduct, one_mul] using hk

theorem uniqueEndpointColors (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    {u v : Fin 6} (huv : u ≠ v) {a b c d : Fin 3}
    (h₁ : mqgs_orderedWeight W u v a b ≠ 0) (h₂ : mqgs_orderedWeight W u v c d ≠ 0) :
    a = c ∧ b = d := by
  have atEnd {p q : Fin 6} (hpq : p ≠ q) {i j k l : Fin 3}
      (hi : mqgs_orderedWeight W p q i j ≠ 0) (hk : mqgs_orderedWeight W p q k l ≠ 0) : j = l := by
    let σ := Equiv.swap 0 p
    let W' := mqgs_relabelWeights W σ
    have hroot : σ 0 = p := Equiv.swap_apply_left _ _
    have hne : σ.symm q ≠ 0 := fun h => hpq (hroot.symm.trans (by rw [← h]; simp))
    apply uniqueRootColumn W' (mqgs_relabelWeights_eqSystem W σ hW) (σ.symm q) hne j l i k
    · simpa [W', mqgs_orderedWeight_relabelWeights, hroot] using hi
    · simpa [W', mqgs_orderedWeight_relabelWeights, hroot] using hk
  exact ⟨atEnd huv.symm (by rwa [mqgs_orderedWeight_swap W v u b a])
    (by rwa [mqgs_orderedWeight_swap W v u d c]), atEnd huv h₁ h₂⟩

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
