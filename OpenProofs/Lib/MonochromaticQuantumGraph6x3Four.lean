import OpenProofs.Lib.MonochromaticQuantumGraph6x3Contraction
import OpenProofs.Lib.MonochromaticQuantumGraphSharpBase

/-! A four-colour obstruction on six vertices, obtained by contracting the fifth root edge. -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

private abbrev colorWeight (W : WeightsN 6 4 ℂ) (u v : Fin 6) (a b : Fin 4) :=
  W (mkEdge u v a b)

/-- With three root edges zero, just the first and last choices of root partner survive. -/
private theorem twoRootTerms (W : WeightsN 6 4 ℂ) (hW : EqSystemN 6 4 W)
    (r k a b t h : Fin 4)
    (h₂ : colorWeight W 0 2 r a = 0) (h₃ : colorWeight W 0 3 r b = 0)
    (h₄ : colorWeight W 0 4 r t = 0) :
    colorWeight W 0 1 r k *
      (colorWeight W 2 3 a b * colorWeight W 4 5 t h +
       colorWeight W 2 4 a t * colorWeight W 3 5 b h +
       colorWeight W 2 5 a h * colorWeight W 3 4 b t) +
    colorWeight W 0 5 r h *
      (colorWeight W 1 2 k a * colorWeight W 3 4 b t +
       colorWeight W 1 3 k b * colorWeight W 2 4 a t +
       colorWeight W 1 4 k t * colorWeight W 2 3 a b) =
    if a = k ∧ b = k ∧ t = k then (if h = k then (if r = k then 1 else 0) else 0) else 0 := by
  have eqn := hW ![r,k,a,b,t,h]
  have hchain : allEqual ![r,k,a,b,t,h] ↔ r = k ∧ k = a ∧ a = b ∧ b = t ∧ t = h := by
    simp [allEqual, allEqualList, vertices]
  rw [if_congr hchain rfl rfl] at eqn
  change W _ = 0 at h₂ h₃ h₄
  have rhs : (if r = k ∧ k = a ∧ a = b ∧ b = t ∧ t = h then (1 : ℂ) else 0) =
      (if a = k ∧ b = k ∧ t = k then (if h = k then (if r = k then 1 else 0) else 0) else 0) := by
    split_ifs <;> first | rfl | omega
  rw [← rhs]
  simpa [colorWeight, pmSumN, pmSumList, pmSumListAux, vertices, h₂, h₃, h₄, add_assoc] using eqn

/-- A fourth coordinate absorbs the entire dot product, leaving the other three equal to one. -/
private theorem pickSpectator (row : Fin 4 → ℂ) :
    ∃ (e : Fin 4) (z : Fin 4 → ℂ), (∀ d, d ≠ e → z d = 1) ∧ ∑ h, z h * row h = 0 := by
  classical
  by_cases zero : ∀ h, row h = 0
  · exact ⟨0, fun _ => 1, fun _ _ => rfl, by simp [zero]⟩
  obtain ⟨e, he⟩ := not_forall.mp zero
  let total := ∑ h ∈ Finset.univ.erase e, row h
  let z (h : Fin 4) := if h = e then -total / row e else 1
  refine ⟨e, z, fun d hd => if_neg hd, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have hsum : ∑ h ∈ Finset.univ.erase e, z h * row h = total := by
    exact Finset.sum_congr rfl fun h hh => by simp [z, (Finset.mem_erase.mp hh).1]
  rw [hsum]
  simp [z, div_mul_cancel₀ _ he]

/-- There are four forced root columns, and a fifth neighbor. After eliminating the fifth
root edge, the three other coordinates of its test vector all equal one. -/
theorem fourColorsImpossible (W : WeightsN 6 4 ℂ) (hW : EqSystemN 6 4 W) : False := by
  classical
  choose n hn0 hn using fun c : Fin 4 =>
    mqgs_exists_fullColumnAtZero_domain (n := 4) (by decide) (by decide) W hW c
  have hinj : Function.Injective n := by
    intro i j he
    by_contra hij
    obtain ⟨r, hr⟩ := (hn i).1
    exact hr (he ▸ (hn j).2 r i hij)
  have missing : ¬ Function.Surjective (Fin.cons (0 : Fin 6) n) := by
    intro hs
    have hc := Fintype.card_le_of_surjective _ hs
    simp at hc
  obtain ⟨s, hs⟩ := not_forall.mp missing
  have hs0 : (0 : Fin 6) ≠ s := fun h => hs ⟨0, h⟩
  have hns (i : Fin 4) : n i ≠ s := fun h => hs ⟨i.succ, h⟩
  let M := mqgs_orderedWeight W
  have off (i a r : Fin 4) (hai : a ≠ i) : M 0 (n i) r a = 0 := by
    have hlt : (0 : Fin 6) < n i := Fin.pos_iff_ne_zero.mpr (hn0 i)
    simpa [M, mqgs_orderedWeight_of_lt _ _ _ _ _ hlt] using (hn i).2 r a hai
  obtain ⟨e, z, hz, hkill⟩ := pickSpectator (fun h => ∑ r, M 0 s r h)
  let c : Fin 3 → Fin 4 := e.succAbove
  have cinj : Function.Injective c := Fin.succAbove_right_injective
  have hce (i : Fin 3) : c i ≠ e := Fin.succAbove_ne _ _
  let A (t : Fin 3) := ∑ h, z h * M (n e) s (c t) h
  let alpha (k : Fin 3) := ∑ r, M 0 (n (c k)) r (c k)
  let p (u a : Fin 3) := ∑ h, z h * M (n (c u)) s (c a) h
  let q (u a t : Fin 3) := M (n (c u)) (n e) (c a) (c t)
  let coeff (u v a b : Fin 3) := M (n (c u)) (n (c v)) (c a) (c b)
  apply threeSurvivingColorsImpossible A alpha p q coeff
  intro u v k huv huk hvk a b t hau hbv
  let order : Fin 6 → Fin 6 := ![0, n (c k), n (c u), n (c v), n e, s]
  have ho : Function.Injective order := by
    apply List.nodup_ofFn.mp
    change [0, n (c k), n (c u), n (c v), n e, s].Nodup
    simp [hinj.eq_iff, cinj.eq_iff, hce, hns, hs0, fun i => (hn0 i).symm,
      huv, huk.symm, hvk.symm]
  let σ := Equiv.ofBijective order ho.bijective_of_finite
  let W' := mqgs_relabelWeights W σ
  have hW' := mqgs_relabelWeights_eqSystem W σ hW
  let tail := M (n (c k)) (n (c u)) (c k) (c a) * q v b t +
    M (n (c k)) (n (c v)) (c k) (c b) * q u a t +
    q k k t * coeff u v a b
  apply contractTwoRootTerms
    (fun r => M 0 (n (c k)) r (c k)) (fun r h => M 0 s r h) z
    (fun h => M (n e) s (c t) h) (fun h => M (n (c u)) s (c a) h)
    (fun h => M (n (c v)) s (c b) h) (coeff u v a b) (q u a t) (q v b t)
    tail (c k) (a = k ∧ b = k ∧ t = k) (hz _ (hce k)) hkill
  intro r h
  have he := twoRootTerms W' hW' r (c k) (c a) (c b) (c t) h
    (off (c u) (c a) r (cinj.ne hau)) (off (c v) (c b) r (cinj.ne hbv))
    (off e (c t) r (hce t))
  simp only [cinj.eq_iff] at he
  rw [← he]
  rfl

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
