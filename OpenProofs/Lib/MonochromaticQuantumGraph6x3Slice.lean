import OpenProofs.Lib.MonochromaticQuantumGraph6x3Star
import OpenProofs.Lib.MonochromaticQuantumGraph6x3Tests
import OpenProofs.Lib.MonochromaticQuantumGraphSharpBase

/-! The fifteen matching terms, regrouped according to the partner of vertex zero. -/

noncomputable section
open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

abbrev EdgeTable := Fin 6 → Fin 6 → ℂ

def sixEntries (E : EdgeTable) :=
  E 0 1 * (E 2 3 * E 4 5 + E 2 4 * E 3 5 + E 3 4 * E 2 5) +
  E 0 2 * (E 1 3 * E 4 5 + E 1 4 * E 3 5 + E 3 4 * E 1 5) +
  E 0 3 * (E 1 2 * E 4 5 + E 1 4 * E 2 5 + E 2 4 * E 1 5) +
  E 0 4 * (E 1 2 * E 3 5 + E 1 3 * E 2 5 + E 2 3 * E 1 5) +
  E 0 5 * (E 1 2 * E 3 4 + E 1 3 * E 2 4 + E 2 3 * E 1 4)

theorem sixEntriesEq (W : WeightsN 6 3 ℂ) (ι : V 6 → Fin 3) :
    sixEntries (fun u v => W (mkEdge u v (ι u) (ι v))) = pmSumN 6 3 W ι := by
  simp [sixEntries, pmSumN, pmSumList, pmSumListAux, vertices]
  ring

private theorem sixMono (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (r a b c l h : Fin 3) :
    let ι : V 6 → Fin 3 := ![r,a,b,c,l,h]
    sixEntries (fun u v => W (mkEdge u v (ι u) (ι v))) = if a = b ∧ a = c then
      (if r = a then 1 else 0) * (if l = a then 1 else 0) * (if h = a then 1 else 0) else 0 := by
  dsimp only
  rw [sixEntriesEq, hW]
  have chain : allEqual ![r,a,b,c,l,h] ↔ r = a ∧ a = b ∧ b = c ∧ c = l ∧ l = h := by
    simp [allEqual, allEqualList, vertices]
  rw [if_congr chain rfl rfl]
  split_ifs <;> norm_num <;> omega

abbrev EdgeColors := Fin 6 → Fin 6 → Fin 3 → Fin 3 → ℂ

def rootColumn (M : EdgeColors) (x : TripleVector) (v : Fin 6) (d : Fin 3) :=
  evaluateAt x (fun r => M 0 v r d)

def starOf (M : EdgeColors) (x : TripleVector) (n : Fin 3 → Fin 6) (l h : Fin 6) : StarData where
  root := x
  alpha := fun i => rootColumn M x (n i) i
  left := fun y => evaluateAt y (rootColumn M x l)
  right := fun z => evaluateAt z (rootColumn M x h)
  A := fun y z => evaluateAt y (fun t => evaluateAt z (M l h t))
  p := fun i a y => evaluateAt y (M (n i) l a)
  q := fun i a z => evaluateAt z (M (n i) h a)
  edge := fun u v => M (n u) (n v)

theorem starOfEquations (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (x : TripleVector) (n : Fin 3 → Fin 6) (l h : Fin 6)
    (ho : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      Function.Injective (![0, n i, n j, n k, l, h] : Fin 6 → Fin 6))
    (hcol : ∀ i a, a ≠ i → rootColumn (mqgs_orderedWeight W) x (n i) a = 0) :
    (starOf (mqgs_orderedWeight W) x n l h).equations := by
  intro i j k hij hik hjk a b c y z
  let M := mqgs_orderedWeight W
  let ord : Fin 6 → Fin 6 := ![0, n i, n j, n k, l, h]
  let σ := Equiv.ofBijective ord (ho i j k hij hik hjk).bijective_of_finite
  let W' := mqgs_relabelWeights W σ
  have sol := mqgs_relabelWeights_eqSystem W σ hW
  let E (r t u : Fin 3) : EdgeTable := fun v w =>
    M (ord v) (ord w) (![r,a,b,c,t,u] v) (![r,a,b,c,t,u] w)
  have raw (r t u : Fin 3) := sixMono W' sol r a b c t u
  have eqn (r t u : Fin 3) : sixEntries (E r t u) = if a = b ∧ a = c then
      (if r = a then 1 else 0) * (if t = a then 1 else 0) * (if u = a then 1 else 0) else 0 := raw r t u
  let integrate (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :=
    evaluateAt y (fun t => evaluateAt z (fun u => evaluateAt x (fun r => F r t u)))
  have agg := congrArg integrate (funext fun r => funext fun t => funext fun u => eqn r t u)
  have coeff (d a : Fin 3) : rootColumn M x (n d) a = if a = d then rootColumn M x (n d) d else 0 := by
    split
    · congr 1
    · exact hcol _ _ ‹_›
  have averageZero (v : TripleVector) : evaluateAt v (fun _ => 0) = 0 := by simp [evaluateAt]
  have mask (P : Prop) [Decidable P] (r v : ℂ) :
      (if P then r*v else 0) = (if P then r else 0)*v := by split <;> simp_all
  change evaluateAt y (fun t => evaluateAt z (fun u => evaluateAt x (fun r =>
      M 0 (n i) r a * (M (n j) (n k) b c * M l h t u + M (n j) l b t * M (n k) h c u + M (n k) l c t * M (n j) h b u) +
      M 0 (n j) r b * (M (n i) (n k) a c * M l h t u + M (n i) l a t * M (n k) h c u + M (n k) l c t * M (n i) h a u) +
      M 0 (n k) r c * (M (n i) (n j) a b * M l h t u + M (n i) l a t * M (n j) h b u + M (n j) l b t * M (n i) h a u) +
      M 0 l r t * (M (n i) (n j) a b * M (n k) h c u + M (n i) (n k) a c * M (n j) h b u + M (n j) (n k) b c * M (n i) h a u) +
      M 0 h r u * (M (n i) (n j) a b * M (n k) l c t + M (n i) (n k) a c * M (n j) l b t + M (n j) (n k) b c * M (n i) l a t)))) = _ at agg
  dsimp only [integrate] at agg
  simp only [evaluateAdd, evaluateLeft, evaluateRight] at agg
  unfold StarData.four StarData.three
  dsimp only [starOf]
  rw [mask (a=i), mask (b=j), mask (c=k), ← coeff i a, ← coeff j b, ← coeff k c]
  unfold rootColumn
  by_cases hc : a = b ∧ a = c
  · simp only [if_pos hc, evaluateLeft, evaluateRight, evaluateSingle] at agg
    rw [if_pos hc]
    exact agg
  · simp only [if_neg hc, averageZero] at agg
    rw [if_neg hc]
    exact agg

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
