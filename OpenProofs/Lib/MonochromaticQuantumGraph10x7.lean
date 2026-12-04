import OpenProofs.Lib.MonochromaticQuantumGraphSharpBase
import OpenProofs.Lib.MonochromaticQuantumGraph10x7Pairings
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A one-entry obstruction for monochromatic quantum graph equations -/

/- Full-support tests and single-entry matrices -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Algebra

variable {K : Type} [Field K] [Infinite K] {D : ℕ}

abbrev Vec (K : Type) (D : ℕ) := Fin D → K

def normalFunctional (r : Vec K D) : Vec K D →ₗ[K] K where
  toFun := dotProduct r
  map_add' := fun x y => dotProduct_add r x y
  map_smul' := fun k y => dotProduct_smul k r y

theorem chooseTests {I : Type} [Finite I] (v : I → Vec K D) (hv : ∀ i, v i ≠ 0) :
    ∃ x : Vec K D, (∀ j, x j ≠ 0) ∧ ∀ i, dotProduct x (v i) ≠ 0 := by
  classical
  let w : Fin D ⊕ I → Vec K D := Sum.elim (fun j => Pi.single j 1) v
  have hn : ∀ i, w i ≠ 0 := by
    rintro (j | i)
    · intro h
      have he := congrFun h j
      simp [w] at he
    · exact hv i
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) w hn
  let x (j : Fin D) := f (Pi.single j 1)
  refine ⟨x, fun j => hf (.inl j), ?_⟩
  intro i
  have hrep : v i = ∑ j, v i j • Pi.single j 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hh : f (v i) = dotProduct x (v i) := by
    conv_lhs => rw [hrep, map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul, x, mul_comm (v i _)]
  exact hh ▸ hf (.inr i)

theorem torusKernel (r : Vec K D) {a b : Fin D} (hab : a ≠ b)
    (ha : r a ≠ 0) (hb : r b ≠ 0) :
    ∃ y : Vec K D, dotProduct r y = 0 ∧ ∀ j, y j ≠ 0 := by
  classical
  let p := LinearMap.ker (normalFunctional r)
  have hp (i : Fin D) : ∃ y ∈ p, (LinearMap.proj i : Vec K D →ₗ[K] K) y ≠ 0 := by
    obtain ⟨j,hij,hj⟩ : ∃ j, i ≠ j ∧ r j ≠ 0 := by
      by_cases hi : i = a
      · exact ⟨b, hi ▸ hab, hb⟩
      · exact ⟨a, hi, ha⟩
    refine ⟨Pi.single i (r j) - Pi.single j (r i), ?_, ?_⟩
    · change dotProduct r (Pi.single i (r j) - Pi.single j (r i)) = 0
      rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self]
    · simpa [Pi.single_apply, hij, hij.symm] using hj
  obtain ⟨y,hy,h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists p
    (fun i : Fin D => LinearMap.proj i) hp
  exact ⟨y,hy,h⟩

theorem twoColumns (m : Fin D → Fin D → K) {a b : Fin D} (hab : a ≠ b)
    (ha : (fun i => m i a) ≠ 0) (hb : (fun i => m i b) ≠ 0) :
    ∃ x y : Vec K D, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧
      dotProduct (fun j => dotProduct x (fun i => m i j)) y = 0 := by
  let cols (s : Bool) : Vec K D := if s then (fun i => m i a) else (fun i => m i b)
  obtain ⟨x,hx,h⟩ := chooseTests cols (by intro s; cases s <;> simp [cols,ha,hb])
  obtain ⟨y,hy,ht⟩ := torusKernel (fun j => dotProduct x (fun i => m i j)) hab
    (by simpa [cols] using h true) (by simpa [cols] using h false)
  exact ⟨x,y,hx,ht,hy⟩

omit [Infinite K] in
theorem axisCannotVanish {x : Vec K D} (hx : ∀ i, x i ≠ 0) (i : Fin D)
    {a : K} (ha : a ≠ 0) : dotProduct x (Pi.single i a) ≠ 0 := by
  rw [dotProduct_single]
  exact mul_ne_zero (hx i) ha

omit [Infinite K] in
theorem avoidTwoNormals {E : Type} [AddCommGroup E] [Module K E]
    (a b i : Module.Dual K E)
    (hi : i ∉ Submodule.span K ({a, b} : Set (Module.Dual K E)))
    [FiniteDimensional K E] :
    ∃ y : E, a y = 0 ∧ b y = 0 ∧ i y ≠ 0 := by
  let U := Submodule.span K ({a, b} : Set (Module.Dual K E))
  have h : i ∉ U.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  simp only [Submodule.mem_dualAnnihilator, not_forall] at h
  obtain ⟨y,hm,hy⟩ := h
  rw [Submodule.mem_dualCoannihilator] at hm
  exact ⟨y, hm a (Submodule.subset_span (by simp)),
    hm b (Submodule.subset_span (by simp)), hy⟩


def matrixTest (m : Fin D → Fin D → K) (x y : Vec K D) : K :=
  dotProduct (fun j => dotProduct x (fun i => m i j)) y

omit [Infinite K] in
theorem matrixTest_transpose (m : Fin D → Fin D → K) (x y : Vec K D) :
    matrixTest (fun i j => m j i) y x = matrixTest m x y := by
  unfold matrixTest dotProduct
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem uniqueEntry (m : Fin D → Fin D → K)
    (h : ∀ x y : Vec K D, (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) → matrixTest m x y ≠ 0) :
    ∃ a b, m a b ≠ 0 ∧ ∀ i j, m i j ≠ 0 → i = a ∧ j = b := by
  classical
  obtain ⟨a,b,hab⟩ : ∃ a b, m a b ≠ 0 := by
    by_contra! hz
    exact h (fun _ => 1) (fun _ => 1) (by simp) (by simp) (by simp [matrixTest, dotProduct, hz])
  have sameCol (p : Fin D → Fin D → K)
      (hp : ∀ x y : Vec K D, (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) → matrixTest p x y ≠ 0)
      {u v i j : Fin D} (huv : p u v ≠ 0) (hij : p i j ≠ 0) : j = v := by
    by_contra hjv
    obtain ⟨x,y,hx,hy,hxy⟩ := twoColumns p hjv
      (fun hz => hij (congrFun hz i)) (fun hz => huv (congrFun hz u))
    exact hp x y hx hy hxy
  refine ⟨a,b,hab, fun i j hij => ⟨?_, sameCol m h hab hij⟩⟩
  exact sameCol (fun v u => m u v)
    (fun x y hx hy => matrixTest_transpose m y x ▸ h y x hy hx) hab hij


end OpenProofs.Lib.MonochromaticQuantumGraph10x7Algebra

/- Coordinate axes and kernel tests -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Axes

variable {K : Type} [Field K] {D : ℕ} {I : Type}

def onAxis (r : Fin D → K) (i : Fin D) : Prop :=
  r i ≠ 0 ∧ ∀ j, j ≠ i → r j = 0

def kernelPair (r : Fin D → K) (i j : Fin D) : Fin D → K :=
  Pi.single i (r j) - Pi.single j (r i)

theorem kernelPair_zero (r : Fin D → K) (i j : Fin D) :
    dotProduct r (kernelPair r i j) = 0 := by
  rw [kernelPair, dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self]

theorem kernelPair_at (r : Fin D → K) {i j : Fin D} (h : i ≠ j) :
    kernelPair r i j i = r j := by
  simp [kernelPair, h]

theorem kernelPair_away (r : Fin D → K) {i j c : Fin D} (hc : c ≠ i) (hc' : c ≠ j) :
    kernelPair r i j c = 0 := by
  simp [kernelPair, hc, hc']

theorem chooseKernelAt {r : Fin D → K} {i : Fin D} (missing : ¬ onAxis r i) :
    ∃ y, dotProduct r y = 0 ∧ y i ≠ 0 := by
  classical
  by_cases hi : r i = 0
  · exact ⟨Pi.single i 1, by simp [dotProduct_single, hi], by simp⟩
  · obtain ⟨j,hji,hj⟩ : ∃ j, j ≠ i ∧ r j ≠ 0 := by
      by_contra! h
      exact missing ⟨hi,h⟩
    exact ⟨kernelPair r i j, kernelPair_zero .., by rwa [kernelPair_at r hji.symm]⟩

def excludesIsolation (r : I → Fin D → K) : Prop :=
  ∀ (i : Fin D) (y : I → Fin D → K), (∀ v, dotProduct (r v) (y v) = 0) →
    (∀ v, y v i ≠ 0) → (∀ c, c ≠ i → ∃ v, y v c = 0) → False

theorem allNormalsNonzeroAt {r : I → Fin D → K} (h : excludesIsolation r)
    {i : Fin D} (missing : ∀ v, ¬ onAxis (r v) i) (w : I) : r w i ≠ 0 := by
  classical
  intro hw
  choose y hy hn using fun v => chooseKernelAt (missing v)
  let z := Function.update y w (Pi.single i 1)
  refine h i z (fun v => ?_) (fun v => ?_) (fun c hc => ⟨w, ?_⟩)
  · by_cases hv : v = w
    · subst v; simp [z, dotProduct_single, hw]
    · simpa [z, Function.update_of_ne hv] using hy v
  · by_cases hv : v = w
    · subst v; simp [z]
    · simpa [z, Function.update_of_ne hv] using hn v
  · simp [z, hc]

theorem pointwiseAxes {r : I → Fin D → K} (h : excludesIsolation r)
    (hD : 2 < D) (s t : I) (hst : s ≠ t) (i : Fin D) :
    ∃ v, onAxis (r v) i := by
  classical
  by_contra! missing
  have ni := allNormalsNonzeroAt h missing
  have noAxis (c : Fin D) (v : I) : ¬ onAxis (r v) c := by
    by_cases hc : c = i
    · simpa [hc] using missing v
    · exact fun H => ni v (H.2 i (Ne.symm hc))
  have full (v : I) (c : Fin D) := allNormalsNonzeroAt h (noAxis c) v
  obtain ⟨j,hji,_⟩ := Fin.exists_ne_and_ne_of_two_lt i i hD
  obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hD
  let index (v : I) := if v = s then j else k
  let y (v : I) := kernelPair (r v) i (index v)
  apply h i y (fun _ => kernelPair_zero ..)
  · intro v
    have hi : i ≠ index v := by dsimp [index]; split <;> exact Ne.symm (by assumption)
    simpa [y, kernelPair_at _ hi] using full v (index v)
  · intro c hc
    by_cases hj : c = j
    · exact ⟨t, by simpa [y, index, hst.symm] using
        kernelPair_away (r t) hc (hj ▸ hkj.symm)⟩
    · exact ⟨s, by simpa [y, index] using kernelPair_away (r s) hc hj⟩

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Axes

/- A coordinate outside the exceptional spans -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Choice

variable {K : Type} [Field K] {D : ℕ}
abbrev TestDual (K : Type) [Field K] (D : ℕ) := Module.Dual K (Fin D → K)

noncomputable def spanColors (a b : TestDual K D) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun i => (LinearMap.proj i : TestDual K D) ∈ Submodule.span K {a,b}

theorem mem_spanColors (a b : TestDual K D) (i : Fin D) :
    i ∈ spanColors a b ↔ (LinearMap.proj i : TestDual K D) ∈ Submodule.span K {a,b} := by
  classical
  simp [spanColors]

theorem spanColors_card (a b : TestDual K D) : (spanColors a b).card ≤ 2 := by
  classical
  let U := Submodule.span K ({a,b} : Set (TestDual K D))
  let s := spanColors a b
  let f (i : s) : U := ⟨LinearMap.proj i.val, (mem_spanColors ..).1 i.property⟩
  have hp (i : Fin D) : (Pi.basisFun K (Fin D)).dualBasis i = (LinearMap.proj i : TestDual K D) := by
    ext x; simp [Pi.basisFun_repr]
  have hind : LinearIndependent K (fun i : s => (f i : TestDual K D)) := by
    simpa only [Function.comp_def, hp] using
      (Pi.basisFun K (Fin D)).dualBasis.linearIndependent.comp
        (fun i : s => i.val) Subtype.val_injective
  have hsub : LinearIndependent K f := LinearIndependent.of_comp U.subtype (by exact hind)
  have h1 := hsub.fintype_card_le_finrank
  have h4 : Module.finrank K U ≤ 2 := by
    apply (finrank_span_le_card (R := K) ({a,b} : Set (TestDual K D))).trans
    have hc : ({a,b} : Set (TestDual K D)).toFinset ⊆ ({a,b} : Finset (TestDual K D)) := by
      intro p hp
      simpa using hp
    exact (Finset.card_le_card hc).trans Finset.card_le_two
  simpa [s] using h1.trans h4

theorem pickColor {I : Type} [Fintype I] (l r : Fin D ↪ I)
    (hD : 2 < D) (hdense : 4 * (Fintype.card I - D) < D)
    (bad : I → Finset (Fin D)) (hbad : ∀ w, (bad w).card ≤ 2)
    (hl : ∀ i, i ∈ bad (l i)) (hr : ∀ i, i ∈ bad (r i)) :
    ∃ i, (∃ j, l j = r i) ∧ (∃ k, r k = l i) ∧
      (∀ w, (w ∉ Set.range l ∨ w ∉ Set.range r) → i ∉ bad w) ∧
      ∃ w, w ∈ Set.range l ∧ w ∈ Set.range r ∧ w ≠ l i ∧ w ≠ r i := by
  classical
  let extra := (Finset.univ.map l)ᶜ ∪ (Finset.univ.map r)ᶜ
  have extI (w : I) : w ∈ extra ↔ w ∉ Set.range l ∨ w ∉ Set.range r := by
    simp [extra, Set.mem_range]
  have hlr : D ≤ Fintype.card I := by simpa using Fintype.card_le_of_embedding l
  have hsz : extra.card ≤ 2 * (Fintype.card I - D) := by
    simpa [extra, Finset.card_compl, two_mul] using
      Finset.card_union_le (Finset.univ.map l)ᶜ (Finset.univ.map r)ᶜ
  let ban := extra.biUnion bad
  have hban : ban.card ≤ extra.card * 2 :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun w (_ : w ∈ extra) => hbad w)).trans_eq (by simp))
  obtain ⟨i,hi⟩ : ∃ i, i ∉ ban := by
    by_contra! h
    have hall : ban = Finset.univ := Finset.eq_univ_of_forall h
    rw [hall, Finset.card_univ, Fintype.card_fin] at hban
    omega
  have avoid (w : I) (hw : w ∉ Set.range l ∨ w ∉ Set.range r) : i ∉ bad w :=
    fun hb => hi (Finset.mem_biUnion.mpr ⟨w,(extI w).2 hw,hb⟩)
  have H1 : r i ∈ Set.range l := by by_contra h; exact avoid _ (Or.inl h) (hr i)
  have H2 : l i ∈ Set.range r := by by_contra h; exact avoid _ (Or.inr h) (hl i)
  refine ⟨i,H1,H2,avoid,?_⟩
  let excluded := insert (l i) (insert (r i) extra)
  have hex : excluded.card ≤ extra.card + 2 := by
    have ha := Finset.card_insert_le (l i) (insert (r i) extra)
    have hb := Finset.card_insert_le (r i) extra
    dsimp [excluded]; omega
  obtain ⟨w,hw⟩ : ∃ w, w ∉ excluded := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hex
    omega
  have hne := hw
  simp only [excluded, Finset.mem_insert, not_or] at hne
  exact ⟨w,by_contra fun hn => hne.2.2 ((extI w).2 (Or.inl hn)),
    by_contra fun hn => hne.2.2 ((extI w).2 (Or.inr hn)),hne.1,hne.2.1⟩

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Choice

/- Cancelling the two possible pairs at the roots -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Cancellation

open OpenProofs.Lib.MonochromaticQuantumGraph10x7Axes
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Choice
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Algebra

variable {K : Type} [Field K] {D : ℕ} {I : Type} [Fintype I]

theorem axisDot {r : Vec K D} {i : Fin D} (hr : onAxis r i) (y : Vec K D) :
    dotProduct r y = r i * y i := by
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by rw [hr.2 j hj, zero_mul])

theorem projInSpan {r : Vec K D} {i : Fin D} (hr : onAxis r i)
    {U : Submodule K (TestDual K D)} (hm : normalFunctional r ∈ U) :
    (LinearMap.proj i : TestDual K D) ∈ U := by
  have he : (r i)⁻¹ • normalFunctional r = (LinearMap.proj i : TestDual K D) := by
    apply LinearMap.ext
    intro y
    change (r i)⁻¹ * dotProduct r y = y i
    rw [axisDot hr, ← mul_assoc, inv_mul_cancel₀ hr.1, one_mul]
  exact he ▸ U.smul_mem _ hm

omit [Fintype I] in
theorem axisInj {a : I → Vec K D} {f : Fin D → I} (h : ∀ i, onAxis (a (f i)) i) :
    Function.Injective f := by
  intro i j hij
  by_contra hne
  have hz := (h j).2 i hne
  rw [← hij] at hz
  exact (h i).1 hz

theorem cancellationTests (a b : I → Vec K D) (l r : Fin D ↪ I)
    (ha : ∀ i, onAxis (a (l i)) i) (hb : ∀ i, onAxis (b (r i)) i)
    (hD : 2 < D) (hd : 4 * (Fintype.card I - D) < D) :
    ∃ (i : Fin D) (p q : I) (y : I → Vec K D),
      (∀ w, y w i ≠ 0) ∧ (∃ w, y w = Pi.single i 1) ∧
      (∀ w, w ≠ p → w ≠ q → dotProduct (a w) (y w) = 0 ∧ dotProduct (b w) (y w) = 0) ∧
      (p ≠ q → dotProduct (a p) (y p) * dotProduct (b q) (y q) +
        dotProduct (a q) (y q) * dotProduct (b p) (y p) = 0) := by
  classical
  let A (w : I) := normalFunctional (a w)
  let B (w : I) := normalFunctional (b w)
  obtain ⟨i,⟨j,hj⟩,⟨k,hk⟩,hgood,wstar,hsl,hsr,hsp,hsq⟩ :=
    pickColor l r hD hd (fun w => spanColors (A w) (B w)) (fun _ => spanColors_card ..)
      (fun i => (mem_spanColors ..).2 (projInSpan (ha i) (Submodule.subset_span (Set.mem_insert _ _))))
      (fun i => (mem_spanColors ..).2 (projInSpan (hb i) (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  let p := l i
  let q := r i
  have outside (w : I) (hw : w ≠ p) (hw' : w ≠ q) :
      ∃ z : Vec K D, dotProduct (a w) z = 0 ∧ dotProduct (b w) z = 0 ∧ z i ≠ 0 ∧
        (w ∈ Set.range l → w ∈ Set.range r → z = Pi.single i 1) := by
    by_cases he : w ∉ Set.range l ∨ w ∉ Set.range r
    · have hn := hgood w he
      obtain ⟨z,hz,hz',hi⟩ := avoidTwoNormals (A w) (B w) (LinearMap.proj i)
        (fun h => hn ((mem_spanColors ..).2 h))
      exact ⟨z,hz,hz',hi,fun a b => (he.elim (fun n => n a) (fun n => n b)).elim⟩
    · push Not at he
      obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := he
      have hmi : i ≠ m := fun h => hw (hm.symm.trans (congrArg l h.symm))
      have hni : i ≠ n := fun h => hw' (hn.symm.trans (congrArg r h.symm))
      refine ⟨Pi.single i 1,?_,?_,by simp,fun _ _ => rfl⟩
      · rw [← hm, dotProduct_single, (ha m).2 i hmi, zero_mul]
      · rw [← hn, dotProduct_single, (hb n).2 i hni, zero_mul]
  let filler (w : I) := if h : w ≠ p ∧ w ≠ q then
    (outside w h.1 h.2).choose else (fun _ => (1 : K))
  have hf (w : I) (hw : w ≠ p) (hw' : w ≠ q) :
      dotProduct (a w) (filler w) = 0 ∧ dotProduct (b w) (filler w) = 0 ∧
      filler w i ≠ 0 ∧ (w ∈ Set.range l → w ∈ Set.range r → filler w = Pi.single i 1) := by
    simpa only [filler, dif_pos (And.intro hw hw')] using (outside w hw hw').choose_spec
  let ratio := -(a p i * b q i) / (a q j * b p k)
  let right (c : Fin D) := if c = j then ratio else 1
  let y (w : I) : Vec K D := if w = p then fun _ => 1 else if w = q then right else filler w
  have hpqj (hpq : p ≠ q) : i ≠ j := fun h => hpq ((congrArg l h).trans hj)
  have haj : onAxis (a q) j := by simpa only [q, ← hj] using ha j
  have hbk : onAxis (b p) k := by simpa only [p, ← hk] using hb k
  refine ⟨i,p,q,y,?_,⟨wstar,?_⟩,?_,?_⟩
  · intro w
    by_cases hp : w = p
    · simp [y, hp]
    · by_cases hq : w = q
      · have hqp : q ≠ p := hq ▸ hp
        simp [y, hq, right, hqp, hpqj (Ne.symm hqp)]
      · simpa only [y, if_neg hp, if_neg hq] using (hf w hp hq).2.2.1
  · change wstar ≠ p at hsp
    change wstar ≠ q at hsq
    simpa only [y, if_neg hsp, if_neg hsq] using (hf wstar hsp hsq).2.2.2 hsl hsr
  · intro w hp hq
    simp only [y, if_neg hp, if_neg hq]
    exact ⟨(hf w hp hq).1,(hf w hp hq).2.1⟩
  · intro hpq
    have hpi : onAxis (a p) i := ha i
    have hqi : onAxis (b q) i := hb i
    rw [axisDot hpi, axisDot hqi, axisDot haj, axisDot hbk]
    have yp : y p = fun _ => 1 := by simp [y]
    have yq : y q = right := by simp [y, Ne.symm hpq]
    rw [yp, yq]
    simp [right, hpqj hpq, ratio]
    field_simp [haj.1,hbk.1]
    ring

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Cancellation

/- Symmetric matching sums and bilinear edge tests -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp
namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Matching

variable {K : Type} [Field K] {N D : ℕ}

def matchingValue (b : V N → V N → K) (l : List (V N)) : K :=
  pmSumList (D := 1) (fun e => b e.u e.v) (fun _ => 0) l

theorem matchingValue_cons (b : V N → V N → K) (u : V N) (l : List (V N)) :
    matchingValue b (u :: l) = (l.map fun v => b u v * matchingValue b (l.erase v)).sum :=
  mqgs_pmSumList_cons _ _ _ _

theorem matchingValue_perm {b : V N → V N → K} (hs : ∀ u v, b u v = b v u)
    {l l' : List (V N)} (hn : l.Nodup) (hp : l.Perm l') :
    matchingValue b l = matchingValue b l' :=
  mqgs_pmSumList_perm _ _ hs _ _ hn hp

theorem matchingValue_from_weights {b : V N → V N → K} (W : WeightsN N D K)
    (f : V N → Fin D) (l : List (V N))
    (he : ∀ u ∈ l, ∀ v ∈ l, b u v = W (mkEdge u v (f u) (f v))) :
    matchingValue b l = pmSumList W f l := by
  generalize h : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => rfl
    | cons u l =>
      rw [matchingValue_cons, mqgs_pmSumList_cons]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v hv
      rw [he u (by simp) v (by simp [hv])]
      congr 1
      have hlen := List.length_erase_add_one hv
      apply ih (l.erase v).length (by simp only [List.length_cons] at h; omega) _ _ rfl
      intro a ha b hb
      exact he _ (List.mem_cons_of_mem _ (List.mem_of_mem_erase ha)) _
        (List.mem_cons_of_mem _ (List.mem_of_mem_erase hb))

theorem matchingValue_congr {b c : V N → V N → K} (l : List (V N))
    (he : ∀ u ∈ l, ∀ v ∈ l, b u v = c u v) :
    matchingValue b l = matchingValue c l :=
  matchingValue_from_weights (D := 1) (fun e => c e.u e.v) (fun _ => 0) l he

def edgePair (W : WeightsN N D K) (u v : V N) (x y : Fin D → K) : K :=
  ∑ i, ∑ j, x i * y j * mqgs_orderedWeight W u v i j

theorem edgePair_swap (W : WeightsN N D K) (u v : V N) (x y : Fin D → K) :
    edgePair W u v x y = edgePair W v u y x := by
  unfold edgePair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mqgs_orderedWeight_swap, mul_comm (x i)]

def columnTest (W : WeightsN N D K) (u v : V N) (x : Fin D → K) (j : Fin D) : K :=
  ∑ i, x i * mqgs_orderedWeight W u v i j

theorem edgePair_dot (W : WeightsN N D K) (u v : V N) (x y : Fin D → K) :
    edgePair W u v x y = dotProduct (columnTest W u v x) y := by
  unfold edgePair dotProduct columnTest
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, mul_right_comm]

def testedSum (W : WeightsN N D K) (x : V N → Fin D → K) (l : List (V N)) : K :=
  matchingValue (fun u v => edgePair W u v (x u) (x v)) l

theorem testedSum_perm (W : WeightsN N D K) (x : V N → Fin D → K)
    {l l' : List (V N)} (hn : l.Nodup) (hp : l.Perm l') :
    testedSum W x l = testedSum W x l' :=
  matchingValue_perm (fun _ _ => edgePair_swap ..) hn hp

theorem testedSum_congr (W : WeightsN N D K) {x y : V N → Fin D → K}
    {l : List (V N)} (h : ∀ u ∈ l, x u = y u) : testedSum W x l = testedSum W y l :=
  matchingValue_congr _ (fun u hu v hv => by rw [h _ hu, h _ hv])

theorem edgePair_basis_left (W : WeightsN N D K) (u v : V N) (i : Fin D) (y : Fin D → K) :
    edgePair W u v (Pi.single i 1) y = ∑ j, y j * mqgs_orderedWeight W u v i j := by
  classical
  simp [edgePair, Pi.single_apply, ite_mul, Finset.sum_ite_irrel]

theorem testedSum_basis (W : WeightsN N D K) (f : V N → Fin D) :
    testedSum W (fun u => Pi.single (f u) 1) (vertices N) = pmSumN N D W f := by
  trans pmSumList (mqgs_orderedWeights W) f (vertices N)
  · apply matchingValue_from_weights
    intro u _ v _
    simp [edgePair_basis_left, Pi.single_apply, ite_mul, mqgs_orderedWeights, mkEdge]
  · apply mqgs_pmSumList_orderedWeights_eq_of_pairwise_lt _ _ _ (mqgs_vertices_pairwise_lt N)

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Matching

/- Extension from basis tests to arbitrary tests -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Matching

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Tensor

variable {K : Type} [Field K] {N D : ℕ}

theorem rootExpansion (W : WeightsN N D K) (x : V N → Fin D → K) (u : V N)
    (t : Fin D → K) {l : List (V N)} (hn : l.Nodup) (hu : u ∈ l) :
    testedSum W (Function.update x u t) l =
      ∑ v ∈ (l.erase u).toFinset, edgePair W u v t (x v) * testedSum W x ((l.erase u).erase v) := by
  classical
  have hp := List.perm_cons_erase hu
  rw [testedSum_perm W _ hn hp, testedSum, matchingValue_cons, ← List.sum_toFinset _ (hn.erase u)]
  apply Finset.sum_congr rfl
  intro v hv
  have hvu : v ≠ u := fun e => hn.not_mem_erase (e ▸ List.mem_toFinset.mp hv)
  simp only [Function.update_self, Function.update_of_ne hvu]
  congr 1
  apply testedSum_congr
  intro w hw
  exact Function.update_of_ne (fun e => hn.not_mem_erase (e ▸ List.mem_of_mem_erase hw)) ..

theorem edgeExpand (W : WeightsN N D K) (u v : V N) (t y : Fin D → K) :
    edgePair W u v t y = ∑ i, t i * edgePair W u v (Pi.single i 1) y := by
  simp_rw [edgePair_basis_left]
  simp [edgePair, Finset.mul_sum, mul_assoc]

theorem matchingExpand (W : WeightsN N D K) (x : V N → Fin D → K) (u : V N) :
    testedSum W x (vertices N) =
      ∑ i, x u i * testedSum W (Function.update x u (Pi.single i 1)) (vertices N) := by
  classical
  have h := rootExpansion W x u (x u) (mqgs_vertices_nodup N) (mqgs_mem_vertices u)
  rw [Function.update_eq_self] at h
  rw [h]
  simp_rw [rootExpansion W x u _ (mqgs_vertices_nodup N) (mqgs_mem_vertices u), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [edgeExpand, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]

theorem diagonalExpand (x : V N → Fin D → K) (u : V N) :
    mqgs_ghzAmplitude x = ∑ i, x u i * mqgs_ghzAmplitude (Function.update x u (Pi.single i 1)) := by
  classical
  have splitP (t : Fin D → K) (c : Fin D) :
      (∏ v, Function.update x u t v c) = t c * ∏ v ∈ Finset.univ.erase u, x v c := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)])
  unfold mqgs_ghzAmplitude
  simp_rw [splitP, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [Pi.single_apply, ite_mul, mul_ite]
  exact (Finset.mul_prod_erase Finset.univ (fun v => x v c) (Finset.mem_univ u)).symm

theorem basisDiagonal (f : V N → Fin D) (u : V N) :
    mqgs_ghzAmplitude (fun v => Pi.single (f v) (1 : K)) = if allEqual f then 1 else 0 := by
  classical
  simp only [mqgs_ghzAmplitude, Pi.single_apply, Fintype.prod_boole]
  by_cases he : allEqual f
  · have hf := (mqgs_allEqual_iff_forall_eq f).mp he
    have hc (c : Fin D) : (∀ v, c = f v) ↔ c = f u :=
      ⟨fun h => h u, fun h v => h.trans (hf u v)⟩
    simp [he, hc]
  · have hc (c : Fin D) : ¬ ∀ v, c = f v := fun h => he
      ((mqgs_allEqual_iff_forall_eq f).mpr fun a b => (h a).symm.trans (h b))
    simp [he, hc]

theorem testedEquation (W : WeightsN N D K) (hW : EqSystemN N D W)
    (u : V N) (x : V N → Fin D → K) :
    testedSum W x (vertices N) = mqgs_ghzAmplitude x := by
  classical
  suffices part : ∀ (s : Finset (V N)) (y : V N → Fin D → K),
      (∀ v ∉ s, ∃ c, y v = Pi.single c 1) → testedSum W y (vertices N) = mqgs_ghzAmplitude y by
    exact part Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    choose f hf using fun v => hy v (Finset.notMem_empty v)
    rw [show y = _ from funext hf, testedSum_basis, hW, basisDiagonal f u]
  | @insert v s hv ih =>
    intro y hy
    rw [matchingExpand W y v, diagonalExpand y v]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    apply ih
    intro w hw
    by_cases h : w = v
    · exact ⟨c, by simp [h]⟩
    · simpa [Function.update_of_ne h] using hy w (by simp [h, hw])

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Tensor

/- The matching equations at one root -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Matching
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Tensor
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Axes

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Roots

variable {K : Type} [Field K] {N D : ℕ}
abbrev VertexTests (N D : ℕ) (K : Type) := V N → Fin D → K

noncomputable def setValue (W : WeightsN N D K) (x : VertexTests N D K)
    (s : Finset (V N)) : K := testedSum W x s.toList

theorem listValue_toFinset (W : WeightsN N D K) (x : VertexTests N D K)
    {l : List (V N)} (hl : l.Nodup) : testedSum W x l = setValue W x l.toFinset := by
  apply testedSum_perm _ _ hl
  apply (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).2
  simp

theorem setEquation (W : WeightsN N D K) (hW : EqSystemN N D W) (u : V N)
    (x : VertexTests N D K) : setValue W x Finset.univ = mqgs_ghzAmplitude x := by
  rw [← testedEquation W hW u x]
  apply testedSum_perm _ _ (Finset.nodup_toList _)
  exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (mqgs_vertices_nodup N)).2
    (by simp [mqgs_mem_vertices])

theorem setValue_congr (W : WeightsN N D K) {x y : VertexTests N D K} {s : Finset (V N)}
    (h : ∀ v ∈ s, x v = y v) : setValue W x s = setValue W y s := by
  apply testedSum_congr
  simpa using h

theorem setExpansion (W : WeightsN N D K) (x : VertexTests N D K)
    {s : Finset (V N)} {u : V N} (hu : u ∈ s) :
    setValue W x s = ∑ v ∈ s.erase u, edgePair W u v (x u) (x v) * setValue W x ((s.erase u).erase v) := by
  classical
  have hr := rootExpansion W x u (x u) (Finset.nodup_toList s) (Finset.mem_toList.mpr hu)
  rw [Function.update_eq_self] at hr
  rw [setValue, hr]
  have hlist (l : List (V N)) (hn : l.Nodup) (a : V N) :
      (l.erase a).toFinset = l.toFinset.erase a := by
    ext v
    simp [hn.mem_erase_iff]
  simp_rw [listValue_toFinset _ _ (((Finset.nodup_toList s).erase u).erase _),
    hlist _ ((Finset.nodup_toList s).erase u), hlist _ (Finset.nodup_toList s), Finset.toList_toFinset]

theorem setForced (W : WeightsN N D K) (x : VertexTests N D K)
    {s : Finset (V N)} {u v : V N} (hu : u ∈ s) (hv : v ∈ s.erase u)
    (hz : ∀ w ∈ s.erase u, w ≠ v → edgePair W u w (x u) (x w) = 0) :
    setValue W x s = edgePair W u v (x u) (x v) * setValue W x ((s.erase u).erase v) := by
  classical
  rw [setExpansion W x hu]
  exact Finset.sum_eq_single_of_mem v hv (fun w hw hwv => by rw [hz w hw hwv, zero_mul])

theorem setDead (W : WeightsN N D K) (x : VertexTests N D K)
    {s : Finset (V N)} {u : V N} (hu : u ∈ s)
    (hz : ∀ w ∈ s.erase u, edgePair W u w (x u) (x w) = 0) : setValue W x s = 0 := by
  rw [setExpansion W x hu]
  exact Finset.sum_eq_zero (fun w hw => by rw [hz w hw, zero_mul])

theorem diagonalOnly (x : VertexTests N D K) (i : Fin D)
    (hz : ∀ c, c ≠ i → ∃ v, x v c = 0) : mqgs_ghzAmplitude x = ∏ v, x v i := by
  classical
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro c _ hc
  obtain ⟨v,hv⟩ := hz c hc
  exact Finset.prod_eq_zero (Finset.mem_univ v) hv

theorem pointwiseAt (W : WeightsN N D K) (hW : EqSystemN N D W)
    (hN : 2 < N) (hD : 2 < D) (u : V N) (t : Fin D → K)
    (ht : ∀ c, t c ≠ 0) (i : Fin D) :
    ∃ v, v ≠ u ∧ onAxis (columnTest W u v t) i := by
  classical
  let I := {v : V N // v ≠ u}
  let r (v : I) := columnTest W u v.val t
  have h : excludesIsolation r := by
    intro c y hy hn hz
    let x (v : V N) : Fin D → K := if hv : v = u then t else y ⟨v,hv⟩
    have hd : setValue W x Finset.univ = 0 := by
      apply setDead _ _ (Finset.mem_univ u)
      intro w hw
      have hwu := Finset.ne_of_mem_erase hw
      simpa [edgePair_dot, x, hwu, r] using hy ⟨w,hwu⟩
    rw [setEquation W hW u, diagonalOnly x c] at hd
    · apply (Finset.prod_ne_zero_iff.mpr ?_) hd
      intro v _
      by_cases hv : v = u
      · simpa [x, hv] using ht c
      · simpa [x, hv] using hn ⟨v,hv⟩
    · intro j hj
      obtain ⟨v,hv⟩ := hz j hj
      exact ⟨v.val,by simpa [x, v.property] using hv⟩
  obtain ⟨a,ha,_⟩ := Fin.exists_ne_and_ne_of_two_lt u u hN
  obtain ⟨b,hb,hba⟩ := Fin.exists_ne_and_ne_of_two_lt u a hN
  obtain ⟨w,hw⟩ := pointwiseAxes h hD (⟨a,ha⟩ : I) (⟨b,hb⟩ : I)
    (fun he => hba (congrArg Subtype.val he).symm) i
  exact ⟨w.val,w.property,hw⟩

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Roots

/- The two-root obstruction -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Matching
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Tensor
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Axes
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Roots
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Cancellation
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Algebra

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Collapse

variable {K : Type} [Field K] {N D : ℕ}

theorem twoRootSum (W : WeightsN N D K) (x : VertexTests N D K)
    (u v p q : V N) (huv : u ≠ v) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (ha : ∀ w, w ≠ u → w ≠ p → w ≠ q → edgePair W u w (x u) (x w) = 0)
    (hb : ∀ w, w ≠ v → w ≠ p → w ≠ q → edgePair W v w (x v) (x w) = 0)
    (hc : p ≠ q → edgePair W u p (x u) (x p) * edgePair W v q (x v) (x q) +
      edgePair W u q (x u) (x q) * edgePair W v p (x v) (x p) = 0) :
    setValue W x Finset.univ = 0 := by
  classical
  let S : Finset (V N) := Finset.univ.erase u
  have hp : p ∈ S := by simp [S,hpu]
  have hq : q ∈ S := by simp [S,hqu]
  have hv : v ∈ S := by simp [S,Ne.symm huv]
  by_cases he : p = q
  · subst q
    rw [setForced W x (Finset.mem_univ u) hp (fun w hw h => ha w (Finset.ne_of_mem_erase hw) h h)]
    have hz : setValue W x (S.erase p) = 0 := by
      apply setDead W x (Finset.mem_erase.mpr ⟨Ne.symm hpv, hv⟩)
      intro w hw
      obtain ⟨hwv,hwp,_⟩ := (by simpa [Finset.mem_erase] using hw : w ≠ v ∧ w ≠ p ∧ w ∈ S)
      exact hb w hwv hwp hwp
    exact mul_eq_zero_of_right _ hz
  · rw [setExpansion W x (Finset.mem_univ u), Finset.sum_eq_add_of_mem p q hp hq he
        (fun w hw hn => by rw [ha w (Finset.ne_of_mem_erase hw) hn.1 hn.2, zero_mul])]
    have step (a b : V N) (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) (hbs : b ∈ S)
        (hz : ∀ w, w ≠ v → w ≠ a → w ≠ b → edgePair W v w (x v) (x w) = 0) :
        setValue W x (S.erase a) = edgePair W v b (x v) (x b) * setValue W x (((S.erase a).erase v).erase b) := by
      apply setForced W x (Finset.mem_erase.mpr ⟨Ne.symm hav, hv⟩)
        (Finset.mem_erase.mpr ⟨hbv, Finset.mem_erase.mpr ⟨Ne.symm hab,hbs⟩⟩)
      intro w hw hwb
      exact hz w (Finset.ne_of_mem_erase hw) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) hwb
    change _ * setValue W x (S.erase p) + _ * setValue W x (S.erase q) = _
    rw [step p q he hpv hqv hq hb, step q p (Ne.symm he) hqv hpv hp (fun w h a b => hb w h b a)]
    have hs : ((S.erase q).erase v).erase p = ((S.erase p).erase v).erase q := by
      ext w; simp only [Finset.mem_erase]; tauto
    rw [hs, ← mul_assoc, ← mul_assoc, ← add_mul, hc he, zero_mul]

theorem zeroPairImpossible (W : WeightsN N D K) (hW : EqSystemN N D W)
    (hN : 2 < N) (hD : 2 < D) (hd : 4 * (N - 2 - D) < D)
    (u v : V N) (huv : u ≠ v) (t z : Vec K D) (ht : ∀ c, t c ≠ 0) (hz : ∀ c, z c ≠ 0) :
    edgePair W u v t z ≠ 0 := by
  classical
  intro he
  let S := (Finset.univ.erase u).erase v
  let a (w : S) := columnTest W u w t
  let b (w : S) := columnTest W v w z
  have hS (w : V N) : w ∈ S ↔ w ≠ u ∧ w ≠ v := by simp [S, Finset.mem_erase, and_comm]
  have pickL (i : Fin D) : ∃ w : S, onAxis (a w) i := by
    obtain ⟨w,hwu,hw⟩ := pointwiseAt W hW hN hD u t ht i
    have hwv : w ≠ v := by
      intro eq; subst w
      rw [edgePair_dot, axisDot hw] at he
      exact mul_ne_zero hw.1 (hz i) he
    exact ⟨⟨w,(hS w).2 ⟨hwu,hwv⟩⟩,hw⟩
  have pickR (i : Fin D) : ∃ w : S, onAxis (b w) i := by
    obtain ⟨w,hwv,hw⟩ := pointwiseAt W hW hN hD v z hz i
    have hwu : w ≠ u := by
      intro eq; subst w
      rw [edgePair_swap, edgePair_dot, axisDot hw] at he
      exact mul_ne_zero hw.1 (ht i) he
    exact ⟨⟨w,(hS w).2 ⟨hwu,hwv⟩⟩,hw⟩
  choose l hl using pickL
  choose r hr using pickR
  have hcard : Fintype.card S = N - 2 := by
    rw [Fintype.card_coe]
    dsimp only [S]
    rw [Finset.card_erase_of_mem (by simp [Ne.symm huv] : v ∈ Finset.univ.erase u),
      Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,p,q,y,hi,⟨star,hs⟩,hy,hcross⟩ := cancellationTests a b
    ⟨l,axisInj hl⟩ ⟨r,axisInj hr⟩ hl hr hD (hcard ▸ hd)
  let x (w : V N) := if h : w ∈ S then y ⟨w,h⟩ else if w = u then t else z
  have xp (w : S) : x w = y w := by simp [x,w.property]
  have xu : x u = t := by simp [x,hS]
  have xv : x v = z := by simp [x,hS,Ne.symm huv]
  have left (w : S) : edgePair W u w (x u) (x w) = dotProduct (a w) (y w) := by rw [xu,xp,edgePair_dot]
  have right (w : S) : edgePair W v w (x v) (x w) = dotProduct (b w) (y w) := by rw [xv,xp,edgePair_dot]
  obtain ⟨hpu,hpv⟩ := (hS p).1 p.property
  obtain ⟨hqu,hqv⟩ := (hS q).1 q.property
  have hzv : setValue W x Finset.univ = 0 := by
    apply twoRootSum W x u v p q huv hpu hpv hqu hqv
    · intro w hwu hwp hwq
      by_cases hwv : w = v
      · subst w; simpa only [xu,xv] using he
      · let s : S := ⟨w,(hS w).2 ⟨hwu,hwv⟩⟩
        exact (left s).trans (hy s (fun e => hwp (congrArg Subtype.val e))
          (fun e => hwq (congrArg Subtype.val e))).1
    · intro w hwv hwp hwq
      by_cases hwu : w = u
      · subst w; rw [xv,xu,edgePair_swap]; exact he
      · let s : S := ⟨w,(hS w).2 ⟨hwu,hwv⟩⟩
        exact (right s).trans (hy s (fun e => hwp (congrArg Subtype.val e))
          (fun e => hwq (congrArg Subtype.val e))).2
    · intro hpq
      rw [left p, right q, left q, right p]
      exact hcross (fun e => hpq (congrArg Subtype.val e))
  have hdiag := setEquation W hW u x
  rw [hzv, diagonalOnly x i (fun j hj => ⟨star, by rw [xp,hs]; simp [hj]⟩)] at hdiag
  apply (Finset.prod_ne_zero_iff.mpr ?_) hdiag.symm
  intro w _
  by_cases hw : w ∈ S
  · simpa [x,hw] using hi ⟨w,hw⟩
  · simp only [x,dif_neg hw]; split <;> first | exact ht _ | exact hz _

theorem singleEntry [Infinite K] (W : WeightsN N D K) (hW : EqSystemN N D W)
    (hN : 2 < N) (hD : 2 < D) (hd : 4 * (N - 2 - D) < D) (u v : V N) (huv : u ≠ v) :
    ∃ a b, mqgs_orderedWeight W u v a b ≠ 0 ∧
      ∀ i j, mqgs_orderedWeight W u v i j ≠ 0 → i = a ∧ j = b := by
  apply uniqueEntry
  intro x y hx hy
  change dotProduct (columnTest W u v x) y ≠ 0
  rw [← edgePair_dot]
  exact zeroPairImpossible W hW hN hD hd u v huv x y hx hy

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Collapse

/- Endpoint labels and uniquely forced matching products -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Matching
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Tensor
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Roots
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Collapse
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Pairings
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Degrees

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Labels

variable {K : Type} [Field K] {N D : ℕ}

def describes (W : WeightsN N D K) (c : V N → V N → Fin D) : Prop :=
  ∀ u v, u ≠ v → ∀ i j, mqgs_orderedWeight W u v i j ≠ 0 ↔ i = c u v ∧ j = c v u

theorem labelWeights [Infinite K] (W : WeightsN N D K) (hW : EqSystemN N D W)
    (hN : 2 < N) (hD : 2 < D) (hd : 4 * (N - 2 - D) < D) : ∃ c, describes W c := by
  classical
  have pick (u v : V N) : ∃ i : Fin D, u = v ∨ ((∃ j, mqgs_orderedWeight W u v i j ≠ 0) ∧
      ∀ k j, mqgs_orderedWeight W u v k j ≠ 0 → k = i) := by
    by_cases huv : u = v
    · exact ⟨⟨0,by omega⟩,Or.inl huv⟩
    obtain ⟨i,j,hij,hs⟩ := singleEntry W hW hN hD hd u v huv
    exact ⟨i,Or.inr ⟨⟨j,hij⟩,fun k l h => (hs k l h).1⟩⟩
  choose c picked using pick
  have hc (u v : V N) (huv : u ≠ v) := (picked u v).resolve_left huv
  refine ⟨c,?_⟩
  intro u v huv i j
  have fst := (hc u v huv).2
  have snd (k l) (hk : mqgs_orderedWeight W u v k l ≠ 0) : l = c v u :=
    (hc v u (Ne.symm huv)).2 l k (by rwa [mqgs_orderedWeight_swap])
  constructor
  · exact fun h => ⟨fst i j h,snd i j h⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨l,hl⟩ := (hc u v huv).1
    rwa [← snd _ _ hl]

theorem edgeBasis (W : WeightsN N D K) (u v : V N) (i j : Fin D) :
    edgePair W u v (Pi.single i 1) (Pi.single j 1) = mqgs_orderedWeight W u v i j := by
  simp [edgePair_basis_left, Pi.single_apply, ite_mul]

theorem allSlots (W : WeightsN N D K) (hW : EqSystemN N D W)
    {c : V N → V N → Fin D} (hc : describes W c) (u : V N) (i : Fin D) :
    ∃ v, v ≠ u ∧ c u v = i := by
  classical
  by_contra! hn
  let x (_ : V N) : Fin D → K := Pi.single i (1 : K)
  have hz : setValue W x Finset.univ = 0 := by
    apply setDead W x (Finset.mem_univ u)
    intro v hv
    have hvu := Finset.ne_of_mem_erase hv
    rw [show edgePair W u v (x u) (x v) = _ from edgeBasis W u v i i]
    by_contra h
    exact hn v hvu ((hc u v (Ne.symm hvu) i i).1 h).1.symm
  have he := setEquation W hW u x
  have hconst : allEqual (fun _ : V N => i) := mqgs_allEqual_constantColor i
  rw [hz,show mqgs_ghzAmplitude x = _ from basisDiagonal (K := K) (fun _ => i) u,if_pos hconst] at he
  exact zero_ne_one he

theorem forcedColoring (W : WeightsN N D K) (hW : EqSystemN N D W)
    {c : V N → V N → Fin D} (hc : describes W c) (m : Pairing (V N)) (exception : V N)
    (hf : ∀ u, u ≠ exception → u ≠ m.mate exception → forcedEdge c u (m.mate u)) :
    allEqual (fun u => c u (m.mate u)) := by
  classical
  let f (v : V N) := c v (m.mate v)
  let x (v : V N) : Fin D → K := Pi.single (f v) (1 : K)
  have en (u : V N) : edgePair W u (m.mate u) (x u) (x (m.mate u)) ≠ 0 := by
    rw [show edgePair W u (m.mate u) (x u) (x (m.mate u)) = _ from edgeBasis ..]
    exact (hc _ _ (Ne.symm (m.distinct u)) _ _).2 ⟨rfl,by simp [f,m.back]⟩
  have noOther (u : V N) (hu : uniqueLabel c u (m.mate u))
      (w : V N) (hwu : w ≠ u) (hwm : w ≠ m.mate u) : edgePair W u w (x u) (x w) = 0 := by
    rw [show edgePair W u w (x u) (x w) = _ from edgeBasis ..]
    by_contra h
    exact hwm (hu w hwu ((hc u w (Ne.symm hwu) _ _).1 h).1.symm)
  have nonzero (s : Finset (V N)) (closed : ∀ v ∈ s, m.mate v ∈ s) : setValue W x s ≠ 0 := by
    generalize hsize : s.card = n
    induction n using Nat.strong_induction_on generalizing s with
    | h n ih =>
      by_cases empty : s = ∅
      · subst s
        change testedSum W x (∅ : Finset (V N)).toList ≠ 0
        rw [Finset.toList_empty]
        exact one_ne_zero
      have pick : ∃ u ∈ s, ∀ w ∈ s.erase u, w ≠ m.mate u → edgePair W u w (x u) (x w) = 0 := by
        by_cases hx : ∃ u ∈ s, u ≠ exception ∧ u ≠ m.mate exception
        · obtain ⟨u,hu,hue,hum⟩ := hx
          rcases (hf u hue hum).2 with hg | hg
          · exact ⟨u,hu,fun w hw => noOther u hg w (Finset.ne_of_mem_erase hw)⟩
          · have hnew : uniqueLabel c (m.mate u) (m.mate (m.mate u)) := by simpa [m.back] using hg
            exact ⟨m.mate u,closed u hu,fun w hw => noOther _ hnew w (Finset.ne_of_mem_erase hw)⟩
        · have hs (w : V N) (hw : w ∈ s) : w = exception ∨ w = m.mate exception := by
            by_contra! hn
            exact hx ⟨w,hw,hn⟩
          obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
          refine ⟨u,hu,?_⟩
          intro w hw hwm
          have hwu := Finset.ne_of_mem_erase hw
          have hu' := hs u hu
          have hw' := hs w (Finset.mem_of_mem_erase hw)
          exfalso
          rcases hu' with e | e <;> rcases hw' with e' | e'
          · exact hwu (e'.trans e.symm)
          · exact hwm (e'.trans (congrArg m.mate e.symm))
          · exact hwm (by rw [e,e',m.back])
          · exact hwu (e'.trans e.symm)
      obtain ⟨u,hu,hz⟩ := pick
      have hm : m.mate u ∈ s.erase u := Finset.mem_erase.mpr ⟨m.distinct u,closed u hu⟩
      rw [setForced W x hu hm hz]
      apply mul_ne_zero (en u)
      let rest := (s.erase u).erase (m.mate u)
      have hlt : rest.card < n := by
        dsimp only [rest]
        exact (Finset.card_erase_lt_of_mem hm).trans_le ((Finset.card_erase_le).trans_eq hsize)
      apply ih rest.card hlt rest _ rfl
      intro w hw
      obtain ⟨hwm,hwu,hws⟩ := (by simpa [rest, Finset.mem_erase] using hw :
        w ≠ m.mate u ∧ w ≠ u ∧ w ∈ s)
      exact Finset.mem_erase.mpr ⟨fun h => hwu (mateInj m h),
        Finset.mem_erase.mpr ⟨fun h => hwm ((mateEq m).mp h),closed w hws⟩⟩
  by_contra h
  apply nonzero Finset.univ (by simp)
  rw [setEquation W hW exception,show mqgs_ghzAmplitude x = _ from basisDiagonal f exception,if_neg h]

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Labels

/- Infinite-field bounds and the two specializations -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Degrees
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Pairings
open OpenProofs.Lib.MonochromaticQuantumGraph10x7Labels

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7

theorem noSolution {K : Type} [Field K] [Infinite K] {N D : ℕ}
    (hN : 6 ≤ N) (evenN : Even N) (hD : 2 < D)
    (hd : 4 * (N - 2 - D) < D) (hcount : 3 * N ≤ 4 * D + 2) :
    ¬ ∃ W : WeightsN N D K, EqSystemN N D W := by
  classical
  rintro ⟨W,hW⟩
  obtain ⟨c,hc⟩ := labelWeights W hW (by omega) hD hd
  have degree (u : V N) : Fintype.card (V N) ≤ 2 * (Finset.univ.filter (forcedEdge c u)).card :=
    manyForced c (allSlots W hW hc) (by simpa using hcount) u
  obtain ⟨m,hm⟩ := densePairing (initialPairing evenN) (forcedEdge c) (fun h => forcedSym c h)
    (fun u h => h.1 rfl) degree
  let u : V N := ⟨0,by omega⟩
  obtain ⟨w,hw,hwv⟩ : ∃ w, forcedEdge c u w ∧ w ≠ m.mate u := by
    by_contra! h
    have hs : Finset.univ.filter (forcedEdge c u) ⊆ {m.mate u} := by
      intro w hw
      exact Finset.mem_singleton.mpr (h w (Finset.mem_filter.mp hw).2)
    have hn := Finset.card_le_card hs
    have hdeg := degree u
    rw [Finset.card_singleton] at hn
    change Fintype.card (Fin N) ≤ _ at hdeg
    rw [Fintype.card_fin] at hdeg
    omega
  have hwu := Ne.symm hw.1
  obtain ⟨m',hu,hw',hv,ht,hrest⟩ := switchPairs m u w hwu
  have hg (x : V N) (hxv : x ≠ m.mate u) (hxt : x ≠ m'.mate (m.mate u)) :
      forcedEdge c x (m'.mate x) := by
    rw [hv] at hxt
    by_cases hxu : x = u
    · simpa only [hxu,hu] using hw
    by_cases hxw : x = w
    · simpa only [hxw,hw'] using forcedSym c hw
    rw [hrest _ hxu hxw hxv hxt]
    exact hm x
  have he := (mqgs_allEqual_iff_forall_eq _).mp (forcedColoring W hW hc m u (fun x _ _ => hm x))
  have he' := (mqgs_allEqual_iff_forall_eq _).mp (forcedColoring W hW hc m' (m.mate u) hg)
  let four : Finset (V N) := {u,w,m.mate u,m.mate w}
  have hfour : four.card ≤ 4 := by
    have h1 := Finset.card_insert_le u ({w,m.mate u,m.mate w} : Finset (V N))
    have h2 := Finset.card_insert_le w ({m.mate u,m.mate w} : Finset (V N))
    have h3 : ({m.mate u,m.mate w} : Finset (V N)).card ≤ 2 := Finset.card_le_two
    dsimp only [four]; omega
  obtain ⟨a,ha⟩ : ∃ a, a ∉ four := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h,Finset.card_univ,Fintype.card_fin] at hfour
    omega
  simp only [four, Finset.mem_insert, Finset.mem_singleton,not_or] at ha
  have hsame (x : V N) : c x (m'.mate x) = c x (m.mate x) :=
    (he' x a).trans ((congrArg (c a) (hrest a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2)).trans (he a x))
  rcases (hm u).2 with h | h
  · exact hwv (h w hwu (by simpa only [hu] using hsame u))
  · have heq := hsame (m.mate u)
    rw [hv, m.back] at heq
    have htu := h (m.mate w) (fun e => hwu (mateInj m e)) heq
    exact hwv ((mateEq m).mp htu)

theorem tenSeven {K : Type} [Field K] [Infinite K] :
    ¬ ∃ W : WeightsN 10 7 K, EqSystemN 10 7 W :=
  noSolution (by decide) (by decide) (by decide) (by decide) (by decide)

theorem twoFewer {K : Type} [Field K] [Infinite K] {N : ℕ} (hN : 10 ≤ N) (hEven : Even N) :
    ¬ ∃ W : WeightsN N (N - 2) K, EqSystemN N (N - 2) W :=
  noSolution (by omega) hEven (by omega) (by omega) (by omega)

end OpenProofs.Lib.MonochromaticQuantumGraph10x7
