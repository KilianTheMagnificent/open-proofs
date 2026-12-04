import Mathlib.Data.Nat.Count
import Mathlib.Algebra.Ring.Periodic
import OpenProofs.Lib.KoetheAlgebra
import OpenProofs.Lib.KoetheBarrier
import OpenProofs.Lib.KoetheMultilinear

/-! Bounds for the number of prescribed coordinates in finite windows. -/

namespace OpenProofs.Lib.KoetheWindow

open KoetheAlgebra KoethePoint KoetheBarrier
open scoped Classical

variable {F : Type} [Field F]

/-- Number of prescribed positions strictly below n. -/
noncomputable def lockedCount (p : ℕ → Prop) (n : ℕ) : ℕ := Nat.count p n

/-- In an integer number of periods the count scales exactly. -/
theorem count_periods {p : ℕ → Prop} {P : ℕ} (hp : Function.Periodic p P) (m : ℕ) :
    lockedCount p (m * P) = m * lockedCount p P := by
  induction m with
  | zero => simp [lockedCount]
  | succ m ih =>
    rw [Nat.succ_mul, lockedCount, Nat.count_add]
    have shift (k : ℕ) : p (m * P + k) = p k := by
      simpa [add_comm, nsmul_eq_mul] using hp.nsmul m k
    simp only [shift]
    change lockedCount p (m * P) + lockedCount p P = _
    rw [ih, Nat.succ_mul]

/-- Even a window beginning in the middle of a period has at most one
quarter of its positions fixed once it is at least a full period long. -/
theorem count_window {p : ℕ → Prop} {P X : ℕ} (hp : Function.Periodic p P)
    (hP : 0 < P) (hd : 8 * lockedCount p P ≤ P) (hX : P ≤ X) (s : ℕ) :
    4 * lockedCount (fun k => p (s + k)) X ≤ X := by
  let q := fun k => p (s + k)
  have hq : Function.Periodic q P := fun k => by simpa [q, ← add_assoc] using hp (s+k)
  have hc : lockedCount q P = lockedCount p P := by
    have h₁ := Nat.count_add p s P
    have h₂ := Nat.count_add p P s
    have shift (k : ℕ) : p (P + k) = p k := by simpa [add_comm] using hp k
    simp only [shift] at h₂
    rw [Nat.add_comm P s] at h₂
    change Nat.count p (s+P) = Nat.count p P + Nat.count p s at h₂
    change Nat.count (fun k => p (s+k)) P = Nat.count p P
    exact Nat.add_left_cancel (h₁.symm.trans (h₂.trans (Nat.add_comm _ _)))
  let m := X / P
  have hfloor : m * P ≤ X := Nat.div_mul_le_self X P
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hP).mpr (by simpa using hX)
  have hupper : X ≤ (m+1)*P := by
    have hmod := Nat.mod_lt X hP
    have hh := Nat.div_add_mod X P
    rw [Nat.mul_comm P] at hh
    dsimp [m]; rw [Nat.succ_mul]; omega
  have hmono := Nat.count_monotone q hupper
  change lockedCount q X ≤ lockedCount q ((m+1)*P) at hmono
  rw [count_periods hq, hc] at hmono
  have hscale := Nat.mul_le_mul_left m hd
  have hdouble := Nat.mul_le_mul_right (lockedCount p P) hm
  change 4 * lockedCount q X ≤ X
  nlinarith only [hmono, hscale, hdouble, hfloor]

/-- A word is listed in the order in which its letters act on a vector. -/
noncomputable def wordElement (w : List (Fin 3)) : WordPoly F :=
  (w.reverse.map (FreeAlgebra.ι F)).prod

noncomputable def wordWeight (p : ℕ → Fin 3 → F) (s : ℕ) (w : List (Fin 3)) : F :=
  ∏ j : Fin w.length, p (s+j.val) (w.get j)

/-- The generator at position s moves exactly one position. -/
theorem shift_single (p : ℕ → Fin 3 → F) (i : Fin 3) (s : ℕ) (x : F) :
    pointShift (fun n => p n i) (Finsupp.single s x) = Finsupp.single (s+1) (p s i * x) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    by_cases h : s = k <;> simp [h]

/-- Each word advances by its length, with one linear factor from each position. -/
theorem word_action (p : ℕ → Fin 3 → F) (w : List (Fin 3)) (s : ℕ) (x : F) :
    shiftAction p (wordElement w) (Finsupp.single s x) =
      Finsupp.single (s+w.length) (wordWeight p s w * x) := by
  induction w generalizing s x with
  | nil => simp [wordElement,wordWeight]
  | cons i w ih =>
    have he : wordElement (F := F) (i::w) = wordElement w * FreeAlgebra.ι F i := by
      simp [wordElement,List.prod_append]
    rw [he,map_mul,Module.End.mul_apply]
    simp only [shiftAction,FreeAlgebra.lift_ι_apply,shift_single] at *
    rw [ih]
    have hw : wordWeight p s (i::w) = p s i * wordWeight p (s+1) w := by
      unfold wordWeight
      change (∏ j : Fin (w.length+1), p (s+j.val) ((i::w).get j)) = _
      rw [Fin.prod_univ_succ]
      simp [Nat.add_left_comm,Nat.add_comm]
    rw [hw]
    simp [Nat.add_assoc,Nat.add_comm,mul_assoc,mul_left_comm]

/-- Universal coefficients, including the constant word. -/
noncomputable def wordCoefficients (f : WordPoly F) : FreeMonoid (Fin 3) →₀ F :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff

theorem word_expansion (f : WordPoly F) :
    f = (wordCoefficients f).sum (fun w c => c • wordElement w.toList.reverse) := by
  have he := FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply f
  conv_lhs => rw [← he]
  change MonoidAlgebra.lift F _ _ (FreeMonoid.lift (FreeAlgebra.ι F))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid f) = _
  rw [MonoidAlgebra.lift_apply]
  simp [wordElement, FreeMonoid.lift_apply, wordCoefficients]

theorem word_constant (w : List (Fin 3)) :
    constantPart (wordElement (F := F) w) = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [wordElement]
  | cons i w => simp [wordElement,List.prod_append,constantPart]

theorem constant_coefficient (f : WordPoly F) :
    constantPart f = wordCoefficients f 1 := by
  classical
  conv_lhs => rw [word_expansion f]
  simp only [Finsupp.sum, map_sum, map_smul, word_constant, List.reverse_eq_nil_iff,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hnil (w : FreeMonoid (Fin 3)) : w.toList = [] ↔ w = 1 := Iff.rfl
  simp_rw [hnil]
  simp [Finsupp.mem_support_iff]
  exact Eq.symm

theorem poly_action (f : WordPoly F) (p : ℕ → Fin 3 → F) (s : ℕ) :
    shiftAction p f (Finsupp.single s 1) =
      ∑ w ∈ (wordCoefficients f).support, Finsupp.single (s+w.toList.length)
        (wordCoefficients f w * wordWeight p s w.toList.reverse) := by
  classical
  conv_lhs => rw [word_expansion f]
  simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    word_action, mul_one, List.length_reverse, Finsupp.smul_single, smul_eq_mul]

/-- A single width works for all choices of the points. -/
theorem word_band {f : WordPoly F} (hf : constantPart f = 0) :
    ∃ D > 0, ∀ p, ForwardBand (shiftAction p f) D := by
  classical
  let D := (wordCoefficients f).support.sup (fun w => w.toList.length)
  refine ⟨D+1,by omega,?_⟩
  intro p n k hk
  rw [Finsupp.mem_support_iff] at hk
  rw [poly_action,Finsupp.finsetSum_apply] at hk
  obtain ⟨w,hw,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hwlen : w.toList.length ≤ D := Finset.le_sup (f := fun w : FreeMonoid (Fin 3) =>
    w.toList.length) hw
  have hne : w ≠ 1 := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hw) ((constant_coefficient f).symm.trans hf)
  have hpos : w.toList.length ≠ 0 := by
    intro hz
    exact hne (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp hz))
  have he : n + w.toList.length = k := by
    by_contra hh
    exact h (Finsupp.single_eq_of_ne (Ne.symm hh))
  omega

private theorem power_band {T : Module.End F (PointSpace F)} {D : ℕ} (hb : ForwardBand T D)
    (m s z : ℕ) (hz : (T^m) (Finsupp.single s 1) z ≠ 0) : s+m ≤ z ∧ z ≤ s+m*D := by
  classical
  induction m generalizing z with
  | zero =>
    by_cases h : z = s
    · simp [h]
    · exact False.elim (hz (by simp [Finsupp.single_eq_of_ne h]))
  | succ m ih =>
    let v := (T^m) (Finsupp.single s 1)
    have hv : v = ∑ i ∈ v.support, v i • (Finsupp.single i 1 : PointSpace F) := by
      ext j
      simp [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq',Finsupp.mem_support_iff]
    rw [pow_succ',Module.End.mul_apply] at hz
    change T v z ≠ 0 at hz
    rw [hv,map_sum,Finsupp.finsetSum_apply] at hz
    obtain ⟨i,hi,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul] at h
    have h₁ := ih i (Finsupp.mem_support_iff.mp hi)
    have h₂ := hb i z (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h))
    rw [Nat.succ_mul]
    omega

open KoetheMultilinear MvPolynomial

/-- The component advancing k positions is linear in the tensor coordinates
of those k positions. -/
private noncomputable def coordForm (f : WordPoly F) (k : ℕ) : MvPolynomial (Letters k) F :=
  ∑ w ∈ (wordCoefficients f).support, if h : w.toList.reverse.length = k then
    C (wordCoefficients f w) * X (fun i : Fin k => w.toList.reverse.get (Fin.cast h.symm i)) else 0

private theorem form_degree (f : WordPoly F) (k : ℕ) : (coordForm f k).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro w _
  split
  · apply isHomogeneous_C_mul_X
  · exact isHomogeneous_zero _ _ _

private theorem form_action (f : WordPoly F) (k s : ℕ) (p : ℕ → Fin 3 → F) :
    aeval (tensor (n := k) (fun i => p (s+i))) (coordForm f k) =
      shiftAction p f (Finsupp.single s 1) (s+k) := by
  classical
  rw [coordForm,map_sum,poly_action,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : w.toList.reverse.length = k
  · subst k
    simp [wordWeight,tensor]
  · have hn : w.toList.length ≠ k := by simpa using h
    simp [hn]

private theorem tensor_agree {k : ℕ} {p q : ℕ → Fin 3 → F} (h : ∀ i < k, p i = q i) :
    tensor (n := k) p = tensor q := by
  funext w
  apply Finset.prod_congr rfl
  intro i _
  rw [h i i.isLt]

/-- The data a finite-window construction supplies to the periodic schedule.
The width and the killing power are uniform in the starting position. -/
def HasWindow (f : WordPoly F) : Prop :=
  ∀ (P : ℕ) (locked : ℕ → Prop) (p : ℕ → Fin 3 → F),
    0 < P → Function.Periodic locked P → 8 * lockedCount locked P ≤ P →
    (∀ n, p n ≠ 0) →
    ∃ D K L : ℕ, 0 < D ∧ 0 < L ∧ (∀ q, ForwardBand (shiftAction q f) D) ∧
      ∀ s : ℕ, ∃ w : ℕ → Fin 3 → F, (∀ n, w n ≠ 0) ∧
        (∀ n < L, locked (s+n) → w n = p (s+n)) ∧
        ∀ q : ℕ → Fin 3 → F, (∀ n < L, q (s+n) = w n) →
          ∀ j < D, (shiftAction q f ^ K) (Finsupp.single (s+j) 1) = 0

private theorem single_window [IsAlgClosed F] (f : WordPoly F) {D P : ℕ}
    (band : ∀ q, ForwardBand (shiftAction q f) D) {locked : ℕ → Prop}
    (hP : 0 < P) (per : Function.Periodic locked P) (density : 8*lockedCount locked P ≤ P)
    (r : ℕ → Fin 3 → F) (hr : ∀ i, r i ≠ 0) (s d : ℕ) :
    let m := d+P+1
    let N := m*D
    ∃ w : ℕ → Fin 3 → F, (∀ i, w i ≠ 0) ∧
      (∀ i < N, i < d ∨ locked (s+i) → w i = r (s+i)) ∧
      ∀ q : ℕ → Fin 3 → F, (∀ i < N, q (s+i) = w i) →
        (shiftAction q f ^ m) (Finsupp.single s 1) = 0 := by
  classical
  intro m N
  let mark (i : ℕ) := if i < d ∨ locked (s+i) then some (r (s+i)) else none
  let gs (i : ℕ) : List (MvPolynomial (Letters (i+1)) F) :=
    if m ≤ i+1 then [coordForm (f^m) (i+1)] else []
  have cost (k : ℕ) (hk : k < m) : ∑ i ∈ Finset.range k, (gs i).length = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [gs,show ¬ m ≤ i+1 by omega]
  have budget (k : ℕ) : ∑ i ∈ Finset.range k, (gs i).length ≤ 2 * freeCount mark k := by
    by_cases hk : k < m
    · rw [cost k hk]; omega
    have hdk : d ≤ k := by dsimp [m] at hk; omega
    obtain ⟨X,rfl⟩ := Nat.exists_eq_add_of_le hdk
    have hX : P ≤ X := by dsimp [m] at hk; omega
    have hcost : ∑ i ∈ Finset.range (d+X), (gs i).length ≤ X := by
      rw [Finset.sum_range_add,cost d (by dsimp [m]; omega),zero_add]
      calc
        _ ≤ ∑ _i ∈ Finset.range X, 1 := Finset.sum_le_sum fun i _ => by
          dsimp [gs]; split <;> simp
        _ = _ := by simp
    have complement (j : ℕ) : freeCount mark (d+j) + lockedCount (fun i => locked (s+d+i)) j = j := by
      induction j with
      | zero =>
        simp only [lockedCount,Nat.count_zero,add_zero]
        exact Nat.count_of_forall_not (fun i hi => by simp [mark,hi])
      | succ j ih =>
        unfold freeCount lockedCount at *
        rw [← Nat.add_assoc,Nat.count_succ,Nat.count_succ]
        by_cases hl : locked (s+d+j) <;>
          simp [mark,Nat.not_lt.mpr (Nat.le_add_right d j),← Nat.add_assoc,hl] at ih ⊢ <;> omega
    have hd := count_window per hP density hX (s+d)
    have hc := complement X
    omega
  obtain ⟨w,hw,pres,vanish⟩ := common_zero N mark gs (fun i b hb => by
    unfold mark at hb
    split at hb
    · exact (Option.some.inj hb) ▸ hr (s+i)
    · contradiction) (fun i g hg => by
      unfold gs at hg
      split at hg
      · obtain rfl := List.mem_singleton.mp hg
        apply form_degree
      · simp at hg) (fun k _ => budget k)
  refine ⟨w,hw,fun i hi h => pres i hi _ (if_pos h),?_⟩
  intro q hq
  ext z
  change (shiftAction q f ^ m) (Finsupp.single s 1) z = 0
  by_contra hz
  obtain ⟨lo,hi⟩ := power_band (band q) m s z hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ z by omega)
  cases k with
  | zero => dsimp [m] at lo; omega
  | succ k =>
    have hk : k < N := by dsimp [N]; omega
    have hm : m ≤ k+1 := by omega
    have hv := vanish k hk (coordForm (f^m) (k+1)) (by simp [gs,hm])
    have he := form_action (f^m) (k+1) s q
    rw [tensor_agree (k := k+1) (p := fun i => q (s+i)) (q := w)
      (fun i hi => hq i (by omega)),hv,map_pow] at he
    exact hz he.symm

/-- Successively protect the earlier basis vectors when choosing points for the
next one. A bound determined by the degree and the period works at every start. -/
theorem finite_window [IsAlgClosed F] {f : WordPoly F} (hf : constantPart f = 0) : HasWindow f := by
  classical
  obtain ⟨D,hD,band⟩ := word_band hf
  intro P locked p hP per density hp
  let B : ℕ → ℕ := Nat.rec 0 (fun _ b => D+(b+P+1)*D)
  have bsucc (j : ℕ) : B (j+1) = D+(B j+P+1)*D := rfl
  have mono : Monotone B := by
    apply monotone_nat_of_le_succ
    intro j
    rw [bsucc]
    have hz := Nat.mul_le_mul_left (B j+P+1) (show 1 ≤ D by omega)
    omega
  have pos : 0 < B D := by
    have h := mono (show 1 ≤ D by omega)
    change D+(B 0+P+1)*D ≤ B D at h
    omega
  let K := B D+P+1
  refine ⟨D,K,B D,hD,pos,band,?_⟩
  intro s
  have stage (j : ℕ) (hj : j ≤ D) :
      ∃ r : ℕ → Fin 3 → F, (∀ n, r n ≠ 0) ∧ (∀ n, locked n → r n = p n) ∧
        ∀ q : ℕ → Fin 3 → F, (∀ i < B j, q (s+i) = r (s+i)) →
          ∀ a < j, (shiftAction q f ^ K) (Finsupp.single (s+a) 1) = 0 := by
    induction j with
    | zero => exact ⟨p,hp,fun _ _ => rfl,by simp⟩
    | succ j ih =>
      obtain ⟨r,hr,hold,hkill⟩ := ih (by omega)
      let m := B j+P+1
      let N := m*D
      obtain ⟨w,hw,keep,kill⟩ := single_window f band hP per density r hr (s+j) (B j)
      let r' (n : ℕ) := if s+j ≤ n ∧ n < s+j+N then w (n-(s+j)) else r n
      have at_new (i : ℕ) (hi : i < N) : r' (s+j+i) = w i := by simp [r',hi]
      have at_old (i : ℕ) (hi : i < B j) : r' (s+i) = r (s+i) := by
        dsimp [r']
        split
        · rename_i h
          have hh : s+j+(s+i-(s+j)) = s+i := by omega
          exact (keep _ (by change _ < N; omega) (Or.inl (by omega))).trans (congrArg r hh)
        · rfl
      refine ⟨r',fun n => ?_,fun n hn => ?_,?_⟩
      · dsimp [r']; split <;> first | apply hw | apply hr
      · dsimp [r']
        split
        · rename_i h
          have hh : s+j+(n-(s+j)) = n := by omega
          exact (keep _ (by change _ < N; omega) (Or.inr (hh.symm ▸ hn))).trans
            ((congrArg r hh).trans (hold n hn))
        · exact hold n hn
      · intro q hq a ha
        have bound : B (j+1) = D+N := bsucc j
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · exact hkill q (fun i hi => (hq i (lt_of_lt_of_le hi (mono (Nat.le_succ j)))).trans
            (at_old i hi)) a hlt
        · subst a
          have hit := kill q (fun i hi => by
            change i < N at hi
            rw [Nat.add_assoc]
            exact (hq (j+i) (by omega)).trans (by simpa [Nat.add_assoc] using at_new i hi))
          apply power_persists _ _ _ hit
          have bj := mono (show j ≤ D by omega)
          dsimp [K]
          omega
  obtain ⟨r,hr,keep,kill⟩ := stage D le_rfl
  exact ⟨fun n => r (s+n),fun n => hr _,fun n _ hn => keep _ hn,kill⟩

end OpenProofs.Lib.KoetheWindow
