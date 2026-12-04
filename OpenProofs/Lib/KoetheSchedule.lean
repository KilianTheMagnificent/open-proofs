import OpenProofs.Lib.KoetheWindow
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Assemble finite annihilating windows into one infinite sequence. -/

noncomputable section

namespace OpenProofs.Lib.KoetheSchedule

open KoetheAlgebra KoetheWindow KoetheBarrier
open scoped Classical

variable {F : Type} [Field F]

private structure Stage (F : Type) [Field F] (r : ℕ) where
  period : ℕ
  positive : 0 < period
  locked : ℕ → Prop
  periodic : Function.Periodic locked period
  value : ℕ → Fin 3 → F
  nonzero : ∀ n, value n ≠ 0
  density : 8 * 2^r * lockedCount locked period + period ≤ 2^r * period

private def Extends {r t : ℕ} (a : Stage F r) (b : Stage F t) : Prop :=
  ∀ n, a.locked n → b.locked n ∧ b.value n = a.value n

private def Agrees {r : ℕ} (q : ℕ → Fin 3 → F) (a : Stage F r) : Prop :=
  ∀ n, a.locked n → q n = a.value n

private theorem count_union_window (p : ℕ → Prop) (Q L : ℕ) :
    lockedCount (fun n => p n ∨ n % Q < L) Q ≤ lockedCount p Q + L := by
  classical
  simp only [lockedCount, Nat.count_eq_card_filter_range]
  have hs : (Finset.range Q).filter (fun n => p n ∨ n % Q < L) ⊆
      (Finset.range Q).filter p ∪ Finset.range L := by
    intro n hn
    obtain ⟨hn, hl⟩ := Finset.mem_filter.mp hn
    rcases hl with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,h⟩)
    · rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hn)] at h
      exact Finset.mem_union_right _ (Finset.mem_range.mpr h)
  have hu := Finset.card_union_le ((Finset.range Q).filter p) (Finset.range L)
  simp only [Finset.card_range] at hu
  convert! (Finset.card_le_card hs).trans hu using 1
  congr 2

private theorem extend_stage {r : ℕ} (a : Stage F r) {f : WordPoly F} (win : HasWindow f) :
    ∃ b : Stage F (r+1), Extends a b ∧ ∀ q, Agrees q b → IsNilpotent (shiftAction q f) := by
  have hd : 8 * lockedCount a.locked a.period ≤ a.period := by
    have h := a.density
    have h' : 2^r * (8 * lockedCount a.locked a.period) ≤ 2^r * a.period := by
      calc
        _ = 8 * 2^r * lockedCount a.locked a.period := by ring
        _ ≤ _ := by omega
    exact Nat.le_of_mul_le_mul_left h' (by positivity)
  obtain ⟨D,K,L,hD,hL,band,windows⟩ := win a.period a.locked a.value a.positive a.periodic hd a.nonzero
  let M := 16 * 2^(r+1) * L
  let Q := M * a.period
  have hM : 0 < M := by dsimp [M]; positivity
  have hQ : 0 < Q := Nat.mul_pos hM a.positive
  have hLQ : L ≤ Q := by
    have h1 : 0 < 16 * 2^(r+1) := by positivity
    have h2 := Nat.mul_le_mul_right L h1
    have h3 := Nat.mul_le_mul_left M a.positive
    change L ≤ M * a.period
    exact (by simpa [M] using h2 : L ≤ M).trans (by simpa using h3)
  let lock := fun n => a.locked n ∨ n % Q < L
  have periodic : Function.Periodic lock Q := by
    have h := a.periodic.nsmul M
    intro n
    simp only [lock, Nat.add_mod_right]
    rw [show a.locked (n+Q) = a.locked n by simpa [Q,nsmul_eq_mul] using h n]
  choose w wn wp wk using fun m => windows (m*Q)
  let val := fun n => if n % Q < L then w (n/Q) (n%Q) else a.value n
  have dens : 8 * 2^(r+1) * lockedCount lock Q + Q ≤ 2^(r+1) * Q := by
    have cnt := count_union_window a.locked Q L
    change lockedCount lock Q ≤ lockedCount a.locked (M*a.period) + L at cnt
    rw [count_periods a.periodic] at cnt
    have bound := Nat.mul_le_mul_left (8 * 2^(r+1)) cnt
    have prior := Nat.mul_le_mul_left (2*M) a.density
    have extra : 8 * 2^(r+1) * L ≤ Q := by
      have h := Nat.mul_le_mul_left M a.positive
      apply le_trans (b := M) _ (by simpa only [Nat.mul_one] using h)
      exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right _ (by decide : 8 ≤ 16))
    dsimp [Q] at *
    simp only [pow_succ] at *
    nlinarith only [bound, prior, extra]
  let b : Stage F (r+1) := ⟨Q,hQ,lock,periodic,val,fun n => by
    dsimp [val]; split <;> first | apply wn | apply a.nonzero, dens⟩
  refine ⟨b, ?_, ?_⟩
  · intro n hn
    refine ⟨Or.inl hn, ?_⟩
    change (if n % Q < L then _ else _) = _
    split
    · rename_i h
      have eqn : n / Q * Q + n % Q = n := by simpa [Nat.mul_comm] using Nat.div_add_mod n Q
      simpa only [eqn] using wp (n/Q) (n%Q) h (eqn.symm ▸ hn)
    · rfl
  · intro q hq
    refine ⟨K+Q, nilpotent_of_periodic_barriers _ hD hQ (band q) ?_⟩
    intro m
    apply wk
    intro n hn
    have hsmall : n < Q := hn.trans_le hLQ
    have hmod : (m*Q+n)%Q = n := by simp [Nat.mod_eq_of_lt hsmall]
    have hdiv : (m*Q+n)/Q = m := by simp [Nat.add_comm (m*Q), Nat.add_mul_div_right, hQ,
      Nat.div_eq_of_lt hsmall]
    have hh := hq (m*Q+n) (Or.inr (hmod.trans_lt hn))
    simpa only [b, val, hmod, hdiv, if_pos hn] using hh

private def initial : Stage F 0 where
  period := 8
  positive := by decide
  locked _ := False
  periodic _ := rfl
  value _ _ := 1
  nonzero _ h := one_ne_zero (congrFun h 0)
  density := by
    have h : lockedCount (fun _ => False) 8 = 0 := by
      unfold lockedCount
      rw [Nat.count_eq_card_filter_range]
      simp
    simp [h]

/-- A countable list of finite-window solutions suffices for a single sequence. -/
theorem sequence_of_windows (f : ℕ → WordPoly F) (hw : ∀ i, HasWindow (f i)) :
    ∃ p : ℕ → Fin 3 → F, (∀ n, p n ≠ 0) ∧ ∀ i, IsNilpotent (shiftAction p (f i)) := by
  let next (r : ℕ) (a : Stage F r) := (extend_stage a (hw r)).choose
  let st : (r : ℕ) → Stage F r := Nat.rec initial next
  have step (r : ℕ) : Extends (st r) (st (r+1)) ∧
      ∀ q, Agrees q (st (r+1)) → IsNilpotent (shiftAction q (f r)) :=
    (extend_stage (st r) (hw r)).choose_spec
  have later {i j : ℕ} (h : i ≤ j) : Extends (st i) (st j) := by
    induction h with
    | refl => exact fun _ hh => ⟨hh,rfl⟩
    | @step j h ih =>
      intro n hn
      obtain ⟨hj,he⟩ := ih n hn
      obtain ⟨hj',he'⟩ := (step j).1 n hj
      exact ⟨hj',he'.trans he⟩
  let seen (n : ℕ) := ∃ r, (st r).locked n
  let p (n : ℕ) := if h : seen n then (st (Nat.find h)).value n else (st 0).value n
  refine ⟨p, fun n => ?_, fun r => (step r).2 p ?_⟩
  · dsimp [p]; split <;> exact Stage.nonzero _ _
  · intro n hn
    have h : seen n := ⟨r+1,hn⟩
    exact (dif_pos h).trans ((later (Nat.find_min' h hn) n (Nat.find_spec h)).2.symm)

/-- Specialize the schedule to the countable algebraic closure of the two-element field. -/
theorem smallWitness_of_windows
    (h : ∀ f : WordPoly (AlgebraicClosure (ZMod 2)), f ≠ 0 → constantPart f = 0 → HasWindow f) :
    KoetheTransfer.SmallWitness := by
  let F := AlgebraicClosure (ZMod 2)
  have : Countable F := by
    apply Set.countable_univ_iff.mp
    apply (Algebraic.countable (ZMod 2) F).mono
    exact fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have : Countable (WordPoly F) := Cardinal.mk_le_aleph0_iff.mp
    ((FreeAlgebra.cardinalMk_le_max F (Fin 3)).trans (sup_le (sup_le Cardinal.mk_le_aleph0
      Cardinal.mk_le_aleph0) le_rfl))
  let A := { f : WordPoly F // f ≠ 0 ∧ constantPart f = 0 }
  have : Nonempty A := ⟨⟨FreeAlgebra.ι F 0, FreeAlgebra.ι_ne_zero _, FreeAlgebra.lift_ι_apply _ _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat A
  obtain ⟨p,hp,hkill⟩ := sequence_of_windows (fun i => (e i).val)
    (fun i => h _ (e i).property.1 (e i).property.2)
  apply witness_of_points p hp
  intro f hf
  by_cases hz : f = 0
  · simp [hz]
  · obtain ⟨i,hi⟩ := he ⟨f,hz,hf⟩
    simpa only [hi] using hkill i

end OpenProofs.Lib.KoetheSchedule
