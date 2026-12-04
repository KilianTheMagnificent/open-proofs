import FormalConjectures.Wikipedia.PierceBirkhoff

/-! Closed basic polynomial pieces for a determinant-gated finite minimum. -/
namespace OpenProofs.Lib.PierceBirkhoff

open MvPolynomial Finset
open _root_.PierceBirkhoff (IsSemiAlgebraic IsPiecewiseMvPolynomial)

noncomputable section

variable {n : ℕ}

theorem basicNonnegative {α : Type} [Fintype α] (p : α → MvPolynomial (Fin n) ℝ) :
    IsSemiAlgebraic {x | ∀ i, 0 ≤ eval x (p i)} := by
  classical
  refine ⟨Finset α, fun t => t.image p, fun t => (univ \ t).image p, inferInstance, ?_⟩
  ext x
  change (∀ i, 0 ≤ eval x (p i)) ↔ _
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, forall_mem_image, mem_sdiff, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨univ.filter (fun i => eval x (p i) = 0), ?_, ?_⟩
    · simp
    · simpa using fun i (hi : eval x (p i) ≠ 0) => lt_of_le_of_ne (h i) hi.symm
  · rintro ⟨t, hz, hp⟩ i
    by_cases hi : i ∈ t
    · exact (hz hi).ge
    · exact (hp hi).le

theorem basicClosed {α : Type} (p : α → MvPolynomial (Fin n) ℝ) :
    IsClosed {x | ∀ i, 0 ≤ eval x (p i)} := by
  rw [show {x | ∀ i, 0 ≤ eval x (p i)} = ⋂ i, {x | 0 ≤ eval x (p i)} by ext; simp]
  exact isClosed_iInter fun i => isClosed_le continuous_const (p i).continuous_eval

variable {E : Type} [Fintype E] [Nonempty E]

def lowerLabel (p : E → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => eval x (p i)

def gatedLabel (d : MvPolynomial (Fin n) ℝ) (p : E → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  if 0 < eval x d ∧ 0 < lowerLabel p x then lowerLabel p x else 0

private def activeTests (d : MvPolynomial (Fin n) ℝ) (p : E → MvPolynomial (Fin n) ℝ)
    (i : E) : Option (Option E) → MvPolynomial (Fin n) ℝ :=
  Option.elim' d (Option.elim' (p i) (fun j => p j - p i))

omit [Fintype E] [Nonempty E] in
private theorem activeTests_iff (d : MvPolynomial (Fin n) ℝ) (p : E → MvPolynomial (Fin n) ℝ)
    (i : E) (x : Fin n → ℝ) :
    (∀ k, 0 ≤ eval x (activeTests d p i k)) ↔
      0 ≤ eval x d ∧ 0 ≤ eval x (p i) ∧ ∀ j, eval x (p i) ≤ eval x (p j) := by
  simp [Option.forall, activeTests]

theorem gatedLabel_piecewise (d : MvPolynomial (Fin n) ℝ) (p : E → MvPolynomial (Fin n) ℝ)
    (hdet : ∀ x, 0 < lowerLabel p x → eval x d ≠ 0) :
    IsPiecewiseMvPolynomial (gatedLabel d p) := by
  classical
  let active := fun i => {x | ∀ k, 0 ≤ eval x (activeTests d p i k)}
  let zeroTest : Option E → MvPolynomial (Fin n) ℝ := Option.elim' (-d) (fun j => -p j)
  let inactive := fun i => {x | ∀ _ : Unit, 0 ≤ eval x (zeroTest i)}
  refine ⟨E ⊕ Option E, Sum.elim active inactive, Sum.elim p (fun _ => 0), inferInstance,
    ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact basicClosed _
    · exact basicClosed (fun _ : Unit => zeroTest i)
  · rintro (i | i)
    · exact basicNonnegative _
    · exact basicNonnegative (fun _ : Unit => zeroTest i)
  · apply Set.eq_univ_of_forall
    intro x
    apply Set.mem_iUnion.mpr
    by_cases hd : 0 < eval x d
    · obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => eval x (p i))
      by_cases hp : 0 ≤ eval x (p i)
      · refine ⟨Sum.inl i, (activeTests_iff d p i x).2 ⟨hd.le, hp, fun j => ?_⟩⟩
        rw [← hi]
        exact inf'_le _ (mem_univ j)
      · exact ⟨Sum.inr (some i), fun _ => by simpa [zeroTest] using (le_of_not_ge hp)⟩
    · exact ⟨Sum.inr none, fun _ => by simpa [zeroTest] using (le_of_not_gt hd)⟩
  · rintro (i | i) x hx
    · obtain ⟨hd, hp, hmin⟩ := (activeTests_iff d p i x).1 hx
      have he : lowerLabel p x = eval x (p i) :=
        le_antisymm (inf'_le _ (mem_univ i)) (le_inf' _ _ fun j _ => hmin j)
      by_cases h : 0 < lowerLabel p x
      · exact (if_pos ⟨lt_of_le_of_ne hd (Ne.symm (hdet x h)), h⟩).trans he
      · have hz : eval x (p i) = 0 := le_antisymm (he ▸ le_of_not_gt h) hp
        simp [gatedLabel, h, hz]
    · have ht := hx ()
      cases i with
      | none =>
        have hd : eval x d ≤ 0 := by simpa [zeroTest] using ht
        simp [gatedLabel, not_lt.mpr hd]
      | some j =>
        have hj : eval x (p j) ≤ 0 := by simpa [zeroTest] using ht
        have h : lowerLabel p x ≤ 0 := (inf'_le _ (mem_univ j)).trans hj
        simp [gatedLabel, not_lt.mpr h]

theorem product_det_ne_zero (X Y : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ∀ i j, i ≠ j → 4 * |(X * Y) i j| < (X * Y) i i) : X.det ≠ 0 := by
  have hd : (X * Y).det ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun i => by
    let s := (univ : Finset (Fin 5)).erase i
    have hc : s.card = 4 := by simp [s]
    have hn : s.Nonempty := card_pos.mp (by omega)
    have hs := sum_lt_sum_of_nonempty hn (f := fun j => |(X * Y) i j|)
      (g := fun _ => (X * Y) i i / 4) fun j hj => by
        have := h i j (mem_erase.mp hj).1.symm
        linarith
    simp only [sum_const, hc, nsmul_eq_mul] at hs
    simp only [Real.norm_eq_abs]
    exact lt_of_lt_of_le (by linarith : ∑ j ∈ s, |(X * Y) i j| < (X * Y) i i) (le_abs_self _)
  rw [Matrix.det_mul] at hd
  exact left_ne_zero_of_mul hd

end
end OpenProofs.Lib.PierceBirkhoff
