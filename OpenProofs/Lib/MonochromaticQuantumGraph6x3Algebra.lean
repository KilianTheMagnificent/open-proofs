import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.LinearCombination

/-! The twelve equations obtained when three single-column edges carry the three colours. -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

/-- Three mixed products vanish. The two remaining products cannot distinguish two coordinates
in opposite ways. The first and second test coordinates are denoted by `i` and `j`. -/
theorem twoTargetsImpossible {K I : Type*} [Field K] (i j : I)
    (a b c d : K) (u v w z : I → K)
    (h₃ : ∀ t, a * z t + d * u t = 0)
    (h₄ : ∀ t, c * v t + b * w t = 0)
    (h₅ : ∀ t, c * u t + a * w t = 0)
    (h₀ : a * v i + b * u i ≠ 0) (h₀' : a * v j + b * u j = 0)
    (h₁ : c * z j + d * w j ≠ 0) : False := by
  by_cases ha : a = 0
  · subst a
    have hu : u i ≠ 0 := fun h => h₀ (by simp [h])
    have hc : c = 0 := (mul_eq_zero.mp (by simpa using h₅ i)).resolve_right hu
    have hd : d = 0 := (mul_eq_zero.mp (by simpa using h₃ i)).resolve_right hu
    exact h₁ (by simp [hc, hd])
  by_cases hc : c = 0
  · subst c
    have hw : w j ≠ 0 := fun h => h₁ (by simp [h])
    exact ha ((mul_eq_zero.mp (by simpa using h₅ j)).resolve_right hw)
  have hscale (t : I) : c * (a * v t + b * u t) = (2 * b * c) * u t := by
    linear_combination a * h₄ t - b * h₅ t
  have hscale' (t : I) : a * (c * z t + d * w t) = -(2 * d * c) * u t := by
    linear_combination c * h₃ t + d * h₅ t
  have hbc : 2 * b * c ≠ 0 := by
    intro h
    exact (mul_ne_zero hc h₀) (by simpa [h] using hscale i)
  have hu : u j = 0 := by
    exact (mul_eq_zero.mp (by simpa [h₀'] using (hscale j).symm)).resolve_left hbc
  exact (mul_ne_zero ha h₁) (by simpa [hu] using hscale' j)

/-- In the twelve-equation system, each pair of distinct vertices uses one of the two colours
different from its own index. Its matrix is zero off the colour diagonal, and has just column
`a` equal to `m a` on the diagonal. All three prescribed columns are nonzero. -/
theorem twelveEquationsImpossible {K E : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E]
    (A m : Fin 3 → E) (p : Fin 3 → Fin 3 → E)
    (q : Fin 3 → Fin 3 → Fin 3 → K) (coeff : Fin 3 → Fin 3 → Fin 3 → Fin 3 → K)
    (hm : ∀ a, m a ≠ 0)
    (eqn : ∀ u v a b : Fin 3, u ≠ v → a ≠ u → b ≠ v → ∀ t : Fin 3,
      coeff u v a b • A t + q v b t • p u a + q u a t • p v b =
        if a = b ∧ a = t then m a else 0) : False := by
  classical
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) m hm
  let row (t : Fin 3) := l (A t)
  obtain ⟨k, hrow⟩ : ∃ k : Fin 3, row = 0 ∨ row k ≠ 0 := by
    by_cases h : row = 0
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      exact ⟨k, Or.inr hk⟩
  let s : K := if row = 0 then 1 else row k
  have hs : s ≠ 0 := by
    rcases hrow with h | h
    · simp [s, h]
    · have hn : row ≠ 0 := fun hz => h (by rw [hz]; rfl)
      simpa [s, hn] using h
  have hkill (t : Fin 3) : s * row t = row t * row k := by
    by_cases h : row = 0
    · simp [s, h]
    · simp [s, h, mul_comm]
  obtain ⟨i, j, hij, hik, hjk⟩ :
      ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    exact ⟨k.succAbove 0, k.succAbove 1, (Fin.succAbove_right_injective (p := k)).ne (by decide),
      Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩
  let ell (u a : Fin 3) := l (p u a)
  let rem (u a t : Fin 3) := s * q u a t - row t * q u a k
  have project (u v a b : Fin 3) (huv : u ≠ v) (hau : a ≠ u) (hbv : b ≠ v) (hak : a ≠ k)
      (t : Fin 3) :
      ell u a * rem v b t + ell v b * rem u a t =
        if a = b ∧ a = t then s * l (m a) else 0 := by
    have hcol (r : Fin 3) :
        coeff u v a b * row r + q v b r * ell u a + q u a r * ell v b =
          if a = b ∧ a = r then l (m a) else 0 := by
      simpa only [row, ell, map_add, map_smul, smul_eq_mul, apply_ite l, map_zero]
        using congrArg l (eqn u v a b huv hau hbv r)
    have hk := hcol k
    simp [hak] at hk
    have ht := hcol t
    dsimp only [rem]
    split_ifs at ht ⊢ with h <;>
      linear_combination s * ht - row t * hk - coeff u v a b * hkill t
  have hzero (u v a b : Fin 3) (huv : u ≠ v) (hau : a ≠ u) (hbv : b ≠ v)
      (hak : a ≠ k) (hab : a ≠ b) (t : Fin 3) :
      ell u a * rem v b t + ell v b * rem u a t = 0 := by
    simpa [hab] using project u v a b huv hau hbv hak t
  have h₀ := project j k i i hjk hij hik hik i
  have h₀' := project j k i i hjk hij hik hik j
  have h₁ := project i k j j hik hij.symm hjk hjk j
  apply twoTargetsImpossible i j (ell j i) (ell k i) (ell i j) (ell k j)
    (rem j i) (rem k i) (rem i j) (rem k j)
  · exact hzero j k i j hjk hij hjk hik hij
  · exact hzero i k j i hik hij.symm hik hjk hij.symm
  · exact hzero i j j i hij hij.symm hij hjk hij.symm
  · rw [h₀, if_pos ⟨rfl, rfl⟩]
    exact mul_ne_zero hs (hl i)
  · simpa [hij] using h₀'
  · rw [h₁, if_pos ⟨rfl, rfl⟩]
    exact mul_ne_zero hs (hl j)

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
