import OpenProofs.Lib.MonochromaticQuantumGraph6x3Algebra

/-! The nine-equation obstruction, after evaluating one side at a fixed vector. -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

/-- Two independently testable target columns cannot satisfy the four vanishing vector
identities and five matrix identities that arise from the three distinguished neighbors. -/
theorem nineEquationsImpossible {K I : Type*} [Field K] (i j : I)
    (a b d e f x y z w : K) (A X Y Z W B₀ B₁ : I → K)
    (h₀i : B₀ i ≠ 0) (h₀j : B₀ j = 0) (h₁i : B₁ i = 0) (h₁j : B₁ j ≠ 0)
    (m₁ : ∀ t, a * A t + y * Z t + z * Y t = B₀ t)
    (m₂ : ∀ t, d * A t + x * W t + w * X t = B₁ t)
    (m₃ : ∀ t, b * A t + y * W t + w * Y t = 0)
    (m₄ : ∀ t, e * A t + x * Z t + z * X t = 0)
    (m₅ : ∀ t, f * A t + x * Y t + y * X t = 0)
    (v₁ : ∀ t, f * Z t + e * Y t + a * X t = 0)
    (v₂ : ∀ t, f * W t + d * Y t + b * X t = 0)
    (v₃ : f * z + e * y + a * x = 0) (v₄ : f * w + d * y + b * x = 0) : False := by
  by_cases hf : f = 0
  · subst f
    simp only [zero_mul, zero_add] at m₅ v₁ v₂ v₃ v₄
    have collapse (g h : K) (hg : g ≠ 0) (hA : g * B₀ j = h * A j)
        (hi : g * B₀ i = h * A i) (s t : K) (hs : s ≠ 0)
        (hj : s * B₁ j = t * A j) : False := by
      have hn : h ≠ 0 := fun hz => mul_ne_zero hg h₀i (by simpa [hz] using hi)
      have hAj : A j = 0 := (mul_eq_zero.mp (by simpa [h₀j] using hA.symm)).resolve_left hn
      exact mul_ne_zero hs h₁j (by simpa [hAj] using hj)
    by_cases he : e = 0
    · subst e
      by_cases ha : a = 0
      · subst a
        by_cases hd : d = 0
        · subst d
          by_cases hb : b = 0
          · subst b
            simp only [zero_mul, zero_add] at m₁ m₂ m₃ m₄
            exact twoTargetsImpossible i j y z x w Y Z X W m₃ m₄ m₅
              (m₁ i ▸ h₀i) ((m₁ j).trans h₀j) (m₂ j ▸ h₁j)
          · have hx : x = 0 := (mul_eq_zero.mp (by simpa using v₄)).resolve_left hb
            have hX : X j = 0 := (mul_eq_zero.mp (by simpa using v₂ j)).resolve_left hb
            exact h₁j (by simpa [hx, hX] using (m₂ j).symm)
        · by_cases hb : b = 0
          · have hy : y = 0 := (mul_eq_zero.mp (by simpa [hb] using v₄)).resolve_left hd
            have hY : Y i = 0 := (mul_eq_zero.mp (by simpa [hb] using v₂ i)).resolve_left hd
            exact h₀i (by simpa [hy, hY] using (m₁ i).symm)
          · have first (t : I) : d * B₀ t = (b * 0) * A t := by
              linear_combination -d * m₁ t + Z t * v₄ + z * v₂ t - b * m₄ t
            exact mul_ne_zero hd h₀i (by simpa using first i)
      · have hx : x = 0 := (mul_eq_zero.mp (by simpa using v₃)).resolve_left ha
        have hX (t : I) : X t = 0 := (mul_eq_zero.mp (by simpa using v₁ t)).resolve_left ha
        have second (t : I) : B₁ t = d * A t := by simpa [hx, hX] using (m₂ t).symm
        have hd : d ≠ 0 := fun hz => h₁j (by simp [second, hz])
        have hy : y = 0 := (mul_eq_zero.mp (by simpa [hx] using v₄)).resolve_left hd
        have hY (t : I) : Y t = 0 := (mul_eq_zero.mp (by simpa [hX] using v₂ t)).resolve_left hd
        have first (t : I) : 1 * B₀ t = a * A t := by simpa [hy, hY] using (m₁ t).symm
        exact collapse 1 a one_ne_zero (first j) (first i) 1 d one_ne_zero
          (by simpa using second j)
    · by_cases ha : a = 0
      · subst a
        have hy : y = 0 := (mul_eq_zero.mp (by simpa using v₃)).resolve_left he
        have hY : Y i = 0 := (mul_eq_zero.mp (by simpa using v₁ i)).resolve_left he
        exact h₀i (by simpa [hy,hY] using (m₁ i).symm)
      · have first (t : I) : e * B₀ t = 2 * a * e * A t := by
          linear_combination -e * m₁ t + Z t * v₃ + z * v₁ t - a * m₄ t
        have second (t : I) : a * B₁ t = (a*d + e*b) * A t := by
          linear_combination -a * m₂ t + W t * v₃ + w * v₁ t - e * m₃ t
        exact collapse e _ he (first j) (first i) a _ ha (second j)
  · let S (t : I) := x * Y t + y * X t
    have eq₁ (t : I) : f * B₀ t + 2*a*S t + 2*e*y*Y t = 0 := by
      dsimp [S]
      linear_combination -f * m₁ t + a * m₅ t + y * v₁ t + Y t * v₃
    have eq₂ (t : I) : f * B₁ t + 2*d*S t + 2*b*x*X t = 0 := by
      dsimp [S]
      linear_combination -f * m₂ t + d * m₅ t + x * v₂ t + X t * v₄
    have eq₃ (t : I) : 2*b*S t + 2*d*y*Y t = 0 := by
      dsimp [S]
      linear_combination -f * m₃ t + b * m₅ t + y * v₂ t + Y t * v₄
    have eq₄ (t : I) : 2*e*S t + 2*a*x*X t = 0 := by
      dsimp [S]
      linear_combination -f * m₄ t + e * m₅ t + x * v₁ t + X t * v₃
    have prop (t : I) : d * (f * B₀ t) = a * (f * B₁ t) := by
      linear_combination d * eq₁ t - a * eq₂ t - e * eq₃ t + b * eq₄ t
    have hd : d = 0 := (mul_eq_zero.mp (by simpa [h₁i] using prop i)).resolve_right (mul_ne_zero hf h₀i)
    have ha : a = 0 := (mul_eq_zero.mp (by simpa [h₀j] using (prop j).symm)).resolve_right (mul_ne_zero hf h₁j)
    have hY : Y i ≠ 0 := fun hz => mul_ne_zero hf h₀i (by simpa [ha, hz] using eq₁ i)
    have hcoef : 2*b*x ≠ 0 := fun hz => mul_ne_zero hf h₁j (by simpa [hd, hz] using eq₂ j)
    have hX : X i = 0 := (mul_eq_zero.mp (by simpa [hd, h₁i] using eq₂ i)).resolve_left hcoef
    have hx : x ≠ 0 := fun hz => hcoef (by simp [hz])
    have hb : 2*b ≠ 0 := fun hz => hcoef (by rw [hz, zero_mul])
    exact (mul_ne_zero hb (mul_ne_zero hx hY)) (by simpa [S, hX, hd] using eq₃ i)

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
