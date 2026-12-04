import OpenProofs.Lib.MonochromaticQuantumGraph6x3Algebra
import FormalConjectures.Paper.MonochromaticQuantumGraph

/-! Contracting the root and the last vertex in the six-vertex equation. -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

private abbrev C := Fin 4

/-- Sum the root and final colour. The last-root-edge term disappears in the chosen kernel. -/
theorem contractTwoRootTerms
    (g : C → ℂ) (leftover : C → C → ℂ) (z A p p' : C → ℂ)
    (c q q' tail : ℂ) (k : C) (mono : Prop) [Decidable mono]
    (hz : z k = 1) (hkill : ∑ h, z h * ∑ r, leftover r h = 0)
    (eqn : ∀ r h, g r * (c * A h + q * p' h + p h * q') + leftover r h * tail =
      if mono then (if h = k then (if r = k then 1 else 0) else 0) else 0) :
    (∑ r, g r) * (c * (∑ h, z h * A h) + q * (∑ h, z h * p' h) +
      (∑ h, z h * p h) * q') = if mono then 1 else 0 := by
  classical
  have point (h : C) :
      (∑ r, g r) * (c * A h + q * p' h + p h * q') + (∑ r, leftover r h) * tail =
        if mono ∧ h = k then 1 else 0 := by
    have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => eqn r h)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at summed
    by_cases hm : mono <;> by_cases hh : h = k <;> simpa [hm, hh] using summed
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun h _ => congrArg (fun v : ℂ => z h * v) (point h))
  have expand (h : C) :
      z h * ((∑ r, g r) * (c * A h + q * p' h + p h * q') + (∑ r, leftover r h) * tail) =
      (∑ r, g r) * (c * (z h * A h) + q * (z h * p' h) + (z h * p h) * q') +
        (z h * ∑ r, leftover r h) * tail := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hkill,
    zero_mul, add_zero] at summed
  by_cases hm : mono <;> simpa [hm, hz, mul_ite] using summed

/-- The root-edge factors can be divided out because the three diagonal tests all give one. -/
theorem threeSurvivingColorsImpossible
    (A alpha : Fin 3 → ℂ) (p : Fin 3 → Fin 3 → ℂ)
    (q : Fin 3 → Fin 3 → Fin 3 → ℂ) (coeff : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (eqn : ∀ u v k : Fin 3, u ≠ v → u ≠ k → v ≠ k → ∀ a b t : Fin 3, a ≠ u → b ≠ v →
      alpha k * (coeff u v a b * A t + q u a t * p v b + p u a * q v b t) =
        if a = k ∧ b = k ∧ t = k then 1 else 0) : False := by
  have hα (k : Fin 3) : alpha k ≠ 0 := by
    intro hk
    let u := k.succAbove 0
    let v := k.succAbove 1
    have huv : u ≠ v := Fin.succAbove_right_injective.ne (by decide)
    have huk : u ≠ k := Fin.succAbove_ne _ _
    have hvk : v ≠ k := Fin.succAbove_ne _ _
    have he := eqn u v k huv huk hvk k k k huk.symm hvk.symm
    simp [hk] at he
  apply twelveEquationsImpossible A (fun k => (alpha k)⁻¹) p q coeff (fun k => inv_ne_zero (hα k))
  intro u v a b huv hau hbv t
  obtain ⟨k, huk, hvk⟩ : ∃ k : Fin 3, u ≠ k ∧ v ≠ k := by
    fin_cases u <;> fin_cases v <;>
      first
      | exact (huv rfl).elim
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  have he := eqn u v k huv huk hvk a b t hau hbv
  have uniq (d : Fin 3) (hdu : d ≠ u) (hdv : d ≠ v) : d = k := by omega
  have hiff : (a = b ∧ a = t) ↔ a = k ∧ b = k ∧ t = k := by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨uniq _ hau hbv, uniq _ hau hbv, uniq _ hau hbv⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  simp only [smul_eq_mul]
  rw [add_right_comm, mul_comm (q v b t) (p u a)]
  by_cases h : a = b ∧ a = t
  · rw [if_pos h, show (alpha a)⁻¹ = (alpha k)⁻¹ from congrArg (fun n => (alpha n)⁻¹) (hiff.mp h).1]
    rw [if_pos (hiff.mp h)] at he
    exact (mul_left_cancel₀ (hα k)) (he.trans (mul_inv_cancel₀ (hα k)).symm)
  · rw [if_neg h]
    rw [if_neg (fun h' => h (hiff.mpr h'))] at he
    exact (mul_eq_zero.mp he).resolve_left (hα k)

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
