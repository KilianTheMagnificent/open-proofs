import OpenProofs.Lib.MonotoneProgressionPermutations

/-! Five-term exclusion from ordered expanding blocks. -/

namespace OpenProofs.Lib.MonotoneProgressionPermutations
open List

lemma mpp_five_indices (f : ℕ → ℤ) (h : HasMonotoneAP f 5) :
    ∃ i j k l m : ℕ, i < j ∧ j < k ∧ k < l ∧ l < m ∧
      f i + f k = 2 * f j ∧ f j + f l = 2 * f k ∧ f k + f m = 2 * f l := by
  obtain ⟨L, hAP, hp⟩ := h
  have hlen : L.length = 5 := by simpa using hAP.length
  rcases L with _ | ⟨i, L⟩
  · simp at hlen
  rcases L with _ | ⟨j, L⟩
  · simp at hlen
  rcases L with _ | ⟨k, L⟩
  · simp at hlen
  rcases L with _ | ⟨l, L⟩
  · simp at hlen
  rcases L with _ | ⟨m, L⟩
  · simp at hlen
  have hnil : L = [] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at hlen; omega
  subst L
  have hij : i < j := hp.rel_get_of_lt (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) (by change (0 : ℕ) < 1; decide)
  have hjk : j < k := hp.rel_get_of_lt (a := ⟨1, by simp⟩) (b := ⟨2, by simp⟩) (by change (1 : ℕ) < 2; decide)
  have hkl : k < l := hp.rel_get_of_lt (a := ⟨2, by simp⟩) (b := ⟨3, by simp⟩) (by change (2 : ℕ) < 3; decide)
  have hlm : l < m := hp.rel_get_of_lt (a := ⟨3, by simp⟩) (b := ⟨4, by simp⟩) (by change (3 : ℕ) < 4; decide)
  obtain ⟨a, d, hAP⟩ := hAP
  norm_num [List.IsAPOfLengthWith, List.range_succ, nsmul_eq_mul] at hAP
  refine ⟨i, j, k, l, m, hij, hjk, hkl, hlm, ?_, ?_, ?_⟩ <;>
    rcases hAP with hAP | hAP <;> omega

lemma mpp_no_five_of_blocks (f : ℕ → ℤ) (level : ℕ → ℕ)
    (hmono : Monotone level)
    (hup : ∀ i, |f i| ≤ 8 ^ (level i + 1))
    (hlo : ∀ i, level i ≠ 0 → 8 ^ level i ≤ |f i|)
    (hthree : ∀ i j k, i < j → j < k → level i = level j → level j = level k →
      f i + f k ≠ 2 * f j)
    (hfour : ∀ i j k l, i < j → j < k → k < l → 0 < level i →
      level i = level j → level k = level i + 1 → level l = level i + 1 →
      ¬ (f i + f k = 2 * f j ∧ f j + f l = 2 * f k)) : ¬ HasMonotoneAP f 5 := by
  intro h
  obtain ⟨i, j, k, l, m, hij, hjk, hkl, hlm, h1, h2, h3⟩ := mpp_five_indices f h
  let n := level j
  let R : ℤ := 8 ^ (n + 1)
  have hR : 0 < R := pow_pos (by norm_num) _
  have hai : |f i| ≤ R := by
    calc
      |f i| ≤ 8 ^ (level i + 1) := hup i
      _ ≤ R := pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hmono hij.le) 1)
  have haj : |f j| ≤ R := hup j
  have hai' := abs_le.mp hai
  have haj' := abs_le.mp haj
  have hbC : |f k| < 8 ^ (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    change |f k| < R * 8
    rw [abs_lt]
    omega
  have hbD : |f l| < 8 ^ (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    change |f l| < R * 8
    rw [abs_lt]
    omega
  have hbE : |f m| < 8 ^ (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    change |f m| < R * 8
    rw [abs_lt]
    omega
  have hlv (x : ℕ) (hb : |f x| < 8 ^ (n + 2)) : level x ≤ n + 1 := by
    by_contra hn
    have hn' : n + 2 ≤ level x := by omega
    have hx := hlo x (by omega)
    have hpow : (8 : ℤ) ^ (n + 2) ≤ 8 ^ level x := pow_le_pow_right₀ (by norm_num) hn'
    omega
  have hC := hlv k hbC
  have hD := hlv l hbD
  have hE := hlv m hbE
  have hjk' := hmono hjk.le
  have hkl' := hmono hkl.le
  have hlm' := hmono hlm.le
  by_cases hsplit : level j < level k
  · have heC : level k = n + 1 := by dsimp [n] at *; omega
    have heD : level l = n + 1 := by omega
    have heE : level m = n + 1 := by omega
    exact hthree k l m hkl hlm (by omega) (by omega) h3
  · have heC : level j = level k := by omega
    have hn : 0 < level j := by
      by_contra hn
      have hji := hmono hij.le
      have hei : level i = level j := by omega
      exact hthree i j k hij hjk hei heC h1
    have hnext : level j < level l := by
      by_contra hn
      have hek : level k = level l := by omega
      exact hthree j k l hjk hkl heC hek h2
    have heD : level l = level j + 1 := by dsimp [n] at hD; omega
    have heE : level m = level j + 1 := by dsimp [n] at hE; omega
    exact hfour j k l m hjk hkl hlm hn heC heD heE ⟨h2, h3⟩

end OpenProofs.Lib.MonotoneProgressionPermutations
