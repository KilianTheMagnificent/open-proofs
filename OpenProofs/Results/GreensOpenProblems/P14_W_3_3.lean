import FormalConjectures.GreensOpenProblems.«14»

/-!
# `Green14.W_3_3`

Upstream: `Green14.W_3_3` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 161.
Proof idea: To show `W 3 3 ≤ 9`, we check by finite case analysis over all `2^9 = 512` 2-colorings
of `{1, ..., 9}` that at least one of the 16 three-term arithmetic progressions in `{1, ..., 9}` is
monochromatic, giving `9 ∈ mixedMonoAPGuaranteeSet 3 3`. To show `9 ≤ W 3 3`, we exhibit the
explicit 2-coloring `col x = if (x - 1) % 4 < 2 then 0 else 1` (`0, 0, 1, 1, 0, 0, 1, 1`) on
`{1, ..., 8}`, whose restriction to `{1, ..., N}` for any `N < 9` contains no monochromatic
3-term arithmetic progression.
-/

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private lemma green14_ap3_exists {N : ℕ} (c : Icc 1 N → Fin 2) (a d : ℕ)
    (ha : 1 ≤ a) (hd : 0 < d) (hhi : a + 2 * d ≤ N) (γ : Fin 2)
    (h0 : c ⟨a, ⟨ha, by omega⟩⟩ = γ)
    (h1 : c ⟨a + d, ⟨by omega, by omega⟩⟩ = γ)
    (h2 : c ⟨a + 2 * d, ⟨by omega, hhi⟩⟩ = γ) :
    ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = γ := by
  let x0 : Icc 1 N := ⟨a, ⟨ha, by omega⟩⟩
  let x1 : Icc 1 N := ⟨a + d, ⟨by omega, by omega⟩⟩
  let x2 : Icc 1 N := ⟨a + 2 * d, ⟨by omega, hhi⟩⟩
  refine ⟨{x0, x1, x2}, ?_, ?_⟩
  · refine ⟨a, d, ?_, ?_⟩
    · have hset : {(s' : ℕ) | s' ∈ ({x0, x1, x2} : Finset (Icc 1 N))} =
          (({a, a + d, a + 2 * d} : Finset ℕ) : Set ℕ) := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨s', rfl | rfl | rfl, rfl⟩ <;> simp [x0, x1, x2]
        · rintro (rfl | rfl | rfl)
          · exact ⟨x0, Or.inl rfl, rfl⟩
          · exact ⟨x1, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨x2, Or.inr (Or.inr rfl), rfl⟩
      rw [hset, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
      have hc : ({a, a + d, a + 2 * d} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact_mod_cast hc
    · ext y
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨s', rfl | rfl | rfl, rfl⟩
        · exact ⟨0, by norm_num, by simp [x0]⟩
        · exact ⟨1, by norm_num, by simp [x1]⟩
        · exact ⟨2, by norm_num, by simp [x2]⟩
      · rintro ⟨n, hn, rfl⟩
        have hn3 : n < 3 := by exact_mod_cast hn
        interval_cases n
        · exact ⟨x0, Or.inl rfl, by simp [x0]⟩
        · exact ⟨x1, Or.inr (Or.inl rfl), by simp [x1]⟩
        · exact ⟨x2, Or.inr (Or.inr rfl), by simp [x2]⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

private lemma green14_vdw_9_bool :
    ∀ b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      (b1 = b2 ∧ b2 = b3) ∨ (b2 = b3 ∧ b3 = b4) ∨ (b3 = b4 ∧ b4 = b5) ∨
      (b4 = b5 ∧ b5 = b6) ∨ (b5 = b6 ∧ b6 = b7) ∨ (b6 = b7 ∧ b7 = b8) ∨
      (b7 = b8 ∧ b8 = b9) ∨ (b1 = b3 ∧ b3 = b5) ∨ (b2 = b4 ∧ b4 = b6) ∨
      (b3 = b5 ∧ b5 = b7) ∨ (b4 = b6 ∧ b6 = b8) ∨ (b5 = b7 ∧ b7 = b9) ∨
      (b1 = b4 ∧ b4 = b7) ∨ (b2 = b5 ∧ b5 = b8) ∨ (b3 = b6 ∧ b6 = b9) ∨
      (b1 = b5 ∧ b5 = b9) := by
  decide

private lemma green14_fin2_eq_of_beq {x y : Fin 2} (h : (x == 0) = (y == 0)) : x = y := by
  fin_cases x <;> fin_cases y <;> simp_all

private lemma green14_mem_9 : 9 ∈ mixedMonoAPGuaranteeSet 3 3 := by
  intro c
  have hcase := green14_vdw_9_bool
    (c ⟨1, by norm_num⟩ == 0) (c ⟨2, by norm_num⟩ == 0) (c ⟨3, by norm_num⟩ == 0)
    (c ⟨4, by norm_num⟩ == 0) (c ⟨5, by norm_num⟩ == 0) (c ⟨6, by norm_num⟩ == 0)
    (c ⟨7, by norm_num⟩ == 0) (c ⟨8, by norm_num⟩ == 0) (c ⟨9, by norm_num⟩ == 0)
  have finish : ∀ (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d) (hhi : a + 2 * d ≤ 9),
      (c ⟨a, ⟨ha, by omega⟩⟩ == 0) = (c ⟨a + d, ⟨by omega, by omega⟩⟩ == 0) ∧
      (c ⟨a + d, ⟨by omega, by omega⟩⟩ == 0) = (c ⟨a + 2 * d, ⟨by omega, hhi⟩⟩ == 0) →
      (∃ s : Finset (Icc 1 9), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
      (∃ s : Finset (Icc 1 9), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 1) := by
    intro a d ha hd hhi ⟨he1, he2⟩
    have hc1 := green14_fin2_eq_of_beq he1
    have hc2 := green14_fin2_eq_of_beq he2
    generalize hγ : c ⟨a, ⟨ha, by omega⟩⟩ = γ at hc1
    fin_cases γ
    · exact Or.inl (green14_ap3_exists c a d ha hd hhi 0 hγ hc1.symm (hc2.symm.trans hc1.symm))
    · exact Or.inr (green14_ap3_exists c a d ha hd hhi 1 hγ hc1.symm (hc2.symm.trans hc1.symm))
  rcases hcase with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact finish 1 1 (by omega) (by omega) (by omega) h
  · exact finish 2 1 (by omega) (by omega) (by omega) h
  · exact finish 3 1 (by omega) (by omega) (by omega) h
  · exact finish 4 1 (by omega) (by omega) (by omega) h
  · exact finish 5 1 (by omega) (by omega) (by omega) h
  · exact finish 6 1 (by omega) (by omega) (by omega) h
  · exact finish 7 1 (by omega) (by omega) (by omega) h
  · exact finish 1 2 (by omega) (by omega) (by omega) h
  · exact finish 2 2 (by omega) (by omega) (by omega) h
  · exact finish 3 2 (by omega) (by omega) (by omega) h
  · exact finish 4 2 (by omega) (by omega) (by omega) h
  · exact finish 5 2 (by omega) (by omega) (by omega) h
  · exact finish 1 3 (by omega) (by omega) (by omega) h
  · exact finish 2 3 (by omega) (by omega) (by omega) h
  · exact finish 3 3 (by omega) (by omega) (by omega) h
  · exact finish 1 4 (by omega) (by omega) (by omega) h

private def green14_col8 (x : ℕ) : Fin 2 :=
  if (x - 1) % 4 < 2 then 0 else 1

private lemma green14_not_mem_lt_9 {N : ℕ} (hN : N < 9) :
    N ∉ mixedMonoAPGuaranteeSet 3 3 := by
  intro hmem
  have hcol := hmem (fun x => green14_col8 x.1)
  have no_ap : ∀ γ : Fin 2,
      ¬ ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 3 ∧
        ∀ x ∈ s, green14_col8 x.1 = γ := by
    rintro γ ⟨s, ⟨a, d, hcard, hset⟩, hmono⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      have hsub : {(s' : ℕ) | s' ∈ s} ⊆ {a} := by
        intro y hy
        rw [hset] at hy
        obtain ⟨n, _, rfl⟩ := hy
        simp [hd_eq]
      have hle : ({(s' : ℕ) | s' ∈ s} : Set ℕ).encard ≤ ({a} : Set ℕ).encard :=
        Set.encard_le_encard hsub
      rw [← ENat.card_coe_set_eq, hcard, Set.encard_singleton] at hle
      norm_num at hle
    have hmem_term : ∀ n : ℕ, n < 3 → ∃ x ∈ s, (x : ℕ) = a + n * d := by
      intro n hn
      have hmem' : a + n * d ∈ {(s' : ℕ) | s' ∈ s} := by
        rw [hset]
        exact ⟨n, by exact_mod_cast hn, by simp [smul_eq_mul]⟩
      exact hmem'
    obtain ⟨x0, hx0s, hx0v⟩ := hmem_term 0 (by omega)
    obtain ⟨x1, hx1s, hx1v⟩ := hmem_term 1 (by omega)
    obtain ⟨x2, hx2s, hx2v⟩ := hmem_term 2 (by omega)
    have ha1 : 1 ≤ a := by have := x0.2.1; omega
    have hhi : a + 2 * d ≤ 8 := by have := x2.2.2; omega
    have hc0 : green14_col8 a = γ := by
      have := hmono x0 hx0s; simpa [hx0v] using this
    have hc1 : green14_col8 (a + d) = γ := by
      have := hmono x1 hx1s; simpa [hx1v] using this
    have hc2 : green14_col8 (a + 2 * d) = γ := by
      have := hmono x2 hx2s; simpa [hx2v] using this
    have h01 : green14_col8 a = green14_col8 (a + d) := hc0.trans hc1.symm
    have h02 : green14_col8 a = green14_col8 (a + 2 * d) := hc0.trans hc2.symm
    simp only [green14_col8] at h01 h02
    split_ifs at h01 h02 <;> omega
  rcases hcol with h0 | h1
  · exact no_ap 0 h0
  · exact no_ap 1 h1

theorem W_3_3 : W 3 3 = 9 := by
  change sInf (mixedMonoAPGuaranteeSet 3 3) = 9
  apply le_antisymm
  · exact Nat.sInf_le green14_mem_9
  · refine le_csInf ⟨9, green14_mem_9⟩ ?_
    intro N hN
    by_contra hlt
    exact green14_not_mem_lt_9 (by omega) hN

end OpenProofs.Green14
