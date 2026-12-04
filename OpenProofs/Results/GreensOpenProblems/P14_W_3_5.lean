import FormalConjectures.GreensOpenProblems.«14»

/-!
# `Green14.W_3_5`

Upstream: `Green14.W_3_5` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 171.
Proof idea: To show `W 3 5 ≤ 22`, we prove `22 ∈ mixedMonoAPGuaranteeSet 3 5` by assuming a
2-coloring of `{1, ..., 22}` avoids both color-0 3-term arithmetic progressions and color-1 5-term
arithmetic progressions, and deriving a contradiction via a 39-leaf unit-propagation case split.
To show `22 ≤ W 3 5`, we exhibit the explicit coloring `101011110100111101011` on `{1, ..., 21}`
(color 0 on `{2, 4, 9, 11, 12, 17, 19}`), whose restriction to `{1, ..., N}` for any `N < 22`
avoids both a color-0 3-term progression and a color-1 5-term progression (checked on all pairs
`(a, d)` by kernel `decide`).
-/

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private lemma op_g14_w35_fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma op_g14_w35_ap_exists {N k : ℕ} (c : Icc 1 N → Fin 2) (a d : ℕ)
    (ha : 1 ≤ a) (hd : 0 < d) (hhi : a + (k - 1) * d ≤ N) (γ : Fin 2)
    (hcol : ∀ i < k, ∀ hmem : a + i * d ∈ Icc 1 N, c ⟨a + i * d, hmem⟩ = γ) :
    ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, c x = γ := by
  have hmem : ∀ i : Fin k, a + i.1 * d ∈ Icc 1 N := by
    intro i
    have hik : i.1 ≤ k - 1 := by omega
    have hmul : i.1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hik
    exact ⟨by omega, by omega⟩
  let f : Fin k → Icc 1 N := fun i => ⟨a + i.1 * d, hmem i⟩
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · refine ⟨a, d, ?_, ?_⟩
    · have hset : {(s' : ℕ) | s' ∈ Finset.univ.image f} =
          Set.range (fun i : Fin k => a + i.1 * d) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · rintro ⟨s', ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩
      rw [hset]
      have hinj : Function.Injective (fun i : Fin k => a + i.1 * d) := by
        intro i j hij
        apply Fin.ext
        have hmul : i.1 * d = j.1 * d := Nat.add_left_cancel hij
        exact Nat.eq_of_mul_eq_mul_right hd hmul
      rw [← Set.image_univ, ENat.card_image_of_injective _ _ hinj]
      simp
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨s', ⟨i, rfl⟩, rfl⟩
        exact ⟨i.1, by exact_mod_cast i.2, by simp [f]⟩
      · rintro ⟨n, hn, rfl⟩
        have hnk : n < k := by exact_mod_cast hn
        exact ⟨f ⟨n, hnk⟩, ⟨⟨n, hnk⟩, rfl⟩, rfl⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hcol i.1 i.2 (hmem i)

private lemma op_g14_w35_ap_extract {N k : ℕ} (hk : 2 ≤ k) (f : ℕ → Fin 2) (γ : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, f x.1 = γ) :
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧ ∀ i < k, f (a + i * d) = γ := by
  rcases h with ⟨s, ⟨a, d, hcard, hset⟩, hmono⟩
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
    have hk1 : k ≤ 1 := by exact_mod_cast hle
    omega
  have hmem_term : ∀ n : ℕ, n < k → ∃ x ∈ s, (x : ℕ) = a + n * d := by
    intro n hn
    have hmem' : a + n * d ∈ {(s' : ℕ) | s' ∈ s} := by
      rw [hset]
      exact ⟨n, by exact_mod_cast hn, by simp [smul_eq_mul]⟩
    exact hmem'
  obtain ⟨x0, _, hx0v⟩ := hmem_term 0 (by omega)
  obtain ⟨xl, _, hxlv⟩ := hmem_term (k - 1) (by omega)
  refine ⟨a, d, ?_, hd_pos, ?_, ?_⟩
  · have := x0.2.1; omega
  · have := xl.2.2; omega
  · intro i hi
    obtain ⟨xi, hxis, hxiv⟩ := hmem_term i hi
    have := hmono xi hxis
    simpa [hxiv] using this

private lemma op_g14_w35_mem_22 : 22 ∈ mixedMonoAPGuaranteeSet 3 5 := by
  intro coloring
  by_contra hnone
  rcases not_or.mp hnone with ⟨hno3_raw, hno5_raw⟩
  let c : ℕ → Fin 2 := fun n => if h : n ∈ Icc 1 22 then coloring ⟨n, h⟩ else 0
  have hc_eq : ∀ n (hn : n ∈ Icc 1 22), coloring ⟨n, hn⟩ = c n := by
    intro n hn
    dsimp only [c]
    rw [dif_pos hn]
  have hno3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 22 →
      c a = 0 → c (a + d) = 0 → c (a + 2 * d) = 0 → False := by
    intro a d ha hd hhi h0 h1 h2
    apply hno3_raw
    refine op_g14_w35_ap_exists coloring a d ha hd (by omega) 0 ?_
    intro i hi hmem
    rw [hc_eq _ hmem]
    interval_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hno5 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 4 * d ≤ 22 →
      c a = 1 → c (a + d) = 1 → c (a + 2 * d) = 1 → c (a + 3 * d) = 1 → c (a + 4 * d) = 1 →
      False := by
    intro a d ha hd hhi h0 h1 h2 h3 h4
    apply hno5_raw
    refine op_g14_w35_ap_exists coloring a d ha hd (by omega) 1 ?_
    intro i hi hmem
    rw [hc_eq _ hmem]
    interval_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
  have f3a (a d : ℕ) (h1 : c (a + d) = 0) (h2 : c (a + 2 * d) = 0)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 2 * d ≤ 22 := by decide) : c a = 1 := by
    rcases op_g14_w35_fin2_cases (c a) with h0 | h0
    · exact False.elim (hno3 a d ha hd hhi h0 h1 h2)
    · exact h0
  have f3b (a d : ℕ) (h0 : c a = 0) (h2 : c (a + 2 * d) = 0)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 2 * d ≤ 22 := by decide) : c (a + d) = 1 := by
    rcases op_g14_w35_fin2_cases (c (a + d)) with h1 | h1
    · exact False.elim (hno3 a d ha hd hhi h0 h1 h2)
    · exact h1
  have f3c (a d : ℕ) (h0 : c a = 0) (h1 : c (a + d) = 0)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 2 * d ≤ 22 := by decide) : c (a + 2 * d) = 1 := by
    rcases op_g14_w35_fin2_cases (c (a + 2 * d)) with h2 | h2
    · exact False.elim (hno3 a d ha hd hhi h0 h1 h2)
    · exact h2
  have f5a (a d : ℕ) (h1 : c (a + d) = 1) (h2 : c (a + 2 * d) = 1) (h3 : c (a + 3 * d) = 1)
      (h4 : c (a + 4 * d) = 1) (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 4 * d ≤ 22 := by decide) : c a = 0 := by
    rcases op_g14_w35_fin2_cases (c a) with h0 | h0
    · exact h0
    · exact False.elim (hno5 a d ha hd hhi h0 h1 h2 h3 h4)
  have f5b (a d : ℕ) (h0 : c a = 1) (h2 : c (a + 2 * d) = 1) (h3 : c (a + 3 * d) = 1)
      (h4 : c (a + 4 * d) = 1) (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 4 * d ≤ 22 := by decide) : c (a + d) = 0 := by
    rcases op_g14_w35_fin2_cases (c (a + d)) with h1 | h1
    · exact h1
    · exact False.elim (hno5 a d ha hd hhi h0 h1 h2 h3 h4)
  have f5c (a d : ℕ) (h0 : c a = 1) (h1 : c (a + d) = 1) (h3 : c (a + 3 * d) = 1)
      (h4 : c (a + 4 * d) = 1) (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 4 * d ≤ 22 := by decide) : c (a + 2 * d) = 0 := by
    rcases op_g14_w35_fin2_cases (c (a + 2 * d)) with h2 | h2
    · exact h2
    · exact False.elim (hno5 a d ha hd hhi h0 h1 h2 h3 h4)
  have f5d (a d : ℕ) (h0 : c a = 1) (h1 : c (a + d) = 1) (h2 : c (a + 2 * d) = 1)
      (h4 : c (a + 4 * d) = 1) (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 4 * d ≤ 22 := by decide) : c (a + 3 * d) = 0 := by
    rcases op_g14_w35_fin2_cases (c (a + 3 * d)) with h3 | h3
    · exact h3
    · exact False.elim (hno5 a d ha hd hhi h0 h1 h2 h3 h4)
  have f5e (a d : ℕ) (h0 : c a = 1) (h1 : c (a + d) = 1) (h2 : c (a + 2 * d) = 1)
      (h3 : c (a + 3 * d) = 1) (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 4 * d ≤ 22 := by decide) : c (a + 4 * d) = 0 := by
    rcases op_g14_w35_fin2_cases (c (a + 4 * d)) with h4 | h4
    · exact h4
    · exact False.elim (hno5 a d ha hd hhi h0 h1 h2 h3 h4)
  have c5 (a d : ℕ) (h0 : c a = 1) (h1 : c (a + d) = 1) (h2 : c (a + 2 * d) = 1)
      (h3 : c (a + 3 * d) = 1) (h4 : c (a + 4 * d) = 1) (ha : 1 ≤ a := by decide)
      (hd : 0 < d := by decide) (hhi : a + 4 * d ≤ 22 := by decide) : False :=
    hno5 a d ha hd hhi h0 h1 h2 h3 h4
  rcases op_g14_w35_fin2_cases (c 8) with h8 | h8
  · rcases op_g14_w35_fin2_cases (c 10) with h10 | h10
    · have h6 : c 6 = 1 := f3a 6 2 h8 h10
      have h9 : c 9 = 1 := f3b 8 1 h8 h10
      have h12 : c 12 = 1 := f3c 8 2 h8 h10
      rcases op_g14_w35_fin2_cases (c 15) with h15 | h15
      · have h1 : c 1 = 1 := f3a 1 7 h8 h15
        have h5 : c 5 = 1 := f3a 5 5 h10 h15
        have h20 : c 20 = 1 := f3c 10 5 h10 h15
        rcases op_g14_w35_fin2_cases (c 3) with h3 | h3
        · have h13 : c 13 = 1 := f3c 3 5 h3 h8
          have h17 : c 17 = 1 := f3c 3 7 h3 h10
          exact c5 1 4 h1 h5 h9 h13 h17
        · have h7 : c 7 = 0 := f5d 1 2 h1 h3 h5 h9
          have h4 : c 4 = 1 := f3a 4 3 h7 h10
          have h13 : c 13 = 1 := f3c 7 3 h7 h10
          have h2 : c 2 = 0 := f5b 1 1 h1 h3 h4 h5
          have h14 : c 14 = 1 := f3c 2 6 h2 h8
          have h18 : c 18 = 1 := f3c 2 8 h2 h10
          have h17 : c 17 = 0 := f5e 1 4 h1 h5 h9 h13
          have h16 : c 16 = 1 := f3b 15 1 h15 h17
          exact c5 12 2 h12 h14 h16 h18 h20
      · have h3 : c 3 = 0 := f5a 3 3 h6 h9 h12 h15
        have h13 : c 13 = 1 := f3c 3 5 h3 h8
        have h17 : c 17 = 1 := f3c 3 7 h3 h10
        have h11 : c 11 = 0 := f5b 9 2 h9 h13 h15 h17
        have h5 : c 5 = 1 := f3a 5 3 h8 h11
        have h1 : c 1 = 0 := f5a 1 4 h5 h9 h13 h17
        have h21 : c 21 = 1 := f3c 1 10 h1 h11
        exact c5 5 4 h5 h9 h13 h17 h21
    · rcases op_g14_w35_fin2_cases (c 14) with h14 | h14
      · have h2 : c 2 = 1 := f3a 2 6 h8 h14
        have h11 : c 11 = 1 := f3b 8 3 h8 h14
        rcases op_g14_w35_fin2_cases (c 12) with h12 | h12
        · have h4 : c 4 = 1 := f3a 4 4 h8 h12
          have h16 : c 16 = 1 := f3c 8 4 h8 h12
          have h13 : c 13 = 1 := f3b 12 1 h12 h14
          have h7 : c 7 = 0 := f5b 4 3 h4 h10 h13 h16
          have h6 : c 6 = 1 := f3a 6 1 h7 h8
          have h9 : c 9 = 1 := f3c 7 1 h7 h8
          have h17 : c 17 = 1 := f3c 7 5 h7 h12
          have h21 : c 21 = 1 := f3c 7 7 h7 h14
          have h1 : c 1 = 0 := f5a 1 5 h6 h11 h16 h21
          have h15 : c 15 = 1 := f3c 1 7 h1 h8
          exact c5 9 2 h9 h11 h13 h15 h17
        · rcases op_g14_w35_fin2_cases (c 9) with h9 | h9
          · have h4 : c 4 = 1 := f3a 4 5 h9 h14
            have h7 : c 7 = 1 := f3a 7 1 h8 h9
            have h19 : c 19 = 1 := f3c 9 5 h9 h14
            rcases op_g14_w35_fin2_cases (c 1) with h1 | h1
            · have h5 : c 5 = 1 := f3b 1 4 h1 h9
              have h15 : c 15 = 1 := f3c 1 7 h1 h8
              have h17 : c 17 = 1 := f3c 1 8 h1 h9
              have h22 : c 22 = 0 := f5e 2 5 h2 h7 h12 h17
              have h6 : c 6 = 1 := f3a 6 8 h14 h22
              have h3 : c 3 = 0 := f5b 2 1 h2 h4 h5 h6
              have h13 : c 13 = 1 := f3c 3 5 h3 h8
              exact c5 11 2 h11 h13 h15 h17 h19
            · have h13 : c 13 = 0 := f5e 1 3 h1 h4 h7 h10
              have h3 : c 3 = 1 := f3a 3 5 h8 h13
              have h5 : c 5 = 1 := f3a 5 4 h9 h13
              exact c5 1 1 h1 h2 h3 h4 h5
          · have h13 : c 13 = 0 := f5e 9 1 h9 h10 h11 h12
            have h3 : c 3 = 1 := f3a 3 5 h8 h13
            have h18 : c 18 = 1 := f3c 8 5 h8 h13
            have h15 : c 15 = 1 := f3c 13 1 h13 h14
            have h6 : c 6 = 0 := f5b 3 3 h3 h9 h12 h15
            have h7 : c 7 = 1 := f3b 6 1 h6 h8
            have h22 : c 22 = 1 := f3c 6 8 h6 h14
            have h17 : c 17 = 0 := f5d 2 5 h2 h7 h12 h22
            have h21 : c 21 = 1 := f3c 13 4 h13 h17
            exact c5 9 3 h9 h12 h15 h18 h21
      · rcases op_g14_w35_fin2_cases (c 6) with h6 | h6
        · have h4 : c 4 = 1 := f3a 4 2 h6 h8
          have h7 : c 7 = 1 := f3b 6 1 h6 h8
          rcases op_g14_w35_fin2_cases (c 16) with h16 | h16
          · have h11 : c 11 = 1 := f3b 6 5 h6 h16
            have h12 : c 12 = 1 := f3b 8 4 h8 h16
            have h13 : c 13 = 0 := f5d 10 1 h10 h11 h12 h14
            have h3 : c 3 = 1 := f3a 3 5 h8 h13
            have h19 : c 19 = 1 := f3c 13 3 h13 h16
            have h15 : c 15 = 0 := f5d 3 4 h3 h7 h11 h19
            have h1 : c 1 = 1 := f3a 1 7 h8 h15
            have h22 : c 22 = 1 := f3c 8 7 h8 h15
            have h17 : c 17 = 1 := f3c 13 2 h13 h15
            have h2 : c 2 = 0 := f5a 2 5 h7 h12 h17 h22
            have h5 : c 5 = 1 := f3b 2 3 h2 h8
            have h9 : c 9 = 1 := f3b 2 7 h2 h16
            exact c5 1 2 h1 h3 h5 h7 h9
          · have h13 : c 13 = 0 := f5d 4 3 h4 h7 h10 h16
            have h3 : c 3 = 1 := f3a 3 5 h8 h13
            have h20 : c 20 = 1 := f3c 6 7 h6 h13
            have h18 : c 18 = 1 := f3c 8 5 h8 h13
            have h12 : c 12 = 0 := f5b 10 2 h10 h14 h16 h18
            have h9 : c 9 = 1 := f3b 6 3 h6 h12
            have h11 : c 11 = 1 := f3a 11 1 h12 h13
            have h5 : c 5 = 0 := f5b 3 2 h3 h7 h9 h11
            have h19 : c 19 = 1 := f3c 5 7 h5 h12
            have h15 : c 15 = 0 := f5d 3 4 h3 h7 h11 h19
            have h22 : c 22 = 1 := f3c 8 7 h8 h15
            exact c5 14 2 h14 h16 h18 h20 h22
        · rcases op_g14_w35_fin2_cases (c 18) with h18 | h18
          · have h13 : c 13 = 1 := f3b 8 5 h8 h18
            rcases op_g14_w35_fin2_cases (c 12) with h12 | h12
            · have h4 : c 4 = 1 := f3a 4 4 h8 h12
              have h16 : c 16 = 1 := f3c 8 4 h8 h12
              have h15 : c 15 = 1 := f3b 12 3 h12 h18
              have h7 : c 7 = 0 := f5b 4 3 h4 h10 h13 h16
              have h17 : c 17 = 1 := f3c 7 5 h7 h12
              exact c5 13 1 h13 h14 h15 h16 h17
            · have h11 : c 11 = 0 := f5b 10 1 h10 h12 h13 h14
              have h4 : c 4 = 1 := f3a 4 7 h11 h18
              have h5 : c 5 = 1 := f3a 5 3 h8 h11
              rcases op_g14_w35_fin2_cases (c 1) with h1 | h1
              · have h15 : c 15 = 1 := f3c 1 7 h1 h8
                have h21 : c 21 = 1 := f3c 1 10 h1 h11
                have h16 : c 16 = 0 := f5e 12 1 h12 h13 h14 h15
                have h17 : c 17 = 1 := f3b 16 1 h16 h18
                have h9 : c 9 = 0 := f5b 5 4 h5 h13 h17 h21
                have h2 : c 2 = 1 := f3a 2 7 h9 h16
                have h3 : c 3 = 0 := f5b 2 1 h2 h4 h5 h6
                have h19 : c 19 = 1 := f3c 3 8 h3 h11
                exact c5 13 2 h13 h15 h17 h19 h21
              · have h7 : c 7 = 0 := f5c 1 3 h1 h4 h10 h13
                have h3 : c 3 = 1 := f3a 3 4 h7 h11
                have h9 : c 9 = 1 := f3c 7 1 h7 h8
                have h15 : c 15 = 1 := f3c 7 4 h7 h11
                exact c5 3 3 h3 h6 h9 h12 h15
          · have h2 : c 2 = 0 := f5a 2 4 h6 h10 h14 h18
            have h22 : c 22 = 0 := f5e 6 4 h6 h10 h14 h18
            have h12 : c 12 = 1 := f3b 2 10 h2 h22
            have h15 : c 15 = 1 := f3b 8 7 h8 h22
            have h9 : c 9 = 0 := f5b 6 3 h6 h12 h15 h18
            have h16 : c 16 = 1 := f3c 2 7 h2 h9
            exact c5 10 2 h10 h12 h14 h16 h18
  · rcases op_g14_w35_fin2_cases (c 6) with h6 | h6
    · rcases op_g14_w35_fin2_cases (c 5) with h5 | h5
      · have h4 : c 4 = 1 := f3a 4 1 h5 h6
        have h7 : c 7 = 1 := f3c 5 1 h5 h6
        rcases op_g14_w35_fin2_cases (c 9) with h9 | h9
        · have h1 : c 1 = 1 := f3a 1 4 h5 h9
          have h13 : c 13 = 1 := f3c 5 4 h5 h9
          have h12 : c 12 = 1 := f3c 6 3 h6 h9
          have h10 : c 10 = 0 := f5d 1 3 h1 h4 h7 h13
          have h15 : c 15 = 1 := f3c 5 5 h5 h10
          have h14 : c 14 = 1 := f3c 6 4 h6 h10
          have h11 : c 11 = 1 := f3c 9 1 h9 h10
          exact c5 11 1 h11 h12 h13 h14 h15
        · rcases op_g14_w35_fin2_cases (c 10) with h10 | h10
          · have h15 : c 15 = 1 := f3c 5 5 h5 h10
            have h14 : c 14 = 1 := f3c 6 4 h6 h10
            rcases op_g14_w35_fin2_cases (c 11) with h11 | h11
            · have h16 : c 16 = 1 := f3c 6 5 h6 h11
              have h12 : c 12 = 1 := f3c 10 1 h10 h11
              have h20 : c 20 = 0 := f5e 4 4 h4 h8 h12 h16
              have h13 : c 13 = 1 := f3b 6 7 h6 h20
              exact c5 12 1 h12 h13 h14 h15 h16
            · have h13 : c 13 = 0 := f5d 7 2 h7 h9 h11 h15
              have h20 : c 20 = 1 := f3c 6 7 h6 h13
              have h16 : c 16 = 1 := f3c 10 3 h10 h13
              have h12 : c 12 = 0 := f5c 4 4 h4 h8 h16 h20
              have h19 : c 19 = 1 := f3c 5 7 h5 h12
              have h3 : c 3 = 0 := f5a 3 4 h7 h11 h15 h19
              have h17 : c 17 = 1 := f3c 3 7 h3 h10
              exact c5 8 3 h8 h11 h14 h17 h20
          · have h11 : c 11 = 0 := f5e 7 1 h7 h8 h9 h10
            have h1 : c 1 = 1 := f3a 1 5 h6 h11
            have h16 : c 16 = 1 := f3c 6 5 h6 h11
            have h13 : c 13 = 0 := f5e 1 3 h1 h4 h7 h10
            have h20 : c 20 = 1 := f3c 6 7 h6 h13
            have h12 : c 12 = 1 := f3b 11 1 h11 h13
            exact c5 4 4 h4 h8 h12 h16 h20
      · rcases op_g14_w35_fin2_cases (c 10) with h10 | h10
        · have h2 : c 2 = 1 := f3a 2 4 h6 h10
          have h14 : c 14 = 1 := f3c 6 4 h6 h10
          have h11 : c 11 = 0 := f5d 2 3 h2 h5 h8 h14
          have h1 : c 1 = 1 := f3a 1 5 h6 h11
          have h16 : c 16 = 1 := f3c 6 5 h6 h11
          have h9 : c 9 = 1 := f3a 9 1 h10 h11
          have h12 : c 12 = 1 := f3c 10 1 h10 h11
          rcases op_g14_w35_fin2_cases (c 3) with h3 | h3
          · have h7 : c 7 = 1 := f3b 3 4 h3 h11
            have h17 : c 17 = 1 := f3c 3 7 h3 h10
            have h13 : c 13 = 0 := f5d 1 4 h1 h5 h9 h17
            have h20 : c 20 = 1 := f3c 6 7 h6 h13
            have h22 : c 22 = 0 := f5e 2 5 h2 h7 h12 h17
            have h4 : c 4 = 1 := f3a 4 9 h13 h22
            exact c5 4 4 h4 h8 h12 h16 h20
          · have h4 : c 4 = 0 := f5d 1 1 h1 h2 h3 h5
            have h7 : c 7 = 1 := f3b 4 3 h4 h10
            exact c5 1 2 h1 h3 h5 h7 h9
        · rcases op_g14_w35_fin2_cases (c 9) with h9 | h9
          · have h3 : c 3 = 1 := f3a 3 3 h6 h9
            have h12 : c 12 = 1 := f3c 6 3 h6 h9
            rcases op_g14_w35_fin2_cases (c 16) with h16 | h16
            · have h2 : c 2 = 1 := f3a 2 7 h9 h16
              have h11 : c 11 = 1 := f3b 6 5 h6 h16
              have h14 : c 14 = 0 := f5e 2 3 h2 h5 h8 h11
              have h4 : c 4 = 1 := f3a 4 5 h9 h14
              have h22 : c 22 = 1 := f3c 6 8 h6 h14
              have h19 : c 19 = 1 := f3c 9 5 h9 h14
              have h15 : c 15 = 1 := f3b 14 1 h14 h16
              have h1 : c 1 = 0 := f5a 1 1 h2 h3 h4 h5
              have h17 : c 17 = 1 := f3c 1 8 h1 h9
              have h7 : c 7 = 0 := f5b 2 5 h2 h12 h17 h22
              have h13 : c 13 = 1 := f3c 1 6 h1 h7
              exact c5 11 2 h11 h13 h15 h17 h19
            · have h14 : c 14 = 0 := f5d 8 2 h8 h10 h12 h16
              have h4 : c 4 = 1 := f3a 4 5 h9 h14
              have h22 : c 22 = 1 := f3c 6 8 h6 h14
              have h19 : c 19 = 1 := f3c 9 5 h9 h14
              have h20 : c 20 = 0 := f5e 4 4 h4 h8 h12 h16
              have h13 : c 13 = 1 := f3b 6 7 h6 h20
              exact c5 10 3 h10 h13 h16 h19 h22
          · rcases op_g14_w35_fin2_cases (c 11) with h11 | h11
            · have h1 : c 1 = 1 := f3a 1 5 h6 h11
              have h16 : c 16 = 1 := f3c 6 5 h6 h11
              rcases op_g14_w35_fin2_cases (c 12) with h12 | h12
              · have h13 : c 13 = 1 := f3c 11 1 h11 h12
                have h17 : c 17 = 0 := f5e 1 4 h1 h5 h9 h13
                have h7 : c 7 = 1 := f3a 7 5 h12 h17
                have h3 : c 3 = 0 := f5b 1 2 h1 h5 h7 h9
                have h19 : c 19 = 1 := f3c 3 8 h3 h11
                exact c5 7 3 h7 h10 h13 h16 h19
              · have h14 : c 14 = 0 := f5d 8 2 h8 h10 h12 h16
                have h22 : c 22 = 1 := f3c 6 8 h6 h14
                have h17 : c 17 = 1 := f3c 11 3 h11 h14
                have h13 : c 13 = 0 := f5d 1 4 h1 h5 h9 h17
                have h20 : c 20 = 1 := f3c 6 7 h6 h13
                have h15 : c 15 = 1 := f3c 11 2 h11 h13
                have h4 : c 4 = 0 := f5a 4 4 h8 h12 h16 h20
                have h2 : c 2 = 1 := f3a 2 2 h4 h6
                have h18 : c 18 = 1 := f3c 4 7 h4 h11
                have h7 : c 7 = 0 := f5b 2 5 h2 h12 h17 h22
                have h19 : c 19 = 1 := f3c 7 6 h7 h13
                exact c5 15 1 h15 h16 h17 h18 h19
            · have h7 : c 7 = 0 := f5a 7 1 h8 h9 h10 h11
              have h12 : c 12 = 0 := f5e 8 1 h8 h9 h10 h11
              have h2 : c 2 = 1 := f3a 2 5 h7 h12
              have h17 : c 17 = 1 := f3c 7 5 h7 h12
              have h14 : c 14 = 0 := f5e 2 3 h2 h5 h8 h11
              have h21 : c 21 = 1 := f3c 7 7 h7 h14
              have h13 : c 13 = 1 := f3b 12 1 h12 h14
              exact c5 5 4 h5 h9 h13 h17 h21
    · rcases op_g14_w35_fin2_cases (c 4) with h4 | h4
      · rcases op_g14_w35_fin2_cases (c 10) with h10 | h10
        · have h7 : c 7 = 1 := f3b 4 3 h4 h10
          have h16 : c 16 = 1 := f3c 4 6 h4 h10
          rcases op_g14_w35_fin2_cases (c 5) with h5 | h5
          · have h3 : c 3 = 1 := f3a 3 1 h4 h5
            have h15 : c 15 = 1 := f3c 5 5 h5 h10
            rcases op_g14_w35_fin2_cases (c 9) with h9 | h9
            · have h14 : c 14 = 1 := f3c 4 5 h4 h9
              have h13 : c 13 = 1 := f3c 5 4 h5 h9
              have h11 : c 11 = 1 := f3c 9 1 h9 h10
              have h19 : c 19 = 0 := f5e 3 4 h3 h7 h11 h15
              have h12 : c 12 = 1 := f3b 5 7 h5 h19
              exact c5 11 1 h11 h12 h13 h14 h15
            · have h12 : c 12 = 0 := f5d 3 3 h3 h6 h9 h15
              have h19 : c 19 = 1 := f3c 5 7 h5 h12
              have h11 : c 11 = 1 := f3b 10 1 h10 h12
              exact c5 3 4 h3 h7 h11 h15 h19
          · have h9 : c 9 = 0 := f5e 5 1 h5 h6 h7 h8
            have h14 : c 14 = 1 := f3c 4 5 h4 h9
            have h11 : c 11 = 1 := f3c 9 1 h9 h10
            have h2 : c 2 = 0 := f5a 2 3 h5 h8 h11 h14
            have h3 : c 3 = 1 := f3b 2 1 h2 h4
            have h17 : c 17 = 0 := f5e 5 3 h5 h8 h11 h14
            have h1 : c 1 = 1 := f3a 1 8 h9 h17
            have h21 : c 21 = 0 := f5e 1 5 h1 h6 h11 h16
            have h15 : c 15 = 1 := f3b 9 6 h9 h21
            have h19 : c 19 = 1 := f3b 17 2 h17 h21
            exact c5 3 4 h3 h7 h11 h15 h19
        · rcases op_g14_w35_fin2_cases (c 12) with h12 | h12
          · have h20 : c 20 = 1 := f3c 4 8 h4 h12
            rcases op_g14_w35_fin2_cases (c 2) with h2 | h2
            · have h3 : c 3 = 1 := f3b 2 1 h2 h4
              have h7 : c 7 = 1 := f3b 2 5 h2 h12
              have h22 : c 22 = 1 := f3c 2 10 h2 h12
              have h9 : c 9 = 0 := f5d 6 1 h6 h7 h8 h10
              have h14 : c 14 = 1 := f3c 4 5 h4 h9
              have h15 : c 15 = 1 := f3c 9 3 h9 h12
              have h18 : c 18 = 0 := f5d 6 4 h6 h10 h14 h22
              have h11 : c 11 = 1 := f3b 4 7 h4 h18
              have h19 : c 19 = 0 := f5e 3 4 h3 h7 h11 h15
              have h5 : c 5 = 1 := f3a 5 7 h12 h19
              have h17 : c 17 = 1 := f3a 17 1 h18 h19
              exact c5 5 3 h5 h8 h11 h14 h17
            · rcases op_g14_w35_fin2_cases (c 14) with h14 | h14
              · have h9 : c 9 = 1 := f3b 4 5 h4 h14
                have h13 : c 13 = 1 := f3b 12 1 h12 h14
                have h16 : c 16 = 1 := f3c 12 2 h12 h14
                have h7 : c 7 = 0 := f5b 6 1 h6 h8 h9 h10
                have h1 : c 1 = 1 := f3a 1 3 h4 h7
                have h17 : c 17 = 1 := f3c 7 5 h7 h12
                have h21 : c 21 = 1 := f3c 7 7 h7 h14
                have h5 : c 5 = 0 := f5b 1 4 h1 h9 h13 h17
                have h19 : c 19 = 1 := f3c 5 7 h5 h12
                have h11 : c 11 = 0 := f5c 1 5 h1 h6 h16 h21
                have h18 : c 18 = 1 := f3c 4 7 h4 h11
                exact c5 16 1 h16 h17 h18 h19 h20
              · have h18 : c 18 = 0 := f5e 2 4 h2 h6 h10 h14
                have h11 : c 11 = 1 := f3b 4 7 h4 h18
                have h15 : c 15 = 1 := f3b 12 3 h12 h18
                have h5 : c 5 = 0 := f5b 2 3 h2 h8 h11 h14
                have h3 : c 3 = 1 := f3a 3 1 h4 h5
                have h19 : c 19 = 1 := f3c 5 7 h5 h12
                have h7 : c 7 = 0 := f5b 3 4 h3 h11 h15 h19
                have h17 : c 17 = 1 := f3c 7 5 h7 h12
                exact c5 8 3 h8 h11 h14 h17 h20
          · have h14 : c 14 = 0 := f5e 6 2 h6 h8 h10 h12
            have h9 : c 9 = 1 := f3b 4 5 h4 h14
            have h7 : c 7 = 0 := f5b 6 1 h6 h8 h9 h10
            have h11 : c 11 = 0 := f5d 8 1 h8 h9 h10 h12
            have h3 : c 3 = 1 := f3a 3 4 h7 h11
            have h15 : c 15 = 1 := f3c 7 4 h7 h11
            exact c5 3 3 h3 h6 h9 h12 h15
      · rcases op_g14_w35_fin2_cases (c 10) with h10 | h10
        · rcases op_g14_w35_fin2_cases (c 15) with h15 | h15
          · have h5 : c 5 = 1 := f3a 5 5 h10 h15
            have h20 : c 20 = 1 := f3c 10 5 h10 h15
            have h7 : c 7 = 0 := f5d 4 1 h4 h5 h6 h8
            have h13 : c 13 = 1 := f3c 7 3 h7 h10
            have h11 : c 11 = 1 := f3b 7 4 h7 h15
            rcases op_g14_w35_fin2_cases (c 2) with h2 | h2
            · have h12 : c 12 = 1 := f3c 2 5 h2 h7
              have h16 : c 16 = 0 := f5d 4 4 h4 h8 h12 h20
              have h14 : c 14 = 1 := f3a 14 1 h15 h16
              have h17 : c 17 = 1 := f3c 15 1 h15 h16
              exact c5 5 3 h5 h8 h11 h14 h17
            · have h3 : c 3 = 0 := f5b 2 1 h2 h4 h5 h6
              have h9 : c 9 = 1 := f3b 3 6 h3 h15
              have h17 : c 17 = 1 := f3c 3 7 h3 h10
              have h14 : c 14 = 0 := f5e 2 3 h2 h5 h8 h11
              have h21 : c 21 = 1 := f3c 7 7 h7 h14
              exact c5 5 4 h5 h9 h13 h17 h21
          · rcases op_g14_w35_fin2_cases (c 11) with h11 | h11
            · have h9 : c 9 = 1 := f3a 9 1 h10 h11
              have h12 : c 12 = 1 := f3c 10 1 h10 h11
              have h3 : c 3 = 0 := f5a 3 3 h6 h9 h12 h15
              have h7 : c 7 = 1 := f3b 3 4 h3 h11
              have h17 : c 17 = 1 := f3c 3 7 h3 h10
              have h18 : c 18 = 0 := f5e 6 3 h6 h9 h12 h15
              have h2 : c 2 = 1 := f3a 2 8 h10 h18
              have h22 : c 22 = 0 := f5e 2 5 h2 h7 h12 h17
              have h16 : c 16 = 1 := f3b 10 6 h10 h22
              have h20 : c 20 = 1 := f3b 18 2 h18 h22
              exact c5 4 4 h4 h8 h12 h16 h20
            · rcases op_g14_w35_fin2_cases (c 13) with h13 | h13
              · have h7 : c 7 = 1 := f3a 7 3 h10 h13
                have h16 : c 16 = 1 := f3c 10 3 h10 h13
                have h5 : c 5 = 0 := f5b 4 1 h4 h6 h7 h8
                have h21 : c 21 = 1 := f3c 5 8 h5 h13
                have h1 : c 1 = 0 := f5a 1 5 h6 h11 h16 h21
                have h3 : c 3 = 1 := f3b 1 2 h1 h5
                have h19 : c 19 = 1 := f3c 1 9 h1 h10
                exact c5 3 4 h3 h7 h11 h15 h19
              · rcases op_g14_w35_fin2_cases (c 12) with h12 | h12
                · have h14 : c 14 = 1 := f3c 10 2 h10 h12
                  rcases op_g14_w35_fin2_cases (c 2) with h2 | h2
                  · have h7 : c 7 = 1 := f3b 2 5 h2 h12
                    have h5 : c 5 = 0 := f5b 4 1 h4 h6 h7 h8
                    have h19 : c 19 = 1 := f3c 5 7 h5 h12
                    have h3 : c 3 = 0 := f5a 3 4 h7 h11 h15 h19
                    have h17 : c 17 = 1 := f3c 3 7 h3 h10
                    exact c5 11 2 h11 h13 h15 h17 h19
                  · have h5 : c 5 = 0 := f5b 2 3 h2 h8 h11 h14
                    have h19 : c 19 = 1 := f3c 5 7 h5 h12
                    have h17 : c 17 = 0 := f5d 11 2 h11 h13 h15 h19
                    have h3 : c 3 = 1 := f3a 3 7 h10 h17
                    have h7 : c 7 = 1 := f3a 7 5 h12 h17
                    exact c5 3 4 h3 h7 h11 h15 h19
                · have h14 : c 14 = 0 := f5d 11 1 h11 h12 h13 h15
                  have h18 : c 18 = 1 := f3c 10 4 h10 h14
                  have h9 : c 9 = 0 := f5b 6 3 h6 h12 h15 h18
                  have h19 : c 19 = 1 := f3c 9 5 h9 h14
                  have h17 : c 17 = 0 := f5d 11 2 h11 h13 h15 h19
                  have h1 : c 1 = 1 := f3a 1 8 h9 h17
                  have h3 : c 3 = 1 := f3a 3 7 h10 h17
                  have h7 : c 7 = 0 := f5b 3 4 h3 h11 h15 h19
                  have h5 : c 5 = 1 := f3a 5 2 h7 h9
                  have h21 : c 21 = 1 := f3c 7 7 h7 h14
                  have h2 : c 2 = 0 := f5b 1 1 h1 h3 h4 h5
                  have h16 : c 16 = 1 := f3c 2 7 h2 h9
                  exact c5 1 5 h1 h6 h11 h16 h21
        · have h2 : c 2 = 0 := f5a 2 2 h4 h6 h8 h10
          have h12 : c 12 = 0 := f5e 4 2 h4 h6 h8 h10
          have h7 : c 7 = 1 := f3b 2 5 h2 h12
          have h5 : c 5 = 0 := f5b 4 1 h4 h6 h7 h8
          have h9 : c 9 = 0 := f5d 6 1 h6 h7 h8 h10
          have h1 : c 1 = 1 := f3a 1 4 h5 h9
          have h13 : c 13 = 1 := f3c 5 4 h5 h9
          exact c5 1 3 h1 h4 h7 h10 h13

private def op_g14_w35_col21 (x : ℕ) : Fin 2 :=
  if x = 2 ∨ x = 4 ∨ x = 9 ∨ x = 11 ∨ x = 12 ∨ x = 17 ∨ x = 19 then 0 else 1

private lemma op_g14_w35_col21_no_ap3 :
    ∀ (a : Fin 22) (d : Fin 11), 1 ≤ a.1 → 0 < d.1 → a.1 + 2 * d.1 ≤ 21 →
      ¬ (op_g14_w35_col21 a.1 = 0 ∧ op_g14_w35_col21 (a.1 + d.1) = 0 ∧
         op_g14_w35_col21 (a.1 + 2 * d.1) = 0) := by
  decide

private lemma op_g14_w35_col21_no_ap5 :
    ∀ (a : Fin 22) (d : Fin 6), 1 ≤ a.1 → 0 < d.1 → a.1 + 4 * d.1 ≤ 21 →
      ¬ (op_g14_w35_col21 a.1 = 1 ∧ op_g14_w35_col21 (a.1 + d.1) = 1 ∧
         op_g14_w35_col21 (a.1 + 2 * d.1) = 1 ∧ op_g14_w35_col21 (a.1 + 3 * d.1) = 1 ∧
         op_g14_w35_col21 (a.1 + 4 * d.1) = 1) := by
  decide

private lemma op_g14_w35_not_mem_lt_22 {N : ℕ} (hN : N < 22) :
    N ∉ mixedMonoAPGuaranteeSet 3 5 := by
  intro hmem
  rcases hmem (fun x => op_g14_w35_col21 x.1) with h0 | h1
  · obtain ⟨a, d, ha, hd, hhi, hcol⟩ := op_g14_w35_ap_extract (by omega) op_g14_w35_col21 0 h0
    have hhi21 : a + 2 * d ≤ 21 := by omega
    exact op_g14_w35_col21_no_ap3 ⟨a, by omega⟩ ⟨d, by omega⟩ ha hd hhi21
      ⟨by simpa using hcol 0 (by omega),
       by simpa using hcol 1 (by omega),
       by simpa using hcol 2 (by omega)⟩
  · obtain ⟨a, d, ha, hd, hhi, hcol⟩ := op_g14_w35_ap_extract (by omega) op_g14_w35_col21 1 h1
    have hhi21 : a + 4 * d ≤ 21 := by omega
    exact op_g14_w35_col21_no_ap5 ⟨a, by omega⟩ ⟨d, by omega⟩ ha hd hhi21
      ⟨by simpa using hcol 0 (by omega),
       by simpa using hcol 1 (by omega),
       by simpa using hcol 2 (by omega),
       by simpa using hcol 3 (by omega),
       by simpa using hcol 4 (by omega)⟩

theorem W_3_5 : W 3 5 = 22 := by
  change sInf (mixedMonoAPGuaranteeSet 3 5) = 22
  apply le_antisymm
  · exact Nat.sInf_le op_g14_w35_mem_22
  · refine le_csInf ⟨22, op_g14_w35_mem_22⟩ ?_
    intro N hN
    by_contra hlt
    exact op_g14_w35_not_mem_lt_22 (by omega) hN

end OpenProofs.Green14
