import FormalConjectures.GreensOpenProblems.«14»

/-!
# `Green14.W_3_4`

Upstream: `Green14.W_3_4` (category research solved), `FormalConjectures/GreensOpenProblems/14.lean` line 166.
Proof idea: To show `W 3 4 ≤ 18`, we prove `18 ∈ mixedMonoAPGuaranteeSet 3 4` by assuming a
2-coloring of `{1, ..., 18}` avoids both color-0 3-term arithmetic progressions and color-1 4-term
arithmetic progressions, and deriving a contradiction via a 14-leaf unit-propagation case split.
To show `18 ≤ W 3 4`, we exhibit the explicit periodic-mod-7 coloring `11100101110010111` on
`{1, ..., 17}`, whose restriction to `{1, ..., N}` for any `N < 18` avoids both a color-0 3-term
progression and a color-1 4-term progression (checked on all pairs `(a, d)` by kernel `decide`).
-/

open Filter Set Topology
open Green14

namespace OpenProofs.Green14

private lemma op_g14_w34_fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma op_g14_w34_ap_exists {N k : ℕ} (c : Icc 1 N → Fin 2) (a d : ℕ)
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

private lemma op_g14_w34_ap_extract {N k : ℕ} (hk : 2 ≤ k) (f : ℕ → Fin 2) (γ : Fin 2)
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

private lemma op_g14_w34_mem_18 : 18 ∈ mixedMonoAPGuaranteeSet 3 4 := by
  intro coloring
  by_contra hnone
  rcases not_or.mp hnone with ⟨hno3_raw, hno4_raw⟩
  let c : ℕ → Fin 2 := fun n => if h : n ∈ Icc 1 18 then coloring ⟨n, h⟩ else 0
  have hc_eq : ∀ n (hn : n ∈ Icc 1 18), coloring ⟨n, hn⟩ = c n := by
    intro n hn
    dsimp only [c]
    rw [dif_pos hn]
  have hno3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 18 →
      c a = 0 → c (a + d) = 0 → c (a + 2 * d) = 0 → False := by
    intro a d ha hd hhi h0 h1 h2
    apply hno3_raw
    refine op_g14_w34_ap_exists coloring a d ha hd (by omega) 0 ?_
    intro i hi hmem
    rw [hc_eq _ hmem]
    interval_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hno4 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3 * d ≤ 18 →
      c a = 1 → c (a + d) = 1 → c (a + 2 * d) = 1 → c (a + 3 * d) = 1 → False := by
    intro a d ha hd hhi h0 h1 h2 h3
    apply hno4_raw
    refine op_g14_w34_ap_exists coloring a d ha hd (by omega) 1 ?_
    intro i hi hmem
    rw [hc_eq _ hmem]
    interval_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have f3a (a d : ℕ) (h1 : c (a + d) = 0) (h2 : c (a + 2 * d) = 0)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 2 * d ≤ 18 := by decide) : c a = 1 := by
    rcases op_g14_w34_fin2_cases (c a) with h0 | h0
    · exact False.elim (hno3 a d ha hd hhi h0 h1 h2)
    · exact h0
  have f3b (a d : ℕ) (h0 : c a = 0) (h2 : c (a + 2 * d) = 0)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 2 * d ≤ 18 := by decide) : c (a + d) = 1 := by
    rcases op_g14_w34_fin2_cases (c (a + d)) with h1 | h1
    · exact False.elim (hno3 a d ha hd hhi h0 h1 h2)
    · exact h1
  have f3c (a d : ℕ) (h0 : c a = 0) (h1 : c (a + d) = 0)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 2 * d ≤ 18 := by decide) : c (a + 2 * d) = 1 := by
    rcases op_g14_w34_fin2_cases (c (a + 2 * d)) with h2 | h2
    · exact False.elim (hno3 a d ha hd hhi h0 h1 h2)
    · exact h2
  have f4a (a d : ℕ) (h1 : c (a + d) = 1) (h2 : c (a + 2 * d) = 1) (h3 : c (a + 3 * d) = 1)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 3 * d ≤ 18 := by decide) : c a = 0 := by
    rcases op_g14_w34_fin2_cases (c a) with h0 | h0
    · exact h0
    · exact False.elim (hno4 a d ha hd hhi h0 h1 h2 h3)
  have f4b (a d : ℕ) (h0 : c a = 1) (h2 : c (a + 2 * d) = 1) (h3 : c (a + 3 * d) = 1)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 3 * d ≤ 18 := by decide) : c (a + d) = 0 := by
    rcases op_g14_w34_fin2_cases (c (a + d)) with h1 | h1
    · exact h1
    · exact False.elim (hno4 a d ha hd hhi h0 h1 h2 h3)
  have f4c (a d : ℕ) (h0 : c a = 1) (h1 : c (a + d) = 1) (h3 : c (a + 3 * d) = 1)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 3 * d ≤ 18 := by decide) : c (a + 2 * d) = 0 := by
    rcases op_g14_w34_fin2_cases (c (a + 2 * d)) with h2 | h2
    · exact h2
    · exact False.elim (hno4 a d ha hd hhi h0 h1 h2 h3)
  have f4d (a d : ℕ) (h0 : c a = 1) (h1 : c (a + d) = 1) (h2 : c (a + 2 * d) = 1)
      (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 3 * d ≤ 18 := by decide) : c (a + 3 * d) = 0 := by
    rcases op_g14_w34_fin2_cases (c (a + 3 * d)) with h3 | h3
    · exact h3
    · exact False.elim (hno4 a d ha hd hhi h0 h1 h2 h3)
  have c4 (a d : ℕ) (h0 : c a = 1) (h1 : c (a + d) = 1) (h2 : c (a + 2 * d) = 1)
      (h3 : c (a + 3 * d) = 1) (ha : 1 ≤ a := by decide) (hd : 0 < d := by decide)
      (hhi : a + 3 * d ≤ 18 := by decide) : False :=
    hno4 a d ha hd hhi h0 h1 h2 h3
  rcases op_g14_w34_fin2_cases (c 6) with h6 | h6
  · rcases op_g14_w34_fin2_cases (c 8) with h8 | h8
    · have h4 : c 4 = 1 := f3a 4 2 h6 h8
      have h7 : c 7 = 1 := f3b 6 1 h6 h8
      have h10 : c 10 = 1 := f3c 6 2 h6 h8
      have h1 : c 1 = 0 := f4a 1 3 h4 h7 h10
      have h11 : c 11 = 1 := f3c 1 5 h1 h6
      have h15 : c 15 = 1 := f3c 1 7 h1 h8
      have h3 : c 3 = 0 := f4a 3 4 h7 h11 h15
      have h5 : c 5 = 1 := f3c 1 2 h1 h3
      have h9 : c 9 = 1 := f3c 3 3 h3 h6
      exact c4 5 2 h5 h7 h9 h11
    · rcases op_g14_w34_fin2_cases (c 10) with h10 | h10
      · have h2 : c 2 = 1 := f3a 2 4 h6 h10
        have h14 : c 14 = 1 := f3c 6 4 h6 h10
        rcases op_g14_w34_fin2_cases (c 11) with h11 | h11
        · have h16 : c 16 = 1 := f3c 6 5 h6 h11
          have h12 : c 12 = 1 := f3c 10 1 h10 h11
          have h4 : c 4 = 0 := f4a 4 4 h8 h12 h16
          have h18 : c 18 = 1 := f3c 4 7 h4 h11
          exact c4 12 2 h12 h14 h16 h18
        · have h5 : c 5 = 0 := f4b 2 3 h2 h8 h11
          have h7 : c 7 = 1 := f3c 5 1 h5 h6
          have h15 : c 15 = 1 := f3c 5 5 h5 h10
          have h3 : c 3 = 0 := f4a 3 4 h7 h11 h15
          have h17 : c 17 = 1 := f3c 3 7 h3 h10
          exact c4 8 3 h8 h11 h14 h17
      · rcases op_g14_w34_fin2_cases (c 9) with h9 | h9
        · have h3 : c 3 = 1 := f3a 3 3 h6 h9
          have h12 : c 12 = 1 := f3c 6 3 h6 h9
          have h14 : c 14 = 0 := f4d 8 2 h8 h10 h12
          have h4 : c 4 = 1 := f3a 4 5 h9 h14
          have h16 : c 16 = 0 := f4d 4 4 h4 h8 h12
          have h2 : c 2 = 1 := f3a 2 7 h9 h16
          have h1 : c 1 = 0 := f4a 1 1 h2 h3 h4
          have h5 : c 5 = 1 := f3b 1 4 h1 h9
          exact c4 2 1 h2 h3 h4 h5
        · have h7 : c 7 = 0 := f4a 7 1 h8 h9 h10
          have h5 : c 5 = 1 := f3a 5 1 h6 h7
          have h11 : c 11 = 0 := f4d 8 1 h8 h9 h10
          have h1 : c 1 = 1 := f3a 1 5 h6 h11
          have h16 : c 16 = 1 := f3c 6 5 h6 h11
          have h15 : c 15 = 1 := f3c 7 4 h7 h11
          have h13 : c 13 = 0 := f4d 1 4 h1 h5 h9
          have h12 : c 12 = 1 := f3b 11 1 h11 h13
          have h4 : c 4 = 0 := f4a 4 4 h8 h12 h16
          have h18 : c 18 = 1 := f3c 4 7 h4 h11
          exact c4 9 3 h9 h12 h15 h18
  · rcases op_g14_w34_fin2_cases (c 2) with h2 | h2
    · rcases op_g14_w34_fin2_cases (c 8) with h8 | h8
      · have h5 : c 5 = 1 := f3b 2 3 h2 h8
        have h14 : c 14 = 1 := f3c 2 6 h2 h8
        rcases op_g14_w34_fin2_cases (c 3) with h3 | h3
        · have h1 : c 1 = 1 := f3a 1 1 h2 h3
          have h13 : c 13 = 1 := f3c 3 5 h3 h8
          have h9 : c 9 = 0 := f4c 1 4 h1 h5 h13
          have h16 : c 16 = 1 := f3c 2 7 h2 h9
          have h15 : c 15 = 1 := f3c 3 6 h3 h9
          exact c4 13 1 h13 h14 h15 h16
        · have h4 : c 4 = 0 := f4b 3 1 h3 h5 h6
          have h12 : c 12 = 1 := f3c 4 4 h4 h8
          have h9 : c 9 = 0 := f4c 3 3 h3 h6 h12
          have h16 : c 16 = 1 := f3c 2 7 h2 h9
          have h10 : c 10 = 1 := f3c 8 1 h8 h9
          exact c4 10 2 h10 h12 h14 h16
      · rcases op_g14_w34_fin2_cases (c 7) with h7 | h7
        · have h12 : c 12 = 1 := f3c 2 5 h2 h7
          have h10 : c 10 = 0 := f4c 6 2 h6 h8 h12
          have h18 : c 18 = 1 := f3c 2 8 h2 h10
          have h13 : c 13 = 1 := f3c 7 3 h7 h10
          have h3 : c 3 = 0 := f4a 3 5 h8 h13 h18
          have h1 : c 1 = 1 := f3a 1 1 h2 h3
          have h5 : c 5 = 1 := f3b 3 2 h3 h7
          have h11 : c 11 = 1 := f3c 3 4 h3 h7
          have h9 : c 9 = 0 := f4c 1 4 h1 h5 h13
          have h16 : c 16 = 1 := f3c 2 7 h2 h9
          exact c4 1 5 h1 h6 h11 h16
        · have h5 : c 5 = 0 := f4a 5 1 h6 h7 h8
          have h9 : c 9 = 0 := f4d 6 1 h6 h7 h8
          have h1 : c 1 = 1 := f3a 1 4 h5 h9
          have h16 : c 16 = 1 := f3c 2 7 h2 h9
          have h13 : c 13 = 1 := f3c 5 4 h5 h9
          have h11 : c 11 = 0 := f4c 1 5 h1 h6 h16
          have h10 : c 10 = 1 := f3b 9 1 h9 h11
          exact c4 7 3 h7 h10 h13 h16
    · rcases op_g14_w34_fin2_cases (c 8) with h8 | h8
      · rcases op_g14_w34_fin2_cases (c 10) with h10 | h10
        · have h9 : c 9 = 1 := f3b 8 1 h8 h10
          have h12 : c 12 = 1 := f3c 8 2 h8 h10
          have h3 : c 3 = 0 := f4a 3 3 h6 h9 h12
          have h13 : c 13 = 1 := f3c 3 5 h3 h8
          have h17 : c 17 = 1 := f3c 3 7 h3 h10
          have h7 : c 7 = 0 := f4b 2 5 h2 h12 h17
          have h5 : c 5 = 1 := f3b 3 2 h3 h7
          exact c4 5 4 h5 h9 h13 h17
        · have h14 : c 14 = 0 := f4d 2 4 h2 h6 h10
          have h11 : c 11 = 1 := f3b 8 3 h8 h14
          rcases op_g14_w34_fin2_cases (c 9) with h9 | h9
          · have h4 : c 4 = 1 := f3a 4 5 h9 h14
            have h7 : c 7 = 1 := f3a 7 1 h8 h9
            have h1 : c 1 = 0 := f4a 1 3 h4 h7 h10
            have h5 : c 5 = 1 := f3b 1 4 h1 h9
            exact c4 4 1 h4 h5 h6 h7
          · have h12 : c 12 = 0 := f4d 9 1 h9 h10 h11
            have h16 : c 16 = 1 := f3c 8 4 h8 h12
            have h13 : c 13 = 1 := f3b 12 1 h12 h14
            have h1 : c 1 = 0 := f4a 1 5 h6 h11 h16
            have h15 : c 15 = 1 := f3c 1 7 h1 h8
            exact c4 9 2 h9 h11 h13 h15
      · have h4 : c 4 = 0 := f4b 2 2 h2 h6 h8
        rcases op_g14_w34_fin2_cases (c 7) with h7 | h7
        · have h1 : c 1 = 1 := f3a 1 3 h4 h7
          have h10 : c 10 = 1 := f3c 4 3 h4 h7
          have h14 : c 14 = 0 := f4d 2 4 h2 h6 h10
          have h9 : c 9 = 1 := f3b 4 5 h4 h14
          have h12 : c 12 = 0 := f4d 6 2 h6 h8 h10
          have h13 : c 13 = 1 := f3b 12 1 h12 h14
          have h16 : c 16 = 1 := f3c 12 2 h12 h14
          have h5 : c 5 = 0 := f4b 1 4 h1 h9 h13
          have h3 : c 3 = 1 := f3a 3 1 h4 h5
          have h11 : c 11 = 0 := f4c 1 5 h1 h6 h16
          have h18 : c 18 = 1 := f3c 4 7 h4 h11
          exact c4 3 5 h3 h8 h13 h18
        · have h5 : c 5 = 0 := f4a 5 1 h6 h7 h8
          have h9 : c 9 = 0 := f4d 6 1 h6 h7 h8
          have h14 : c 14 = 1 := f3c 4 5 h4 h9
          have h13 : c 13 = 1 := f3c 5 4 h5 h9
          have h10 : c 10 = 0 := f4c 2 4 h2 h6 h14
          have h16 : c 16 = 1 := f3c 4 6 h4 h10
          have h15 : c 15 = 1 := f3c 5 5 h5 h10
          exact c4 13 1 h13 h14 h15 h16

private def op_g14_w34_col17 (x : ℕ) : Fin 2 :=
  if (x - 1) % 7 = 3 ∨ (x - 1) % 7 = 4 ∨ (x - 1) % 7 = 6 then 0 else 1

private lemma op_g14_w34_col17_no_ap3 :
    ∀ a d : Fin 18, 1 ≤ a.1 → 0 < d.1 → a.1 + 2 * d.1 ≤ 17 →
      ¬ (op_g14_w34_col17 a.1 = 0 ∧ op_g14_w34_col17 (a.1 + d.1) = 0 ∧
         op_g14_w34_col17 (a.1 + 2 * d.1) = 0) := by
  decide

private lemma op_g14_w34_col17_no_ap4 :
    ∀ a d : Fin 18, 1 ≤ a.1 → 0 < d.1 → a.1 + 3 * d.1 ≤ 17 →
      ¬ (op_g14_w34_col17 a.1 = 1 ∧ op_g14_w34_col17 (a.1 + d.1) = 1 ∧
         op_g14_w34_col17 (a.1 + 2 * d.1) = 1 ∧ op_g14_w34_col17 (a.1 + 3 * d.1) = 1) := by
  decide

private lemma op_g14_w34_not_mem_lt_18 {N : ℕ} (hN : N < 18) :
    N ∉ mixedMonoAPGuaranteeSet 3 4 := by
  intro hmem
  rcases hmem (fun x => op_g14_w34_col17 x.1) with h0 | h1
  · obtain ⟨a, d, ha, hd, hhi, hcol⟩ := op_g14_w34_ap_extract (by omega) op_g14_w34_col17 0 h0
    have hhi17 : a + 2 * d ≤ 17 := by omega
    exact op_g14_w34_col17_no_ap3 ⟨a, by omega⟩ ⟨d, by omega⟩ ha hd hhi17
      ⟨by simpa using hcol 0 (by omega),
       by simpa using hcol 1 (by omega),
       by simpa using hcol 2 (by omega)⟩
  · obtain ⟨a, d, ha, hd, hhi, hcol⟩ := op_g14_w34_ap_extract (by omega) op_g14_w34_col17 1 h1
    have hhi17 : a + 3 * d ≤ 17 := by omega
    exact op_g14_w34_col17_no_ap4 ⟨a, by omega⟩ ⟨d, by omega⟩ ha hd hhi17
      ⟨by simpa using hcol 0 (by omega),
       by simpa using hcol 1 (by omega),
       by simpa using hcol 2 (by omega),
       by simpa using hcol 3 (by omega)⟩

theorem W_3_4 : W 3 4 = 18 := by
  change sInf (mixedMonoAPGuaranteeSet 3 4) = 18
  apply le_antisymm
  · exact Nat.sInf_le op_g14_w34_mem_18
  · refine le_csInf ⟨18, op_g14_w34_mem_18⟩ ?_
    intro N hN
    by_contra hlt
    exact op_g14_w34_not_mem_lt_18 (by omega) hN

end OpenProofs.Green14
