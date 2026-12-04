import FormalConjectures.ErdosProblems.«633»
import OpenProofs.Results.Erdos.P633_IsCuttable_sq

/-!
# `Erdos633.IsSimiliCuttable.of_ne_zero_two_three_five`

Upstream: `Erdos633.IsSimiliCuttable.of_ne_zero_two_three_five` (category research solved), `FormalConjectures/ErdosProblems/633.lean` line 110.
Proof idea: Prove the stronger statement `IsSimiliCuttableTo n T` (every piece is similar to `T`
itself) for all `n ∉ {0, 2, 3, 5}`. Reusing the `k × k` congruent tiling `piece633` from
`P633_IsCuttable_sq`:
- `n = 1` is trivial;
- `n = 2 * k` (`k ≥ 2`, in particular `n = 4, 6, 8`) merges the `(k - 1)^2` inner tiles of the
  `k × k` grid (`s + t ≤ (k - 1)/k`) into one homothetic copy of `T` of scale `(k - 1)/k`,
  keeping the `2k - 1` strip tiles along `(k - 1)/k ≤ s + t ≤ 1`;
- `n → n + 3` (`n ≥ 1`) replaces one piece `T₀` with its `2 × 2 = 4` similar sub-triangles.
Since `{1, 6, 8}` covers all residue classes mod 3, strong induction closes every `n ∉ {0, 2, 3, 5}`.
-/

open Affine
open scoped Congruent EuclideanGeometry Similar NNReal
open Erdos633

namespace OpenProofs.Erdos633

private def IsSimiliCuttableTo (n : ℕ) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i, (Ts i).points ∼ T.points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

private lemma isSimiliCuttable_of_to {n : ℕ} {T : Triangle ℝ ℝ²}
    (h : IsSimiliCuttableTo n T) : IsSimiliCuttable n T := by
  obtain ⟨Ts, hsim, hdisj, hunion⟩ := h
  exact ⟨Ts, fun i j => (hsim i).trans (hsim j).symm, hdisj, hunion⟩

private lemma mem_interior_of_coord633 {T : Triangle ℝ ℝ²} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) : coord633 T s t ∈ T.interior := by
  have hsum : ∑ i, ![1 - s - t, s, t] i = 1 := by simp [Fin.sum_univ_three]; ring
  refine ⟨![1 - s - t, s, t], hsum, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, coord633_sum]

private lemma similar_opHom633 (T : Triangle ℝ ℝ²) {r : ℝ} (hr : r ≠ 0) (c : ℝ²) :
    (T.map (opHom633 r c) (opHom633_injective hr c)).points ∼ T.points := by
  rw [similar_iff_exists_dist_eq]
  refine ⟨⟨|r|, abs_nonneg r⟩, ?_, fun i j => ?_⟩
  · intro h
    exact hr (abs_eq_zero.mp (congrArg NNReal.toReal h))
  · change dist (opHom633 r c (T.points i)) (opHom633 r c (T.points j)) =
      |r| * dist (T.points i) (T.points j)
    exact dist_opHom633 r c (T.points i) (T.points j)

private lemma similar_piece633 (T : Triangle ℝ ℝ²) {k : ℕ} (hk : k ≠ 0) (p : Fin k × Fin k) :
    (T.map (piece633 T k p) (piece633_injective hk p)).points ∼ T.points := by
  rw [similar_iff_exists_dist_eq]
  refine ⟨⟨1 / k, by positivity⟩, ?_, fun i j => ?_⟩
  · intro h
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    exact one_div_ne_zero hk' (congrArg NNReal.toReal h)
  · change dist (piece633 T k p (T.points i)) (piece633 T k p (T.points j)) =
      (1 / (k : ℝ)) * dist (T.points i) (T.points j)
    exact dist_piece633 T k p (T.points i) (T.points j)

private lemma piece633_interior_subset {T : Triangle ℝ ℝ²} {k : ℕ} (hk : k ≠ 0)
    (p : Fin k × Fin k) : piece633 T k p '' T.interior ⊆ T.interior := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := coord633_of_mem_interior hy
  have hi : ((p.1 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast p.1.isLt
  have hj : ((p.2 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast p.2.isLt
  by_cases h : (p.1 : ℕ) + (p.2 : ℕ) < k
  · rw [piece633_up hk h]
    refine mem_interior_of_coord633 (by positivity) (by positivity) ?_
    rw [← add_div, div_lt_one hk0]
    have : ((p.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · rw [piece633_down hk h]
    refine mem_interior_of_coord633 (div_pos (by linarith) hk0) (div_pos (by linarith) hk0) ?_
    rw [← add_div, div_lt_one hk0]
    have : (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ) := by exact_mod_cast not_lt.mp h
    linarith

private lemma isSimiliCuttableTo_one (T : Triangle ℝ ℝ²) : IsSimiliCuttableTo 1 T := by
  refine ⟨fun _ => T, fun _ => Similar.refl _, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  exact Set.iUnion_const T.closedInterior

private lemma isSimiliCuttableTo_add_three {n : ℕ} {T : Triangle ℝ ℝ²}
    (hn : 0 < n) (h : IsSimiliCuttableTo n T) : IsSimiliCuttableTo (n + 3) T := by
  obtain ⟨Ts, hsim, hdisj, hunion⟩ := h
  let T₀ : Triangle ℝ ℝ² := Ts ⟨0, hn⟩
  let e4 : Fin 4 ≃ Fin 2 × Fin 2 :=
    (finCongr (by decide : 4 = 2 * 2)).trans finProdFinEquiv.symm
  let sub : Fin 4 → Triangle ℝ ℝ² :=
    fun q => T₀.map (piece633 T₀ 2 (e4 q)) (piece633_injective (by decide) _)
  let Ts' : Fin (n + 3) → Triangle ℝ ℝ² := fun i =>
    if hi : i.val < 4 then sub ⟨i.val, hi⟩ else Ts ⟨i.val - 3, by omega⟩
  have hsub_sim : ∀ q : Fin 4, (sub q).points ∼ T.points := fun q =>
    (similar_piece633 T₀ (by decide) (e4 q)).trans (hsim ⟨0, hn⟩)
  have hsub_int : ∀ q : Fin 4, (sub q).interior ⊆ T₀.interior := by
    intro q
    simp only [sub, Simplex.interior_map]
    exact piece633_interior_subset (by decide) (e4 q)
  have hsub_disj : Pairwise (fun q₁ q₂ : Fin 4 => Disjoint (sub q₁).interior (sub q₂).interior) := by
    intro q₁ q₂ hne
    simp only [sub, Simplex.interior_map]
    exact disjoint_pieces633 (by decide) (e4.injective.ne hne)
  have hsub_union : ⋃ q : Fin 4, (sub q).closedInterior = T₀.closedInterior := by
    simp only [sub, Simplex.closedInterior_map]
    rw [e4.surjective.iUnion_comp (fun p => piece633 T₀ 2 p '' T₀.closedInterior)]
    exact union_pieces633 (by decide)
  refine ⟨Ts', ?_, ?_, ?_⟩
  · intro i
    dsimp [Ts']
    split_ifs
    · exact hsub_sim _
    · exact hsim _
  · intro i j hij
    dsimp [Ts']
    split_ifs with hi hj hj
    · exact hsub_disj (fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    · have h0j : (⟨0, hn⟩ : Fin n) ≠ ⟨j.val - 3, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      exact (hdisj h0j).mono_left (hsub_int _)
    · have hi0 : (⟨i.val - 3, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      exact (hdisj hi0).mono_right (hsub_int _)
    · have hne : (⟨i.val - 3, by omega⟩ : Fin n) ≠ ⟨j.val - 3, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; exact hij (Fin.ext (by omega))
      exact hdisj hne
  · apply Set.Subset.antisymm
    · rw [Set.iUnion_subset_iff]
      intro i
      dsimp [Ts']
      split_ifs with hi
      · have h1 : (sub ⟨i.val, hi⟩).closedInterior ⊆ T₀.closedInterior := by
          rw [← hsub_union]
          exact Set.subset_iUnion (fun q => (sub q).closedInterior) ⟨i.val, hi⟩
        exact h1.trans (by
          rw [← hunion]
          exact Set.subset_iUnion (fun q => (Ts q).closedInterior) ⟨0, hn⟩)
      · rw [← hunion]
        exact Set.subset_iUnion (fun q => (Ts q).closedInterior) ⟨i.val - 3, by omega⟩
    · intro x hx
      rw [← hunion, Set.mem_iUnion] at hx
      obtain ⟨j, hj⟩ := hx
      rw [Set.mem_iUnion]
      by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj0
        rw [hjeq, ← hsub_union, Set.mem_iUnion] at hj
        obtain ⟨q, hq⟩ := hj
        refine ⟨⟨q.val, by omega⟩, ?_⟩
        dsimp [Ts']
        rw [dif_pos q.isLt]
        exact hq
      · refine ⟨⟨j.val + 3, by omega⟩, ?_⟩
        dsimp [Ts']
        rw [dif_neg (by omega)]
        have hjeq : (⟨j.val + 3 - 3, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rwa [hjeq]

private noncomputable def bigHom633 (T : Triangle ℝ ℝ²) (k : ℕ) : ℝ² →ᵃ[ℝ] ℝ² :=
  opHom633 (((k - 1 : ℕ) : ℝ) / k) (T.points 0 - (((k - 1 : ℕ) : ℝ) / k) • T.points 0)

private lemma bigHom633_coord (T : Triangle ℝ ℝ²) (k : ℕ) (s t : ℝ) :
    bigHom633 T k (coord633 T s t) =
      coord633 T ((((k - 1 : ℕ) : ℝ) / k) * s) ((((k - 1 : ℕ) : ℝ) / k) * t) := by
  simp only [bigHom633, opHom633_apply, coord633]
  simp only [smul_add, smul_sub, smul_smul]
  exact by module

private lemma isSimiliCuttableTo_two_mul (T : Triangle ℝ ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    IsSimiliCuttableTo (2 * k) T := by
  have hk0 : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / k := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    positivity
  have hr_le1 : ((k - 1 : ℕ) : ℝ) / k ≤ 1 := by
    rw [div_le_one hk_pos]
    exact_mod_cast (by omega : k - 1 ≤ k)
  let bigT : Triangle ℝ ℝ² :=
    T.map (bigHom633 T k) (opHom633_injective hr_pos.ne' _)
  have hbigT_int : bigT.interior = bigHom633 T k '' T.interior :=
    Simplex.interior_map T (opHom633_injective hr_pos.ne' _)
  have hbigT_closed : bigT.closedInterior = bigHom633 T k '' T.closedInterior :=
    Simplex.closedInterior_map T (opHom633_injective hr_pos.ne' _)
  let stripPair (m : Fin (2 * k)) (hm : 0 < m.val) : Fin k × Fin k :=
    if h : m.val ≤ k then
      (⟨m.val - 1, by omega⟩, ⟨k - m.val, by omega⟩)
    else
      (⟨m.val - k, by omega⟩, ⟨2 * k - m.val, by omega⟩)
  let Ts : Fin (2 * k) → Triangle ℝ ℝ² := fun m =>
    if hm : m.val = 0 then bigT
    else T.map (piece633 T k (stripPair m (by omega))) (piece633_injective hk0 _)
  have hTs_zero : Ts ⟨0, by omega⟩ = bigT := by
    dsimp only [Ts]
    exact dif_pos rfl
  have hTs_pos : ∀ (m : Fin (2 * k)) (hm : 0 < m.val),
      Ts m = T.map (piece633 T k (stripPair m hm)) (piece633_injective hk0 _) := by
    intro m hm
    dsimp only [Ts]
    exact dif_neg (Nat.ne_of_gt hm)
  have hbig_int : ∀ x ∈ bigT.interior,
      ∃ s t, coord633 T s t = x ∧ s + t < ((k - 1 : ℕ) : ℝ) / k := by
    intro x hx
    rw [hbigT_int] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := coord633_of_mem_interior hy
    rw [bigHom633_coord]
    refine ⟨_, _, rfl, ?_⟩
    nlinarith
  have hstrip_int : ∀ (m : Fin (2 * k)) (hm : 0 < m.val) x,
      x ∈ (T.map (piece633 T k (stripPair m hm)) (piece633_injective hk0 _)).interior →
      ∃ s t, coord633 T s t = x ∧ ((k - 1 : ℕ) : ℝ) / k < s + t := by
    intro m hm x hx
    simp only [Simplex.interior_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := coord633_of_mem_interior hy
    dsimp [stripPair]
    split_ifs with hle
    · have hlt : (m.val - 1) + (k - m.val) < k := by omega
      rw [piece633_up hk0 hlt]
      refine ⟨_, _, rfl, ?_⟩
      rw [← add_div, div_lt_div_iff_of_pos_right hk_pos]
      have heq : ((m.val - 1 : ℕ) : ℝ) + ((k - m.val : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (m.val - 1) + (k - m.val) = k - 1)
      linarith
    · have hge : ¬ ((m.val - k) + (2 * k - m.val) < k) := by omega
      rw [piece633_down hk0 hge]
      refine ⟨_, _, rfl, ?_⟩
      rw [← add_div, div_lt_div_iff_of_pos_right hk_pos]
      have heq : ((m.val - k : ℕ) : ℝ) + ((2 * k - m.val : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast (by omega : (m.val - k) + (2 * k - m.val) = k)
      have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast (by omega : (k - 1) + 1 = k)
      linarith
  have hstrip_inj : ∀ (m₁ m₂ : Fin (2 * k)) (h1 : 0 < m₁.val) (h2 : 0 < m₂.val),
      stripPair m₁ h1 = stripPair m₂ h2 → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 heq
    dsimp [stripPair] at heq
    split_ifs at heq with c1 c2 c2
    · have := congrArg (fun p : Fin k × Fin k => p.1.val) heq; dsimp at this; exact Fin.ext (by omega)
    · have hsum := congrArg (fun p : Fin k × Fin k => p.1.val + p.2.val) heq; dsimp at hsum; omega
    · have hsum := congrArg (fun p : Fin k × Fin k => p.1.val + p.2.val) heq; dsimp at hsum; omega
    · have := congrArg (fun p : Fin k × Fin k => p.1.val) heq; dsimp at this; exact Fin.ext (by omega)
  refine ⟨Ts, ?_, ?_, ?_⟩
  · intro m
    dsimp [Ts]
    split_ifs
    · exact similar_opHom633 T hr_pos.ne' _
    · exact similar_piece633 T hk0 _
  · intro m₁ m₂ hne
    dsimp [Ts]
    split_ifs with c1 c2 c2
    · exact absurd (Fin.ext (c1.trans c2.symm)) hne
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨s1, t1, h1, hlt⟩ := hbig_int x hx1
      obtain ⟨s2, t2, h2, hgt⟩ := hstrip_int m₂ (by omega) x hx2
      obtain ⟨rfl, rfl⟩ := coord633_inj (h1.trans h2.symm)
      linarith
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨s1, t1, h1, hgt⟩ := hstrip_int m₁ (by omega) x hx1
      obtain ⟨s2, t2, h2, hlt⟩ := hbig_int x hx2
      obtain ⟨rfl, rfl⟩ := coord633_inj (h1.trans h2.symm)
      linarith
    · simp only [Simplex.interior_map]
      exact disjoint_pieces633 hk0 fun heq => hne (hstrip_inj m₁ m₂ (by omega) (by omega) heq)
  · apply Set.Subset.antisymm
    · rw [Set.iUnion_subset_iff]
      intro m
      dsimp [Ts]
      split_ifs with hm
      · rintro x hx
        rw [hbigT_closed] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := mem_closedInterior_iff633.mp hy
        rw [bigHom633_coord, mem_closedInterior_iff633]
        refine ⟨_, _, by positivity, by positivity, ?_, rfl⟩
        nlinarith
      · simp only [Simplex.closedInterior_map]
        conv_rhs => rw [← union_pieces633 (T := T) hk0]
        exact Set.subset_iUnion (fun p => piece633 T k p '' T.closedInterior) (stripPair m (by omega))
    · intro x hx
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := mem_closedInterior_iff633.mp hx
      rw [Set.mem_iUnion]
      by_cases hle : s + t ≤ ((k - 1 : ℕ) : ℝ) / k
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hTs_zero, hbigT_closed]
        let r : ℝ := ((k - 1 : ℕ) : ℝ) / k
        refine ⟨coord633 T (s / r) (t / r), mem_closedInterior_iff633.mpr ⟨s / r, t / r,
          div_nonneg hs hr_pos.le, div_nonneg ht hr_pos.le, ?_, rfl⟩, ?_⟩
        · rw [← add_div, div_le_one hr_pos]
          exact hle
        · rw [bigHom633_coord]
          dsimp [r]
          rw [mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hr_pos.ne']
      · push_neg at hle
        have hx' : coord633 T s t ∈ ⋃ p : Fin k × Fin k, piece633 T k p '' T.closedInterior := by
          rw [union_pieces633 hk0]
          exact hx
        rw [Set.mem_iUnion] at hx'
        obtain ⟨p, hp⟩ := hx'
        obtain ⟨y, hy, hyx⟩ := hp
        obtain ⟨s', t', hs', ht', hst', rfl⟩ := mem_closedInterior_iff633.mp hy
        by_cases hup : (p.1 : ℕ) + (p.2 : ℕ) < k
        · rw [piece633_up hk0 hup] at hyx
          obtain ⟨e1, e2⟩ := coord633_inj hyx
          have hsum_gt : ((k - 1 : ℕ) : ℝ) < ((p.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ) + s' + t' := by
            have := (div_lt_div_iff_of_pos_right hk_pos).mp (show ((k - 1 : ℕ) : ℝ) / k <
              (((p.1 : ℕ) : ℝ) + s' + (((p.2 : ℕ) : ℝ) + t')) / k by rw [add_div, e1, e2]; exact hle)
            linarith
          have hsum_nat : (p.1 : ℕ) + (p.2 : ℕ) = k - 1 := by
            have h1 : ((k - 1 : ℕ) : ℝ) < ((p.1.val + p.2.val + 1 : ℕ) : ℝ) := by
              push_cast; linarith
            have h2 : k - 1 < p.1.val + p.2.val + 1 := by exact_mod_cast h1
            omega
          let m : Fin (2 * k) := ⟨p.1.val + 1, by omega⟩
          refine ⟨m, ?_⟩
          rw [hTs_pos m (by dsimp [m]; omega), Simplex.closedInterior_map]
          have hpair : stripPair m (by dsimp [m]; omega) = p := by
            dsimp [stripPair, m]
            rw [dif_pos (by omega)]
            ext <;> dsimp <;> omega
          rw [hpair]
          exact ⟨coord633 T s' t', hy, by rw [piece633_up hk0 hup]; exact hyx⟩
        · rw [piece633_down hk0 hup] at hyx
          obtain ⟨e1, e2⟩ := coord633_inj hyx
          have hsum_gt : ((k - 1 : ℕ) : ℝ) <
              2 * (k : ℝ) - ((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) - s' - t' := by
            have := (div_lt_div_iff_of_pos_right hk_pos).mp (show ((k - 1 : ℕ) : ℝ) / k <
              ((k : ℝ) - ((p.1 : ℕ) : ℝ) - s' + ((k : ℝ) - ((p.2 : ℕ) : ℝ) - t')) / k by
                rw [add_div, e1, e2]; exact hle)
            linarith
          have hsum_nat : (p.1 : ℕ) + (p.2 : ℕ) = k := by
            have h1 : ((k - 1 : ℕ) : ℝ) + ((p.1.val + p.2.val : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) := by
              push_cast; linarith
            have h2 : (k - 1) + (p.1.val + p.2.val) < 2 * k := by exact_mod_cast h1
            omega
          have hp1_pos : 0 < p.1.val := by omega
          let m : Fin (2 * k) := ⟨k + p.1.val, by omega⟩
          refine ⟨m, ?_⟩
          rw [hTs_pos m (by dsimp [m]; omega), Simplex.closedInterior_map]
          have hpair : stripPair m (by dsimp [m]; omega) = p := by
            dsimp [stripPair, m]
            rw [dif_neg (by omega)]
            ext <;> dsimp <;> omega
          rw [hpair]
          exact ⟨coord633 T s' t', hy, by rw [piece633_down hk0 hup]; exact hyx⟩

private lemma isSimiliCuttableTo_of_ne (T : Triangle ℝ ℝ²) :
    ∀ n : ℕ, n ≠ 0 → n ≠ 2 → n ≠ 3 → n ≠ 5 → IsSimiliCuttableTo n T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h0 h2 h3 h5
    by_cases hlt : n < 9
    · interval_cases n
      · exact absurd rfl h0
      · exact isSimiliCuttableTo_one T
      · exact absurd rfl h2
      · exact absurd rfl h3
      · exact isSimiliCuttableTo_two_mul T (k := 2) (by omega)
      · exact absurd rfl h5
      · exact isSimiliCuttableTo_two_mul T (k := 3) (by omega)
      · exact isSimiliCuttableTo_add_three (by omega) (isSimiliCuttableTo_two_mul T (k := 2) (by omega))
      · exact isSimiliCuttableTo_two_mul T (k := 4) (by omega)
    · have hprev := ih (n - 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      have heq : n - 3 + 3 = n := by omega
      rw [← heq]
      exact isSimiliCuttableTo_add_three (by omega) hprev

variable {n : ℕ} {T : Triangle ℝ ℝ²}

theorem IsSimiliCuttable.of_ne_zero_two_three_five (hn₀ : n ≠ 0) (hn₂ : n ≠ 2) (hn₃ : n ≠ 3)
    (hn₅ : n ≠ 5) : IsSimiliCuttable n T :=
  isSimiliCuttable_of_to (isSimiliCuttableTo_of_ne T n hn₀ hn₂ hn₃ hn₅)

end OpenProofs.Erdos633
