import FormalConjectures.ErdosProblems.«36»

/-!
# `Erdos36.minimum_overlap.variants.lower.swierczkowski_1958`

Upstream: `Erdos36.minimum_overlap.variants.lower.swierczkowski_1958` (category research solved), `FormalConjectures/ErdosProblems/36.lean` line 293.
Proof idea: For any balanced partition `(A, B)` of `{1, ..., 2n}` (`n ≥ 1`) with maximum overlap
`M = MaxOverlap A B`, we bound the centered second moment `∑ k, (k - d)^2 * Overlap A B k` (with
`d = (∑ a ∈ A, a - ∑ b ∈ B, b) / n`) from above by `(2 / 3) * n^4` via exact sum-of-squares
identities, and from below using `Overlap A B k ≤ M` and a truncation radius `R = n^2 / (2 * M)`
by `R^2 * n^2 - M * ((4 / 3) * R^3 + 3 * R^2)`. Comparing the two bounds yields
`n^2 ≤ 8 * M^2 + 9 * M`, which implies `MinOverlapQuotient n ≥ 33 / 100` for all `n ≥ 100`.
Together with `MinOverlapQuotient n ≤ 1`, this gives `33 / 100 ≤ atTop.liminf MinOverlapQuotient`,
strictly beating `(4 - √6) / 5`.
-/

open scoped Topology
open Filter
open Erdos36

namespace OpenProofs.Erdos36

private lemma overlap_le_card_left_aux (A B : Finset ℤ) (k : ℤ) :
    Overlap A B k ≤ A.card := by
  change ((A.product B).filter (fun (a, b) => a - b = k)).card ≤ A.card
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · rcases p with ⟨pa, pb⟩
    rcases q with ⟨qa, qb⟩
    obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    simp only at hpk hqk h
    exact Prod.ext h (by omega)

private lemma bddAbove_range_overlap_aux (A B : Finset ℤ) :
    BddAbove (Set.range (Overlap A B)) := by
  refine ⟨A.card, ?_⟩
  rintro x ⟨k, rfl⟩
  exact overlap_le_card_left_aux A B k

private lemma maxOverlap_le_card_left_aux (A B : Finset ℤ) :
    MaxOverlap A B ≤ A.card := by
  change iSup (Overlap A B) ≤ A.card
  exact ciSup_le fun k => overlap_le_card_left_aux A B k

private lemma overlap_le_maxOverlap_aux (A B : Finset ℤ) (k : ℤ) :
    Overlap A B k ≤ MaxOverlap A B := by
  change Overlap A B k ≤ iSup (Overlap A B)
  exact le_ciSup (bddAbove_range_overlap_aux A B) k

private lemma one_le_maxOverlap_of_nonempty_aux {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) : 1 ≤ MaxOverlap A B := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine le_trans ?_ (overlap_le_maxOverlap_aux A B (a - b))
  change 1 ≤ ((A.product B).filter (fun (x, y) => x - y = a - b)).card
  exact Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩

private lemma sum_mul_overlap_aux (A B K : Finset ℤ)
    (hK : ∀ a ∈ A, ∀ b ∈ B, a - b ∈ K) (f : ℤ → ℝ) :
    ∑ k ∈ K, f k * (Overlap A B k : ℝ) = ∑ a ∈ A, ∑ b ∈ B, f (a - b) := by
  have hterm (k : ℤ) :
      f k * (Overlap A B k : ℝ) =
        ∑ p ∈ (A ×ˢ B).filter (fun p : ℤ × ℤ => p.1 - p.2 = k), f (p.1 - p.2) := by
    have hcongr :
        ∑ p ∈ (A ×ˢ B).filter (fun p : ℤ × ℤ => p.1 - p.2 = k), f (p.1 - p.2) =
          ∑ _p ∈ (A ×ˢ B).filter (fun p : ℤ × ℤ => p.1 - p.2 = k), f k := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
  calc
    ∑ k ∈ K, f k * (Overlap A B k : ℝ)
        = ∑ k ∈ K, ∑ p ∈ (A ×ˢ B).filter (fun p : ℤ × ℤ => p.1 - p.2 = k), f (p.1 - p.2) :=
          Finset.sum_congr rfl fun k _ => hterm k
    _ = ∑ p ∈ A ×ˢ B, f (p.1 - p.2) := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) (fun p : ℤ × ℤ => f (p.1 - p.2))
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          exact hK p.1 ha p.2 hb
    _ = ∑ a ∈ A, ∑ b ∈ B, f (a - b) := by
          rw [Finset.sum_product]

private lemma sum_Icc_one_int_aux (m : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (m : ℤ), (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hins : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

private lemma sum_Icc_one_int_sq_aux (m : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (m : ℤ), (j : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hins : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

private lemma sum_range_sq_aux (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_max_sub_sq_le_aux (K : Finset ℤ) (d R : ℝ) (hR : 0 < R) :
    ∑ k ∈ K, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 ≤ (4 / 3) * R ^ 3 + 3 * R ^ 2 := by
  let c : ℤ := ⌊d⌋
  let m : ℕ := ⌊R⌋₊
  have hc_le : (c : ℝ) ≤ d := Int.floor_le d
  have hd_lt : d < (c : ℝ) + 1 := Int.lt_floor_add_one d
  have hm_le : (m : ℝ) ≤ R := Nat.floor_le hR.le
  have hR_lt : R < (m : ℝ) + 1 := Nat.lt_floor_add_one R
  let S : Finset ℤ := K.filter fun k => 0 < R ^ 2 - ((k : ℝ) - d) ^ 2
  let U₁ : Finset ℤ := (Finset.range (m + 1)).image (fun j : ℕ => c + 1 + (j : ℤ))
  let U₂ : Finset ℤ := (Finset.range (m + 1)).image (fun j : ℕ => c - (j : ℤ))
  have hS_eq :
      ∑ k ∈ K, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 =
        ∑ k ∈ S, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro k _ hne
    by_contra hle
    exact hne (max_eq_right (le_of_not_gt hle))
  have hsub : S ⊆ U₁ ∪ U₂ := by
    intro k hk
    have hpos : 0 < R ^ 2 - ((k : ℝ) - d) ^ 2 := (Finset.mem_filter.mp hk).2
    have hlt1 : (k : ℝ) - d < R := by nlinarith
    have hlt2 : d - (k : ℝ) < R := by nlinarith
    by_cases hkc : c + 1 ≤ k
    · refine Finset.mem_union_left U₂ (Finset.mem_image.mpr ⟨(k - (c + 1)).toNat, ?_, ?_⟩)
      · rw [Finset.mem_range]
        have h1 : (((k - (c + 1)).toNat : ℕ) : ℤ) = k - (c + 1) := Int.toNat_of_nonneg (by omega)
        have h2 : (((k - (c + 1)).toNat : ℕ) : ℝ) = (k : ℝ) - ((c : ℝ) + 1) := by
          calc (((k - (c + 1)).toNat : ℕ) : ℝ)
              = ((((k - (c + 1)).toNat : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]
            _ = ((k - (c + 1) : ℤ) : ℝ) := by rw [h1]
            _ = (k : ℝ) - ((c : ℝ) + 1) := by push_cast; rfl
        have hcast : (((k - (c + 1)).toNat : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_lt.mp hcast
      · have h1 : (((k - (c + 1)).toNat : ℕ) : ℤ) = k - (c + 1) := Int.toNat_of_nonneg (by omega)
        omega
    · refine Finset.mem_union_right U₁ (Finset.mem_image.mpr ⟨(c - k).toNat, ?_, ?_⟩)
      · rw [Finset.mem_range]
        have h1 : (((c - k).toNat : ℕ) : ℤ) = c - k := Int.toNat_of_nonneg (by omega)
        have h2 : (((c - k).toNat : ℕ) : ℝ) = (c : ℝ) - (k : ℝ) := by
          calc (((c - k).toNat : ℕ) : ℝ)
              = ((((c - k).toNat : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]
            _ = ((c - k : ℤ) : ℝ) := by rw [h1]
            _ = (c : ℝ) - (k : ℝ) := by push_cast; rfl
        have hcast : (((c - k).toNat : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_lt.mp hcast
      · have h1 : (((c - k).toNat : ℕ) : ℤ) = c - k := Int.toNat_of_nonneg (by omega)
        omega
  have hdisjU : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨j2, _, h⟩
    omega
  have hU1 : ∑ k ∈ U₁, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 ≤
      ∑ j ∈ Finset.range (m + 1), (R ^ 2 - (j : ℝ) ^ 2) := by
    rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjm : (j : ℝ) ≤ (m : ℝ) := by
      have : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact_mod_cast this
    have hcast : ((c + 1 + (j : ℤ) : ℤ) : ℝ) = (c : ℝ) + 1 + (j : ℝ) := by push_cast; rfl
    rw [hcast]
    refine max_le ?_ ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hU2 : ∑ k ∈ U₂, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 ≤
      ∑ j ∈ Finset.range (m + 1), (R ^ 2 - (j : ℝ) ^ 2) := by
    rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjm : (j : ℝ) ≤ (m : ℝ) := by
      have : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact_mod_cast this
    have hcast : ((c - (j : ℤ) : ℤ) : ℝ) = (c : ℝ) - (j : ℝ) := by push_cast; rfl
    rw [hcast]
    refine max_le ?_ ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hsum_range :
      ∑ j ∈ Finset.range (m + 1), (R ^ 2 - (j : ℝ) ^ 2) =
        ((m : ℝ) + 1) * R ^ 2 - (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sum_range_sq_aux]
    push_cast
    ring
  have hpoly :
      2 * (((m : ℝ) + 1) * R ^ 2 - (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) ≤
        (4 / 3) * R ^ 3 + 3 * R ^ 2 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hθ : (0 : ℝ) ≤ R - (m : ℝ) := sub_nonneg.mpr hm_le
    have hdiff :
        (4 / 3) * R ^ 3 + 3 * R ^ 2 -
          2 * (((m : ℝ) + 1) * R ^ 2 - (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) =
        2 * (m : ℝ) ^ 2 + (2 * (R - (m : ℝ)) ^ 2 + 2 * (R - (m : ℝ)) + 1 / 3) * (m : ℝ) +
          (4 / 3) * (R - (m : ℝ)) ^ 3 + (R - (m : ℝ)) ^ 2 := by
      ring
    have hnn :
        0 ≤ 2 * (m : ℝ) ^ 2 + (2 * (R - (m : ℝ)) ^ 2 + 2 * (R - (m : ℝ)) + 1 / 3) * (m : ℝ) +
          (4 / 3) * (R - (m : ℝ)) ^ 3 + (R - (m : ℝ)) ^ 2 := by
      positivity
    linarith
  calc
    ∑ k ∈ K, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0
        = ∑ k ∈ S, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 := hS_eq
    _ ≤ ∑ k ∈ U₁ ∪ U₂, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
    _ = (∑ k ∈ U₁, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0) +
          (∑ k ∈ U₂, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0) := Finset.sum_union hdisjU
    _ ≤ 2 * ∑ j ∈ Finset.range (m + 1), (R ^ 2 - (j : ℝ) ^ 2) := by linarith
    _ ≤ (4 / 3) * R ^ 3 + 3 * R ^ 2 := by rw [hsum_range]; exact hpoly

private lemma partition_cards_aux {n : ℕ} {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hcard : A.card = B.card) : A.card = n ∧ B.card = n := by
  have hcardsum : A.card + B.card = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Int.card_Icc]
    omega
  omega

private lemma partition_maxOverlap_quad_aux {n : ℕ} (hn : 1 ≤ n) (A B : Finset ℤ)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hcard : A.card = B.card) :
    (n : ℝ) ^ 2 ≤ 8 * (MaxOverlap A B : ℝ) ^ 2 + 9 * (MaxOverlap A B : ℝ) := by
  obtain ⟨hAcard, hBcard⟩ := partition_cards_aux hdisj hunion hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let K : Finset ℤ := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  have hK : ∀ a ∈ A, ∀ b ∈ B, a - b ∈ K := by
    intro a ha b hb
    have ha' : a ∈ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.mem_union_left B ha
    have hb' : b ∈ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.mem_union_right A hb
    simp only [Finset.mem_Icc] at ha' hb'
    simp only [K, Finset.mem_Icc]
    omega
  let SA : ℝ := ∑ a ∈ A, (a : ℝ)
  let SB : ℝ := ∑ b ∈ B, (b : ℝ)
  let SA2 : ℝ := ∑ a ∈ A, (a : ℝ) ^ 2
  let SB2 : ℝ := ∑ b ∈ B, (b : ℝ) ^ 2
  let d : ℝ := (SA - SB) / (n : ℝ)
  have hnd : (n : ℝ) * d = SA - SB := mul_div_cancel₀ _ hn_pos.ne'
  have hsum_overlaps : ∑ k ∈ K, (Overlap A B k : ℝ) = (n : ℝ) ^ 2 := by
    have h := sum_mul_overlap_aux A B K hK (fun _ => (1 : ℝ))
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hAcard, hBcard] at h
    linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have hsum1 : SA + SB = (n : ℝ) * (2 * (n : ℝ) + 1) := by
    have h1 : SA + SB = ∑ j ∈ Finset.Icc (1 : ℤ) ((2 * n : ℕ) : ℤ), (j : ℝ) := by
      dsimp only [SA, SB]
      rw [← Finset.sum_union hdisj, hunion]
      push_cast
      rfl
    rw [h1, sum_Icc_one_int_aux (2 * n)]
    push_cast
    ring
  have hsum2 : SA2 + SB2 = (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) / 6 := by
    have h2 : SA2 + SB2 = ∑ j ∈ Finset.Icc (1 : ℤ) ((2 * n : ℕ) : ℤ), (j : ℝ) ^ 2 := by
      dsimp only [SA2, SB2]
      rw [← Finset.sum_union hdisj, hunion]
      push_cast
      rfl
    rw [h2, sum_Icc_one_int_sq_aux (2 * n)]
    push_cast
    ring
  have hvar_eq :
      ∑ k ∈ K, ((k : ℝ) - d) ^ 2 * (Overlap A B k : ℝ) =
        (n : ℝ) * (SA2 + SB2) - 2 * ((n : ℝ) * d) * (SA - SB) + ((n : ℝ) * d) ^ 2 -
          2 * SA * SB := by
    rw [sum_mul_overlap_aux A B K hK (fun k => ((k : ℝ) - d) ^ 2)]
    have hinner (a : ℤ) :
        ∑ b ∈ B, (((a - b : ℤ) : ℝ) - d) ^ 2 =
          (n : ℝ) * ((a : ℝ) ^ 2 - 2 * d * (a : ℝ) + d ^ 2) +
            (SB2 + 2 * d * SB) - 2 * (a : ℝ) * SB := by
      have hterm (b : ℤ) :
          (((a - b : ℤ) : ℝ) - d) ^ 2 =
            ((a : ℝ) ^ 2 - 2 * d * (a : ℝ) + d ^ 2) +
              ((b : ℝ) ^ 2 + 2 * d * (b : ℝ)) - 2 * (a : ℝ) * (b : ℝ) := by
        push_cast
        ring
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hBcard, ← Finset.mul_sum]
      dsimp only [SB, SB2]
      ring
    simp_rw [hinner]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hAcard, ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [SA, SA2]
    ring
  have hup : ∑ k ∈ K, ((k : ℝ) - d) ^ 2 * (Overlap A B k : ℝ) ≤ (2 / 3) * (n : ℝ) ^ 4 := by
    rw [hvar_eq, hnd, hsum2]
    have hident :
        (n : ℝ) * ((2 * (n : ℝ)) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) / 6) -
            2 * (SA - SB) * (SA - SB) + (SA - SB) ^ 2 - 2 * SA * SB =
          (n : ℝ) * ((2 * (n : ℝ)) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) / 6) -
            ((SA + SB) ^ 2 + (SA - SB) ^ 2) / 2 := by
      ring
    rw [hident, hsum1]
    nlinarith [sq_nonneg (SA - SB), sq_nonneg (n : ℝ)]
  have hM1 : 1 ≤ MaxOverlap A B :=
    one_le_maxOverlap_of_nonempty_aux
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  let Mval : ℝ := (MaxOverlap A B : ℝ)
  have hMpos : 0 < Mval := Nat.cast_pos.mpr (by omega)
  let R : ℝ := (n : ℝ) ^ 2 / (2 * Mval)
  have hRpos : 0 < R := by positivity
  have hpt : ∀ k ∈ K,
      R ^ 2 * (Overlap A B k : ℝ) - Mval * max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 ≤
        ((k : ℝ) - d) ^ 2 * (Overlap A B k : ℝ) := by
    intro k _
    have hMk_le : (Overlap A B k : ℝ) ≤ Mval :=
      Nat.cast_le.mpr (overlap_le_maxOverlap_aux A B k)
    have hMk_nn : (0 : ℝ) ≤ (Overlap A B k : ℝ) := Nat.cast_nonneg _
    by_cases hcase : 0 ≤ R ^ 2 - ((k : ℝ) - d) ^ 2
    · rw [max_eq_left hcase]
      nlinarith
    · rw [max_eq_right (le_of_not_ge hcase)]
      nlinarith
  have hlow1 :
      R ^ 2 * (n : ℝ) ^ 2 - Mval * ∑ k ∈ K, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 ≤
        ∑ k ∈ K, ((k : ℝ) - d) ^ 2 * (Overlap A B k : ℝ) := by
    calc
      R ^ 2 * (n : ℝ) ^ 2 - Mval * ∑ k ∈ K, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0
          = R ^ 2 * (∑ k ∈ K, (Overlap A B k : ℝ)) -
              Mval * ∑ k ∈ K, max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0 := by rw [hsum_overlaps]
      _ = ∑ k ∈ K, (R ^ 2 * (Overlap A B k : ℝ) - Mval * max (R ^ 2 - ((k : ℝ) - d) ^ 2) 0) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ k ∈ K, ((k : ℝ) - d) ^ 2 * (Overlap A B k : ℝ) :=
            Finset.sum_le_sum fun k hk => hpt k hk
  have hstep3 := sum_max_sub_sq_le_aux K d R hRpos
  have hcomb : R ^ 2 * (n : ℝ) ^ 2 - Mval * ((4 / 3) * R ^ 3 + 3 * R ^ 2) ≤ (2 / 3) * (n : ℝ) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hstep3 hMpos.le
    linarith
  have hident :
      R ^ 2 * (n : ℝ) ^ 2 - Mval * ((4 / 3) * R ^ 3 + 3 * R ^ 2) =
        ((n : ℝ) ^ 6 - 9 * (n : ℝ) ^ 4 * Mval) / (12 * Mval ^ 2) := by
    dsimp only [R]
    field_simp [hMpos.ne']
    ring
  rw [hident] at hcomb
  have h12M : (0 : ℝ) < 12 * Mval ^ 2 := by positivity
  have hmul : (n : ℝ) ^ 6 - 9 * (n : ℝ) ^ 4 * Mval ≤ (2 / 3) * (n : ℝ) ^ 4 * (12 * Mval ^ 2) :=
    (div_le_iff₀ h12M).mp hcomb
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hprod : 0 ≤ (n : ℝ) ^ 4 * (8 * Mval ^ 2 + 9 * Mval - (n : ℝ) ^ 2) := by
    linarith [show (n : ℝ) ^ 4 * (8 * Mval ^ 2 + 9 * Mval - (n : ℝ) ^ 2) =
      (2 / 3) * (n : ℝ) ^ 4 * (12 * Mval ^ 2) - ((n : ℝ) ^ 6 - 9 * (n : ℝ) ^ 4 * Mval) by ring]
  have hnonneg : 0 ≤ 8 * Mval ^ 2 + 9 * Mval - (n : ℝ) ^ 2 :=
    nonneg_of_mul_nonneg_right hprod hn4
  linarith

private lemma balanced_partition_exists_aux (n : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧ A.card = B.card := by
  refine ⟨Finset.Icc (1 : ℤ) n, Finset.Icc ((n : ℤ) + 1) (2 * n), ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · simp only [Int.card_Icc]
    omega

private lemma M_exists_partition_aux (n : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧
      A.card = B.card ∧ MaxOverlap A B = M n := by
  have hne : {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B)
      (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_same_card : A.card = B.card)}.Nonempty := by
    obtain ⟨A, B, hd, hu, hc⟩ := balanced_partition_exists_aux n
    exact ⟨MaxOverlap A B, A, B, hd, hu, hc, rfl⟩
  have hmem : M n ∈ {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B)
      (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_same_card : A.card = B.card)} := by
    change sInf _ ∈ _
    exact Nat.sInf_mem hne
  rcases hmem with ⟨A, B, hd, hu, hc, hM⟩
  exact ⟨A, B, hd, hu, hc, hM⟩

private lemma minOverlapQuotient_le_one_aux (n : ℕ) : MinOverlapQuotient n ≤ 1 := by
  change (M n : ℝ) / (n : ℝ) ≤ 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨A, B, hd, hu, hc, hM⟩ := M_exists_partition_aux n
    obtain ⟨hAcard, -⟩ := partition_cards_aux hd hu hc
    have hMle : M n ≤ n := by
      rw [← hM, ← hAcard]
      exact maxOverlap_le_card_left_aux A B
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_one hn_pos).mpr (by exact_mod_cast hMle)

private lemma minOverlapQuotient_ge_33_100_aux {n : ℕ} (hn : 100 ≤ n) :
    (33 : ℝ) / 100 ≤ MinOverlapQuotient n := by
  change (33 : ℝ) / 100 ≤ (M n : ℝ) / (n : ℝ)
  obtain ⟨A, B, hd, hu, hc, hM⟩ := M_exists_partition_aux n
  have hquad := partition_maxOverlap_quad_aux (by omega : 1 ≤ n) A B hd hu hc
  rw [hM] at hquad
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hMnn : (0 : ℝ) ≤ (M n : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hn_pos]
  by_contra hlt
  have hlt' : (M n : ℝ) < (33 : ℝ) / 100 * (n : ℝ) := not_le.mp hlt
  nlinarith

theorem swierczkowski_1958_aux :
    (33 : ℝ) / 100 ≤ atTop.liminf MinOverlapQuotient := by
  refine Filter.le_liminf_of_le ?_ ?_
  · refine Filter.IsBoundedUnder.isCoboundedUnder_ge ?_
    exact ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall minOverlapQuotient_le_one_aux)⟩
  · exact Filter.eventually_atTop.mpr ⟨100, fun n hn => minOverlapQuotient_ge_33_100_aux hn⟩

theorem minimum_overlap.variants.lower.swierczkowski_1958 :
    (4 - 6 ^ ((1 : ℝ) / 2)) / 5 < atTop.liminf MinOverlapQuotient := by
  refine lt_of_lt_of_le ?_ swierczkowski_1958_aux
  rw [← Real.sqrt_eq_rpow]
  have hsq : (47 / 20 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end OpenProofs.Erdos36
