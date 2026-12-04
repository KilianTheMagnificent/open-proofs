import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

/-!
# `Arxiv.«1609.08688».maximalLength_pow`

Upstream: `Arxiv.«1609.08688».maximalLength_pow` (category research solved), `FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean` line 279.
Proof idea: Given `2`-increasing sequences `s` in `{1, …, a}^3` and `t` in `{1, …, b}^3` attaining
`maximalLength a` and `maximalLength b`, form their lexicographic product list `u` of triples
`i ↦ (x i - 1) * b + y i` over `x ∈ s`, `y ∈ t`. The coordinates lie in `{1, …, a * b}`, `u` has
length `s.length * t.length`, and `u` is `2`-increasing (within a fixed `x` by `t`, and across
`x₁ <₂ x₂` since `x₁ k < x₂ k` implies `(x₁ k - 1) * b + y₁ k ≤ x₁ k * b < (x₂ k - 1) * b + y₂ k`).
This yields supermultiplicativity `maximalLength a * maximalLength b ≤ maximalLength (a * b)`
and hence `maximalLength n ^ k ≤ maximalLength (n ^ k)`. Taking `m = n ^ M ≥ M` gives
`m ^ e = (n ^ e) ^ M = maximalLength n ^ M ≤ maximalLength m`.
-/

open Arxiv.«1609.08688»

namespace OpenProofs.Arxiv.«1609.08688»

private lemma arx_length_flatMap_map {α β γ : Type*} (s : List α) (t : List β) (g : α → β → γ) :
    (s.flatMap fun x => t.map (g x)).length = s.length * t.length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

theorem maximalLength_set_bddAbove (m : ℕ) :
    BddAbove { List.length s | (s : List (Fin 3 → ℕ))
      (_ : ∀ x ∈ s, Set.range x ⊆ Set.Icc 1 m) (_ : IsIncreasing₂ s) } := by
  refine ⟨m ^ 2, ?_⟩
  rintro _ ⟨s, hrange, hinc, rfl⟩
  by_cases hm : 2 ≤ m
  · by_contra hgt
    have hlen : m ^ 2 < s.length := Nat.lt_of_not_ge hgt
    obtain ⟨i, j, hij, h0, h1⟩ := exists_pair_of_mem_Icc hm hrange hlen
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.ge h1.ge)
        (List.pairwise_iff_get.1 hinc i j hij)
    · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.le h1.le)
        (List.pairwise_iff_get.1 hinc j i hji)
  · have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl
    · cases s with
      | nil => simp
      | cons x _ =>
        have h0 := hrange x List.mem_cons_self ⟨0, rfl⟩
        simp only [Set.mem_Icc] at h0
        omega
    · have hconst : ∀ x ∈ s, ∀ j : Fin 3, x j = 1 := by
        intro x hx j
        have hj := hrange x hx ⟨j, rfl⟩
        simp only [Set.mem_Icc] at hj
        omega
      have hlt := isIncreasing₂_const_length hinc hconst
      omega

theorem maximalLength_mono {a b : ℕ} (hab : a ≤ b) : maximalLength a ≤ maximalLength b := by
  let Sa : Set ℕ := { List.length s | (s : List (Fin 3 → ℕ))
    (_ : ∀ x ∈ s, Set.range x ⊆ Set.Icc 1 a) (_ : IsIncreasing₂ s) }
  have hSa_ne : Sa.Nonempty := ⟨0, [], by simp, isIncreasing₂_nil, rfl⟩
  obtain ⟨s, hs_range, hs_inc, hs_len⟩ := Nat.sSup_mem hSa_ne (maximalLength_set_bddAbove a)
  have hmem : s.length ∈ { List.length s | (s : List (Fin 3 → ℕ))
      (_ : ∀ x ∈ s, Set.range x ⊆ Set.Icc 1 b) (_ : IsIncreasing₂ s) } :=
    ⟨s, fun x hx => (hs_range x hx).trans (Set.Icc_subset_Icc_right hab), hs_inc, rfl⟩
  unfold maximalLength
  rw [← hs_len]
  exact le_csSup (maximalLength_set_bddAbove b) hmem

theorem maximalLength_mul_ge (a b : ℕ) :
    maximalLength a * maximalLength b ≤ maximalLength (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp [maximalLength_zero]
  by_cases hb : b = 0
  · subst hb; simp [maximalLength_zero]
  have ha1 : 1 ≤ a := by omega
  let Sa : Set ℕ := { List.length s | (s : List (Fin 3 → ℕ))
    (_ : ∀ x ∈ s, Set.range x ⊆ Set.Icc 1 a) (_ : IsIncreasing₂ s) }
  let Sb : Set ℕ := { List.length t | (t : List (Fin 3 → ℕ))
    (_ : ∀ y ∈ t, Set.range y ⊆ Set.Icc 1 b) (_ : IsIncreasing₂ t) }
  obtain ⟨s, hs_range, hs_inc, hs_len⟩ :=
    Nat.sSup_mem (⟨0, [], by simp, isIncreasing₂_nil, rfl⟩ : Sa.Nonempty)
      (maximalLength_set_bddAbove a)
  obtain ⟨t, ht_range, ht_inc, ht_len⟩ :=
    Nat.sSup_mem (⟨0, [], by simp, isIncreasing₂_nil, rfl⟩ : Sb.Nonempty)
      (maximalLength_set_bddAbove b)
  let comb (x y : Fin 3 → ℕ) : Fin 3 → ℕ := fun i => (x i - 1) * b + y i
  let u : List (Fin 3 → ℕ) := s.flatMap fun x => t.map (comb x)
  have hu_len : u.length = maximalLength a * maximalLength b := by
    dsimp only [u]
    rw [arx_length_flatMap_map, hs_len, ht_len]
    rfl
  have hu_range : ∀ z ∈ u, Set.range z ⊆ Set.Icc 1 (a * b) := by
    intro z hz v hv
    obtain ⟨x, hx, hz'⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
    obtain ⟨i, rfl⟩ := hv
    have hxi := Set.mem_Icc.mp (hs_range x hx ⟨i, rfl⟩)
    have hyi := Set.mem_Icc.mp (ht_range y hy ⟨i, rfl⟩)
    refine Set.mem_Icc.mpr ⟨by dsimp only [comb]; omega, ?_⟩
    dsimp only [comb]
    have hmul : (x i - 1) * b ≤ (a - 1) * b := Nat.mul_le_mul_right b (by omega)
    have hab_eq : (a - 1) * b + b = a * b := by
      calc (a - 1) * b + b = (a - 1 + 1) * b := by ring
        _ = a * b := by rw [Nat.sub_add_cancel ha1]
    omega
  have hu_inc : IsIncreasing₂ u := by
    unfold IsIncreasing₂
    dsimp only [u]
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro x _
      refine List.pairwise_map.mpr (ht_inc.imp fun {y₁ y₂} hy => ?_)
      obtain ⟨i, j, hij, hi, hj⟩ := hy
      exact ⟨i, j, hij, by dsimp only [comb]; omega, by dsimp only [comb]; omega⟩
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq z₁ hz₁ z₂ hz₂
      obtain ⟨y₁, hy₁, rfl⟩ := List.mem_map.mp hz₁
      obtain ⟨y₂, hy₂, rfl⟩ := List.mem_map.mp hz₂
      have hx₁ : s[p] ∈ s := List.getElem_mem hp
      have hlt : lt₂ s[p] s[q] := List.pairwise_iff_getElem.mp hs_inc p q hp hq hpq
      obtain ⟨i, j, hij, hi, hj⟩ := hlt
      have hcoord : ∀ k : Fin 3, s[p] k < s[q] k → comb s[p] y₁ k < comb s[q] y₂ k := by
        intro k hk
        have hxk := Set.mem_Icc.mp (hs_range s[p] hx₁ ⟨k, rfl⟩)
        have hy1k := Set.mem_Icc.mp (ht_range y₁ hy₁ ⟨k, rfl⟩)
        have hy2k := Set.mem_Icc.mp (ht_range y₂ hy₂ ⟨k, rfl⟩)
        dsimp only [comb]
        have heq : (s[p] k - 1) * b + b = s[p] k * b := by
          calc (s[p] k - 1) * b + b = (s[p] k - 1 + 1) * b := by ring
            _ = s[p] k * b := by rw [Nat.sub_add_cancel hxk.1]
        have hmul : s[p] k * b ≤ (s[q] k - 1) * b := Nat.mul_le_mul_right b (by omega)
        omega
      exact ⟨i, j, hij, hcoord i hi, hcoord j hj⟩
  rw [← hu_len]
  unfold maximalLength
  exact le_csSup (maximalLength_set_bddAbove (a * b)) ⟨u, hu_range, hu_inc, rfl⟩

theorem maximalLength_pow_ge (n k : ℕ) : maximalLength n ^ k ≤ maximalLength (n ^ k) := by
  induction k with
  | zero => simp [maximalLength_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Nat.mul_le_mul_right (maximalLength n) ih).trans (maximalLength_mul_ge (n ^ k) n)

theorem maximalLength_pow {n : ℕ} {e : ℝ} (hn : 1 < n) (h : maximalLength n = (n : ℝ) ^ e) :
    ∃ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ e ≤ maximalLength m := by
  rw [Filter.frequently_atTop]
  intro M
  have hM_le : M ≤ n ^ M := by
    induction M with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      rw [pow_succ]
      have hpos : 1 ≤ n ^ r := pow_pos (by omega : 0 < n) r
      nlinarith
  refine ⟨n ^ M, hM_le, ?_⟩
  have hnat : maximalLength n ^ M ≤ maximalLength (n ^ M) := maximalLength_pow_ge n M
  have hcast : (maximalLength n : ℝ) ^ M ≤ (maximalLength (n ^ M) : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at hc
    exact hc
  calc ((n ^ M : ℕ) : ℝ) ^ e
      = ((n : ℝ) ^ (M : ℕ)) ^ e := by rw [Nat.cast_pow]
    _ = ((n : ℝ) ^ e) ^ (M : ℕ) := by
        rw [← Real.rpow_natCast (n : ℝ) M, ← Real.rpow_natCast ((n : ℝ) ^ e) M,
          ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm]
    _ = (maximalLength n : ℝ) ^ M := by rw [h]
    _ ≤ (maximalLength (n ^ M) : ℝ) := hcast

end OpenProofs.Arxiv.«1609.08688»
