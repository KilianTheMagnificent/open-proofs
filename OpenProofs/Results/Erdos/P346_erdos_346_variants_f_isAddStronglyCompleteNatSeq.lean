import FormalConjectures.ErdosProblems.«346»

/-!
# `Erdos346.erdos_346.variants.f_isAddStronglyCompleteNatSeq`

Upstream: `Erdos346.erdos_346.variants.f_isAddStronglyCompleteNatSeq` (category research solved), `FormalConjectures/ErdosProblems/346.lean` line 87.
Proof idea: Following Graham (1964), we show that for every `N ≥ 4`, the tail sequence
`m ↦ f (N + m)` is additively complete (which suffices for all `N` by monotonicity). First,
using `f (m + 2) = f (m + 1) + f m - (-1)^m`, the partial sums `S N m = ∑ i ∈ Ico N m, f i`
satisfy `f m ≤ S N m` for `m ≥ N + 3`, so the subset sums of `f` from `N` onward have bounded
gaps `v = S N (N + 3)`. Next, we show every integer within any fixed radius `r` of `f m` is a
subset sum of `{f N, ..., f m}` for all large `m`, using alternating telescoping sums
`f a + f (a + 1) + f (a + 3) + ⋯ + f (a + 2k - 1) = f (a + 2k) ± k`, an initial block sum for
upward shifts at odd `m`, and complementation in `Ico N m` for downward shifts at even `m`.
Finally, given a gap bound `w + 1`, we reduce it to `w` on each interval `[f h, f (h + 1))`
for large `h`: near the endpoints every integer is representable, on the lower middle we combine
a subset sum below `f (h - 2)` with the consecutive pair `{f h, f (h - 1) + f (h - 2)}`, and on
the upper middle we apply the same step to the complement in `Ico N (h + 1)`. Iterating this
descent `v` times reduces the gap bound to `0`, establishing completeness.
-/

open Filter Topology Set
open Erdos346

namespace OpenProofs.Erdos346

/- Basic monotonicity and recurrence helpers for `f` -/

private lemma fsc_lt_iff {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) : f i < f j ↔ i < j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [erdos_346.variants.f_strictMono.lt_iff_lt]
  omega

private lemma fsc_le_iff {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) : f i ≤ f j ↔ i ≤ j := by
  rw [← not_lt, ← not_lt, fsc_lt_iff hj hi]

private lemma fsc_inj {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) (h : f i = f j) : i = j := by
  have h1 : i ≤ j := (fsc_le_iff hi hj).1 h.le
  have h2 : j ≤ i := (fsc_le_iff hj hi).1 h.ge
  omega

private lemma fsc_ge_two {i : ℕ} (hi : 4 ≤ i) : 2 ≤ f i := by
  have h4 : f 4 = 2 := by decide
  have : f 4 ≤ f i := (fsc_le_iff le_rfl hi).2 hi
  omega

private lemma fsc_linear_lb {i : ℕ} (hi : 4 ≤ i) : i ≤ f i + 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero =>
    simp only [add_zero]
    have h4 : f 4 = 2 := by decide
    omega
  | succ k ih =>
    have hlt : f (4 + k) < f (4 + (k + 1)) :=
      erdos_346.variants.f_strictMono (Nat.lt_succ_self k)
    omega

private lemma fsc_add_two_even {m : ℕ} (hm : 1 ≤ m) (he : Even m) :
    f (m + 2) + 1 = f (m + 1) + f m := by
  have h := erdos_346.variants.f_add_two m hm
  simp only [if_pos he] at h
  omega

private lemma fsc_add_two_odd {m : ℕ} (hm : 1 ≤ m) (ho : ¬ Even m) :
    f (m + 2) = f (m + 1) + f m + 1 := by
  have h := erdos_346.variants.f_add_two m hm
  simp only [if_neg ho] at h
  omega

private lemma fsc_add_two_le_two_mul {m : ℕ} (hm : 4 ≤ m) :
    f (m + 2) ≤ 2 * f (m + 1) := by
  have hlt : f m < f (m + 1) := (fsc_lt_iff hm (by omega)).2 (by omega)
  have h := erdos_346.variants.f_add_two m (by omega)
  split_ifs at h <;> omega

/- Finite prefix subset sums `fsc_P` and partial sums `fsc_S` -/

private def fsc_P (N m : ℕ) : Set ℕ :=
  {k | ∃ I : Finset ℕ, I ⊆ Finset.Ico N m ∧ k = ∑ i ∈ I, f i}

private def fsc_S (N m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico N m, f i

private def fsc_tailSet (N : ℕ) : Set ℕ :=
  Set.range (fun m => f (N + m))

private lemma fsc_P_mono {N m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : fsc_P N m₁ ⊆ fsc_P N m₂ := by
  rintro k ⟨I, hI, rfl⟩
  exact ⟨I, hI.trans (Finset.Ico_subset_Ico_right h), rfl⟩

private lemma fsc_P_subset_subsetSums {N m : ℕ} (hN : 4 ≤ N) :
    fsc_P N m ⊆ subsetSums (fsc_tailSet N) := by
  rintro k ⟨I, hI, rfl⟩
  refine ⟨I.image f, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
    have hiN : N ≤ i := (Finset.mem_Ico.1 (hI hi)).1
    exact ⟨i - N, by dsimp only; rw [Nat.add_sub_cancel' hiN]⟩
  · rw [Finset.sum_image]
    intro a ha b hb hab
    exact fsc_inj (by have := (Finset.mem_Ico.1 (hI ha)).1; omega)
      (by have := (Finset.mem_Ico.1 (hI hb)).1; omega) hab

private lemma fsc_mem_P_of_lt {N m k : ℕ} (hN : 4 ≤ N) (hNm : N ≤ m)
    (hk : k ∈ subsetSums (fsc_tailSet N)) (hkl : k < f m) : k ∈ fsc_P N m := by
  rcases hk with ⟨B, hB, rfl⟩
  let I : Finset ℕ := (Finset.Ico N m).filter (fun i => f i ∈ B)
  have hIsub : I ⊆ Finset.Ico N m := Finset.filter_subset _ _
  have himg : I.image f = B := by
    ext x
    simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨_, hfi⟩, rfl⟩
      exact hfi
    · intro hx
      obtain ⟨j, hj⟩ := hB hx
      dsimp only at hj
      have hle : x ≤ ∑ y ∈ B, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      have hlt : f (N + j) < f m := by rw [hj]; omega
      have hjm : N + j < m := (fsc_lt_iff (by omega) (by omega)).1 hlt
      exact ⟨N + j, ⟨⟨by omega, hjm⟩, hj.symm ▸ hx⟩, hj⟩
  refine ⟨I, hIsub, ?_⟩
  rw [← himg, Finset.sum_image]
  intro a ha b hb hab
  exact fsc_inj (by have := (Finset.mem_Ico.1 (hIsub ha)).1; omega)
    (by have := (Finset.mem_Ico.1 (hIsub hb)).1; omega) hab

private lemma fsc_P_add_disjoint' {N a b k₁ k₂ : ℕ} (hNa : N ≤ a) (hab : a ≤ b)
    (hk₁ : k₁ ∈ fsc_P N a) {J : Finset ℕ} (hJ : J ⊆ Finset.Ico a b) (hk₂ : k₂ = ∑ i ∈ J, f i) :
    k₁ + k₂ ∈ fsc_P N b := by
  rcases hk₁ with ⟨I, hI, rfl⟩
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    have h1 := (Finset.mem_Ico.1 (hI hxI)).2
    have h2 := (Finset.mem_Ico.1 (hJ hxJ)).1
    omega
  have hsub : I ∪ J ⊆ Finset.Ico N b := Finset.union_subset
    (hI.trans (Finset.Ico_subset_Ico_right hab))
    (hJ.trans (Finset.Ico_subset_Ico_left hNa))
  exact ⟨I ∪ J, hsub, by rw [Finset.sum_union hdisj, hk₂]⟩

private lemma fsc_P_compl {N m k : ℕ} (hk : k ∈ fsc_P N m) :
    fsc_S N m - k ∈ fsc_P N m := by
  rcases hk with ⟨I, hI, rfl⟩
  refine ⟨Finset.Ico N m \ I, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff hI (f := f)
  change ∑ i ∈ Finset.Ico N m, f i - ∑ i ∈ I, f i = ∑ i ∈ Finset.Ico N m \ I, f i
  omega

private lemma fsc_S_succ {N m : ℕ} (hNm : N ≤ m) :
    fsc_S N (m + 1) = fsc_S N m + f m := by
  simp only [fsc_S, Nat.Ico_succ_right_eq_insert_Ico hNm,
    Finset.sum_insert (by simp : m ∉ Finset.Ico N m)]
  omega

private lemma fsc_S_ge_two_mul {N m : ℕ} (hN : 4 ≤ N) (hNm : N ≤ m) :
    2 * (m - N) ≤ fsc_S N m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNm
  induction d with
  | zero => simp [fsc_S]
  | succ d ih =>
    rw [show N + (d + 1) = (N + d) + 1 by omega, fsc_S_succ (by omega)]
    have h2 : 2 ≤ f (N + d) := fsc_ge_two (by omega)
    omega

private lemma fsc_prefix_add_S {N m : ℕ} (hN : 1 ≤ N) (hNm : N ≤ m) :
    (∑ i ∈ Finset.range N, f i) + fsc_S N m + (if Even m then 1 else 0) = f (m + 1) := by
  have hsplit : ∑ i ∈ Finset.range N, f i + ∑ i ∈ Finset.Ico N m, f i =
      ∑ i ∈ Finset.range m, f i := Finset.sum_range_add_sum_Ico f hNm
  have hsum := erdos_346.variants.sum_range_f m (by omega)
  simp only [fsc_S]
  omega

private lemma fsc_prefix_add_S_even {N m : ℕ} (hN : 4 ≤ N) (hNm : N ≤ m) (he : Even m) :
    (∑ i ∈ Finset.range N, f i) + fsc_S N m = f m + f (m - 1) := by
  have h1 := fsc_prefix_add_S (by omega) hNm
  simp only [if_pos he] at h1
  have ho : ¬ Even (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, Nat.even_add_one] at he
    exact not_not.1 (by simpa using he)
  have h2 := fsc_add_two_odd (m := m - 1) (by omega) ho
  rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h2
  omega

private lemma fsc_S_succ_bounds {N h : ℕ} (hN : 4 ≤ N) (hNh : N ≤ h) :
    f (h + 1) + f h ≤ (∑ i ∈ Finset.range N, f i) + fsc_S N (h + 1) + 1 ∧
      (∑ i ∈ Finset.range N, f i) + fsc_S N (h + 1) ≤ f (h + 1) + f h := by
  have h1 := fsc_prefix_add_S (N := N) (m := h + 1) (by omega) (by omega)
  rw [show h + 1 + 1 = h + 2 by omega] at h1
  have h2 := erdos_346.variants.f_add_two h (by omega)
  by_cases he : Even h
  · have ho : ¬ Even (h + 1) := by simp [Nat.even_add_one, he]
    simp only [if_neg ho] at h1
    simp only [if_pos he] at h2
    omega
  · have he1 : Even (h + 1) := by simp [Nat.even_add_one, he]
    simp only [if_pos he1] at h1
    simp only [if_neg he] at h2
    omega

/- Lemma 1: Bounded gaps for the tail sequence -/

private def fsc_HasGap (N w x : ℕ) : Prop :=
  ∀ n, x ≤ n → ∃ p ∈ subsetSums (fsc_tailSet N), n ≤ p ∧ p ≤ n + w

private lemma fsc_lemma1_aux (N : ℕ) (hN : 4 ≤ N) (k : ℕ) :
    f (N + 3 + k) ≤ fsc_S N (N + 3 + k) ∧
      ∀ n ≤ fsc_S N (N + 3 + k), ∃ p ∈ fsc_P N (N + 3 + k),
        n ≤ p ∧ p ≤ n + fsc_S N (N + 3) := by
  induction k with
  | zero =>
    simp only [add_zero]
    have hS : fsc_S N (N + 3) = f N + f (N + 1) + f (N + 2) := by
      rw [show N + 3 = (N + 2) + 1 by omega, fsc_S_succ (by omega),
          show N + 2 = (N + 1) + 1 by omega, fsc_S_succ (by omega),
          fsc_S_succ (by omega)]
      simp [fsc_S]
    have hf3 : f (N + 3) ≤ f (N + 2) + f (N + 1) + 1 := by
      have h := erdos_346.variants.f_add_two (N + 1) (by omega)
      rw [show N + 1 + 2 = N + 3 by omega, show N + 1 + 1 = N + 2 by omega] at h
      split_ifs at h <;> omega
    have hfN : 2 ≤ f N := fsc_ge_two hN
    refine ⟨by omega, fun n hn => ?_⟩
    refine ⟨fsc_S N (N + 3), ⟨Finset.Ico N (N + 3), Finset.Subset.rfl, rfl⟩, hn, by omega⟩
  | succ k ih =>
    rcases ih with ⟨hfle, hcov⟩
    set m := N + 3 + k with hm_def
    have hSm1 : fsc_S N (m + 1) = fsc_S N m + f m := fsc_S_succ (by omega)
    have hfm1 : f (m + 1) ≤ 2 * f m := by
      have := fsc_add_two_le_two_mul (m := m - 1) (by omega)
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at this
      exact this
    rw [show N + 3 + (k + 1) = m + 1 by omega]
    refine ⟨by omega, fun n hn => ?_⟩
    by_cases hle : n ≤ fsc_S N m
    · rcases hcov n hle with ⟨p, hp, hnp, hpu⟩
      exact ⟨p, fsc_P_mono (Nat.le_succ m) hp, hnp, hpu⟩
    · have hfn : f m ≤ n := by omega
      have hsub : n - f m ≤ fsc_S N m := by omega
      rcases hcov (n - f m) hsub with ⟨p, hp, hnp, hpu⟩
      have hp' : p + f m ∈ fsc_P N (m + 1) :=
        fsc_P_add_disjoint' (by omega) (Nat.le_succ m) hp (J := {m})
          (by simp) (by simp)
      exact ⟨p + f m, hp', by omega, by omega⟩

private lemma fsc_lemma1 (N : ℕ) (hN : 4 ≤ N) :
    ∃ v x, fsc_HasGap N v x := by
  refine ⟨fsc_S N (N + 3), 0, fun n _ => ?_⟩
  have hS : n ≤ fsc_S N (N + 3 + n) := by
    have := fsc_S_ge_two_mul hN (m := N + 3 + n) (by omega)
    omega
  rcases (fsc_lemma1_aux N hN n).2 n hS with ⟨p, hp, hnp, hpu⟩
  exact ⟨p, fsc_P_subset_subsetSums hN hp, hnp, hpu⟩

/- Part (a) of Lemma 2: Representing `f m ± y` for bounded `y` -/

private def fsc_tele (a k : ℕ) : Finset ℕ :=
  insert a ((Finset.range k).image (fun j => a + 2 * j + 1))

private lemma fsc_tele_zero (a : ℕ) : fsc_tele a 0 = {a} := by
  simp [fsc_tele]

private lemma fsc_tele_succ (a k : ℕ) :
    fsc_tele a (k + 1) = insert (a + 2 * k + 1) (fsc_tele a k) := by
  simp [fsc_tele, Finset.range_add_one, Finset.insert_comm]

private lemma fsc_tele_subset (a k : ℕ) :
    fsc_tele a k ⊆ Finset.Ico a (a + 2 * k + 1) := by
  intro x hx
  simp only [fsc_tele, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with rfl | ⟨j, hj, rfl⟩
  · simp only [Finset.mem_Ico]; omega
  · simp only [Finset.mem_Ico]; omega

private lemma fsc_tele_not_mem (a k : ℕ) :
    a + 2 * k + 1 ∉ fsc_tele a k := by
  intro h
  have := Finset.mem_Ico.1 (fsc_tele_subset a k h)
  omega

private lemma fsc_tele_sum_even {a : ℕ} (ha : 1 ≤ a) (he : Even a) (k : ℕ) :
    ∑ i ∈ fsc_tele a k, f i = f (a + 2 * k) + k := by
  induction k with
  | zero => simp [fsc_tele_zero]
  | succ k ih =>
    rw [fsc_tele_succ, Finset.sum_insert (fsc_tele_not_mem a k), ih]
    have hek : Even (a + 2 * k) := by
      rcases he with ⟨t, rfl⟩
      exact ⟨t + k, by omega⟩
    have hstep := fsc_add_two_even (m := a + 2 * k) (by omega) hek
    rw [show a + 2 * k + 2 = a + 2 * (k + 1) by omega] at hstep
    omega

private lemma fsc_tele_sum_odd {a : ℕ} (ha : 1 ≤ a) (ho : ¬ Even a) (k : ℕ) :
    (∑ i ∈ fsc_tele a k, f i) + k = f (a + 2 * k) := by
  induction k with
  | zero => simp [fsc_tele_zero]
  | succ k ih =>
    rw [fsc_tele_succ, Finset.sum_insert (fsc_tele_not_mem a k)]
    have hok : ¬ Even (a + 2 * k) := by
      intro h
      apply ho
      rcases h with ⟨t, ht⟩
      exact ⟨t - k, by omega⟩
    have hstep := fsc_add_two_odd (m := a + 2 * k) (by omega) hok
    rw [show a + 2 * k + 2 = a + 2 * (k + 1) by omega] at hstep
    omega

private lemma fsc_even_add_mem {N m y : ℕ} (hN : 4 ≤ N) (he : Even m) (hm : N + 2 * y ≤ m) :
    f m + y ∈ fsc_P N (m + 1) := by
  set a := m - 2 * y
  have hae : Even a := by
    rcases he with ⟨t, ht⟩
    exact ⟨t - y, by omega⟩
  have hsum := fsc_tele_sum_even (a := a) (by omega) hae y
  rw [show a + 2 * y = m by omega] at hsum
  refine ⟨fsc_tele a y, ?_, hsum.symm⟩
  exact (fsc_tele_subset a y).trans (Finset.Ico_subset_Ico (by omega) (by omega))

private lemma fsc_odd_sub_mem {N m y : ℕ} (hN : 4 ≤ N) (ho : ¬ Even m) (hm : N + 2 * y ≤ m) :
    f m - y ∈ fsc_P N (m + 1) := by
  set a := m - 2 * y
  have hao : ¬ Even a := by
    intro h
    apply ho
    rcases h with ⟨t, ht⟩
    exact ⟨t + y, by omega⟩
  have hsum := fsc_tele_sum_odd (a := a) (by omega) hao y
  rw [show a + 2 * y = m by omega] at hsum
  refine ⟨fsc_tele a y, ?_, by omega⟩
  exact (fsc_tele_subset a y).trans (Finset.Ico_subset_Ico (by omega) (by omega))

private lemma fsc_odd_add_mem {N r m y : ℕ} (hN : 4 ≤ N) (ho : ¬ Even m) (hy : y ≤ r)
    (hm : N + r + 2 * fsc_S N (N + r) ≤ m) :
    f m + y ∈ fsc_P N (m + 1) := by
  set s := N + r
  set A := fsc_S N s
  have hAr : r ≤ A := by
    have := fsc_S_ge_two_mul hN (m := s) (by omega)
    omega
  set k := A - y
  set a := m - 2 * k
  have hao : ¬ Even a := by
    intro h
    apply ho
    rcases h with ⟨t, ht⟩
    exact ⟨t + k, by omega⟩
  have hsum := fsc_tele_sum_odd (a := a) (by omega) hao k
  rw [show a + 2 * k = m by omega] at hsum
  have hA_mem : A ∈ fsc_P N s := ⟨Finset.Ico N s, Finset.Subset.rfl, rfl⟩
  have hadd := fsc_P_add_disjoint' (N := N) (a := s) (b := m + 1) (by omega) (by omega)
    hA_mem (J := fsc_tele a k)
    ((fsc_tele_subset a k).trans (Finset.Ico_subset_Ico (by omega) (by omega))) rfl
  have heq : A + ∑ i ∈ fsc_tele a k, f i = f m + y := by omega
  rwa [heq] at hadd

private lemma fsc_odd_near_mem (N r : ℕ) (hN : 4 ≤ N) :
    ∃ t, ∀ m, t ≤ m → ¬ Even m → ∀ z, f m ≤ z + r → z ≤ f m + r → z ∈ fsc_P N (m + 1) := by
  refine ⟨N + r + 2 * fsc_S N (N + r) + 2 * r, fun m hm ho z hzl hzr => ?_⟩
  by_cases hle : z ≤ f m
  · have := fsc_odd_sub_mem (N := N) (m := m) (y := f m - z) hN ho (by omega)
    rwa [show f m - (f m - z) = z by omega] at this
  · have := fsc_odd_add_mem (N := N) (r := r) (m := m) (y := z - f m) hN ho (by omega) (by omega)
    rwa [show f m + (z - f m) = z by omega] at this

private lemma fsc_near_mem (N r : ℕ) (hN : 4 ≤ N) :
    ∃ t, ∀ m, t ≤ m → ∀ z, f m ≤ z + r → z ≤ f m + r → z ∈ fsc_P N (m + 1) := by
  set c := ∑ i ∈ Finset.range N, f i
  obtain ⟨t_odd, ht_odd⟩ := fsc_odd_near_mem N (r + c) hN
  refine ⟨max (t_odd + 1) (max (N + 2 * r) (c + r + 6)), fun m hm z hzl hzr => ?_⟩
  by_cases he : Even m
  · by_cases hle : f m ≤ z
    · have := fsc_even_add_mem (N := N) (m := m) (y := z - f m) hN he (by omega)
      rwa [show f m + (z - f m) = z by omega] at this
    · have hrel := fsc_prefix_add_S_even hN (by omega) he
      have hfm1 : c ≤ f (m - 1) := by
        have := fsc_linear_lb (i := m - 1) (by omega)
        omega
      have hzS : z ≤ fsc_S N m := by omega
      have hho : ¬ Even (m - 1) := by
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, Nat.even_add_one] at he
        exact not_not.1 (by simpa using he)
      set u := fsc_S N m - z
      have hu_mem : u ∈ fsc_P N ((m - 1) + 1) :=
        ht_odd (m - 1) (by omega) hho u (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega] at hu_mem
      have hcomp := fsc_P_compl hu_mem
      rw [show fsc_S N m - u = z by omega] at hcomp
      exact fsc_P_mono (Nat.le_succ m) hcomp
  · exact ht_odd m (by omega) he z (by omega) (by omega)

/- Part (b) of Lemma 2: Reducing the maximum gap by 1 -/

private lemma fsc_gap_shrink_step {N w x h z : ℕ} (hN : 4 ≤ N) (hNh : N + 3 ≤ h)
    (hgap : fsc_HasGap N (w + 1) x)
    (hz1 : f h + x + 2 ≤ z) (hz2 : z + w + 2 < f h + f (h - 2)) :
    ∃ q ∈ fsc_P N (h + 1), z ≤ q ∧ q ≤ z + w := by
  -- Extract consecutive sums `d, d + 1` from `{h - 2, h - 1, h}`
  have hpair : ∃ d : ℕ, f h ≤ d + 1 ∧ d ≤ f h ∧
      (∃ J₀ ⊆ Finset.Ico (h - 2) (h + 1), d = ∑ i ∈ J₀, f i) ∧
      (∃ J₁ ⊆ Finset.Ico (h - 2) (h + 1), d + 1 = ∑ i ∈ J₁, f i) := by
    have hJ_single : ({h} : Finset ℕ) ⊆ Finset.Ico (h - 2) (h + 1) := by
      intro i hi; simp only [Finset.mem_singleton] at hi; subst hi
      simp only [Finset.mem_Ico]; omega
    have hJ_pair : ({h - 2, h - 1} : Finset ℕ) ⊆ Finset.Ico (h - 2) (h + 1) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_Ico]; omega
    have hsum_pair : ∑ i ∈ ({h - 2, h - 1} : Finset ℕ), f i = f (h - 2) + f (h - 1) := by
      rw [Finset.sum_pair (by omega)]
    by_cases he : Even (h - 2)
    · have hrec := fsc_add_two_even (m := h - 2) (by omega) he
      rw [show h - 2 + 2 = h by omega, show h - 2 + 1 = h - 1 by omega] at hrec
      refine ⟨f h, by omega, le_rfl, ⟨{h}, hJ_single, by simp⟩,
        ⟨{h - 2, h - 1}, hJ_pair, by rw [hsum_pair]; omega⟩⟩
    · have hrec := fsc_add_two_odd (m := h - 2) (by omega) he
      rw [show h - 2 + 2 = h by omega, show h - 2 + 1 = h - 1 by omega] at hrec
      refine ⟨f (h - 2) + f (h - 1), by omega, by omega,
        ⟨{h - 2, h - 1}, hJ_pair, hsum_pair.symm⟩,
        ⟨{h}, hJ_single, by simp; omega⟩⟩
  rcases hpair with ⟨d, hd1, hd2, ⟨J₀, hJ₀, hdJ₀⟩, ⟨J₁, hJ₁, hdJ₁⟩⟩
  set m := z - (d + 1)
  have hmz : m + (d + 1) = z := by omega
  rcases hgap m (by omega) with ⟨p, hp, hmp, hpu⟩
  have hplt : p < f (h - 2) := by omega
  have hpP : p ∈ fsc_P N (h - 2) := fsc_mem_P_of_lt hN (by omega) hp hplt
  by_cases hpm : p = m
  · refine ⟨p + (d + 1), fsc_P_add_disjoint' (by omega) (by omega) hpP hJ₁ hdJ₁,
      by omega, by omega⟩
  · refine ⟨p + d, fsc_P_add_disjoint' (by omega) (by omega) hpP hJ₀ hdJ₀,
      by omega, by omega⟩

private lemma fsc_lemma2 {N w x : ℕ} (hN : 4 ≤ N) (hgap : fsc_HasGap N (w + 1) x) :
    ∃ x', fsc_HasGap N w x' := by
  set c := ∑ i ∈ Finset.range N, f i
  set r := x + c + w + 10
  obtain ⟨t₁, ht₁⟩ := fsc_near_mem N r hN
  set H := max (max t₁ (N + 6)) (w + 14)
  refine ⟨f H, fun n hn => ?_⟩
  -- Find `h ≥ H` with `f h ≤ n < f (h + 1)`
  have hex : ∃ k : ℕ, n < f (H + k) := by
    refine ⟨n + 3, ?_⟩
    have := fsc_linear_lb (i := H + (n + 3)) (by omega)
    omega
  classical
  let k := Nat.find hex
  have hk_spec : n < f (H + k) := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, add_zero] at hk_spec
    omega
  set h := H + (k - 1)
  have hH_le : H ≤ h := by omega
  have hfh_le : f h ≤ n := by
    change f (H + (k - 1)) ≤ n
    exact not_lt.1 (Nat.find_min hex (m := k - 1) (by omega))
  have hlt_fh1 : n < f (h + 1) := by
    rwa [show h + 1 = H + k by omega]
  by_cases hc1 : n ≤ f h + r
  · have hmem : n ∈ fsc_P N (h + 1) := ht₁ h (by omega) n (by omega) hc1
    exact ⟨n, fsc_P_subset_subsetSums hN hmem, le_rfl, by omega⟩
  · by_cases hc2 : f (h + 1) ≤ n + r
    · have hmem : n ∈ fsc_P N (h + 2) := ht₁ (h + 1) (by omega) n hc2 (by omega)
      exact ⟨n, fsc_P_subset_subsetSums hN hmem, le_rfl, by omega⟩
    · by_cases hc3 : n + w + 2 < f h + f (h - 2)
      · rcases fsc_gap_shrink_step hN (by omega) hgap (by omega) hc3 with ⟨q, hq, hnq, hqu⟩
        exact ⟨q, fsc_P_subset_subsetSums hN hq, hnq, hqu⟩
      · -- Upper middle: apply gap-shrink to the complement `z = S N (h + 1) - (n + w)`
        have hSb := fsc_S_succ_bounds hN (h := h) (by omega)
        have hrec1 := erdos_346.variants.f_add_two (h - 1) (by omega)
        rw [show h - 1 + 2 = h + 1 by omega, show h - 1 + 1 = h by omega] at hrec1
        have hrec2 := erdos_346.variants.f_add_two (h - 3) (by omega)
        rw [show h - 3 + 2 = h - 1 by omega, show h - 3 + 1 = h - 2 by omega] at hrec2
        have hrec3 := erdos_346.variants.f_add_two (h - 4) (by omega)
        rw [show h - 4 + 2 = h - 2 by omega, show h - 4 + 1 = h - 3 by omega] at hrec3
        have hfh4 : w + 8 ≤ f (h - 4) := by
          have := fsc_linear_lb (i := h - 4) (by omega)
          omega
        have hdiff : f (h + 1) + w + 5 ≤ f h + 2 * f (h - 2) := by
          split_ifs at hrec1 hrec2 hrec3 <;> omega
        set Sh := fsc_S N (h + 1)
        set z := Sh - (n + w)
        have hz1 : f h + x + 2 ≤ z := by omega
        have hz2 : z + w + 2 < f h + f (h - 2) := by omega
        rcases fsc_gap_shrink_step hN (by omega) hgap hz1 hz2 with ⟨q, hq, hzq, hqu⟩
        have hqS : q ≤ Sh := by omega
        have hp_mem : Sh - q ∈ fsc_P N (h + 1) := fsc_P_compl hq
        exact ⟨Sh - q, fsc_P_subset_subsetSums hN hp_mem, by omega, by omega⟩

private lemma fsc_gap_zero {N : ℕ} (hN : 4 ≤ N) (v : ℕ) :
    (∃ x, fsc_HasGap N v x) → ∃ x, fsc_HasGap N 0 x := by
  induction v with
  | zero => exact id
  | succ v ih =>
    rintro ⟨x, hx⟩
    exact ih (fsc_lemma2 hN hx)

private lemma fsc_tail_complete (N : ℕ) (hN : 4 ≤ N) :
    IsAddComplete (fsc_tailSet N) := by
  obtain ⟨v, x, hx⟩ := fsc_lemma1 N hN
  obtain ⟨x₀, hx₀⟩ := fsc_gap_zero hN v ⟨x, hx⟩
  rw [IsAddComplete, Filter.eventually_atTop]
  refine ⟨x₀, fun n hn => ?_⟩
  rcases hx₀ n hn with ⟨p, hp, hnp, hpn⟩
  have hpeq : p = n := by omega
  rwa [← hpeq]

theorem erdos_346.variants.f_isAddStronglyCompleteNatSeq : IsAddStronglyCompleteNatSeq f := by
  intro n
  have hsub : fsc_tailSet (max n 4) ⊆ Set.range (fun m => f (n + m)) := by
    rintro _ ⟨m, rfl⟩
    refine ⟨max n 4 - n + m, ?_⟩
    dsimp only
    congr 1
    omega
  exact (fsc_tail_complete (max n 4) (le_max_right n 4)).mono hsub

end OpenProofs.Erdos346
