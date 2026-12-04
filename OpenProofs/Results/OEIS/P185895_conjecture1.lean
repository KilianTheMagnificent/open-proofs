import FormalConjectures.OEIS.«185895»

/-!
# `OeisA185895.conjecture1`

Upstream: `OeisA185895.conjecture1` (category research solved), `FormalConjectures/OEIS/185895.lean` line 111.
Proof idea: Expanding `P n = ∏_{k=1}^n (1 - X^k / k!)` gives `coeff (P n) n = ∑_j (-1)^j L_j(n)`,
where `L_j(n)` sums `∏_{s ∈ S} 1/s!` over subsets `S ⊆ {1, ..., n}` of size `j` and sum `n`, and
multinomial divisibility shows `coeff (P n) n * n!` is already an integer so `(a n : ℚ) = coeff (P n) n * n!`.
Stratifying subsets of `[b, ∞)` by their least missing element `g ≥ b`, a one-step down map
(decrementing the least element above `g`) yields `W b j m g ≤ W b j (m-1) (g+1)/(g+1) + W b j (m-1) g/(g+2)`.
Iterating this `a` times on the `a`-th piece of the inclusion-exclusion expansion of `L 1 (k-1) n`
gives `L 1 (k-1) n ≤ (99/100) * L 1 k n < L 1 k n` for all `k ≥ 1` and `n ≥ k(k+1)/2`.
Hence the nonzero layers `L_1(n) < ... < L_m(n)` strictly increase up to the maximal triangular index `m`,
forcing `(-1)^m * a n > 0` for every `n`, so `a n * a (n - 1) < 0` holds iff `n` is triangular.
-/

open Polynomial
open OeisA185895

namespace OpenProofs.OeisA185895

section Helpers

/-- Weight `∏_{x ∈ S} (1 / x!)` of a finite set of natural numbers. -/
private def partWeight (S : Finset ℕ) : ℚ :=
  ∏ x ∈ S, (1 / (x.factorial : ℚ))

private lemma partWeight_pos (S : Finset ℕ) : 0 < partWeight S := by
  unfold partWeight
  apply Finset.prod_pos
  intro x _
  positivity

private lemma partWeight_nonneg (S : Finset ℕ) : 0 ≤ partWeight S :=
  le_of_lt (partWeight_pos S)

private lemma partWeight_insert {x : ℕ} {S : Finset ℕ} (hx : x ∉ S) :
    partWeight (insert x S) = (1 / (x.factorial : ℚ)) * partWeight S := by
  unfold partWeight
  exact Finset.prod_insert hx

/-- Minimum sum of `j` distinct natural numbers all at least `b`: `b + (b+1) + ... + (b+j-1)`. -/
private def minSum (b j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (b + i)

private lemma minSum_zero (b : ℕ) : minSum b 0 = 0 := by
  simp [minSum]

private lemma minSum_succ (b j : ℕ) : minSum b (j + 1) = b + minSum (b + 1) j := by
  unfold minSum
  rw [Finset.sum_range_succ']
  simp [add_comm, add_left_comm]

private lemma minSum_succ_right (b j : ℕ) : minSum b (j + 1) = minSum b j + (b + j) := by
  unfold minSum
  rw [Finset.sum_range_succ]

private lemma minSum_one_eq_tri (k : ℕ) : minSum 1 k = k * (k + 1) / 2 := by
  induction k with
  | zero => simp [minSum]
  | succ k ih =>
    rw [minSum_succ_right, ih]
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have h2' : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hmul : 2 * (k * (k + 1) / 2 + (1 + k)) = (k + 1) * (k + 1 + 1) := by
      nlinarith
    omega

private lemma minSum_split (a k : ℕ) (hak : a ≤ k) :
    minSum 1 a + minSum (a + 1) (k - a) = minSum 1 k := by
  unfold minSum
  have h1 : ∑ i ∈ Finset.range (k - a), (a + 1 + i) = ∑ i ∈ Finset.range (k - a), (1 + (a + i)) := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [h1, ← Finset.sum_range_add (fun i => 1 + i) a (k - a), Nat.add_sub_of_le hak]

private lemma minSum_one_strictMono : StrictMono (minSum 1) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [minSum_succ_right]
  omega

private lemma minSum_le_sum (b : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, b ≤ x) :
    minSum b S.card ≤ ∑ x ∈ S, x := by
  induction hcard : S.card generalizing b S with
  | zero =>
    rw [minSum_zero]
    exact Nat.zero_le _
  | succ j ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x0 := S.min' hne
    have hx0_mem : x0 ∈ S := Finset.min'_mem S hne
    have hx0_ge : b ≤ x0 := hS x0 hx0_mem
    have hS' : ∀ y ∈ S.erase x0, b + 1 ≤ y := by
      intro y hy
      have hy_mem : y ∈ S := Finset.mem_of_mem_erase hy
      have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
      have hx0_le : x0 ≤ y := Finset.min'_le S y hy_mem
      omega
    have hcard' : (S.erase x0).card = j := by
      rw [Finset.card_erase_of_mem hx0_mem, hcard]
      omega
    have hih := ih (b + 1) (S.erase x0) hS' hcard'
    rw [minSum_succ]
    have hsum : ∑ x ∈ S, x = x0 + ∑ y ∈ S.erase x0, y := by
      rw [add_comm, Finset.sum_erase_add S _ hx0_mem]
    omega

private lemma sum_Ico_eq_minSum (b j : ℕ) :
    ∑ x ∈ Finset.Ico b (b + j), x = minSum b j := by
  induction j with
  | zero => simp [minSum]
  | succ j ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih, minSum_succ_right]

/-- Subsets of `[b, m]` of cardinality `j` and sum `m`. -/
private def layerSets (b j m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc b m).powerset.filter (fun S => S.card = j ∧ ∑ x ∈ S, x = m)

private lemma mem_layerSets {b j m : ℕ} {S : Finset ℕ} :
    S ∈ layerSets b j m ↔ (∀ x ∈ S, b ≤ x) ∧ S.card = j ∧ ∑ x ∈ S, x = m := by
  simp only [layerSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨hsub, hcard, hsum⟩
    exact ⟨fun x hx => (hsub hx).1, hcard, hsum⟩
  · rintro ⟨hge, hcard, hsum⟩
    refine ⟨fun x hx => ⟨hge x hx, ?_⟩, hcard, hsum⟩
    calc x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
      _ = m := hsum

/-- Layer weight sum `L^{(b)}_j(m)`. -/
private def layerSum (b j m : ℕ) : ℚ :=
  ∑ S ∈ layerSets b j m, partWeight S

private lemma layerSum_nonneg (b j m : ℕ) : 0 ≤ layerSum b j m :=
  Finset.sum_nonneg (fun S _ => partWeight_nonneg S)

private lemma layerSum_eq_zero_of_lt {b j m : ℕ} (h : m < minSum b j) :
    layerSum b j m = 0 := by
  have hempty : layerSets b j m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_layerSets] at hS
    have hle := minSum_le_sum b S hS.1
    rw [hS.2.1, hS.2.2] at hle
    omega
  simp [layerSum, hempty]

private lemma layerSum_zero_eq_zero {b m : ℕ} (hm : 0 < m) :
    layerSum b 0 m = 0 := by
  have hempty : layerSets b 0 m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_layerSets] at hS
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hS.2.1
    subst hS0
    simp at hS
    omega
  simp [layerSum, hempty]

private lemma layerSum_pos {b j m : ℕ} (hj : 1 ≤ j) (hm : minSum b j ≤ m) :
    0 < layerSum b j m := by
  let S0 : Finset ℕ := insert (b + j - 1 + (m - minSum b j)) (Finset.Ico b (b + j - 1))
  have hnotmem : b + j - 1 + (m - minSum b j) ∉ Finset.Ico b (b + j - 1) := by
    simp only [Finset.mem_Ico]
    omega
  have hS0_mem : S0 ∈ layerSets b j m := by
    rw [mem_layerSets]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [S0, Finset.mem_insert, Finset.mem_Ico] at hx
      rcases hx with rfl | ⟨h1, _⟩ <;> omega
    · rw [Finset.card_insert_of_notMem hnotmem, Nat.card_Ico]
      omega
    · rw [Finset.sum_insert hnotmem]
      have hico : b + j - 1 = b + (j - 1) := by omega
      rw [hico, sum_Ico_eq_minSum]
      have hms : minSum b j = minSum b (j - 1) + (b + (j - 1)) := by
        have := minSum_succ_right b (j - 1)
        rwa [Nat.sub_add_cancel hj] at this
      omega
  unfold layerSum
  exact Finset.sum_pos' (fun S _ => partWeight_nonneg S) ⟨S0, hS0_mem, partWeight_pos S0⟩

/- ### Part 1: Polynomial expansion and integrality of `coeff (P n) n * n!` -/

private lemma prod_factorial_dvd_sum_factorial (S : Finset ℕ) :
    (∏ x ∈ S, x.factorial) ∣ (∑ x ∈ S, x).factorial := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs]
    exact dvd_trans (mul_dvd_mul_left x.factorial ih)
      (Nat.factorial_mul_factorial_dvd_factorial_add x (∑ y ∈ s, y))

private lemma P_eq_sum_powerset (n : ℕ) :
    P n = ∑ S ∈ (Finset.Icc 1 n).powerset,
      C ((-1 : ℚ) ^ S.card * partWeight S) * X ^ (∑ x ∈ S, x) := by
  have hP : P n = ∏ k ∈ Finset.Icc 1 n, (1 - C (1 / (k.factorial : ℚ)) * X ^ k) := rfl
  rw [hP]
  have hrew : (∏ k ∈ Finset.Icc 1 n, (1 - C (1 / (k.factorial : ℚ)) * X ^ k)) =
      ∏ k ∈ Finset.Icc 1 n, (1 + C (-(1 / (k.factorial : ℚ))) * X ^ k) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [map_neg]
    ring
  rw [hrew, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hneg : ∏ x ∈ S, (-(1 / (x.factorial : ℚ))) =
      (-1 : ℚ) ^ S.card * partWeight S := by
    unfold partWeight
    rw [← Finset.prod_const (-1 : ℚ), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _
    ring
  rw [hneg]

private lemma coeff_P_eq_sum_layerSum (n : ℕ) :
    coeff (P n) n = ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * layerSum 1 j n := by
  rw [P_eq_sum_powerset, finsetSum_coeff]
  have h1 : ∑ S ∈ (Finset.Icc 1 n).powerset,
      coeff (C ((-1 : ℚ) ^ S.card * partWeight S) * X ^ (∑ x ∈ S, x)) n =
      ∑ S ∈ (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = n),
        (-1 : ℚ) ^ S.card * partWeight S := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    rw [coeff_C_mul_X_pow]
    by_cases h : ∑ x ∈ S, x = n
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [h1]
  have hmaps : ∀ S ∈ (Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = n),
      S.card ∈ Finset.range (n + 1) := by
    intro S hS
    rw [Finset.mem_range]
    have hsub : S ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hcard : S.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro j _
  have hfilt : ((Finset.Icc 1 n).powerset.filter (fun S => ∑ x ∈ S, x = n)).filter
      (fun S => S.card = j) = layerSets 1 j n := by
    ext S
    simp only [layerSets, Finset.mem_filter, and_assoc]
    tauto
  rw [hfilt, layerSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(mem_layerSets.mp hS).2.1]

private lemma coeff_P_mul_factorial_isInt (n : ℕ) :
    ∃ z : ℤ, coeff (P n) n * (n.factorial : ℚ) = (z : ℚ) := by
  rw [P_eq_sum_powerset, finsetSum_coeff, Finset.sum_mul]
  have hterm : ∀ S ∈ (Finset.Icc 1 n).powerset,
      ∃ z : ℤ, coeff (C ((-1 : ℚ) ^ S.card * partWeight S) * X ^ (∑ x ∈ S, x)) n *
        (n.factorial : ℚ) = (z : ℚ) := by
    intro S _
    rw [coeff_C_mul_X_pow]
    split_ifs with hsum
    · have hdvd : (∏ x ∈ S, x.factorial) ∣ n.factorial := by
        rw [hsum]
        exact prod_factorial_dvd_sum_factorial S
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(-1 : ℤ) ^ S.card * (q : ℤ), ?_⟩
      have hprod_ne : (∏ x ∈ S, (x.factorial : ℚ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro x _
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
      have hw : partWeight S = (∏ x ∈ S, (x.factorial : ℚ))⁻¹ := by
        unfold partWeight
        simp only [one_div]
        rw [← Finset.prod_inv_distrib]
      rw [hw]
      have hq' : (n.factorial : ℚ) = (∏ x ∈ S, (x.factorial : ℚ)) * (q : ℚ) := by
        have := congrArg (fun k : ℕ => (k : ℚ)) hq
        simpa [Nat.cast_prod] using this
      rw [hq']
      push_cast
      field_simp [hprod_ne]
    · exact ⟨0, by simp⟩
  choose f hf using hterm
  refine ⟨∑ S ∈ (Finset.Icc 1 n).powerset.attach, f S.1 S.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.Icc 1 n).powerset]
  apply Finset.sum_congr rfl
  intro S _
  exact hf S.1 S.2

private lemma cast_a_eq (n : ℕ) :
    (a n : ℚ) = coeff (P n) n * (n.factorial : ℚ) := by
  by_cases hn : n = 0
  · subst hn
    have ha0 : a 0 = 1 := rfl
    have hP0 : P 0 = 1 := by
      have h : P 0 = ∏ k ∈ Finset.Icc 1 0, (1 - C (1 / (k.factorial : ℚ)) * X ^ k) := rfl
      rw [h]
      simp
    rw [ha0, hP0]
    simp
  · have ha : a n = (coeff (P n) n * (n.factorial : ℚ)).floor := by
      change (if n = 0 then 1 else (coeff (P n) n * (n.factorial : ℚ)).floor) = _
      exact if_neg hn
    obtain ⟨z, hz⟩ := coeff_P_mul_factorial_isInt n
    have hfl : (z : ℚ).floor = z := by
      change ⌊(z : ℚ)⌋ = z
      exact Int.floor_intCast z
    rw [ha, hz, hfl]

/- ### Part 2: First gap, gap stratification, and the one-step down map -/

private lemma Icc_sdiff_nonempty (b : ℕ) (S : Finset ℕ) :
    ((Finset.Icc b (b + S.card)) \ S).Nonempty := by
  rw [Finset.sdiff_nonempty]
  intro hsub
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hle
  omega

/-- Least integer `g ≥ b` not belonging to `S`. -/
private def firstGap (b : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.Icc b (b + S.card)) \ S).min' (Icc_sdiff_nonempty b S)

private lemma firstGap_ge (b : ℕ) (S : Finset ℕ) : b ≤ firstGap b S := by
  have hmem := Finset.min'_mem _ (Icc_sdiff_nonempty b S)
  exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hmem).1).1

private lemma firstGap_le (b : ℕ) (S : Finset ℕ) : firstGap b S ≤ b + S.card := by
  have hmem := Finset.min'_mem _ (Icc_sdiff_nonempty b S)
  exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hmem).1).2

private lemma firstGap_notMem (b : ℕ) (S : Finset ℕ) : firstGap b S ∉ S := by
  have hmem := Finset.min'_mem _ (Icc_sdiff_nonempty b S)
  exact (Finset.mem_sdiff.mp hmem).2

private lemma mem_of_lt_firstGap {b x : ℕ} {S : Finset ℕ}
    (hbx : b ≤ x) (hxg : x < firstGap b S) : x ∈ S := by
  by_contra hx
  have hle : firstGap b S ≤ b + S.card := firstGap_le b S
  have hmem : x ∈ (Finset.Icc b (b + S.card)) \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hbx, by omega⟩, hx⟩
  have := Finset.min'_le _ x hmem
  exact not_le.mpr hxg this

private lemma firstGap_eq_iff {b g : ℕ} {S : Finset ℕ} :
    firstGap b S = g ↔ b ≤ g ∧ g ∉ S ∧ ∀ x, b ≤ x → x < g → x ∈ S := by
  constructor
  · rintro rfl
    exact ⟨firstGap_ge b S, firstGap_notMem b S, fun _ h1 h2 => mem_of_lt_firstGap h1 h2⟩
  · rintro ⟨hbg, hg, hlt⟩
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      exact hg (mem_of_lt_firstGap hbg hgt)
    · by_contra hlt'
      push Not at hlt'
      exact firstGap_notMem b S (hlt (firstGap b S) (firstGap_ge b S) hlt')

/-- Subsets in `layerSets b j m` whose first gap at or above `b` equals `g`. -/
private def gapSets (b j m g : ℕ) : Finset (Finset ℕ) :=
  (layerSets b j m).filter (fun S => firstGap b S = g)

/-- Stratified weight sum `W b j m g`. -/
private def gapSum (b j m g : ℕ) : ℚ :=
  ∑ S ∈ gapSets b j m g, partWeight S

private lemma gapSum_nonneg (b j m g : ℕ) : 0 ≤ gapSum b j m g :=
  Finset.sum_nonneg (fun S _ => partWeight_nonneg S)

private lemma gapSum_eq_zero_of_gt {b j m g : ℕ} (hg : b + j < g) :
    gapSum b j m g = 0 := by
  have hempty : gapSets b j m g = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [gapSets, Finset.mem_filter, mem_layerSets] at hS
    have hle := firstGap_le b S
    rw [hS.1.2.1, hS.2] at hle
    omega
  simp [gapSum, hempty]

private lemma layerSum_eq_sum_gapSum (b j m : ℕ) :
    layerSum b j m = ∑ g ∈ Finset.Icc b (b + j), gapSum b j m g := by
  unfold layerSum gapSum gapSets
  rw [← Finset.sum_fiberwise_of_maps_to (g := firstGap b)]
  intro S hS
  rw [Finset.mem_Icc]
  have hcard := (mem_layerSets.mp hS).2.1
  exact ⟨firstGap_ge b S, by rw [← hcard]; exact firstGap_le b S⟩

private lemma gapSum_eq_layerSum_succ (b j m : ℕ) :
    gapSum b j m b = layerSum (b + 1) j m := by
  unfold gapSum layerSum
  congr 1
  ext S
  simp only [gapSets, Finset.mem_filter, mem_layerSets, firstGap_eq_iff]
  constructor
  · rintro ⟨⟨hge, hcard, hsum⟩, ⟨_, hb, _⟩⟩
    refine ⟨fun x hx => ?_, hcard, hsum⟩
    have := hge x hx
    have hne : x ≠ b := fun h => hb (h ▸ hx)
    omega
  · rintro ⟨hge, hcard, hsum⟩
    refine ⟨⟨fun x hx => by have := hge x hx; omega, hcard, hsum⟩, le_rfl, ?_, fun x h1 h2 => by omega⟩
    intro hb
    have := hge b hb
    omega

private lemma gapSum_shift {b j m g : ℕ} (hm : b ≤ m) (hg : b + 1 ≤ g) :
    gapSum b (j + 1) m g = (1 / (b.factorial : ℚ)) * gapSum (b + 1) j (m - b) g := by
  unfold gapSum
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun S => S.erase b) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [gapSets, Finset.mem_filter, mem_layerSets, firstGap_eq_iff] at hS ⊢
    rcases hS with ⟨⟨hge, hcard, hsum⟩, ⟨_, hgS, hlt⟩⟩
    have hbS : b ∈ S := hlt b le_rfl (by omega)
    refine ⟨⟨?_, ?_, ?_⟩, hg, ?_, ?_⟩
    · intro x hx
      have hxS := Finset.mem_of_mem_erase hx
      have hne := Finset.ne_of_mem_erase hx
      have := hge x hxS
      omega
    · rw [Finset.card_erase_of_mem hbS, hcard]
      omega
    · have := Finset.sum_erase_add S (fun x => x) hbS
      omega
    · exact fun h => hgS (Finset.mem_of_mem_erase h)
    · intro x h1 h2
      exact Finset.mem_erase.mpr ⟨by omega, hlt x (by omega) h2⟩
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_coe, gapSets, Finset.mem_filter, firstGap_eq_iff] at hS1 hS2
    dsimp only at heq
    have hb1 : b ∈ S1 := hS1.2.2.2 b le_rfl (by omega)
    have hb2 : b ∈ S2 := hS2.2.2.2 b le_rfl (by omega)
    have h1 : insert b (S1.erase b) = S1 := Finset.insert_erase hb1
    have h2 : insert b (S2.erase b) = S2 := Finset.insert_erase hb2
    rw [← h1, ← h2, heq]
  · intro T hT
    simp only [Finset.mem_coe, gapSets, Finset.mem_filter, mem_layerSets, firstGap_eq_iff] at hT
    rcases hT with ⟨⟨hge, hcard, hsum⟩, ⟨_, hgT, hlt⟩⟩
    have hbT : b ∉ T := fun hb => by have := hge b hb; omega
    refine ⟨insert b T, ?_, Finset.erase_insert hbT⟩
    simp only [Finset.mem_coe, gapSets, Finset.mem_filter, mem_layerSets, firstGap_eq_iff]
    refine ⟨⟨?_, ?_, ?_⟩, by omega, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact le_rfl
      · have := hge x hxT; omega
    · rw [Finset.card_insert_of_notMem hbT, hcard]
    · rw [Finset.sum_insert hbT, hsum]
      omega
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, hgT⟩
    · intro x h1 h2
      by_cases hxb : x = b
      · rw [hxb]; exact Finset.mem_insert_self b T
      · exact Finset.mem_insert_of_mem (hlt x (by omega) h2)
  · intro S hS
    simp only [gapSets, Finset.mem_filter, firstGap_eq_iff] at hS
    have hbS : b ∈ S := hS.2.2.2 b le_rfl (by omega)
    have h1 : insert b (S.erase b) = S := Finset.insert_erase hbS
    conv_lhs => rw [← h1]
    exact partWeight_insert (Finset.notMem_erase b S)

private lemma layerSum_decomp {b j m : ℕ} (hm : b ≤ m) :
    layerSum b (j + 1) m =
      layerSum (b + 1) (j + 1) m + (1 / (b.factorial : ℚ)) * layerSum (b + 1) j (m - b) := by
  rw [layerSum_eq_sum_gapSum b (j + 1) m]
  have hIcc : Finset.Icc b (b + (j + 1)) = insert b (Finset.Icc (b + 1) (b + 1 + j)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), gapSum_eq_layerSum_succ]
  congr 1
  rw [layerSum_eq_sum_gapSum (b + 1) j (m - b), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.mem_Icc] at hg
  exact gapSum_shift hm hg.1

/-- Every set in `gapSets b j m g` with `m > minSum b j` has an element strictly greater than `g`. -/
private lemma exists_gt_firstGap {b j m g : ℕ} {S : Finset ℕ}
    (hS : S ∈ gapSets b j m g) (hm : minSum b j < m) :
    (S.filter (fun x => g < x)).Nonempty := by
  rw [gapSets, Finset.mem_filter, mem_layerSets, firstGap_eq_iff] at hS
  rcases hS with ⟨⟨hge, hcard, hsum⟩, ⟨hbg, hgS, hlt⟩⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hSeq : S = Finset.Ico b g := by
    ext x
    rw [Finset.mem_Ico]
    constructor
    · intro hx
      refine ⟨hge x hx, ?_⟩
      by_contra hnotlt
      push Not at hnotlt
      by_cases hxg : x = g
      · exact hgS (hxg ▸ hx)
      · have : x ∈ S.filter (fun y => g < y) := Finset.mem_filter.mpr ⟨hx, by omega⟩
        rw [hempty] at this
        exact Finset.notMem_empty x this
    · rintro ⟨h1, h2⟩
      exact hlt x h1 h2
  have hcard_eq : j = g - b := by
    rw [← hcard, hSeq, Nat.card_Ico]
  have hsum_eq : m = minSum b j := by
    rw [← hsum, hSeq, hcard_eq]
    have hbg' : b + (g - b) = g := Nat.add_sub_of_le hbg
    conv_lhs => rw [← hbg']
    exact sum_Ico_eq_minSum b (g - b)
  omega

/-- Key one-step down inequality on `gapSum`. -/
private lemma gapSum_down_le {b j m g : ℕ} (hb : 1 ≤ b) (hm : minSum b j < m) (hg : b ≤ g) :
    gapSum b j m g ≤
      (1 / ((g + 1 : ℕ) : ℚ)) * gapSum b j (m - 1) (g + 1) +
      (1 / ((g + 2 : ℕ) : ℚ)) * gapSum b j (m - 1) g := by
  let A := (gapSets b j m g).filter (fun S => g + 1 ∈ S)
  let B := (gapSets b j m g).filter (fun S => g + 1 ∉ S)
  have hsplit : gapSum b j m g = (∑ S ∈ A, partWeight S) + ∑ S ∈ B, partWeight S := by
    unfold gapSum
    rw [← Finset.sum_filter_add_sum_filter_not (gapSets b j m g) (fun S => g + 1 ∈ S)]
  rw [hsplit]
  apply add_le_add
  · -- Case A: `g + 1 ∈ S`, map `S ↦ insert g (S.erase (g + 1))`
    let fA : Finset ℕ → Finset ℕ := fun S => insert g (S.erase (g + 1))
    have hA_maps : ∀ S ∈ A, fA S ∈ gapSets b j (m - 1) (g + 1) := by
      intro S hS
      simp only [A, gapSets, Finset.mem_filter, mem_layerSets, firstGap_eq_iff] at hS ⊢
      rcases hS with ⟨⟨⟨hge, hcard, hsum⟩, ⟨hbg, hgS, hlt⟩⟩, hgp1⟩
      have hg_not_er : g ∉ S.erase (g + 1) := fun h => hgS (Finset.mem_of_mem_erase h)
      refine ⟨⟨?_, ?_, ?_⟩, by omega, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hg
        · exact hge x (Finset.mem_of_mem_erase hx')
      · rw [Finset.card_insert_of_notMem hg_not_er, Finset.card_erase_of_mem hgp1, hcard]
        have : 1 ≤ S.card := Finset.card_pos.mpr ⟨g + 1, hgp1⟩
        omega
      · rw [Finset.sum_insert hg_not_er]
        have h1 := Finset.sum_erase_add S (fun x => x) hgp1
        have hgp1_le : g + 1 ≤ m := by
          calc g + 1 ≤ ∑ y ∈ S, y :=
                Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hgp1
            _ = m := hsum
        omega
      · simp only [fA, Finset.mem_insert, not_or]
        exact ⟨by omega, Finset.notMem_erase (g + 1) S⟩
      · intro x h1 h2
        by_cases hxg : x = g
        · rw [hxg]; exact Finset.mem_insert_self g _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hlt x h1 (by omega)⟩)
    have hA_inj : Set.InjOn fA (A : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      simp only [Finset.mem_coe, A, gapSets, Finset.mem_filter, firstGap_eq_iff] at hS1 hS2
      have hg1 : g ∉ S1 := hS1.1.2.2.1
      have hg2 : g ∉ S2 := hS2.1.2.2.1
      have hgp1 : g + 1 ∈ S1 := hS1.2
      have hgp2 : g + 1 ∈ S2 := hS2.2
      have hrec1 : insert (g + 1) ((fA S1).erase g) = S1 := by
        simp only [fA]
        rw [Finset.erase_insert (fun h => hg1 (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hgp1]
      have hrec2 : insert (g + 1) ((fA S2).erase g) = S2 := by
        simp only [fA]
        rw [Finset.erase_insert (fun h => hg2 (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hgp2]
      rw [← hrec1, ← hrec2, heq]
    have hA_wt : ∀ S ∈ A, partWeight S = (1 / ((g + 1 : ℕ) : ℚ)) * partWeight (fA S) := by
      intro S hS
      simp only [A, gapSets, Finset.mem_filter, firstGap_eq_iff] at hS
      have hgS : g ∉ S := hS.1.2.2.1
      have hgp1 : g + 1 ∈ S := hS.2
      have hg_not_er : g ∉ S.erase (g + 1) := fun h => hgS (Finset.mem_of_mem_erase h)
      have h1 : partWeight S = (1 / (((g + 1).factorial : ℕ) : ℚ)) * partWeight (S.erase (g + 1)) := by
        conv_lhs => rw [← Finset.insert_erase hgp1]
        exact partWeight_insert (Finset.notMem_erase (g + 1) S)
      have h2 : partWeight (fA S) = (1 / ((g.factorial : ℕ) : ℚ)) * partWeight (S.erase (g + 1)) :=
        partWeight_insert hg_not_er
      rw [h1, h2, Nat.factorial_succ, Nat.cast_mul]
      have hne1 : ((g + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (g.factorial : ℚ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    calc ∑ S ∈ A, partWeight S
        = ∑ S ∈ A, (1 / ((g + 1 : ℕ) : ℚ)) * partWeight (fA S) :=
          Finset.sum_congr rfl hA_wt
      _ = (1 / ((g + 1 : ℕ) : ℚ)) * ∑ S ∈ A, partWeight (fA S) := by
          rw [← Finset.mul_sum]
      _ = (1 / ((g + 1 : ℕ) : ℚ)) * ∑ T ∈ A.image fA, partWeight T := by
          rw [Finset.sum_image hA_inj]
      _ ≤ (1 / ((g + 1 : ℕ) : ℚ)) * gapSum b j (m - 1) (g + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro T hT
            rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
            exact hA_maps S hS
          · intro T _ _
            exact partWeight_nonneg T
  · -- Case B: `g + 1 ∉ S`, lower the least element `x > g` of `S` by `1`.
    let minAbove : Finset ℕ → ℕ := fun S =>
      if h : (S.filter (fun x => g < x)).Nonempty then (S.filter (fun x => g < x)).min' h else 0
    let fB : Finset ℕ → Finset ℕ := fun S =>
      insert (minAbove S - 1) (S.erase (minAbove S))
    have hB_props : ∀ S ∈ B,
        minAbove S ∈ S ∧ g + 2 ≤ minAbove S ∧
        (∀ y ∈ S, g < y → minAbove S ≤ y) ∧ (minAbove S - 1) ∉ S := by
      intro S hS
      simp only [B, Finset.mem_filter] at hS
      have hne := exists_gt_firstGap hS.1 hm
      have hdef : minAbove S = (S.filter (fun x => g < x)).min' hne := dif_pos hne
      have hmem_f := Finset.min'_mem _ hne
      rw [← hdef, Finset.mem_filter] at hmem_f
      have hge2 : g + 2 ≤ minAbove S := by
        have hne1 : minAbove S ≠ g + 1 := fun h => hS.2 (h ▸ hmem_f.1)
        omega
      have hle_all : ∀ y ∈ S, g < y → minAbove S ≤ y := by
        intro y hy hgy
        rw [hdef]
        exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hgy⟩)
      have hnm : minAbove S - 1 ∉ S := by
        intro hmem
        have := hle_all (minAbove S - 1) hmem (by omega)
        omega
      exact ⟨hmem_f.1, hge2, hle_all, hnm⟩
    have hB_maps : ∀ S ∈ B, fB S ∈ gapSets b j (m - 1) g := by
      intro S hS
      obtain ⟨hxS, hxge2, _, hxm1_notS⟩ := hB_props S hS
      simp only [B, gapSets, Finset.mem_filter, mem_layerSets, firstGap_eq_iff] at hS ⊢
      rcases hS with ⟨⟨⟨hge, hcard, hsum⟩, ⟨hbg, hgS, hlt⟩⟩, _⟩
      have hxm1_not_er : minAbove S - 1 ∉ S.erase (minAbove S) :=
        fun h => hxm1_notS (Finset.mem_of_mem_erase h)
      refine ⟨⟨?_, ?_, ?_⟩, hg, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · omega
        · exact hge y (Finset.mem_of_mem_erase hy')
      · rw [Finset.card_insert_of_notMem hxm1_not_er, Finset.card_erase_of_mem hxS, hcard]
        have : 1 ≤ S.card := Finset.card_pos.mpr ⟨minAbove S, hxS⟩
        omega
      · rw [Finset.sum_insert hxm1_not_er]
        have h1 := Finset.sum_erase_add S (fun y => y) hxS
        have hx_le : minAbove S ≤ m := by
          calc minAbove S ≤ ∑ y ∈ S, y :=
                Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hxS
            _ = m := hsum
        omega
      · simp only [fB, Finset.mem_insert, not_or]
        exact ⟨by omega, fun h => hgS (Finset.mem_of_mem_erase h)⟩
      · intro y h1 h2
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hlt y h1 h2⟩)
    have hB_minAbove : ∀ S ∈ B, minAbove (fB S) = minAbove S - 1 := by
      intro S hS
      obtain ⟨_, hxge2, hle_all, _⟩ := hB_props S hS
      have hneT : ((fB S).filter (fun y => g < y)).Nonempty :=
        ⟨minAbove S - 1, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by omega⟩⟩
      change (if h : ((fB S).filter (fun y => g < y)).Nonempty
              then ((fB S).filter (fun y => g < y)).min' h else 0) = minAbove S - 1
      rw [dif_pos hneT]
      apply le_antisymm
      · exact Finset.min'_le _ (minAbove S - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by omega⟩)
      · apply Finset.le_min'
        intro y hy
        rw [Finset.mem_filter] at hy
        rcases Finset.mem_insert.mp hy.1 with rfl | hy'
        · exact le_rfl
        · have := hle_all y (Finset.mem_of_mem_erase hy') hy.2
          omega
    have hB_inj : Set.InjOn fB (B : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      have hS1' : S1 ∈ B := hS1
      have hS2' : S2 ∈ B := hS2
      obtain ⟨hx1, hxge1, _, hnm1⟩ := hB_props S1 hS1'
      obtain ⟨hx2, hxge2, _, hnm2⟩ := hB_props S2 hS2'
      have hmin1 := hB_minAbove S1 hS1'
      have hmin2 := hB_minAbove S2 hS2'
      have hx_eq : minAbove S1 = minAbove S2 := by
        have htmp : minAbove (fB S1) = minAbove (fB S2) := congrArg minAbove heq
        rw [hmin1, hmin2] at htmp
        omega
      have hrec1 : insert (minAbove S1) ((fB S1).erase (minAbove S1 - 1)) = S1 := by
        simp only [fB]
        rw [Finset.erase_insert (fun h => hnm1 (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hx1]
      have hrec2 : insert (minAbove S2) ((fB S2).erase (minAbove S2 - 1)) = S2 := by
        simp only [fB]
        rw [Finset.erase_insert (fun h => hnm2 (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hx2]
      rw [← hrec1, ← hrec2, hx_eq, heq]
    have hB_wt : ∀ S ∈ B, partWeight S ≤ (1 / ((g + 2 : ℕ) : ℚ)) * partWeight (fB S) := by
      intro S hS
      obtain ⟨hxS, hxge2, _, hxm1_notS⟩ := hB_props S hS
      have hxm1_not_er : minAbove S - 1 ∉ S.erase (minAbove S) :=
        fun h => hxm1_notS (Finset.mem_of_mem_erase h)
      have h1 : partWeight S =
          (1 / (((minAbove S).factorial : ℕ) : ℚ)) * partWeight (S.erase (minAbove S)) := by
        conv_lhs => rw [← Finset.insert_erase hxS]
        exact partWeight_insert (Finset.notMem_erase (minAbove S) S)
      have h2 : partWeight (fB S) =
          (1 / ((((minAbove S - 1).factorial : ℕ)) : ℚ)) * partWeight (S.erase (minAbove S)) :=
        partWeight_insert hxm1_not_er
      have hfac : (minAbove S).factorial = minAbove S * (minAbove S - 1).factorial := by
        have hpos : 1 ≤ minAbove S := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ, Nat.sub_add_cancel hpos]
      have hEq : partWeight S = (1 / ((minAbove S : ℕ) : ℚ)) * partWeight (fB S) := by
        rw [h1, h2, hfac, Nat.cast_mul]
        have hne1 : ((minAbove S : ℕ) : ℚ) ≠ 0 := by
          exact Nat.cast_ne_zero.mpr (by omega)
        have hne2 : (((minAbove S - 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      rw [hEq]
      apply mul_le_mul_of_nonneg_right _ (partWeight_nonneg _)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hxge2
    calc ∑ S ∈ B, partWeight S
        ≤ ∑ S ∈ B, (1 / ((g + 2 : ℕ) : ℚ)) * partWeight (fB S) :=
          Finset.sum_le_sum hB_wt
      _ = (1 / ((g + 2 : ℕ) : ℚ)) * ∑ S ∈ B, partWeight (fB S) := by
          rw [← Finset.mul_sum]
      _ = (1 / ((g + 2 : ℕ) : ℚ)) * ∑ T ∈ B.image fB, partWeight T := by
          rw [Finset.sum_image hB_inj]
      _ ≤ (1 / ((g + 2 : ℕ) : ℚ)) * gapSum b j (m - 1) g := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro T hT
            rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
            exact hB_maps S hS
          · intro T _ _
            exact partWeight_nonneg T

/- ### Part 3: Iterating the down inequality via `binomBound` -/

private def binomTerm (s h r : ℕ) : ℚ :=
  ((Nat.choose s r : ℚ) * ((h - r).factorial : ℚ) / (h.factorial : ℚ)) *
  (1 / (((h - r + 2 : ℕ) : ℚ) ^ (s - r)))

private def binomBound (b s h : ℕ) : ℚ :=
  if h < b then 0
  else ∑ r ∈ Finset.range (h - b + 1), binomTerm s h r

private lemma binomTerm_nonneg (s h r : ℕ) : 0 ≤ binomTerm s h r := by
  unfold binomTerm
  positivity

private lemma binomBound_nonneg (b s h : ℕ) : 0 ≤ binomBound b s h := by
  unfold binomBound
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg (fun r _ => binomTerm_nonneg s h r)

private lemma binomBound_zero {b h : ℕ} (hb : b ≤ h) : binomBound b 0 h = 1 := by
  unfold binomBound
  rw [if_neg (not_lt.mpr hb), Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (h - b), binomTerm 0 h (k + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [binomTerm]
  rw [hrest, zero_add]
  unfold binomTerm
  have hfac : (h.factorial : ℚ) ≠ 0 := by positivity
  simp [hfac]

private lemma binomBound_step {b s h : ℕ} (hb1 : 1 ≤ b) (hbh : b ≤ h) :
    binomBound b s h / ((h + 2 : ℕ) : ℚ) + binomBound b s (h - 1) / (h : ℚ) ≤
      binomBound b (s + 1) h := by
  by_cases heq : h = b
  · subst h
    have hlt : b - 1 < b := by omega
    simp only [binomBound, if_neg (not_lt.mpr le_rfl), if_pos hlt, zero_div, add_zero, Nat.sub_self,
      zero_add, Finset.range_one, Finset.sum_singleton, binomTerm, Nat.choose_zero_right,
      Nat.sub_zero, Nat.cast_one, one_mul]
    have hfac : (b.factorial : ℚ) ≠ 0 := by positivity
    rw [div_self hfac, one_mul, one_mul, pow_succ]
    ring_nf
    exact le_rfl
  · have hgt : b < h := by omega
    have hd : h - b = (h - 1 - b) + 1 := by omega
    simp only [binomBound, if_neg (not_lt.mpr hbh), if_neg (by omega : ¬ h - 1 < b)]
    rw [Finset.sum_div, Finset.sum_div, hd]
    have hRHS : ∑ r ∈ Finset.range (h - 1 - b + 1 + 1), binomTerm (s + 1) h r =
        binomTerm (s + 1) h 0 +
          ∑ r ∈ Finset.range (h - 1 - b + 1), binomTerm (s + 1) h (r + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    have hLHS1 : ∑ r ∈ Finset.range (h - 1 - b + 1 + 1), binomTerm s h r / ((h + 2 : ℕ) : ℚ) =
        binomTerm s h 0 / ((h + 2 : ℕ) : ℚ) +
          ∑ r ∈ Finset.range (h - 1 - b + 1), binomTerm s h (r + 1) / ((h + 2 : ℕ) : ℚ) := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hRHS, hLHS1, add_assoc, ← Finset.sum_add_distrib]
    apply add_le_add
    · -- r = 0 term
      simp only [binomTerm, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
      have hfac : (h.factorial : ℚ) ≠ 0 := by positivity
      rw [div_self hfac, one_mul, one_mul, pow_succ]
      ring_nf
      exact le_rfl
    · -- r + 1 terms
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_range] at hr
      have hr_lt_h : r + 1 ≤ h := by omega
      have hsub_eq : h - 1 - r = h - (r + 1) := by omega
      have h2 : binomTerm s (h - 1) r / (h : ℚ) =
          ((Nat.choose s r : ℚ) * ((h - (r + 1)).factorial : ℚ) / (h.factorial : ℚ)) *
          (1 / (((h - (r + 1) + 2 : ℕ) : ℚ) ^ (s + 1 - (r + 1)))) := by
        unfold binomTerm
        rw [hsub_eq]
        have hsr : s + 1 - (r + 1) = s - r := by omega
        rw [hsr]
        have hfac : (h.factorial : ℚ) = (h : ℚ) * ((h - 1).factorial : ℚ) := by
          have hpos : 1 ≤ h := by omega
          have := Nat.factorial_succ (h - 1)
          rw [Nat.sub_add_cancel hpos] at this
          exact_mod_cast this
        rw [hfac]
        ring
      have h1 : binomTerm s h (r + 1) / ((h + 2 : ℕ) : ℚ) ≤
          ((Nat.choose s (r + 1) : ℚ) * ((h - (r + 1)).factorial : ℚ) / (h.factorial : ℚ)) *
          (1 / (((h - (r + 1) + 2 : ℕ) : ℚ) ^ (s + 1 - (r + 1)))) := by
        by_cases hrs : r + 1 ≤ s
        · unfold binomTerm
          have hexp : s + 1 - (r + 1) = (s - (r + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          have hle_div : 1 / ((h + 2 : ℕ) : ℚ) ≤ 1 / ((h - (r + 1) + 2 : ℕ) : ℚ) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast (by omega : h - (r + 1) + 2 ≤ h + 2)
          have hA : 0 ≤ ((Nat.choose s (r + 1) : ℚ) * ((h - (r + 1)).factorial : ℚ) /
              (h.factorial : ℚ)) * (1 / (((h - (r + 1) + 2 : ℕ) : ℚ) ^ (s - (r + 1)))) := by
            positivity
          calc (((Nat.choose s (r + 1) : ℚ) * ((h - (r + 1)).factorial : ℚ) / (h.factorial : ℚ)) *
                (1 / (((h - (r + 1) + 2 : ℕ) : ℚ) ^ (s - (r + 1))))) / ((h + 2 : ℕ) : ℚ)
              = (((Nat.choose s (r + 1) : ℚ) * ((h - (r + 1)).factorial : ℚ) / (h.factorial : ℚ)) *
                (1 / (((h - (r + 1) + 2 : ℕ) : ℚ) ^ (s - (r + 1))))) * (1 / ((h + 2 : ℕ) : ℚ)) := by
                ring
            _ ≤ (((Nat.choose s (r + 1) : ℚ) * ((h - (r + 1)).factorial : ℚ) / (h.factorial : ℚ)) *
                (1 / (((h - (r + 1) + 2 : ℕ) : ℚ) ^ (s - (r + 1))))) *
                (1 / ((h - (r + 1) + 2 : ℕ) : ℚ)) :=
                mul_le_mul_of_nonneg_left hle_div hA
            _ = ((Nat.choose s (r + 1) : ℚ) * ((h - (r + 1)).factorial : ℚ) / (h.factorial : ℚ)) *
                (1 / (((h - (r + 1) + 2 : ℕ) : ℚ) ^ (s - (r + 1)) * ((h - (r + 1) + 2 : ℕ) : ℚ))) := by
                ring
        · have hch0 : Nat.choose s (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [binomTerm, hch0]
      rw [h2]
      refine le_trans (add_le_add h1 le_rfl) (le_of_eq ?_)
      unfold binomTerm
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      push_cast
      ring

private lemma layerSum_iter_down_le {b j s m : ℕ} (hb : 1 ≤ b) (hm : minSum b j + s ≤ m) :
    layerSum b j m ≤
      ∑ h ∈ Finset.Icc b (b + j), binomBound b s h * gapSum b j (m - s) h := by
  induction s with
  | zero =>
    rw [Nat.sub_zero, layerSum_eq_sum_gapSum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro h hh
    rw [binomBound_zero (Finset.mem_Icc.mp hh).1, one_mul]
  | succ s ih =>
    have hm' : minSum b j + s ≤ m := by omega
    have hgt : minSum b j < m - s := by omega
    have hsub : m - s - 1 = m - (s + 1) := by omega
    have h1 := ih hm'
    have h2 : ∑ h ∈ Finset.Icc b (b + j), binomBound b s h * gapSum b j (m - s) h ≤
        ∑ h ∈ Finset.Icc b (b + j),
          (binomBound b s h * (1 / ((h + 1 : ℕ) : ℚ)) * gapSum b j (m - (s + 1)) (h + 1) +
           binomBound b s h * (1 / ((h + 2 : ℕ) : ℚ)) * gapSum b j (m - (s + 1)) h) := by
      apply Finset.sum_le_sum
      intro h hh
      have hbh := (Finset.mem_Icc.mp hh).1
      have hd := gapSum_down_le hb hgt hbh
      rw [hsub] at hd
      calc binomBound b s h * gapSum b j (m - s) h
          ≤ binomBound b s h * ((1 / ((h + 1 : ℕ) : ℚ)) * gapSum b j (m - (s + 1)) (h + 1) +
              (1 / ((h + 2 : ℕ) : ℚ)) * gapSum b j (m - (s + 1)) h) :=
            mul_le_mul_of_nonneg_left hd (binomBound_nonneg b s h)
        _ = _ := by ring
    rw [Finset.sum_add_distrib] at h2
    have hshift : ∑ h ∈ Finset.Icc b (b + j),
        binomBound b s h * (1 / ((h + 1 : ℕ) : ℚ)) * gapSum b j (m - (s + 1)) (h + 1) =
        ∑ h ∈ Finset.Icc b (b + j),
          (binomBound b s (h - 1) / (h : ℚ)) * gapSum b j (m - (s + 1)) h := by
      have hL : Finset.Icc b (b + j) = insert (b + j) (Finset.Ico b (b + j)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]; omega
      have hR : Finset.Icc b (b + j) = insert b (Finset.Icc (b + 1) (b + j)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      conv_lhs => rw [hL]
      rw [Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      conv_rhs => rw [hR]
      rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hzeroL : gapSum b j (m - (s + 1)) (b + j + 1) = 0 := gapSum_eq_zero_of_gt (by omega)
      have hzeroR : binomBound b s (b - 1) = 0 := by
        unfold binomBound
        exact if_pos (by omega)
      rw [hzeroL, mul_zero, zero_add, hzeroR, zero_div, zero_mul, zero_add]
      refine Finset.sum_nbij (fun h => h + 1) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hh ⊢
        omega
      · intro h1 _ h2 _ heq
        dsimp only at heq
        omega
      · intro h hh
        simp only [Finset.mem_coe, Finset.mem_Icc] at hh
        exact ⟨h - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro h _
        simp only [Nat.add_sub_cancel]
        ring
    calc layerSum b j m
        ≤ _ := h1
      _ ≤ _ := h2
      _ = ∑ h ∈ Finset.Icc b (b + j),
            (binomBound b s h / ((h + 2 : ℕ) : ℚ) + binomBound b s (h - 1) / (h : ℚ)) *
            gapSum b j (m - (s + 1)) h := by
          rw [hshift, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro h _
          ring
      _ ≤ ∑ h ∈ Finset.Icc b (b + j),
            binomBound b (s + 1) h * gapSum b j (m - (s + 1)) h := by
          apply Finset.sum_le_sum
          intro h hh
          exact mul_le_mul_of_nonneg_right
            (binomBound_step hb (Finset.mem_Icc.mp hh).1) (gapSum_nonneg _ _ _ _)

/- ### Part 4: Pure rational bound `∑_{a=1}^{h-1} a! * binomBound (a+1) a h ≤ 99/100` -/

private def boundSum (h : ℕ) : ℚ :=
  ∑ a ∈ Finset.Ico 1 h, (a.factorial : ℚ) * binomBound (a + 1) a h

private lemma factorial_div_le {d t r : ℕ} (hdt : d ≤ t + 1) :
    d ^ r * t.factorial ≤ (t + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← add_assoc, Nat.factorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

private lemma binomBound_le_pow {a h : ℕ} (ha : 1 ≤ a) (hah : a + 1 ≤ h) :
    binomBound (a + 1) a h ≤
      (2 : ℚ) ^ a / (((max (h - a + 1) (a + 2) : ℕ) : ℚ) ^ a) := by
  let d : ℕ := max (h - a + 1) (a + 2)
  have hd_pos : (0 : ℚ) < (d : ℚ) := by
    have : 1 ≤ d := le_trans (by omega : 1 ≤ a + 2) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < d)
  unfold binomBound
  rw [if_neg (not_lt.mpr hah)]
  have hterm : ∀ r ∈ Finset.range (h - (a + 1) + 1),
      binomTerm a h r ≤ (Nat.choose a r : ℚ) / ((d : ℚ) ^ a) := by
    intro r hr
    rw [Finset.mem_range] at hr
    by_cases hra : r ≤ a
    · unfold binomTerm
      have hd_le1 : d ≤ h - r + 1 := by
        apply max_le <;> omega
      have hd_le2 : d ≤ h - r + 2 := by omega
      have hfac_nat : d ^ r * (h - r).factorial ≤ h.factorial := by
        have := factorial_div_le hd_le1 (r := r)
        rwa [Nat.sub_add_cancel (by omega : r ≤ h)] at this
      have hfac_q : ((h - r).factorial : ℚ) / (h.factorial : ℚ) ≤ 1 / ((d : ℚ) ^ r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have : ((d ^ r * (h - r).factorial : ℕ) : ℚ) ≤ (h.factorial : ℚ) := by
          exact_mod_cast hfac_nat
        simpa [mul_comm] using this
      have hpow_q : 1 / (((h - r + 2 : ℕ) : ℚ) ^ (a - r)) ≤ 1 / ((d : ℚ) ^ (a - r)) := by
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ (le_of_lt hd_pos)
        exact_mod_cast hd_le2
      have hmul : (((h - r).factorial : ℚ) / (h.factorial : ℚ)) *
          (1 / (((h - r + 2 : ℕ) : ℚ) ^ (a - r))) ≤ 1 / ((d : ℚ) ^ a) := by
        calc (((h - r).factorial : ℚ) / (h.factorial : ℚ)) *
              (1 / (((h - r + 2 : ℕ) : ℚ) ^ (a - r)))
            ≤ (1 / ((d : ℚ) ^ r)) * (1 / ((d : ℚ) ^ (a - r))) :=
              mul_le_mul hfac_q hpow_q (by positivity) (by positivity)
          _ = 1 / ((d : ℚ) ^ (r + (a - r))) := by rw [pow_add]; ring
          _ = 1 / ((d : ℚ) ^ a) := by rw [Nat.add_sub_of_le hra]
      calc ((Nat.choose a r : ℚ) * ((h - r).factorial : ℚ) / (h.factorial : ℚ)) *
            (1 / (((h - r + 2 : ℕ) : ℚ) ^ (a - r)))
          = (Nat.choose a r : ℚ) * ((((h - r).factorial : ℚ) / (h.factorial : ℚ)) *
            (1 / (((h - r + 2 : ℕ) : ℚ) ^ (a - r)))) := by ring
        _ ≤ (Nat.choose a r : ℚ) * (1 / ((d : ℚ) ^ a)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (Nat.choose a r : ℚ) / ((d : ℚ) ^ a) := by ring
    · have hch0 : Nat.choose a r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [binomTerm, hch0]
  have hsum_ch : ∑ r ∈ Finset.range (h - (a + 1) + 1), (Nat.choose a r : ℚ) ≤ (2 : ℚ) ^ a := by
    have hfull : ∑ r ∈ Finset.range (a + 1), (Nat.choose a r : ℚ) = (2 : ℚ) ^ a := by
      have := Nat.sum_range_choose a
      exact_mod_cast this
    rw [← hfull]
    by_cases hle : h - (a + 1) + 1 ≤ a + 1
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
        (fun _ _ _ => by positivity)
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro r _ hr
      rw [Finset.mem_range] at hr
      simp [Nat.choose_eq_zero_of_lt (by omega : a < r)]
  calc ∑ r ∈ Finset.range (h - (a + 1) + 1), binomTerm a h r
      ≤ ∑ r ∈ Finset.range (h - (a + 1) + 1), (Nat.choose a r : ℚ) / ((d : ℚ) ^ a) :=
        Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range (h - (a + 1) + 1), (Nat.choose a r : ℚ)) / ((d : ℚ) ^ a) := by
        rw [Finset.sum_div]
    _ ≤ (2 : ℚ) ^ a / ((d : ℚ) ^ a) :=
        div_le_div_of_nonneg_right hsum_ch (by positivity)

private lemma five_halves_le_one_add_inv_pow {a : ℕ} (ha : 6 ≤ a) :
    (5 / 2 : ℚ) * (a : ℚ) ^ a ≤ ((a + 1 : ℕ) : ℚ) ^ a := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := by positivity
  have hpow_pos : (0 : ℚ) < (a : ℚ) ^ a := by positivity
  suffices h : (5 / 2 : ℚ) ≤ (1 + 1 / (a : ℚ)) ^ a by
    have h1 : (1 + 1 / (a : ℚ)) ^ a * (a : ℚ) ^ a = ((a + 1 : ℕ) : ℚ) ^ a := by
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp [ne_of_gt ha_pos]
    rw [← h1]
    exact mul_le_mul_of_nonneg_right h (le_of_lt hpow_pos)
  have hsub : Finset.range 4 ⊆ Finset.range (a + 1) := Finset.range_mono (by omega)
  have hcomm : (1 + 1 / (a : ℚ)) ^ a =
      ∑ i ∈ Finset.range (a + 1), (1 / (a : ℚ)) ^ i * (1 : ℚ) ^ (a - i) * (a.choose i : ℚ) := by
    rw [add_comm, add_pow]
  rw [hcomm]
  have hle' : ∑ i ∈ Finset.range 4, (1 / (a : ℚ)) ^ i * (1 : ℚ) ^ (a - i) * (a.choose i : ℚ) ≤
      ∑ i ∈ Finset.range (a + 1), (1 / (a : ℚ)) ^ i * (1 : ℚ) ^ (a - i) * (a.choose i : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  refine le_trans ?_ hle'
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    one_pow, mul_one, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  have hc2 : (a.choose 2 : ℚ) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
    have h2 : a.choose 2 * 2 = a * (a - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd]
    have h2q : (a.choose 2 : ℚ) * 2 = (a : ℚ) * ((a - 1 : ℕ) : ℚ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at h2q
    linarith
  have hc3 : (a.choose 3 : ℚ) = (a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) / 6 := by
    have h3 : a.choose 3 * 6 = a * (a - 1) * (a - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose a 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
        Nat.factorial] at hdesc
      have h6 : Nat.succ 2 * (Nat.succ 1 * Nat.succ 0) = 6 := by decide
      rw [h6] at hdesc
      nlinarith
    have h3q : (a.choose 3 : ℚ) * 6 = (a : ℚ) * ((a - 1 : ℕ) : ℚ) * ((a - 2 : ℕ) : ℚ) := by
      exact_mod_cast h3
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 2 ≤ a)] at h3q
    push_cast at h3q
    linarith
  rw [hc2, hc3]
  have haq : (6 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  field_simp [ne_of_gt ha_pos]
  nlinarith

private lemma factorial_stirling_bound {a : ℕ} (ha : 1 ≤ a) :
    (5 / 2 : ℚ) ^ a * (a.factorial : ℚ) ≤ 4 * (a : ℚ) ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> norm_num [Nat.factorial]
    · have hk6 : 6 ≤ k := by omega
      have hih := ih (by omega)
      have hstep := five_halves_le_one_add_inv_pow hk6
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      calc (5 / 2 : ℚ) ^ k * (5 / 2 : ℚ) * (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ))
          = ((k + 1 : ℕ) : ℚ) * (5 / 2 : ℚ) * ((5 / 2 : ℚ) ^ k * (k.factorial : ℚ)) := by ring
        _ ≤ ((k + 1 : ℕ) : ℚ) * (5 / 2 : ℚ) * (4 * (k : ℚ) ^ k) := by
            apply mul_le_mul_of_nonneg_left hih (by positivity)
        _ = 4 * ((k + 1 : ℕ) : ℚ) * ((5 / 2 : ℚ) * (k : ℚ) ^ k) := by ring
        _ ≤ 4 * ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) ^ k) := by
            apply mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 4 * ((k + 1 : ℕ) : ℚ) ^ (k + 1) := by rw [pow_succ']; ring

private lemma geom_tail_le (M h : ℕ) (hMh : M ≤ h) :
    ∑ a ∈ Finset.Ico M h, (4 : ℚ) * (4 / 5 : ℚ) ^ a ≤ 20 * (4 / 5 : ℚ) ^ M := by
  have heq : ∑ a ∈ Finset.Ico M h, (4 : ℚ) * (4 / 5 : ℚ) ^ a + 20 * (4 / 5 : ℚ) ^ h =
      20 * (4 / 5 : ℚ) ^ M := by
    induction h, hMh using Nat.le_induction with
    | base => simp
    | succ k hMk ih =>
      rw [Finset.sum_Ico_succ_top hMk]
      linarith [show (4 : ℚ) * (4 / 5 : ℚ) ^ k + 20 * (4 / 5 : ℚ) ^ (k + 1) =
          20 * (4 / 5 : ℚ) ^ k by rw [pow_succ]; ring]
  linarith [show (0 : ℚ) ≤ 20 * (4 / 5 : ℚ) ^ h by positivity]

private lemma boundSum_le_powSum (h : ℕ) :
    boundSum h ≤
      ∑ a ∈ Finset.Ico 1 h,
        ((a.factorial : ℚ) * (2 : ℚ) ^ a) / (((max (h - a + 1) (a + 2) : ℕ) : ℚ) ^ a) := by
  unfold boundSum
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mem_Ico] at ha
  have hb := binomBound_le_pow ha.1 (by omega : a + 1 ≤ h)
  calc (a.factorial : ℚ) * binomBound (a + 1) a h
      ≤ (a.factorial : ℚ) * ((2 : ℚ) ^ a / (((max (h - a + 1) (a + 2) : ℕ) : ℚ) ^ a)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((a.factorial : ℚ) * (2 : ℚ) ^ a) / (((max (h - a + 1) (a + 2) : ℕ) : ℚ) ^ a) := by
        ring

private lemma binomBound_eq_min {a h : ℕ} (hah : a + 1 ≤ h) :
    binomBound (a + 1) a h =
      ∑ r ∈ Finset.range (min a (h - (a + 1)) + 1), binomTerm a h r := by
  unfold binomBound
  rw [if_neg (not_lt.mpr hah)]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro r hr_mem hr
  rw [Finset.mem_range] at hr_mem hr
  have hgt : a < r := by omega
  simp [binomTerm, Nat.choose_eq_zero_of_lt hgt]

private lemma boundSum_eval_eq (h : ℕ) :
    boundSum h =
      ∑ a ∈ Finset.Ico 1 h,
        (a.factorial : ℚ) * ∑ r ∈ Finset.range (min a (h - (a + 1)) + 1), binomTerm a h r := by
  unfold boundSum
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_Ico] at ha
  rw [binomBound_eq_min (by omega)]

private lemma boundSum_le_2_6 {h : ℕ} (h1 : 2 ≤ h) (h2 : h ≤ 6) :
    boundSum h ≤ 99 / 100 := by
  rw [boundSum_eval_eq]
  interval_cases h <;>
    norm_num [binomTerm, Finset.sum_Ico_succ_top, Finset.sum_range_succ,
      Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
      Nat.factorial]

private lemma boundSum_le_7 : boundSum 7 ≤ 99 / 100 := by
  rw [boundSum_eval_eq]
  norm_num [binomTerm, Finset.sum_Ico_succ_top, Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial]

private lemma boundSum_le_8 : boundSum 8 ≤ 99 / 100 := by
  rw [boundSum_eval_eq]
  norm_num [binomTerm, Finset.sum_Ico_succ_top, Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial]

private lemma boundSum_le_9 : boundSum 9 ≤ 99 / 100 := by
  rw [boundSum_eval_eq]
  norm_num [binomTerm, Finset.sum_Ico_succ_top, Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial]

private lemma boundSum_le_10 : boundSum 10 ≤ 99 / 100 := by
  rw [boundSum_eval_eq]
  norm_num [binomTerm, Finset.sum_Ico_succ_top, Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial]

private lemma boundSum_le_11 : boundSum 11 ≤ 99 / 100 := by
  rw [boundSum_eval_eq]
  norm_num [binomTerm, Finset.sum_Ico_succ_top, Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial]

private lemma boundSum_le_12 : boundSum 12 ≤ 99 / 100 := by
  rw [boundSum_eval_eq]
  norm_num [binomTerm, Finset.sum_Ico_succ_top, Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial]

private lemma boundSum_small_le {h : ℕ} (h1 : 2 ≤ h) (h2 : h ≤ 17) :
    boundSum h ≤ 99 / 100 := by
  by_cases h6 : h ≤ 6
  · exact boundSum_le_2_6 h1 h6
  · by_cases h12 : h ≤ 12
    · interval_cases h
      · exact boundSum_le_7
      · exact boundSum_le_8
      · exact boundSum_le_9
      · exact boundSum_le_10
      · exact boundSum_le_11
      · exact boundSum_le_12
    · refine le_trans (boundSum_le_powSum h) ?_
      have h13 : 13 ≤ h := by omega
      interval_cases h <;> norm_num [Finset.sum_Ico_succ_top, Nat.factorial]

private lemma boundSum_le {h : ℕ} (hh : 2 ≤ h) : boundSum h ≤ 99 / 100 := by
  by_cases hsmall : h ≤ 17
  · exact boundSum_small_le hh hsmall
  · have h18 : 18 ≤ h := by omega
    unfold boundSum
    have hsplit : Finset.Ico 1 h = Finset.Ico 1 17 ∪ Finset.Ico 17 h := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 1 17) (Finset.Ico 17 h) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ a ∈ Finset.Ico 1 17, (a.factorial : ℚ) * binomBound (a + 1) a h ≤
        ∑ a ∈ Finset.Ico 1 17,
          ((a.factorial : ℚ) * (2 : ℚ) ^ a) / (((max (18 - a + 1) (a + 2) : ℕ) : ℚ) ^ a) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.mem_Ico] at ha
      have hb := binomBound_le_pow ha.1 (by omega : a + 1 ≤ h)
      calc (a.factorial : ℚ) * binomBound (a + 1) a h
          ≤ (a.factorial : ℚ) * ((2 : ℚ) ^ a / (((max (h - a + 1) (a + 2) : ℕ) : ℚ) ^ a)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((a.factorial : ℚ) * (2 : ℚ) ^ a) / (((max (h - a + 1) (a + 2) : ℕ) : ℚ) ^ a) := by
            ring
        _ ≤ ((a.factorial : ℚ) * (2 : ℚ) ^ a) / (((max (18 - a + 1) (a + 2) : ℕ) : ℚ) ^ a) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast (max_le_max_right (a + 2) (by omega : 18 - a + 1 ≤ h - a + 1))
    have htail : ∑ a ∈ Finset.Ico 17 h, (a.factorial : ℚ) * binomBound (a + 1) a h ≤
        20 * (4 / 5 : ℚ) ^ 17 := by
      refine le_trans ?_ (geom_tail_le 17 h (by omega))
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.mem_Ico] at ha
      have ha1 : 1 ≤ a := by omega
      have ha_pos : (0 : ℚ) < (a : ℚ) := by positivity
      have hb := binomBound_le_pow ha1 (by omega : a + 1 ≤ h)
      have hst := factorial_stirling_bound ha1
      have hd_ge : a ≤ max (h - a + 1) (a + 2) := le_trans (by omega : a ≤ a + 2) (le_max_right _ _)
      calc (a.factorial : ℚ) * binomBound (a + 1) a h
          ≤ (a.factorial : ℚ) * ((2 : ℚ) ^ a / (((max (h - a + 1) (a + 2) : ℕ) : ℚ) ^ a)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ (a.factorial : ℚ) * ((2 : ℚ) ^ a / ((a : ℚ) ^ a)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            apply pow_le_pow_left₀ (le_of_lt ha_pos)
            exact_mod_cast hd_ge
        _ = ((5 / 2 : ℚ) ^ a * (a.factorial : ℚ)) / ((a : ℚ) ^ a) * (4 / 5 : ℚ) ^ a := by
            have h2 : (2 : ℚ) ^ a = (5 / 2 : ℚ) ^ a * (4 / 5 : ℚ) ^ a := by
              rw [← mul_pow]; norm_num
            rw [h2]; ring
        _ ≤ (4 * (a : ℚ) ^ a) / ((a : ℚ) ^ a) * (4 / 5 : ℚ) ^ a := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_right hst (by positivity)
        _ = 4 * (4 / 5 : ℚ) ^ a := by
            have hpow_ne : (a : ℚ) ^ a ≠ 0 := pow_ne_zero a (ne_of_gt ha_pos)
            field_simp [hpow_ne]
    have hnum : (∑ a ∈ Finset.Ico 1 17,
          ((a.factorial : ℚ) * (2 : ℚ) ^ a) / (((max (18 - a + 1) (a + 2) : ℕ) : ℚ) ^ a)) +
        20 * (4 / 5 : ℚ) ^ 17 ≤ 99 / 100 := by
      norm_num [Finset.sum_Ico_succ_top, Nat.factorial]
    linarith

/- ### Part 5: Combining into `layerSum 1 (k - 1) n < layerSum 1 k n` -/

/-- Product `1! * 2! * ... * a!`. -/
private def pfact (a : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 a, (i.factorial : ℚ)

private lemma pfact_zero : pfact 0 = 1 := by
  simp [pfact]

private lemma pfact_succ (a : ℕ) : pfact (a + 1) = pfact a * ((a + 1).factorial : ℚ) := by
  unfold pfact
  have h : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

private lemma pfact_pos (a : ℕ) : 0 < pfact a := by
  unfold pfact
  apply Finset.prod_pos
  intro i _
  positivity

private lemma layerSum_telescope {k n : ℕ} (hk : 1 ≤ k) (hn : minSum 1 k ≤ n) :
    ∀ t ≤ k - 1,
      layerSum 1 (k - 1) n =
        (∑ a ∈ Finset.Icc 1 t,
          (1 / pfact (a - 1)) * layerSum (a + 1) (k - a) (n - minSum 1 (a - 1))) +
        (1 / pfact t) * layerSum (t + 1) (k - 1 - t) (n - minSum 1 t) := by
  intro t ht
  induction t with
  | zero =>
    simp [pfact_zero, minSum_zero]
  | succ t ih =>
    rw [ih (by omega)]
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hk_sub : k - 1 - t = (k - 1 - (t + 1)) + 1 := by omega
    have hm_ge : t + 1 ≤ n - minSum 1 t := by
      have htri : minSum 1 (t + 1) ≤ minSum 1 k :=
        minSum_one_strictMono.monotone (by omega)
      rw [minSum_succ_right] at htri
      omega
    have hdec := layerSum_decomp (b := t + 1) (j := k - 1 - (t + 1)) (m := n - minSum 1 t) hm_ge
    rw [← hk_sub] at hdec
    have hsub_tri : n - minSum 1 t - (t + 1) = n - minSum 1 (t + 1) := by
      rw [minSum_succ_right]; omega
    rw [hsub_tri] at hdec
    rw [hdec, Nat.add_sub_cancel, show k - (t + 1) = k - 1 - t by omega, pfact_succ]
    have hne1 : pfact t ≠ 0 := ne_of_gt (pfact_pos t)
    have hne2 : ((t + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hne1, hne2]
    ring

private lemma gapSum_shift_iter {k n h : ℕ} (hk : 1 ≤ k) (hn : minSum 1 k ≤ n) :
    ∀ a, 1 ≤ a → a ≤ k - 1 → a + 1 ≤ h →
      gapSum 2 (k - 1) (n - 1) h =
        (1 / pfact a) * gapSum (a + 1) (k - a) (n - minSum 1 a) h := by
  intro a ha hak hah
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst ha0
      simp [pfact_succ, pfact_zero, minSum_succ_right, minSum_zero]
    · have ha1 : 1 ≤ a := by omega
      rw [ih ha1 (by omega) (by omega)]
      have hsub_k : k - a = (k - (a + 1)) + 1 := by omega
      have hsub_n : n - minSum 1 a - (a + 1) = n - minSum 1 (a + 1) := by
        rw [minSum_succ_right]; omega
      have hm_ge : a + 1 ≤ n - minSum 1 a := by
        have htri : minSum 1 (a + 1) ≤ minSum 1 k :=
          minSum_one_strictMono.monotone (by omega)
        rw [minSum_succ_right] at htri
        omega
      rw [hsub_k, gapSum_shift hm_ge hah, hsub_n, pfact_succ]
      have hne1 : pfact a ≠ 0 := ne_of_gt (pfact_pos a)
      have hne2 : ((a + 1).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hne1, hne2]

private lemma layerSum_pred_lt {k n : ℕ} (hk : 1 ≤ k) (hn : minSum 1 k ≤ n) :
    layerSum 1 (k - 1) n < layerSum 1 k n := by
  have hpos : 0 < layerSum 1 k n := layerSum_pos hk hn
  by_cases hk1 : k = 1
  · subst hk1
    have hn1 : 0 < n := by
      have : minSum 1 1 = 1 := by simp [minSum]
      omega
    rw [Nat.sub_self, layerSum_zero_eq_zero hn1]
    exact hpos
  · have htel := layerSum_telescope hk hn (k - 1) le_rfl
    have hrem_zero : layerSum k 0 (n - minSum 1 (k - 1)) = 0 := by
      apply layerSum_zero_eq_zero
      have htri : minSum 1 k = minSum 1 (k - 1) + k := by
        have := minSum_succ_right 1 (k - 1)
        rwa [Nat.sub_add_cancel hk, show 1 + (k - 1) = k by omega] at this
      omega
    rw [Nat.sub_self, Nat.sub_add_cancel hk, hrem_zero, mul_zero, add_zero] at htel
    have hstep : layerSum 1 (k - 1) n ≤
        ∑ a ∈ Finset.Icc 1 (k - 1),
          ∑ h ∈ Finset.Icc 2 (k + 1),
            (a.factorial : ℚ) * binomBound (a + 1) a h * gapSum 2 (k - 1) (n - 1) h := by
      rw [htel]
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.mem_Icc] at ha
      have hsplit_ms := minSum_split a k (by omega)
      have htri_a : minSum 1 a = minSum 1 (a - 1) + a := by
        have := minSum_succ_right 1 (a - 1)
        rwa [Nat.sub_add_cancel ha.1, show 1 + (a - 1) = a by omega] at this
      have hdown_cond : minSum (a + 1) (k - a) + a ≤ n - minSum 1 (a - 1) := by omega
      have hdown := layerSum_iter_down_le (b := a + 1) (j := k - a) (s := a)
        (m := n - minSum 1 (a - 1)) (by omega) hdown_cond
      have hsub_eq : n - minSum 1 (a - 1) - a = n - minSum 1 a := by omega
      have htop_eq : a + 1 + (k - a) = k + 1 := by omega
      rw [hsub_eq, htop_eq] at hdown
      calc (1 / pfact (a - 1)) * layerSum (a + 1) (k - a) (n - minSum 1 (a - 1))
          ≤ (1 / pfact (a - 1)) *
            ∑ h ∈ Finset.Icc (a + 1) (k + 1),
              binomBound (a + 1) a h * gapSum (a + 1) (k - a) (n - minSum 1 a) h :=
            mul_le_mul_of_nonneg_left hdown (div_nonneg zero_le_one (le_of_lt (pfact_pos (a - 1))))
        _ = ∑ h ∈ Finset.Icc (a + 1) (k + 1),
              (a.factorial : ℚ) * binomBound (a + 1) a h * gapSum 2 (k - 1) (n - 1) h := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro h hh
            rw [Finset.mem_Icc] at hh
            have hsh := gapSum_shift_iter hk hn a ha.1 ha.2 hh.1
            have hpf : pfact a = pfact (a - 1) * (a.factorial : ℚ) := by
              have := pfact_succ (a - 1)
              rwa [Nat.sub_add_cancel ha.1] at this
            have hne1 : pfact (a - 1) ≠ 0 := ne_of_gt (pfact_pos (a - 1))
            have hne2 : (a.factorial : ℚ) ≠ 0 := by positivity
            rw [hsh, hpf]
            field_simp [hne1, hne2]
        _ = ∑ h ∈ Finset.Icc 2 (k + 1),
              (a.factorial : ℚ) * binomBound (a + 1) a h * gapSum 2 (k - 1) (n - 1) h := by
            apply Finset.sum_subset
            · intro h hh
              simp only [Finset.mem_Icc] at hh ⊢
              omega
            · intro h hh hnot
              simp only [Finset.mem_Icc] at hh hnot
              have hlt : h < a + 1 := by omega
              have hzero : binomBound (a + 1) a h = 0 := if_pos hlt
              rw [hzero, mul_zero, zero_mul]
    rw [Finset.sum_comm] at hstep
    have hbound : layerSum 1 (k - 1) n ≤ (99 / 100 : ℚ) * layerSum 2 (k - 1) (n - 1) := by
      refine le_trans hstep ?_
      rw [layerSum_eq_sum_gapSum 2 (k - 1) (n - 1),
        show 2 + (k - 1) = k + 1 by omega, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h hh
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (gapSum_nonneg _ _ _ _)
      have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
      have hsub_sum : ∑ a ∈ Finset.Icc 1 (k - 1),
            (a.factorial : ℚ) * binomBound (a + 1) a h ≤ boundSum h := by
        unfold boundSum
        calc ∑ a ∈ Finset.Icc 1 (k - 1), (a.factorial : ℚ) * binomBound (a + 1) a h
            = ∑ a ∈ (Finset.Icc 1 (k - 1)).filter (fun a => a < h),
                (a.factorial : ℚ) * binomBound (a + 1) a h := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro a ha hnot
              simp only [Finset.mem_filter, not_and, not_lt] at hnot
              have hge : h ≤ a := hnot ha
              have hlt : h < a + 1 := by omega
              have hzero : binomBound (a + 1) a h = 0 := if_pos hlt
              rw [hzero, mul_zero]
          _ ≤ ∑ a ∈ Finset.Ico 1 h, (a.factorial : ℚ) * binomBound (a + 1) a h := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro a ha
                simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at ha ⊢
                exact ⟨ha.1.1, ha.2⟩
              · intro a _ _
                exact mul_nonneg (by positivity) (binomBound_nonneg _ _ _)
      exact le_trans hsub_sum (boundSum_le hh2)
    have hL2_le : layerSum 2 (k - 1) (n - 1) ≤ layerSum 1 k n := by
      have hn1 : 1 ≤ n := by
        have htri : 1 ≤ minSum 1 k := by
          have := minSum_one_strictMono.monotone hk
          simpa [minSum] using this
        omega
      have hdec := layerSum_decomp (b := 1) (j := k - 1) (m := n) hn1
      rw [Nat.sub_add_cancel hk] at hdec
      simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul] at hdec
      linarith [layerSum_nonneg 2 k n]
    linarith

/- ### Part 6: Alternating sum sign and proof of `conjecture1` -/

private lemma alt_sum_nonneg (f : ℕ → ℚ) :
    ∀ m : ℕ, 0 ≤ f 0 → (∀ j < m, f j ≤ f (j + 1)) →
      0 ≤ (-1 : ℚ) ^ m * ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * f j := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hf0 hmono
    match m with
    | 0 => simpa using hf0
    | 1 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, one_mul, neg_one_mul]
      linarith [hmono 0 (by omega)]
    | k + 2 =>
      have hih := ih k (by omega) hf0 (fun j hj => hmono j (by omega))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep : (-1 : ℚ) ^ (k + 2) *
          ((∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * f j) +
            (-1 : ℚ) ^ (k + 1) * f (k + 1) + (-1 : ℚ) ^ (k + 2) * f (k + 2)) =
          (-1 : ℚ) ^ k * (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * f j) +
            (f (k + 2) - f (k + 1)) := by
        have hsq : ((-1 : ℚ) ^ k) * ((-1 : ℚ) ^ k) = 1 := by
          rw [← mul_pow]; norm_num
        simp only [pow_succ]
        linear_combination (f (k + 2) - f (k + 1)) * hsq
      rw [hstep]
      linarith [hmono (k + 1) (by omega)]

private lemma alt_sum_pos (f : ℕ → ℚ) {m : ℕ} (hm : 1 ≤ m)
    (hf0 : 0 ≤ f 0) (hmono : ∀ j < m, f j ≤ f (j + 1)) (hstrict : f (m - 1) < f m) :
    0 < (-1 : ℚ) ^ m * ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * f j := by
  match m with
  | 0 => omega
  | 1 =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, one_mul, neg_one_mul]
    simpa using sub_pos.mpr hstrict
  | k + 2 =>
    have hnn := alt_sum_nonneg f k hf0 (fun j hj => hmono j (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : (-1 : ℚ) ^ (k + 2) *
        ((∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * f j) +
          (-1 : ℚ) ^ (k + 1) * f (k + 1) + (-1 : ℚ) ^ (k + 2) * f (k + 2)) =
        (-1 : ℚ) ^ k * (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * f j) +
          (f (k + 2) - f (k + 1)) := by
      have hsq : ((-1 : ℚ) ^ k) * ((-1 : ℚ) ^ k) = 1 := by
        rw [← mul_pow]; norm_num
      simp only [pow_succ]
      linear_combination (f (k + 2) - f (k + 1)) * hsq
    rw [hstep]
    have : f (k + 1) < f (k + 2) := by simpa using hstrict
    linarith

private lemma exists_tri_bounds (n : ℕ) :
    ∃ m : ℕ, minSum 1 m ≤ n ∧ n < minSum 1 (m + 1) := by
  induction n with
  | zero => exact ⟨0, by simp [minSum], by simp [minSum]⟩
  | succ n ih =>
    rcases ih with ⟨m, h1, h2⟩
    by_cases hlt : n + 1 < minSum 1 (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · refine ⟨m + 1, by omega, ?_⟩
      have := minSum_one_strictMono (show m + 1 < m + 1 + 1 by omega)
      omega

private lemma sign_a {n m : ℕ} (h1 : minSum 1 m ≤ n) (h2 : n < minSum 1 (m + 1)) :
    0 < (-1 : ℚ) ^ m * (a n : ℚ) := by
  by_cases hn : n = 0
  · subst hn
    have hm0 : m = 0 := by
      by_contra hne
      have : 1 ≤ minSum 1 m := by
        have := minSum_one_strictMono.monotone (show 1 ≤ m by omega)
        simpa [minSum] using this
      omega
    subst hm0
    have ha0 : a 0 = 1 := rfl
    rw [ha0]
    norm_num
  · have hm1 : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      subst hm0
      have : minSum 1 (0 + 1) = 1 := by simp [minSum]
      omega
    rw [cast_a_eq]
    have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := by positivity
    rw [← mul_assoc]
    apply mul_pos _ hfac_pos
    rw [coeff_P_eq_sum_layerSum]
    have hmn : m ≤ n := by
      have hle : m ≤ minSum 1 m := by
        induction m with
        | zero => simp [minSum]
        | succ r ihr => rw [minSum_succ_right]; omega
      omega
    have htrunc : ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * layerSum 1 j n =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * layerSum 1 j n := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hjnot
      rw [Finset.mem_range] at hjnot
      have hlt : n < minSum 1 j := lt_of_lt_of_le h2 (minSum_one_strictMono.monotone (by omega))
      rw [layerSum_eq_zero_of_lt hlt, mul_zero]
    rw [htrunc]
    apply alt_sum_pos (fun j => layerSum 1 j n) hm1 (layerSum_nonneg 1 0 n)
    · intro j hj
      have htri : minSum 1 (j + 1) ≤ n :=
        le_trans (minSum_one_strictMono.monotone (by omega)) h1
      exact le_of_lt (by simpa using layerSum_pred_lt (by omega : 1 ≤ j + 1) htri)
    · exact layerSum_pred_lt hm1 h1

end Helpers

theorem conjecture1 (n : ℕ) (hn : 0 < n) :
    a n * a (n - 1) < 0 ↔ IsTriangular n := by
  obtain ⟨m, hm1, hm2⟩ := exists_tri_bounds n
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    have : minSum 1 (0 + 1) = 1 := by simp [minSum]
    omega
  have ha_n := sign_a hm1 hm2
  constructor
  · intro hneg
    by_contra hntri
    have hstrict : minSum 1 m < n := by
      rcases lt_or_eq_of_le hm1 with hlt | heq
      · exact hlt
      · exfalso
        exact hntri ⟨m, by rw [← heq, minSum_one_eq_tri]⟩
    have ha_prev := sign_a (m := m) (by omega : minSum 1 m ≤ n - 1) (by omega)
    have hprod_pos : 0 < ((a n : ℚ) * (a (n - 1) : ℚ)) := by
      have hmul := mul_pos ha_n ha_prev
      have hsq : ((-1 : ℚ) ^ m) * ((-1 : ℚ) ^ m) = 1 := by
        rw [← mul_pow]; norm_num
      have hrew : ((-1 : ℚ) ^ m * (a n : ℚ)) * ((-1 : ℚ) ^ m * (a (n - 1) : ℚ)) =
          (((-1 : ℚ) ^ m) * ((-1 : ℚ) ^ m)) * ((a n : ℚ) * (a (n - 1) : ℚ)) := by ring
      rw [hrew, hsq, one_mul] at hmul
      exact hmul
    have hprod_neg : ((a n : ℚ) * (a (n - 1) : ℚ)) < 0 := by exact_mod_cast hneg
    linarith
  · rintro ⟨k, hk⟩
    have hkeq : n = minSum 1 k := by rw [hk, minSum_one_eq_tri]
    have hkm : k = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := minSum_one_strictMono hlt
        omega
      · have := minSum_one_strictMono.monotone (show m + 1 ≤ k by omega)
        omega
    subst k
    have hprev1 : minSum 1 (m - 1) ≤ n - 1 := by
      have hstep : minSum 1 m = minSum 1 (m - 1) + m := by
        have := minSum_succ_right 1 (m - 1)
        rwa [Nat.sub_add_cancel hm_pos, show 1 + (m - 1) = m by omega] at this
      omega
    have hprev2 : n - 1 < minSum 1 ((m - 1) + 1) := by
      rw [Nat.sub_add_cancel hm_pos]
      omega
    have ha_prev := sign_a hprev1 hprev2
    have hmul := mul_pos ha_n ha_prev
    have hneg_pow : (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - 1) = -1 := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      have hsq : ((-1 : ℚ) ^ (m - 1)) * ((-1 : ℚ) ^ (m - 1)) = 1 := by
        rw [← mul_pow]; norm_num
      conv_lhs => arg 1; rw [hm_eq, pow_succ]
      linarith [show (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) * (-1 : ℚ) ^ (m - 1) =
          -1 * (((-1 : ℚ) ^ (m - 1)) * ((-1 : ℚ) ^ (m - 1))) by ring]
    have hprod_neg : (a n : ℚ) * (a (n - 1) : ℚ) < 0 := by
      have hrew : ((-1 : ℚ) ^ m * (a n : ℚ)) * ((-1 : ℚ) ^ (m - 1) * (a (n - 1) : ℚ)) =
          ((-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - 1)) * ((a n : ℚ) * (a (n - 1) : ℚ)) := by ring
      rw [hrew, hneg_pow] at hmul
      linarith
    exact_mod_cast hprod_neg

end OpenProofs.OeisA185895
