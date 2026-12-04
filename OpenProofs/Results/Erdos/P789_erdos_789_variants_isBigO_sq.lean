import FormalConjectures.ErdosProblems.«789»

/-!
# `Erdos789.erdos_789.variants.isBigO_sq`

Upstream: `Erdos789.erdos_789.variants.isBigO_sq` (category research solved), `FormalConjectures/ErdosProblems/789.lean` line 93.
Proof idea: Straus (1966) upper bound `subsetSumThreshold n ≤ 3 * √n`. Apply the separating
property to `A = Icc (1 : ℤ) n` to obtain `B ⊆ A` of size `k ≥ m` sorted as `b 0 < ... < b (k - 1)`.
The `r`-element subset-sum sets `S_r` (`1 ≤ r ≤ k`) are pairwise disjoint subsets of
`Icc (1 : ℤ) (k * n)`. Shifting the chosen indices one step at a time from `{0, ..., r - 1}` up to
`{k - r, ..., k - 1}` produces `r * (k - r) + 1` strictly increasing `r`-element subset sums, so
`#S_r ≥ r * (k - r) + 1`. Summing over `1 ≤ r ≤ k` gives
`k³ + 5 k = 6 * ∑ (r * (k - r) + 1) ≤ 6 * k * n`, hence `m² ≤ k² ≤ 6 n ≤ 9 n` and `m ≤ 3 √n`.
-/

open Filter
open scoped Asymptotics Finset
open Erdos789

namespace OpenProofs.Erdos789

private lemma e789_threshold_le {n M : ℕ}
    (hM : ∀ m, IsSubsetSumSeparatingCard n m → m ≤ M) :
    subsetSumThreshold n ≤ M :=
  csSup_le ⟨0, fun A _ => ⟨∅, Finset.empty_subset A, Nat.zero_le _,
    fun _ _ _ hS hSne => hSne.elim fun x hx => absurd (hS hx) (Finset.notMem_empty x)⟩⟩ hM

private lemma e789_sum_id_Icc (k : ℕ) :
    2 * ∑ r ∈ Finset.Icc 1 k, r = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    ring

private lemma e789_sum_quad_Icc (k : ℕ) :
    6 * ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1) = k ^ 3 + 5 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hsplit : ∑ r ∈ Finset.Icc 1 k, (r * (k + 1 - r) + 1) =
        ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1) + ∑ r ∈ Finset.Icc 1 k, r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
      rw [show k + 1 - r = (k - r) + 1 by omega, mul_add, mul_one]
      ring
    rw [hsplit, Nat.sub_self, mul_zero, zero_add]
    have hid := e789_sum_id_Icc k
    linarith [show (k + 1) ^ 3 + 5 * (k + 1) = (k ^ 3 + 5 * k) + 3 * (k * (k + 1)) + 6 by ring]

private def e789_stepSet (k r q rem : ℕ) : Finset ℕ :=
  Finset.range (r - 1 - q) ∪ {r - 1 - q + rem} ∪ Finset.Ico (k - q) k

private lemma e789_stepSet_disj1 (r q rem : ℕ) :
    Disjoint (Finset.range (r - 1 - q)) {r - 1 - q + rem} := by
  rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega

private lemma e789_stepSet_disj2 {k r q rem : ℕ} (hrk : r ≤ k) (hq : q < r) (hrem : rem ≤ k - r) :
    Disjoint (Finset.range (r - 1 - q) ∪ {r - 1 - q + rem}) (Finset.Ico (k - q) k) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  have := (Finset.mem_Ico.mp hi2).1
  rcases Finset.mem_union.mp hi1 with h | h
  · have := Finset.mem_range.mp h; omega
  · have := Finset.mem_singleton.mp h; omega

private lemma e789_stepSet_sub {k r q rem : ℕ} (hrk : r ≤ k) (hq : q < r) (hrem : rem ≤ k - r) :
    e789_stepSet k r q rem ⊆ Finset.range k := by
  intro i hi
  rw [Finset.mem_range]
  rcases Finset.mem_union.mp hi with h | h
  · rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_range.mp h; omega
    · have := Finset.mem_singleton.mp h; omega
  · exact (Finset.mem_Ico.mp h).2

private lemma e789_stepSet_card {k r q rem : ℕ} (hrk : r ≤ k) (hq : q < r) (hrem : rem ≤ k - r) :
    (e789_stepSet k r q rem).card = r := by
  unfold e789_stepSet
  rw [Finset.card_union_of_disjoint (e789_stepSet_disj2 hrk hq hrem),
    Finset.card_union_of_disjoint (e789_stepSet_disj1 r q rem),
    Finset.card_range, Finset.card_singleton, Nat.card_Ico]
  omega

private lemma e789_stepSet_carry {k r q : ℕ} (hrk : r ≤ k) (hqr : q + 1 < r) :
    e789_stepSet k r (q + 1) 0 = e789_stepSet k r q (k - r) := by
  ext i
  simp only [e789_stepSet, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
    Finset.mem_Ico]
  omega

private lemma e789_stepSet_sum_lt {k r q rem : ℕ} {b : ℕ → ℤ}
    (hb : ∀ i j, i < j → j < k → b i < b j)
    (hrk : r ≤ k) (hq : q < r) (hrem : rem < k - r) :
    ∑ i ∈ e789_stepSet k r q rem, b i < ∑ i ∈ e789_stepSet k r q (rem + 1), b i := by
  unfold e789_stepSet
  rw [Finset.sum_union (e789_stepSet_disj2 hrk hq hrem.le),
    Finset.sum_union (e789_stepSet_disj1 r q rem), Finset.sum_singleton,
    Finset.sum_union (e789_stepSet_disj2 hrk hq hrem),
    Finset.sum_union (e789_stepSet_disj1 r q (rem + 1)), Finset.sum_singleton]
  have hlt := hb (r - 1 - q + rem) (r - 1 - q + (rem + 1)) (by omega) (by omega)
  linarith

private lemma e789_layer_card_ge {B : Finset ℤ} {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ B.card) :
    r * (B.card - r) + 1 ≤ #((B.powersetCard r).image fun T => ∑ a ∈ T, a) := by
  set k := B.card
  rcases eq_or_lt_of_le hrk with rfl | hlt
  · rw [Nat.sub_self, mul_zero, zero_add]
    exact Finset.one_le_card.mpr ⟨∑ a ∈ B, a,
      Finset.mem_image.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, rfl⟩, rfl⟩⟩
  set w := k - r
  have hw_pos : 0 < w := by omega
  let e : Fin k ≃o B := B.orderIsoOfFin rfl
  let b : ℕ → ℤ := fun i => if h : i < k then (e ⟨i, h⟩).1 else 0
  have hb_mono : ∀ i j, i < j → j < k → b i < b j := fun i j hij hjk => by
    dsimp only [b]
    rw [dif_pos (lt_trans hij hjk), dif_pos hjk]
    exact e.strictMono (show (⟨i, lt_trans hij hjk⟩ : Fin k) < ⟨j, hjk⟩ from hij)
  have hb_mem : ∀ i < k, b i ∈ B := fun i hi => by
    dsimp only [b]; rw [dif_pos hi]; exact (e ⟨i, hi⟩).2
  have hb_inj : Set.InjOn b (Finset.range k : Set ℕ) := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (hb_mono i j h (Finset.mem_range.mp hj)).ne
    · exact h
    · exact absurd heq.symm (hb_mono j i h (Finset.mem_range.mp hi)).ne
  let J : ℕ → Finset ℕ := fun t =>
    if t = r * w then Finset.Ico (k - r) k else e789_stepSet k r (t / w) (t % w)
  have hJ_succ : ∀ t < r * w, J (t + 1) = e789_stepSet k r (t / w) (t % w + 1) := by
    intro t ht
    set q := t / w
    set rem := t % w
    have hrem : rem < w := Nat.mod_lt t hw_pos
    have hdiv : w * q + rem = t := Nat.div_add_mod t w
    have hq : q < r := by nlinarith
    by_cases hstep : rem + 1 < w
    · have hne : t + 1 ≠ r * w := by nlinarith
      dsimp only [J]
      rw [if_neg hne]
      have ht1 : t + 1 = w * q + (rem + 1) := by omega
      have hd : (t + 1) / w = q := by
        rw [ht1, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hstep, add_zero]
      have hm : (t + 1) % w = rem + 1 := by
        rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt hstep]
      rw [hd, hm]
    · have hrem_eq : rem + 1 = w := by omega
      have ht1 : t + 1 = w * (q + 1) := by rw [mul_add, mul_one]; omega
      rw [hrem_eq]
      by_cases hqr : q + 1 = r
      · dsimp only [J]
        rw [if_pos (by nlinarith)]
        ext i
        simp only [e789_stepSet, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
          Finset.mem_Ico]
        omega
      · dsimp only [J]
        have hne : t + 1 ≠ r * w := fun heq =>
          hqr (Nat.eq_of_mul_eq_mul_left hw_pos (by rw [← ht1, heq, mul_comm]))
        rw [if_neg hne]
        have hd : (t + 1) / w = q + 1 := by rw [ht1]; exact Nat.mul_div_right _ hw_pos
        have hm : (t + 1) % w = 0 := by rw [ht1]; exact Nat.mul_mod_right w (q + 1)
        rw [hd, hm]
        exact e789_stepSet_carry hrk (by omega)
  let g : ℕ → ℤ := fun t =>
    if t ≤ r * w then ∑ i ∈ J t, b i
    else (∑ i ∈ J (r * w), b i) + ((t - r * w : ℕ) : ℤ)
  have hg_mono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    by_cases h1 : t < r * w
    · dsimp only [g]
      rw [if_pos h1.le, if_pos (by omega), hJ_succ t h1]
      have hJt : J t = e789_stepSet k r (t / w) (t % w) := if_neg h1.ne
      rw [hJt]
      have hq : t / w < r := by
        by_contra hge
        push Not at hge
        have hmul : w * r ≤ w * (t / w) := Nat.mul_le_mul_left w hge
        have hdiv := Nat.div_add_mod t w
        rw [mul_comm w r] at hmul
        omega
      exact e789_stepSet_sum_lt hb_mono hrk hq (Nat.mod_lt t hw_pos)
    · by_cases h2 : t = r * w
      · subst h2; dsimp only [g]; rw [if_pos le_rfl, if_neg (by omega)]; simp
      · dsimp only [g]; rw [if_neg (by omega), if_neg (by omega)]; omega
  have hg_sub : (Finset.range (r * w + 1)).image g ⊆
      (B.powersetCard r).image fun T => ∑ a ∈ T, a := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have ht_le : t ≤ r * w := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    dsimp only [g]; rw [if_pos ht_le]
    have hJsub : J t ⊆ Finset.range k := by
      dsimp only [J]
      split_ifs with heq
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · have hq : t / w < r := by
          by_contra hge
          push Not at hge
          have hmul : w * r ≤ w * (t / w) := Nat.mul_le_mul_left w hge
          have hdiv := Nat.div_add_mod t w
          rw [mul_comm w r] at hmul
          omega
        exact e789_stepSet_sub hrk hq (Nat.mod_lt t hw_pos).le
    have hJcard : (J t).card = r := by
      dsimp only [J]
      split_ifs with heq
      · rw [Nat.card_Ico]; omega
      · have hq : t / w < r := by
          by_contra hge
          push Not at hge
          have hmul : w * r ≤ w * (t / w) := Nat.mul_le_mul_left w hge
          have hdiv := Nat.div_add_mod t w
          rw [mul_comm w r] at hmul
          omega
        exact e789_stepSet_card hrk hq (Nat.mod_lt t hw_pos).le
    refine Finset.mem_image.mpr ⟨(J t).image b, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hb_mem i (Finset.mem_range.mp (hJsub hi))
    · rw [Finset.card_image_of_injOn (hb_inj.mono hJsub), hJcard]
    · exact Finset.sum_image fun i hi j hj => hb_inj (hJsub hi) (hJsub hj)
  calc r * w + 1 = (Finset.range (r * w + 1)).card := (Finset.card_range _).symm
    _ = ((Finset.range (r * w + 1)).image g).card :=
        (Finset.card_image_of_injective _ hg_mono.injective).symm
    _ ≤ #((B.powersetCard r).image fun T => ∑ a ∈ T, a) := Finset.card_le_card hg_sub

private lemma e789_sep_card_bound {n m : ℕ} (hm : IsSubsetSumSeparatingCard n m) :
    m ≤ Nat.sqrt (6 * n) := by
  let A : Finset ℤ := Finset.Icc (1 : ℤ) (n : ℤ)
  have hAc : #A = n := by dsimp only [A]; rw [Int.card_Icc]; omega
  obtain ⟨B, hBA, hmB, hsep⟩ := hm A hAc
  set k := #B
  let S : ℕ → Finset ℤ := fun r => (B.powersetCard r).image fun T => ∑ a ∈ T, a
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) S := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨T₁, hT₁, hsum1⟩ := Finset.mem_image.mp hz1
    obtain ⟨T₂, hT₂, hsum2⟩ := Finset.mem_image.mp hz2
    have h1 := Finset.mem_powersetCard.mp hT₁
    have h2 := Finset.mem_powersetCard.mp hT₂
    have hne1 : T₁.Nonempty := Finset.card_pos.mp (by rw [h1.2]; exact (Finset.mem_Icc.mp hr₁).1)
    have hne2 : T₂.Nonempty := Finset.card_pos.mp (by rw [h2.2]; exact (Finset.mem_Icc.mp hr₂).1)
    have heq := hsep T₁ h1.1 T₂ h2.1 hne2 hne1 (hsum1.trans hsum2.symm)
    exact hne (h1.2.symm.trans (heq.trans h2.2))
  have hsub : (Finset.Icc 1 k).biUnion S ⊆ Finset.Icc (1 : ℤ) ((k * n : ℕ) : ℤ) := by
    intro z hz
    obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
    have hrb := Finset.mem_Icc.mp hr
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hzr
    have hTb := Finset.mem_powersetCard.mp hT
    have hlo : (r : ℤ) ≤ ∑ a ∈ T, a := by
      calc (r : ℤ) = ∑ _a ∈ T, (1 : ℤ) := by
            rw [Finset.sum_const, hTb.2, nsmul_eq_mul, mul_one]
        _ ≤ ∑ a ∈ T, a := Finset.sum_le_sum fun a ha => (Finset.mem_Icc.mp (hBA (hTb.1 ha))).1
    have hhi : ∑ a ∈ T, a ≤ (r : ℤ) * (n : ℤ) := by
      calc ∑ a ∈ T, a ≤ ∑ _a ∈ T, (n : ℤ) :=
            Finset.sum_le_sum fun a ha => (Finset.mem_Icc.mp (hBA (hTb.1 ha))).2
        _ = (r : ℤ) * (n : ℤ) := by rw [Finset.sum_const, hTb.2, nsmul_eq_mul]
    have hrk : (r : ℤ) * (n : ℤ) ≤ ((k * n : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrb.2) (Nat.cast_nonneg n)
    exact Finset.mem_Icc.mpr ⟨by linarith [show (1 : ℤ) ≤ (r : ℤ) by exact_mod_cast hrb.1],
      hhi.trans hrk⟩
  have hsum_le : ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1) ≤ k * n :=
    calc ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1)
        ≤ ∑ r ∈ Finset.Icc 1 k, #(S r) := Finset.sum_le_sum fun r hr =>
          e789_layer_card_ge (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      _ = #((Finset.Icc 1 k).biUnion S) := (Finset.card_biUnion hdisj).symm
      _ ≤ #(Finset.Icc (1 : ℤ) ((k * n : ℕ) : ℤ)) := Finset.card_le_card hsub
      _ = k * n := by rw [Int.card_Icc]; omega
  have hcube : k ^ 3 + 5 * k ≤ 6 * (k * n) := by
    rw [← e789_sum_quad_Icc k]; omega
  have hk2 : k * k ≤ 6 * n := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; simp
    · nlinarith [show k ^ 3 = k * (k * k) by ring]
  have hm2 : m * m ≤ 6 * n := by nlinarith
  by_contra hgt
  push Not at hgt
  have := Nat.lt_succ_sqrt (6 * n)
  nlinarith

private lemma e789_norm_le {n t : ℕ} (ht : t ≤ Nat.sqrt (6 * n)) :
    ‖(t : ℝ)‖ ≤ 3 * ‖√(n : ℝ)‖ := by
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : t * t ≤ 9 * n := by nlinarith [Nat.sqrt_le (6 * n)]
  have hsqR : (t : ℝ) * (t : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hsq
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ),
    Nat.cast_nonneg (α := ℝ) t]

theorem erdos_789.variants.isBigO_sq :
    (fun n ↦ (subsetSumThreshold n : ℝ)) =O[atTop] fun n ↦ √n :=
  Asymptotics.isBigO_iff.mpr ⟨3, Filter.Eventually.of_forall fun _n =>
    e789_norm_le (e789_threshold_le fun _ => e789_sep_card_bound)⟩

end OpenProofs.Erdos789
