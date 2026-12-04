import FormalConjectures.ErdosProblems.«786»
import Mathlib.NumberTheory.Chebyshev

/-!
# Uniform Upper Density Gap for `IsMulCardSet` Subsets of `{1, ..., N}`

This library proves `exists_density_gap`: there exist absolute constants `η ∈ (0, 1)` and `N₀`
such that for all `N ≥ N₀` and every `A ⊆ {1, ..., N}` satisfying `Erdos786.Set.IsMulCardSet`,
`|A| ≤ (1 - η) * N`.

Attribution: Erdős Problem #786 was answered negatively in September 2026 by Shisheng Li
(*A negative answer to Erdős Problem #786*, arXiv:2609.37471). The proof here is a clean-room
elementary formalization combining:
1. A linear ratio-pair lifting lemma (`2 * t` pairs per step, avoiding exponential blow-up),
2. An abstract Cauchy–Schwarz bound on divisor reciprocals (`sum_inv_bad_divisors_le`),
   applied globally once to bad primes and once to bad semiprimes across all scales,
3. Base-4 dyadic Chebyshev bounds derived directly from `Chebyshev.theta_ge` and
   `Chebyshev.theta_le_log4_mul_x`, and
4. A strong-induction bootstrap showing almost all base-4 dyadic prime blocks up to `N^(9/10)`
   are reachable in linear step count `≤ 2 * m + 1`.
-/

namespace OpenProofs.Lib.MulCardUpperBound

open Finset
open scoped Classical

set_option maxHeartbeats 1200000

-- == Section 1: Linear Ratio-Pair Lifting Lemma ==

/-- The set of pairs `(x, y) ∈ A × A` realizing the ratio `u / v` (i.e. `v * x = u * y`). -/
def ratioPairs (A : Finset ℕ) (u v : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => v * p.1 = u * p.2)

lemma mem_ratioPairs {A : Finset ℕ} {u v : ℕ} {p : ℕ × ℕ} :
    p ∈ ratioPairs A u v ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ v * p.1 = u * p.2 := by
  simp [ratioPairs, and_assoc]

lemma ratioPairs_card_symm (A : Finset ℕ) (u v : ℕ) :
    (ratioPairs A u v).card = (ratioPairs A v u).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [mem_ratioPairs] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; ext <;> [exact h.2; exact h.1]
  · intro p hp
    rw [mem_ratioPairs] at hp
    exact ⟨(p.2, p.1), mem_ratioPairs.mpr ⟨hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩

lemma card_filter_fst_mem_le (A S : Finset ℕ) {u v : ℕ} (hu : 0 < u) :
    ((ratioPairs A u v).filter (fun p => p.1 ∈ S)).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => (Finset.mem_filter.mp hp).2) ?_
  intro p₁ hp₁ p₂ hp₂ hfst
  have h1 := mem_ratioPairs.mp (Finset.mem_filter.mp hp₁).1
  have h2 := mem_ratioPairs.mp (Finset.mem_filter.mp hp₂).1
  have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hu (by
    calc u * p₁.2 = v * p₁.1 := h1.2.2.symm
      _ = v * p₂.1 := by rw [hfst]
      _ = u * p₂.2 := h2.2.2)
  exact Prod.ext hfst hsnd

lemma card_filter_snd_mem_le (A S : Finset ℕ) {u v : ℕ} (hv : 0 < v) :
    ((ratioPairs A u v).filter (fun p => p.2 ∈ S)).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => (Finset.mem_filter.mp hp).2) ?_
  intro p₁ hp₁ p₂ hp₂ hsnd
  have h1 := mem_ratioPairs.mp (Finset.mem_filter.mp hp₁).1
  have h2 := mem_ratioPairs.mp (Finset.mem_filter.mp hp₂).1
  have hfst : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left hv (by
    calc v * p₁.1 = u * p₁.2 := h1.2.2
      _ = u * p₂.2 := by rw [hsnd]
      _ = v * p₂.1 := h2.2.2.symm)
  exact Prod.ext hfst hsnd

/-- `ReachesIn A k t n` means `n` factors as a product of `t` ratios `uᵢ / vᵢ` each realized by
at least `k` pairs in `A × A`. -/
def ReachesIn (A : Finset ℕ) (k t n : ℕ) : Prop :=
  ∃ (u v : Fin t → ℕ),
    (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
    n * ∏ i, v i = ∏ i, u i ∧
    ∀ i, k ≤ (ratioPairs A (u i) (v i)).card

lemma reachesIn_mono {A : Finset ℕ} {k₁ k₂ t n : ℕ} (hk : k₁ ≤ k₂)
    (h : ReachesIn A k₂ t n) : ReachesIn A k₁ t n := by
  obtain ⟨u, v, hu, hv, hp, hc⟩ := h
  exact ⟨u, v, hu, hv, hp, fun i => le_trans hk (hc i)⟩

lemma reachesIn_zero_one (A : Finset ℕ) (k : ℕ) : ReachesIn A k 0 1 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩

lemma reachesIn_one {A : Finset ℕ} {k n : ℕ} (hn : 0 < n) (hc : k ≤ (ratioPairs A n 1).card) :
    ReachesIn A k 1 n :=
  ⟨fun _ => n, fun _ => 1, fun _ => hn, fun _ => Nat.one_pos, by simp, fun _ => hc⟩

lemma reachesIn_mul {A : Finset ℕ} {k t₁ t₂ n₁ n₂ : ℕ}
    (h₁ : ReachesIn A k t₁ n₁) (h₂ : ReachesIn A k t₂ n₂) :
    ReachesIn A k (t₁ + t₂) (n₁ * n₂) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hp₁, hc₁⟩ := h₁
  obtain ⟨u₂, v₂, hu₂, hv₂, hp₂, hc₂⟩ := h₂
  refine ⟨Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using hu₁ j
    · simpa only [Fin.addCases_right] using hu₂ j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using hv₁ j
    · simpa only [Fin.addCases_right] using hv₂ j
  · rw [Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    calc n₁ * n₂ * ((∏ i, v₁ i) * ∏ i, v₂ i)
        = (n₁ * ∏ i, v₁ i) * (n₂ * ∏ i, v₂ i) := by ring
      _ = (∏ i, u₁ i) * ∏ i, u₂ i := by rw [hp₁, hp₂]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using hc₁ j
    · simpa only [Fin.addCases_right] using hc₂ j

lemma reachesIn_step {A : Finset ℕ} {k t p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (h : ReachesIn A k t m) (hc : k ≤ (ratioPairs A p m).card) :
    ReachesIn A k (t + 1) p := by
  obtain ⟨u, v, hu, hv, hprod, hcard⟩ := h
  refine ⟨Fin.cons p u, Fin.cons m v, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hp
    · simpa only [Fin.cons_succ] using hu j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hm
    · simpa only [Fin.cons_succ] using hv j
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hprod]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hc
    · simpa only [Fin.cons_succ] using hcard j

lemma reachesIn_list_prod {A : Finset ℕ} {k : ℕ} (bound : ℕ → ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, ∃ t ≤ bound p, ReachesIn A k t p) :
    ∃ t ≤ (l.map bound).sum, ReachesIn A k t l.prod := by
  induction l with
  | nil => exact ⟨0, le_rfl, reachesIn_zero_one A k⟩
  | cons p l ih =>
    obtain ⟨t₁, ht₁, hr₁⟩ := hl p (List.mem_cons_self ..)
    obtain ⟨t₂, ht₂, hr₂⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simpa only [List.prod_cons] using reachesIn_mul hr₁ hr₂

/-- Linear lifting lemma: if `a ∈ A` (`a ≥ 2`) is reachable in `t` steps using ratios each with
at least `2 * t` pairs in `A × A`, then `A` cannot satisfy `IsMulCardSet`. -/
theorem not_reachesIn_of_isMulCardSet {A : Finset ℕ}
    (hMul : Erdos786.Set.IsMulCardSet (A : Set ℕ)) {a t : ℕ}
    (ha : a ∈ A) (ha2 : 2 ≤ a) (hreach : ReachesIn A (2 * t) t a) : False := by
  obtain ⟨u, v, hu, hv, hprod, hcard⟩ := hreach
  have hbuild : ∀ m (hm : m ≤ t), ∃ (x y : Fin m → ℕ),
      (∀ i : Fin m, (x i, y i) ∈ ratioPairs A (u ⟨i.1, lt_of_lt_of_le i.2 hm⟩) (v ⟨i.1, lt_of_lt_of_le i.2 hm⟩)) ∧
      Function.Injective x ∧ Function.Injective y ∧ ∀ i : Fin m, y i ≠ a := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨x, y, hxy, hx_inj, hy_inj, hya⟩ := ih (by omega)
      let Sx : Finset ℕ := Finset.univ.image x
      let Sy : Finset ℕ := insert a (Finset.univ.image y)
      let um := u ⟨m, by omega⟩
      let vm := v ⟨m, by omega⟩
      let P : Finset (ℕ × ℕ) := ratioPairs A um vm
      let P1 : Finset (ℕ × ℕ) := P.filter (fun p => p.1 ∈ Sx)
      let P2 : Finset (ℕ × ℕ) := P.filter (fun p => p.2 ∈ Sy)
      have hSx : Sx.card ≤ m := (Finset.card_image_le).trans (by simp)
      have hSy : Sy.card ≤ m + 1 := (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_image_le).trans (by simp)) 1)
      have hP1 : P1.card ≤ m := (card_filter_fst_mem_le A Sx (hu ⟨m, by omega⟩)).trans hSx
      have hP2 : P2.card ≤ m + 1 := (card_filter_snd_mem_le A Sy (hv ⟨m, by omega⟩)).trans hSy
      have hbad : (P1 ∪ P2).card ≤ 2 * m + 1 :=
        (Finset.card_union_le P1 P2).trans (by omega)
      have hPcard : 2 * t ≤ P.card := hcard ⟨m, by omega⟩
      have hne : (P \ (P1 ∪ P2)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : P ⊆ P1 ∪ P2 := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨⟨xm, ym⟩, hmem⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_union] at hmem
      have hmemP : (xm, ym) ∈ P := hmem.1
      have hnot1 : xm ∉ Sx := fun hx => hmem.2 (Or.inl (Finset.mem_filter.mpr ⟨hmemP, hx⟩))
      have hnot2 : ym ∉ Sy := fun hy => hmem.2 (Or.inr (Finset.mem_filter.mpr ⟨hmemP, hy⟩))
      let x' : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then x ⟨i.1, h⟩ else xm
      let y' : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then y ⟨i.1, h⟩ else ym
      refine ⟨x', y', ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only [x', y']
        split_ifs with hi
        · exact hxy ⟨i.1, hi⟩
        · have him : i.1 = m := by omega
          have hfin : (⟨i.1, by omega⟩ : Fin t) = ⟨m, by omega⟩ := Fin.ext him
          simpa only [hfin] using hmemP
      · intro i j hij
        dsimp only [x'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (congrArg (Fin.val (n := m)) (hx_inj hij))
        · exfalso; exact hnot1 (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩)
        · exfalso; exact hnot1 (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩)
        · exact Fin.ext (by omega)
      · intro i j hij
        dsimp only [y'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (congrArg (Fin.val (n := m)) (hy_inj hij))
        · exfalso
          exact hnot2 (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩))
        · exfalso
          exact hnot2 (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩))
        · exact Fin.ext (by omega)
      · intro i
        dsimp only [y']
        split_ifs with hi
        · exact hya ⟨i.1, hi⟩
        · intro hEq; exact hnot2 (hEq ▸ Finset.mem_insert_self a _)
  obtain ⟨x, y, hxy, hx_inj, hy_inj, hya⟩ := hbuild t le_rfl
  let L : Finset ℕ := Finset.univ.image x
  let R : Finset ℕ := insert a (Finset.univ.image y)
  have hL_sub : (L : Set ℕ) ⊆ (A : Set ℕ) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact Finset.mem_coe.mpr (mem_ratioPairs.mp (hxy i)).1
  have hR_sub : (R : Set ℕ) ⊆ (A : Set ℕ) := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
    · exact Finset.mem_coe.mpr ha
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz'
      exact Finset.mem_coe.mpr (mem_ratioPairs.mp (hxy i)).2.1
  have hL_card : L.card = t := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
  have ha_notMem : a ∉ Finset.univ.image y := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact hya i hi
  have hR_card : R.card = t + 1 := by
    rw [Finset.card_insert_of_notMem ha_notMem, Finset.card_image_of_injective _ hy_inj,
      Finset.card_fin]
  have hL_prod : L.prod id = ∏ i : Fin t, x i := by
    rw [Finset.prod_image (fun i _ j _ h => hx_inj h)]; rfl
  have hR_prod : R.prod id = a * ∏ i : Fin t, y i := by
    rw [Finset.prod_insert ha_notMem, Finset.prod_image (fun i _ j _ h => hy_inj h)]; rfl
  have hmul_eq : (∏ i : Fin t, v i) * L.prod id = (∏ i : Fin t, v i) * R.prod id := by
    rw [hL_prod, hR_prod, ← Finset.prod_mul_distrib]
    have hstep : ∏ i : Fin t, v i * x i = ∏ i : Fin t, u i * y i :=
      Finset.prod_congr rfl fun i _ => (mem_ratioPairs.mp (hxy i)).2.2
    rw [hstep, Finset.prod_mul_distrib, ← hprod]
    ring
  have hv_pos : 0 < ∏ i : Fin t, v i := Finset.prod_pos fun i _ => hv i
  have hprod_eq : L.prod id = R.prod id := Nat.eq_of_mul_eq_mul_left hv_pos hmul_eq
  have hcard_eq : L.card = R.card := hMul L R hL_sub hR_sub hprod_eq
  omega

-- == Section 2: Good Divisors and Ratio-Pair Lower Bounds ==

/-- Missing elements of `A` in `[1, N]`. -/
def badSet (N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n ∉ A)

/-- Multiples of `d` in `[1, N]`. -/
def mults (N d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N / d)).image (fun m => d * m)

lemma mem_mults_iff {N d n : ℕ} (hd : 0 < d) :
    n ∈ mults N d ↔ n ∈ Finset.Icc 1 N ∧ d ∣ n := by
  simp only [mults, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
    · exact Nat.mul_pos hd (by omega)
    · calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hm2
        _ ≤ N := Nat.mul_div_le N d
  · rintro ⟨⟨hn1, hn2⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · by_contra hm0
      have : m = 0 := by omega
      subst this; omega
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hn2)

lemma card_mults {N d : ℕ} (hd : 0 < d) : (mults N d).card = N / d := by
  rw [mults, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),
    Nat.card_Icc, Nat.add_sub_cancel]

/-- A divisor `d` is good for `A` in `[1, N]` if at most `1/64` of its multiples are missing. -/
def IsGood (N : ℕ) (A : Finset ℕ) (d : ℕ) : Prop :=
  64 * (badSet N A ∩ mults N d).card ≤ N / d

lemma isGood_of_small {N : ℕ} {A : Finset ℕ} {d : ℕ}
    (h : 64 * (badSet N A).card ≤ N / d) : IsGood N A d :=
  (Nat.mul_le_mul_left 64 (Finset.card_le_card Finset.inter_subset_left)).trans h

lemma card_ratioPairs_one {N u : ℕ} {A : Finset ℕ} (hu : 0 < u) :
    N / u ≤ (ratioPairs A u 1).card + 2 * (badSet N A).card := by
  let I := Finset.Icc 1 (N / u)
  let I_good := I.filter (fun m => m ∈ A ∧ u * m ∈ A)
  let I_b1 := I.filter (fun m => m ∉ A)
  let I_b2 := I.filter (fun m => u * m ∉ A)
  have hcov : I ⊆ I_good ∪ (I_b1 ∪ I_b2) := by
    intro m hm
    by_cases h1 : m ∈ A
    · by_cases h2 : u * m ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hm, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hm, h1⟩))
  have hI_card : I.card = N / u := by simp [I]
  have h_good : I_good.card ≤ (ratioPairs A u 1).card := by
    refine Finset.card_le_card_of_injOn (fun m => (u * m, m)) ?_ ?_
    · intro m hm
      have ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_coe.mpr (mem_ratioPairs.mpr ⟨h2, h1, by ring⟩)
    · intro m₁ _ m₂ _ h; exact (Prod.mk.inj h).2
  have h_b1 : I_b1.card ≤ (badSet N A).card := by
    refine Finset.card_le_card fun m hm => ?_
    have ⟨hmI, hmA⟩ := Finset.mem_filter.mp hm
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.div_le_self N u)⟩, hmA⟩
  have h_b2 : I_b2.card ≤ (badSet N A).card := by
    refine Finset.card_le_card_of_injOn (fun m => u * m) ?_ ?_
    · intro m hm
      have ⟨hmI, hmA⟩ := Finset.mem_filter.mp hm
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
      have hle : u * m ≤ N := (Nat.mul_le_mul_left u h2).trans (Nat.mul_div_le N u)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hu (by omega), hle⟩, hmA⟩)
    · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hu h
  have hle := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

lemma card_ratioPairs_of_isGood_le {N u v : ℕ} {A : Finset ℕ}
    (hv : 0 < v) (hvu : v ≤ u) (h16 : u ≤ 16 * v)
    (hgu : IsGood N A u) (hgv : IsGood N A v) :
    N / u ≤ 2 * (ratioPairs A u v).card := by
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  let L := N / u
  let I := Finset.Icc 1 L
  let I_ok := I.filter (fun m => u * m ∈ A ∧ v * m ∈ A)
  let I_bu := I.filter (fun m => u * m ∉ A)
  let I_bv := I.filter (fun m => v * m ∉ A)
  have hcov : I ⊆ I_ok ∪ (I_bu ∪ I_bv) := by
    intro m hm
    by_cases h1 : u * m ∈ A
    · by_cases h2 : v * m ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hm, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hm, h1⟩))
  have h_ok : I_ok.card ≤ (ratioPairs A u v).card := by
    refine Finset.card_le_card_of_injOn (fun m => (u * m, v * m)) ?_ ?_
    · intro m hm
      have ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_coe.mpr (mem_ratioPairs.mpr ⟨h1, h2, by ring⟩)
    · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hu (Prod.mk.inj h).1
  have h_bu : I_bu.card ≤ (badSet N A ∩ mults N u).card := by
    refine Finset.card_le_card_of_injOn (fun m => u * m) ?_ ?_
    · intro m hm
      have ⟨hmI, hmA⟩ := Finset.mem_filter.mp hm
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
      have hle : u * m ≤ N := (Nat.mul_le_mul_left u h2).trans (Nat.mul_div_le N u)
      have hmemB : u * m ∈ badSet N A :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hu (by omega), hle⟩, hmA⟩
      have hmemM : u * m ∈ mults N u :=
        Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hmemB, hmemM⟩)
    · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hu h
  have h_bv : I_bv.card ≤ (badSet N A ∩ mults N v).card := by
    refine Finset.card_le_card_of_injOn (fun m => v * m) ?_ ?_
    · intro m hm
      have ⟨hmI, hmA⟩ := Finset.mem_filter.mp hm
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
      have hle : v * m ≤ N :=
        (Nat.mul_le_mul_right m hvu).trans ((Nat.mul_le_mul_left u h2).trans (Nat.mul_div_le N u))
      have hmemB : v * m ∈ badSet N A :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hv (by omega), hle⟩, hmA⟩
      have hmemM : v * m ∈ mults N v :=
        (mem_mults_iff hv).mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hv (by omega), hle⟩,
          dvd_mul_right v m⟩
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hmemB, hmemM⟩)
    · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hv h
  have hI_card : I.card = L := by simp [I]
  have hsum : L ≤ (ratioPairs A u v).card + (badSet N A ∩ mults N u).card +
      (badSet N A ∩ mults N v).card := by
    have hle := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  have hNv : N / v ≤ 16 * L + 15 := by
    have hlt1 : N < u * (L + 1) := Nat.lt_mul_div_succ N hu
    have hle2 : v * (N / v) ≤ N := Nat.mul_div_le N v
    have hlt3 : v * (N / v) < v * (16 * (L + 1)) := by
      calc v * (N / v) ≤ N := hle2
        _ < u * (L + 1) := hlt1
        _ ≤ (16 * v) * (L + 1) := Nat.mul_le_mul_right (L + 1) h16
        _ = v * (16 * (L + 1)) := by ring
    have hlt4 : N / v < 16 * (L + 1) := Nat.lt_of_mul_lt_mul_left hlt3
    omega
  have hgu' : 64 * (badSet N A ∩ mults N u).card ≤ L := hgu
  have hgv' : 64 * (badSet N A ∩ mults N v).card ≤ 16 * L + 15 := hgv.trans hNv
  omega

lemma card_ratioPairs_of_isGood {N u v : ℕ} {A : Finset ℕ}
    (hu : 0 < u) (hv : 0 < v) (h1 : u ≤ 16 * v) (h2 : v ≤ 16 * u)
    (hgu : IsGood N A u) (hgv : IsGood N A v) :
    N / max u v ≤ 2 * (ratioPairs A u v).card := by
  rcases le_total v u with hvu | huv
  · rw [max_eq_left hvu]
    exact card_ratioPairs_of_isGood_le hv hvu h1 hgu hgv
  · rw [max_eq_right huv, ratioPairs_card_symm]
    exact card_ratioPairs_of_isGood_le hu huv h2 hgv hgu
-- == Section 3: Abstract Cauchy–Schwarz Bad-Divisor Bound ==

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

private lemma lcm_mul_left_coprime {a b c : ℕ} (hc : Nat.Coprime b c) :
    Nat.lcm (a * b) (a * c) = a * b * c := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (dvd_mul_right (a * b) c)
      (by rw [mul_right_comm]; exact dvd_mul_right (a * c) b)
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have hd1 : a * b ∣ Nat.lcm (a * b) (a * c) := Nat.dvd_lcm_left _ _
    have hd2 : a * c ∣ Nat.lcm (a * b) (a * c) := Nat.dvd_lcm_right _ _
    obtain ⟨k, hk⟩ := hd1
    have hkc : c ∣ b * k := by
      have h1 : a * c ∣ a * (b * k) := by rwa [← mul_assoc, ← hk]
      exact (Nat.mul_dvd_mul_iff_left ha).mp h1
    obtain ⟨m, hm⟩ := hc.symm.dvd_of_dvd_mul_left hkc
    exact ⟨m, by rw [hk, hm]; ring⟩

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem sum_inv_bad_divisors_le {N : ℕ} {B D : Finset ℕ} {C η : ℝ}
    (hBsub : B ⊆ Finset.Icc 1 N)
    (hD : ∀ d ∈ D, 0 < d ∧ 2 * d ≤ N)
    (hBad : ∀ d ∈ D, N / d < 64 * (B ∩ mults N d).card)
    (hBcard : (B.card : ℝ) ≤ η * (N : ℝ))
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32768) (hC : 0 ≤ C)
    (hSecond : ∑ d₁ ∈ D, ∑ d₂ ∈ D, ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤
      (N : ℝ) * (C * (∑ d ∈ D, (1 : ℝ) / d) + (∑ d ∈ D, (1 : ℝ) / d) ^ 2)) :
    ∑ d ∈ D, (1 : ℝ) / d ≤ 32768 * C * η := by
  set S : ℝ := ∑ d ∈ D, (1 : ℝ) / d
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hDe : D = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
      have := hD d hd; omega
    subst hDe
    have hSzero : S = 0 := by simp [S]
    rw [hSzero]; positivity
  let X : ℕ → ℝ := fun n => ((D.filter (fun d => d ∣ n)).card : ℝ)
  have hsum_X : ∑ n ∈ B, X n = ∑ d ∈ D, ((B ∩ mults N d).card : ℝ) := by
    have h1 : ∀ n ∈ B, X n = ∑ d ∈ D, (if d ∣ n then (1 : ℝ) else 0) := by
      intro n _
      simp [X, Finset.sum_boole]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos := (hD d hd).1
    have hflt : B.filter (fun n => d ∣ n) = B ∩ mults N d := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_inter, mem_mults_iff hdpos]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hBsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [Finset.sum_boole, hflt]
  have hlow : (N : ℝ) * S / 128 ≤ ∑ n ∈ B, X n := by
    rw [hsum_X, show (N : ℝ) * S / 128 = ∑ d ∈ D, (N : ℝ) / (128 * (d : ℝ)) by
      simp only [S, Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun d _ => ?_; ring]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hd0, hd2⟩ := hD d hd
    have hNd_ge : 2 ≤ N / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
    have hNlt : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd0
    have hNle : N ≤ (2 * d) * (N / d) := by
      have : N / d + 1 ≤ 2 * (N / d) := by omega
      calc N ≤ d * (N / d + 1) := hNlt.le
        _ ≤ d * (2 * (N / d)) := Nat.mul_le_mul_left d this
        _ = (2 * d) * (N / d) := by ring
    have hNleR : (N : ℝ) ≤ (2 * (d : ℝ)) * ((N / d : ℕ) : ℝ) := by exact_mod_cast hNle
    have hbadR : ((N / d : ℕ) : ℝ) ≤ 64 * ((B ∩ mults N d).card : ℝ) := by
      exact_mod_cast (hBad d hd).le
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 128 * (d : ℝ))]
    nlinarith
  have hXsq_le : ∑ n ∈ B, X n ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, X n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hBsub fun _ _ _ => sq_nonneg _
  have hXsq_eq : ∑ n ∈ Finset.Icc 1 N, X n ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
    have hexp : ∀ n : ℕ, X n ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, (if d₁ ∣ n ∧ d₂ ∣ n then (1 : ℝ) else 0) := by
      intro n
      have hX : X n = ∑ d ∈ D, (if d ∣ n then (1 : ℝ) else 0) := by
        simp [X, Finset.sum_boole]
      rw [hX, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hD d₁ hd₁).1.ne' (hD d₂ hd₂).1.ne')
    have hflt : (Finset.Icc 1 N).filter (fun n => d₁ ∣ n ∧ d₂ ∣ n) = mults N (Nat.lcm d₁ d₂) := by
      ext n
      simp only [Finset.mem_filter, mem_mults_iff hlcm_pos, Nat.lcm_dvd_iff]
    rw [Finset.sum_boole, hflt, card_mults hlcm_pos]
  have hCS : ((N : ℝ) * S / 128) ^ 2 ≤ (N : ℝ) ^ 2 * (η * (C * S + S ^ 2)) := by
    have h1 : ((N : ℝ) * S / 128) ^ 2 ≤ (∑ n ∈ B, X n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have h2 : (∑ n ∈ B, X n) ^ 2 ≤ (B.card : ℝ) * ∑ n ∈ B, X n ^ 2 :=
      finset_sq_sum_le_card_mul_sum_sq B X
    have h3 : ∑ n ∈ B, X n ^ 2 ≤ (N : ℝ) * (C * S + S ^ 2) :=
      hXsq_le.trans (hXsq_eq.trans_le hSecond)
    calc ((N : ℝ) * S / 128) ^ 2
        ≤ (B.card : ℝ) * ∑ n ∈ B, X n ^ 2 := h1.trans h2
      _ ≤ (η * (N : ℝ)) * ((N : ℝ) * (C * S + S ^ 2)) :=
          mul_le_mul hBcard h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (N : ℝ) ^ 2 * (η * (C * S + S ^ 2)) := by ring
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hNpos)
  have hineq : S ^ 2 / 16384 ≤ η * (C * S + S ^ 2) := by
    have h1 : (N : ℝ) ^ 2 * (S ^ 2 / 16384) ≤ (N : ℝ) ^ 2 * (η * (C * S + S ^ 2)) := by
      linarith [show ((N : ℝ) * S / 128) ^ 2 = (N : ℝ) ^ 2 * (S ^ 2 / 16384) by ring]
    exact le_of_mul_le_mul_left h1 hNsq
  have hstep : S ^ 2 / 32768 ≤ η * C * S := by
    have : η * S ^ 2 ≤ S ^ 2 / 32768 := by nlinarith [sq_nonneg S]
    linarith
  rcases hS0.eq_or_lt with hSzero | hSpos
  · rw [← hSzero]; positivity
  · nlinarith

-- == Section 4: Base-4 Dyadic Chebyshev Bounds ==

/-- Primes in the base-4 dyadic block `(4^m, 4^(m+1)]`. -/
def primeBlock (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (4 ^ m) (4 ^ (m + 1))).filter Nat.Prime

lemma mem_primeBlock {m p : ℕ} :
    p ∈ primeBlock m ↔ 4 ^ m < p ∧ p ≤ 4 ^ (m + 1) ∧ p.Prime := by
  simp [primeBlock, and_assoc]

lemma not_prime_four_pow {m : ℕ} (hm : 1 ≤ m) : ¬ Nat.Prime (4 ^ m) := by
  have h2dvd : 2 ∣ 4 ^ m := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega))
  have h2lt : 2 < 4 ^ m := by
    calc 2 < 4 := by norm_num
      _ = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  exact Nat.not_prime_of_dvd_of_lt h2dvd (by norm_num) h2lt

lemma primeBlock_lt {m p : ℕ} (hp : p ∈ primeBlock m) : p < 4 ^ (m + 1) := by
  have ⟨_, hle, hpr⟩ := mem_primeBlock.mp hp
  exact lt_of_le_of_ne hle (fun heq => not_prime_four_pow (Nat.succ_pos m) (heq ▸ hpr))

lemma primeBlock_disjoint {m₁ m₂ : ℕ} (h : m₁ ≠ m₂) :
    Disjoint (primeBlock m₁) (primeBlock m₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := mem_primeBlock.mp hp1
  have h2 := mem_primeBlock.mp hp2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have : 4 ^ (m₁ + 1) ≤ 4 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have : 4 ^ (m₂ + 1) ≤ 4 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
    omega

lemma nat_log_four_of_mem_primeBlock {m p : ℕ} (hp : p ∈ primeBlock m) :
    Nat.log 4 p = m := by
  have ⟨hgt, _, hpr⟩ := mem_primeBlock.mp hp
  have hlt := primeBlock_lt hp
  have hlt1 : Nat.log 4 p < m + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) hpr.ne_zero).mpr hlt
  have hge1 : ¬ Nat.log 4 p < m := by
    rw [Nat.log_lt_iff_lt_pow (by norm_num) hpr.ne_zero]; omega
  omega

lemma sum_log_primeBlock (m : ℕ) :
    ∑ p ∈ primeBlock m, Real.log p =
      Chebyshev.theta ((4 ^ (m + 1) : ℕ) : ℝ) - Chebyshev.theta ((4 ^ m : ℕ) : ℝ) := by
  have hθ : ∀ n : ℕ, Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log p := by
    intro n; simp only [Chebyshev.theta, Nat.floor_natCast]
  rw [hθ (4 ^ (m + 1)), hθ (4 ^ m)]
  have hle : 4 ^ m ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
  have h0 : 0 ≤ 4 ^ m := Nat.zero_le _
  have hunion : Finset.Ioc 0 (4 ^ (m + 1)) =
      Finset.Ioc 0 (4 ^ m) ∪ Finset.Ioc (4 ^ m) (4 ^ (m + 1)) :=
    (Finset.Ioc_union_Ioc_eq_Ioc h0 hle).symm
  have hdisj : Disjoint ((Finset.Ioc 0 (4 ^ m)).filter Nat.Prime)
      ((Finset.Ioc (4 ^ m) (4 ^ (m + 1))).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [hunion, Finset.filter_union, Finset.sum_union hdisj]
  simp only [primeBlock, add_sub_cancel_left]

lemma sum_inv_primeBlock_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primeBlock m, (1 : ℝ) / p ≤ 4 / (m : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden_pos : (0 : ℝ) < (4 ^ m : ℝ) * (2 * (m : ℝ) * Real.log 2) := by positivity
  have hterm : ∀ p ∈ primeBlock m,
      (1 : ℝ) / (p : ℝ) ≤ Real.log p / ((4 ^ m : ℝ) * (2 * (m : ℝ) * Real.log 2)) := by
    intro p hp
    have ⟨hgt, _, hpr⟩ := mem_primeBlock.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have h4m_le : ((4 ^ m : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt.le
    have hlog_le : 2 * (m : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      have h4eq : ((4 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
        push_cast; rw [pow_mul]; norm_num
      have h1 : Real.log ((4 ^ m : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) h4m_le
      rw [h4eq, Real.log_pow] at h1
      push_cast at h1; linarith
    rw [div_le_div_iff₀ hp_pos hden_pos]
    have h4m_cast : (4 ^ m : ℝ) ≤ (p : ℝ) := by simpa using h4m_le
    nlinarith [mul_le_mul h4m_cast hlog_le (by positivity) hp_pos.le]
  calc ∑ p ∈ primeBlock m, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ primeBlock m, Real.log p / ((4 ^ m : ℝ) * (2 * (m : ℝ) * Real.log 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ primeBlock m, Real.log p) / ((4 ^ m : ℝ) * (2 * (m : ℝ) * Real.log 2)) := by
        rw [Finset.sum_div]
    _ ≤ Chebyshev.theta ((4 ^ (m + 1) : ℕ) : ℝ) / ((4 ^ m : ℝ) * (2 * (m : ℝ) * Real.log 2)) := by
        gcongr
        rw [sum_log_primeBlock]
        linarith [Chebyshev.theta_nonneg ((4 ^ m : ℕ) : ℝ)]
    _ ≤ (Real.log 4 * ((4 ^ (m + 1) : ℕ) : ℝ)) / ((4 ^ m : ℝ) * (2 * (m : ℝ) * Real.log 2)) := by
        gcongr
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = 4 / (m : ℝ) := by
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        rw [hlog4]
        push_cast
        rw [pow_succ]
        field_simp [hlog2.ne', hmR.ne']

private lemma chebyshev_nat_aux :
    ∀ m : ℕ, 10 ≤ m → (2 * m + 4) + 2 ^ (m + 2) * (2 * m + 2) ≤ 4 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    have hbig : 1000 ≤ 2 ^ (k + 2) := by
      calc 1000 ≤ 2 ^ 12 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h2, h4]
    nlinarith

lemma sum_inv_primeBlock_ge {m : ℕ} (hm : 10 ≤ m) :
    1 / (16 * (m : ℝ)) ≤ ∑ p ∈ primeBlock m, (1 : ℝ) / p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hθ_hi : Chebyshev.theta ((4 ^ m : ℕ) : ℝ) ≤ 2 * Real.log 2 * (4 ^ m : ℝ) := by
    have := Chebyshev.theta_le_log4_mul_x (x := ((4 ^ m : ℕ) : ℝ)) (by positivity)
    rw [hlog4] at this; simpa using this
  have hθ_lo := Chebyshev.theta_ge (4 ^ (m + 1))
  have hsqrt : Real.sqrt ((4 ^ (m + 1) : ℕ) : ℝ) = (2 ^ (m + 1) : ℝ) := by
    have hsq : ((4 ^ (m + 1) : ℕ) : ℝ) = ((2 ^ (m + 1) : ℝ)) ^ 2 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hlog_pow : Real.log ((4 ^ (m + 1) : ℕ) : ℝ) = (2 * (m : ℝ) + 2) * Real.log 2 := by
    have heq : ((4 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (m + 1)) := by
      push_cast; rw [pow_mul]; norm_num
    rw [heq, Real.log_pow]; push_cast; ring
  have hlog_succ : Real.log (((4 ^ (m + 1) : ℕ) : ℝ) + 1) ≤ (2 * (m : ℝ) + 4) * Real.log 2 := by
    have hle : ((4 ^ (m + 1) : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * (m + 2)) := by
      have h1 : 4 ^ (m + 1) + 1 ≤ 4 ^ (m + 2) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
        have : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      have h2 : ((4 ^ (m + 1) + 1 : ℕ) : ℝ) ≤ ((4 ^ (m + 2) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((4 ^ (m + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (m + 2)) := by
        push_cast; rw [pow_mul]; norm_num
      rw [Nat.cast_add, Nat.cast_one] at h2
      linarith
    calc Real.log (((4 ^ (m + 1) : ℕ) : ℝ) + 1)
        ≤ Real.log ((2 : ℝ) ^ (2 * (m + 2))) := Real.log_le_log (by positivity) hle
      _ = (2 * (m : ℝ) + 4) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hauxR : (2 * (m : ℝ) + 4) + (2 ^ (m + 2) : ℝ) * (2 * (m : ℝ) + 2) ≤ (4 ^ m : ℝ) := by
    have hnat := chebyshev_nat_aux m hm
    have hcast : (((2 * m + 4) + 2 ^ (m + 2) * (2 * m + 2) : ℕ) : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast; exact hcast
  have hsum_log : Real.log 2 * (4 ^ m : ℝ) ≤ ∑ p ∈ primeBlock m, Real.log p := by
    rw [sum_log_primeBlock]
    rw [hsqrt, hlog_pow] at hθ_lo
    have h4succ : ((4 ^ (m + 1) : ℕ) : ℝ) = 4 * (4 ^ m : ℝ) := by push_cast; rw [pow_succ]; ring
    have h4mul : ((4 ^ (m + 1) : ℕ) : ℝ) * Real.log 2 = 4 * (4 ^ m : ℝ) * Real.log 2 := by
      rw [h4succ]
    have h2succ : 2 * (2 ^ (m + 1) : ℝ) = (2 ^ (m + 2) : ℝ) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
    have hterm_eq : 2 * (2 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2) =
        (2 ^ (m + 2) : ℝ) * (2 * (m : ℝ) + 2) * Real.log 2 := by
      rw [← h2succ]; ring
    have hmul : ((2 * (m : ℝ) + 4) + (2 ^ (m + 2) : ℝ) * (2 * (m : ℝ) + 2)) * Real.log 2 ≤
        (4 ^ m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hauxR hlog2.le
    linarith only [hθ_lo, hθ_hi, hlog_succ, h4mul, hterm_eq, hmul]
  have hden_pos : (0 : ℝ) < (4 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2) := by positivity
  have hterm : ∀ p ∈ primeBlock m,
      Real.log p ≤ (4 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2) * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have ⟨_, hle, hpr⟩ := mem_primeBlock.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hple : (p : ℝ) ≤ ((4 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hle
    have hlogp : Real.log (p : ℝ) ≤ (2 * (m : ℝ) + 2) * Real.log 2 := by
      rw [← hlog_pow]; exact Real.log_le_log hp_pos hple
    have hratio : (1 : ℝ) ≤ (4 ^ (m + 1) : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
      rw [mul_one_div, one_le_div hp_pos]; simpa using hple
    calc Real.log (p : ℝ)
        ≤ (2 * (m : ℝ) + 2) * Real.log 2 := hlogp
      _ ≤ ((4 ^ (m + 1) : ℝ) * ((1 : ℝ) / (p : ℝ))) * ((2 * (m : ℝ) + 2) * Real.log 2) :=
          le_mul_of_one_le_left (by positivity) hratio
      _ = (4 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2) * ((1 : ℝ) / (p : ℝ)) := by ring
  have hsum_ub : ∑ p ∈ primeBlock m, Real.log p ≤
      (4 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2) * ∑ p ∈ primeBlock m, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have h1 : Real.log 2 * (4 ^ m : ℝ) / ((4 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2)) ≤
      ∑ p ∈ primeBlock m, (1 : ℝ) / (p : ℝ) := by
    rw [div_le_iff₀ hden_pos]; linarith
  have h2 : 1 / (16 * (m : ℝ)) ≤
      Real.log 2 * (4 ^ m : ℝ) / ((4 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2)) := by
    have hsimp : Real.log 2 * (4 ^ m : ℝ) / ((4 ^ (m + 1) : ℝ) * ((2 * (m : ℝ) + 2) * Real.log 2)) =
        1 / (8 * ((m : ℝ) + 1)) := by
      rw [pow_succ]; field_simp [hlog2.ne']; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  exact h2.trans h1

-- == Section 5: Global Bad-Prime and Bad-Semiprime Bounds ==

/-- Pairing indices for block `m ≥ 40`: `i₁ ∈ (m/4, m/2)`, paired with `i₂ = m - 1 - i₁`. -/
def pairIdx (m : ℕ) : Finset ℕ :=
  Finset.Ico (m / 4 + 1) (m / 2)

lemma pairIdx_props {m i₁ : ℕ} (hm : 40 ≤ m) (hi : i₁ ∈ pairIdx m) :
    10 ≤ i₁ ∧ i₁ < m - 1 - i₁ ∧ m - 1 - i₁ ≤ 3 * i₁ ∧ m - 1 - i₁ ≤ 3 * m / 4 ∧
      i₁ + (m - 1 - i₁) = m - 1 := by
  simp only [pairIdx, Finset.mem_Ico] at hi
  omega

/-- All ordered prime pairs `(q₁, q₂)` used across scales `40 ≤ m ≤ M`. -/
def semiPairSet (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 40 M).biUnion fun m =>
    (pairIdx m).biUnion fun i₁ =>
      primeBlock i₁ ×ˢ primeBlock (m - 1 - i₁)

lemma mem_semiPairSet {M : ℕ} {p : ℕ × ℕ} :
    p ∈ semiPairSet M ↔
      ∃ m ∈ Finset.Icc 40 M, ∃ i₁ ∈ pairIdx m,
        p.1 ∈ primeBlock i₁ ∧ p.2 ∈ primeBlock (m - 1 - i₁) := by
  simp only [semiPairSet, Finset.mem_biUnion, Finset.mem_product]

lemma semiPairSet_props {M : ℕ} {p : ℕ × ℕ} (hp : p ∈ semiPairSet M) :
    p.1.Prime ∧ p.2.Prime ∧ p.1 < p.2 ∧ p.1 * p.2 < 4 ^ (M + 1) ∧
    10 ≤ Nat.log 4 p.1 ∧ Nat.log 4 p.1 < Nat.log 4 p.2 ∧
    Nat.log 4 p.2 ≤ 3 * Nat.log 4 p.1 ∧
    p.1 ∈ primeBlock (Nat.log 4 p.1) ∧ p.2 ∈ primeBlock (Nat.log 4 p.2) := by
  obtain ⟨m, hm, i₁, hi₁, h1, h2⟩ := mem_semiPairSet.mp hp
  have hm40 : 40 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  obtain ⟨h10, hlt, h3, _, hsum⟩ := pairIdx_props hm40 hi₁
  have hl1 : Nat.log 4 p.1 = i₁ := nat_log_four_of_mem_primeBlock h1
  have hl2 : Nat.log 4 p.2 = m - 1 - i₁ := nat_log_four_of_mem_primeBlock h2
  have hp1 := (mem_primeBlock.mp h1).2.2
  have hp2 := (mem_primeBlock.mp h2).2.2
  have hp1_lt := primeBlock_lt h1
  have hp2_lt := primeBlock_lt h2
  have hp2_gt := (mem_primeBlock.mp h2).1
  have h1lt2 : p.1 < p.2 := by
    have : 4 ^ (i₁ + 1) ≤ 4 ^ (m - 1 - i₁) := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  have hprod_lt : p.1 * p.2 < 4 ^ (M + 1) := by
    calc p.1 * p.2 < 4 ^ (i₁ + 1) * 4 ^ (m - 1 - i₁ + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt hp1_lt hp2_lt
      _ = 4 ^ (i₁ + 1 + (m - 1 - i₁ + 1)) := (pow_add 4 _ _).symm
      _ = 4 ^ (m + 1) := by congr 1; omega
      _ ≤ 4 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨hp1, hp2, h1lt2, hprod_lt, by omega, by omega, by omega, hl1.symm ▸ h1, hl2.symm ▸ h2⟩

lemma semiProd_injOn (M : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (semiPairSet M : Set (ℕ × ℕ)) := by
  intro p hp r hr hEq
  dsimp only at hEq
  have ⟨hp1, hp2, hplt, _⟩ := semiPairSet_props (Finset.mem_coe.mp hp)
  have ⟨hr1, hr2, hrlt, _⟩ := semiPairSet_props (Finset.mem_coe.mp hr)
  have hdvd : p.1 ∣ r.1 * r.2 := ⟨p.2, hEq.symm⟩
  rcases hp1.dvd_mul.mp hdvd with h1 | h2
  · have hEq1 : p.1 = r.1 := (hr1.eq_one_or_self_of_dvd p.1 h1).resolve_left hp1.ne_one
    have hEq2 : p.2 = r.2 := Nat.eq_of_mul_eq_mul_left hp1.pos (by rw [hEq1] at hEq ⊢; exact hEq)
    exact Prod.ext hEq1 hEq2
  · exfalso
    have hEq1 : p.1 = r.2 := (hr2.eq_one_or_self_of_dvd p.1 h2).resolve_left hp1.ne_one
    have hEq2 : p.2 = r.1 := Nat.eq_of_mul_eq_mul_left hp1.pos (by rw [hEq, hEq1, mul_comm])
    omega

lemma sum_inv_badPrimes_le {N M : ℕ} {A : Finset ℕ} {η : ℝ}
    (hBcard : ((badSet N A).card : ℝ) ≤ η * (N : ℝ))
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32768)
    (hM : 2 * 4 ^ (M + 1) ≤ N) :
    ∑ p ∈ ((Finset.Icc 1 (4 ^ (M + 1))).filter (fun p => p.Prime ∧ ¬ IsGood N A p)),
      (1 : ℝ) / p ≤ 32768 * η := by
  let P := (Finset.Icc 1 (4 ^ (M + 1))).filter (fun p => p.Prime ∧ ¬ IsGood N A p)
  have h1 := sum_inv_bad_divisors_le (N := N) (B := badSet N A) (D := P) (C := 1) (η := η)
    (Finset.filter_subset _ _)
    (fun p hp => by
      have ⟨hI, hpr, _⟩ := Finset.mem_filter.mp hp
      exact ⟨hpr.pos, by have := (Finset.mem_Icc.mp hI).2; omega⟩)
    (fun p hp => by
      have ⟨_, _, hng⟩ := Finset.mem_filter.mp hp
      exact lt_of_not_ge hng)
    hBcard hη0 hη (by norm_num) ?_
  · simpa [P] using h1
  · set S : ℝ := ∑ p ∈ P, (1 : ℝ) / p
    calc ∑ p ∈ P, ∑ q ∈ P, ((N / Nat.lcm p q : ℕ) : ℝ)
        ≤ ∑ p ∈ P, ∑ q ∈ P,
            ((if q = p then (N : ℝ) / p else 0) + (N : ℝ) / p * (1 / q)) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
          have hpP := (Finset.mem_filter.mp hp).2.1
          have hqP := (Finset.mem_filter.mp hq).2.1
          by_cases heq : q = p
          · subst heq
            rw [if_pos rfl, Nat.lcm_self]
            have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
            linarith [show (0 : ℝ) ≤ (N : ℝ) / q * (1 / q) by positivity]
          · rw [if_neg heq, zero_add]
            have hcop : Nat.Coprime p q := (Nat.coprime_primes hpP hqP).mpr (Ne.symm heq)
            rw [hcop.lcm_eq_mul]
            have hdiv : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
            calc ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := hdiv
              _ = (N : ℝ) / p * (1 / q) := by push_cast; ring
      _ = ∑ p ∈ P, ((N : ℝ) / p + (N : ℝ) / p * S) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' P p, if_pos hp, ← Finset.mul_sum]
      _ = (N : ℝ) * (1 * S + S ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          have hNS : ∑ p ∈ P, (N : ℝ) / p = (N : ℝ) * S := by
            simp only [S, Finset.mul_sum, mul_one_div]
          rw [hNS]; ring

private lemma sum_Icc_four_div_le_up {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Finset.Icc i (3 * i), (4 : ℝ) / j ≤ 12 := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  calc ∑ j ∈ Finset.Icc i (3 * i), (4 : ℝ) / j
      ≤ ∑ _j ∈ Finset.Icc i (3 * i), (4 : ℝ) / i := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        exact div_le_div_of_nonneg_left (by norm_num) hiR hji
    _ = ((Finset.Icc i (3 * i)).card : ℝ) * ((4 : ℝ) / i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (i : ℝ)) * ((4 : ℝ) / i) := by
        have hc : (Finset.Icc i (3 * i)).card ≤ 3 * i := by rw [Nat.card_Icc]; omega
        have hcR : ((Finset.Icc i (3 * i)).card : ℝ) ≤ 3 * (i : ℝ) := by exact_mod_cast hc
        exact mul_le_mul_of_nonneg_right hcR (by positivity)
    _ = 12 := by field_simp [hiR.ne']; ring

private lemma sum_Icc_four_div_le_down {i : ℕ} (hi : 10 ≤ i) :
    ∑ j ∈ Finset.Icc (i / 3) i, (4 : ℝ) / j ≤ 20 := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3pos : (0 : ℝ) < ((i / 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5 : (i : ℝ) ≤ 5 * ((i / 3 : ℕ) : ℝ) := by
    have : i ≤ 5 * (i / 3) := by omega
    exact_mod_cast this
  calc ∑ j ∈ Finset.Icc (i / 3) i, (4 : ℝ) / j
      ≤ ∑ _j ∈ Finset.Icc (i / 3) i, (4 : ℝ) / ((i / 3 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : ((i / 3 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        exact div_le_div_of_nonneg_left (by norm_num) h3pos hji
    _ = ((Finset.Icc (i / 3) i).card : ℝ) * ((4 : ℝ) / ((i / 3 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (i : ℝ) * ((20 : ℝ) / (i : ℝ)) := by
        have hc : (Finset.Icc (i / 3) i).card ≤ i := by rw [Nat.card_Icc]; omega
        have hcR : ((Finset.Icc (i / 3) i).card : ℝ) ≤ (i : ℝ) := by exact_mod_cast hc
        have h4 : (4 : ℝ) / ((i / 3 : ℕ) : ℝ) ≤ 20 / (i : ℝ) := by
          rw [div_le_div_iff₀ h3pos hiR]; linarith
        exact mul_le_mul hcR h4 (by positivity) hiR.le
    _ = 20 := by field_simp [hiR.ne']

private lemma sum_inv_filter_prime_bound {S : Finset (ℕ × ℕ)} {a b : ℕ} (ha : 1 ≤ a)
    (hmap : ∀ r ∈ S, r.2 ∈ (Finset.Icc a b).biUnion primeBlock)
    (hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ))) :
    ∑ r ∈ S, (1 : ℝ) / r.2 ≤ ∑ j ∈ Finset.Icc a b, (4 : ℝ) / j := by
  calc ∑ r ∈ S, (1 : ℝ) / r.2
      = ∑ q ∈ S.image Prod.snd, (1 : ℝ) / q :=
        (Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / q) (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ q ∈ (Finset.Icc a b).biUnion primeBlock, (1 : ℝ) / q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact hmap r hr
    _ ≤ ∑ j ∈ Finset.Icc a b, ∑ q ∈ primeBlock j, (1 : ℝ) / q :=
        sum_biUnion_le_of_nonneg (fun _ => by positivity)
    _ ≤ ∑ j ∈ Finset.Icc a b, (4 : ℝ) / j :=
        Finset.sum_le_sum fun j hj => sum_inv_primeBlock_le (le_trans ha (Finset.mem_Icc.mp hj).1)

private lemma sum_inv_filter_prime_bound_fst {S : Finset (ℕ × ℕ)} {a b : ℕ} (ha : 1 ≤ a)
    (hmap : ∀ r ∈ S, r.1 ∈ (Finset.Icc a b).biUnion primeBlock)
    (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ))) :
    ∑ r ∈ S, (1 : ℝ) / r.1 ≤ ∑ j ∈ Finset.Icc a b, (4 : ℝ) / j := by
  calc ∑ r ∈ S, (1 : ℝ) / r.1
      = ∑ q ∈ S.image Prod.fst, (1 : ℝ) / q :=
        (Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / q) (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ q ∈ (Finset.Icc a b).biUnion primeBlock, (1 : ℝ) / q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact hmap r hr
    _ ≤ ∑ j ∈ Finset.Icc a b, ∑ q ∈ primeBlock j, (1 : ℝ) / q :=
        sum_biUnion_le_of_nonneg (fun _ => by positivity)
    _ ≤ ∑ j ∈ Finset.Icc a b, (4 : ℝ) / j :=
        Finset.sum_le_sum fun j hj => sum_inv_primeBlock_le (le_trans ha (Finset.mem_Icc.mp hj).1)
lemma sum_inv_badSemiprimes_le {N M : ℕ} {A : Finset ℕ} {η : ℝ}
    (hBcard : ((badSet N A).card : ℝ) ≤ η * (N : ℝ))
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32768)
    (hM : 2 * 4 ^ (M + 1) ≤ N) :
    ∑ p ∈ (semiPairSet M).filter (fun p => ¬ IsGood N A (p.1 * p.2)),
      (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ≤ 32768 * 65 * η := by
  let S_pairs := (semiPairSet M).filter (fun p => ¬ IsGood N A (p.1 * p.2))
  let D := S_pairs.image (fun p => p.1 * p.2)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (S_pairs : Set (ℕ × ℕ)) :=
    (semiProd_injOn M).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hS_eq : ∑ d ∈ D, (1 : ℝ) / d = ∑ p ∈ S_pairs, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) :=
    Finset.sum_image (fun x hx y hy h => hinj hx hy h)
  rw [← hS_eq]
  refine sum_inv_bad_divisors_le (N := N) (B := badSet N A) (D := D) (C := 65) (η := η)
    (Finset.filter_subset _ _) ?_ ?_ hBcard hη0 hη (by norm_num) ?_
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have ⟨hp1, hp2, _, hlt, _⟩ := semiPairSet_props (Finset.mem_filter.mp hp).1
    exact ⟨Nat.mul_pos hp1.pos hp2.pos, by omega⟩
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact lt_of_not_ge (Finset.mem_filter.mp hp).2
  · rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    have hinner : ∀ p ∈ S_pairs,
        ∑ d₂ ∈ D, ((N / Nat.lcm (p.1 * p.2) d₂ : ℕ) : ℝ) =
        ∑ r ∈ S_pairs, ((N / Nat.lcm (p.1 * p.2) (r.1 * r.2) : ℕ) : ℝ) :=
      fun p _ => Finset.sum_image (fun x hx y hy h => hinj hx hy h)
    rw [Finset.sum_congr rfl hinner, hS_eq]
    set S : ℝ := ∑ p ∈ S_pairs, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)
    have hbound_p : ∀ p ∈ S_pairs,
        ∑ r ∈ S_pairs, ((N / Nat.lcm (p.1 * p.2) (r.1 * r.2) : ℕ) : ℝ) ≤
        ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * (65 + S) := by
      intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).1
      have ⟨hp1, hp2, hplt, _, hi1_10, hi12, hi3, hp1b, hp2b⟩ := semiPairSet_props hp_mem
      set i₁ := Nat.log 4 p.1
      set i₂ := Nat.log 4 p.2
      have hpw : ∀ r ∈ S_pairs,
          ((N / Nat.lcm (p.1 * p.2) (r.1 * r.2) : ℕ) : ℝ) ≤
          (if r = p then (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) else 0) +
          (if r.1 = p.1 ∧ r.2 ≠ p.2 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) +
          (if r.2 = p.2 ∧ r.1 ≠ p.1 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) +
          (if r.2 = p.1 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) +
          (if r.1 = p.2 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) +
          ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ)) := by
        intro r hr
        have ⟨hr1, hr2, hrlt, _⟩ := semiPairSet_props (Finset.mem_filter.mp hr).1
        have hnn1 : 0 ≤ (if r = p then (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) else 0) := by
          split_ifs <;> positivity
        have hnn2 : 0 ≤ (if r.1 = p.1 ∧ r.2 ≠ p.2 then
            ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) := by
          split_ifs <;> positivity
        have hnn3 : 0 ≤ (if r.2 = p.2 ∧ r.1 ≠ p.1 then
            ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) := by
          split_ifs <;> positivity
        have hnn4 : 0 ≤ (if r.2 = p.1 then
            ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) := by
          split_ifs <;> positivity
        have hnn5 : 0 ≤ (if r.1 = p.2 then
            ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) := by
          split_ifs <;> positivity
        have hnn6 : 0 ≤ ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
            ((1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ)) := by positivity
        by_cases heq : r = p
        · have hlcm : Nat.lcm (p.1 * p.2) (r.1 * r.2) = p.1 * p.2 := by rw [heq, Nat.lcm_self]
          rw [hlcm]
          have hle : ((N / (p.1 * p.2) : ℕ) : ℝ) ≤ (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := Nat.cast_div_le
          have h1 : (if r = p then (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) else 0) =
              (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := if_pos heq
          linarith
        · by_cases h11 : r.1 = p.1
          · have h22 : r.2 ≠ p.2 := fun h => heq (Prod.ext h11 h)
            have hcop : Nat.Coprime p.2 r.2 := (Nat.coprime_primes hp2 hr2).mpr (Ne.symm h22)
            have hlcm : Nat.lcm (p.1 * p.2) (r.1 * r.2) = p.1 * p.2 * r.2 := by
              rw [h11]; exact lcm_mul_left_coprime hcop
            rw [hlcm]
            have hle : ((N / (p.1 * p.2 * r.2) : ℕ) : ℝ) ≤
                ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) := by
              calc ((N / (p.1 * p.2 * r.2) : ℕ) : ℝ)
                  ≤ (N : ℝ) / ((p.1 * p.2 * r.2 : ℕ) : ℝ) := Nat.cast_div_le
                _ = ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) := by push_cast; ring
            have h2 : (if r.1 = p.1 ∧ r.2 ≠ p.2 then
                ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) =
                ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) := if_pos ⟨h11, h22⟩
            linarith
          · by_cases h22 : r.2 = p.2
            · have hcop : Nat.Coprime p.1 r.1 := (Nat.coprime_primes hp1 hr1).mpr (Ne.symm h11)
              have hlcm : Nat.lcm (p.1 * p.2) (r.1 * r.2) = p.1 * p.2 * r.1 := by
                rw [h22, mul_comm p.1 p.2, mul_comm r.1 p.2, lcm_mul_left_coprime hcop]
              rw [hlcm]
              have hle : ((N / (p.1 * p.2 * r.1) : ℕ) : ℝ) ≤
                  ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) := by
                calc ((N / (p.1 * p.2 * r.1) : ℕ) : ℝ)
                    ≤ (N : ℝ) / ((p.1 * p.2 * r.1 : ℕ) : ℝ) := Nat.cast_div_le
                  _ = ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) := by push_cast; ring
              have h3 : (if r.2 = p.2 ∧ r.1 ≠ p.1 then
                  ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) =
                  ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) := if_pos ⟨h22, h11⟩
              linarith
            · by_cases h21 : r.2 = p.1
              · have hne : p.2 ≠ r.1 := by omega
                have hcop : Nat.Coprime p.2 r.1 := (Nat.coprime_primes hp2 hr1).mpr hne
                have hlcm : Nat.lcm (p.1 * p.2) (r.1 * r.2) = p.1 * p.2 * r.1 := by
                  rw [h21, mul_comm r.1 p.1]; exact lcm_mul_left_coprime hcop
                rw [hlcm]
                have hle : ((N / (p.1 * p.2 * r.1) : ℕ) : ℝ) ≤
                    ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) := by
                  calc ((N / (p.1 * p.2 * r.1) : ℕ) : ℝ)
                      ≤ (N : ℝ) / ((p.1 * p.2 * r.1 : ℕ) : ℝ) := Nat.cast_div_le
                    _ = ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) := by push_cast; ring
                have h4 : (if r.2 = p.1 then
                    ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) =
                    ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) := if_pos h21
                linarith
              · by_cases h12 : r.1 = p.2
                · have hne : p.1 ≠ r.2 := by omega
                  have hcop : Nat.Coprime p.1 r.2 := (Nat.coprime_primes hp1 hr2).mpr hne
                  have hlcm : Nat.lcm (p.1 * p.2) (r.1 * r.2) = p.1 * p.2 * r.2 := by
                    rw [h12, mul_comm p.1 p.2, lcm_mul_left_coprime hcop]
                  rw [hlcm]
                  have hle : ((N / (p.1 * p.2 * r.2) : ℕ) : ℝ) ≤
                      ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) := by
                    calc ((N / (p.1 * p.2 * r.2) : ℕ) : ℝ)
                        ≤ (N : ℝ) / ((p.1 * p.2 * r.2 : ℕ) : ℝ) := Nat.cast_div_le
                      _ = ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) := by push_cast; ring
                  have h5 : (if r.1 = p.2 then
                      ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) =
                      ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) := if_pos h12
                  linarith
                · have hc11 : Nat.Coprime p.1 r.1 := (Nat.coprime_primes hp1 hr1).mpr (Ne.symm h11)
                  have hc12 : Nat.Coprime p.1 r.2 := (Nat.coprime_primes hp1 hr2).mpr (Ne.symm h21)
                  have hc21 : Nat.Coprime p.2 r.1 := (Nat.coprime_primes hp2 hr1).mpr (Ne.symm h12)
                  have hc22 : Nat.Coprime p.2 r.2 := (Nat.coprime_primes hp2 hr2).mpr (Ne.symm h22)
                  have hcop : Nat.Coprime (p.1 * p.2) (r.1 * r.2) :=
                    (hc11.mul_right hc12).mul_left (hc21.mul_right hc22)
                  rw [hcop.lcm_eq_mul]
                  have hle : ((N / ((p.1 * p.2) * (r.1 * r.2)) : ℕ) : ℝ) ≤
                      ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ)) := by
                    calc ((N / ((p.1 * p.2) * (r.1 * r.2)) : ℕ) : ℝ)
                        ≤ (N : ℝ) / (((p.1 * p.2) * (r.1 * r.2) : ℕ) : ℝ) := Nat.cast_div_le
                      _ = ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
                          ((1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ)) := by push_cast; ring
                  linarith
      have hsum := Finset.sum_le_sum hpw
      simp only [Finset.sum_add_distrib] at hsum
      have ht1 : ∑ r ∈ S_pairs, (if r = p then (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) else 0) =
          (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
        rw [Finset.sum_ite_eq' S_pairs p, if_pos hp]
      have ht2 : ∑ r ∈ S_pairs,
          (if r.1 = p.1 ∧ r.2 ≠ p.2 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) ≤
          ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * 12 := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_inv_filter_prime_bound (a := i₁) (b := 3 * i₁) (by omega) ?_ ?_).trans
          (sum_Icc_four_div_le_up (by omega))
        · intro r hr
          have ⟨hrS, hr1, _⟩ := Finset.mem_filter.mp hr
          have ⟨_, _, _, _, _, hrlt, hr3, _, hr2b⟩ := semiPairSet_props (Finset.mem_filter.mp hrS).1
          rw [hr1] at hrlt hr3
          exact Finset.mem_biUnion.mpr ⟨Nat.log 4 r.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr2b⟩
        · intro x hx y hy hsnd
          exact Prod.ext ((Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm) hsnd
      have ht3 : ∑ r ∈ S_pairs,
          (if r.2 = p.2 ∧ r.1 ≠ p.1 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) ≤
          ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * 20 := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_inv_filter_prime_bound_fst (a := i₂ / 3) (b := i₂) (by omega) ?_ ?_).trans
          (sum_Icc_four_div_le_down (by omega))
        · intro r hr
          have ⟨hrS, hr2, _⟩ := Finset.mem_filter.mp hr
          have ⟨_, _, _, _, _, hrlt, hr3, hr1b, _⟩ := semiPairSet_props (Finset.mem_filter.mp hrS).1
          rw [hr2] at hrlt hr3
          exact Finset.mem_biUnion.mpr ⟨Nat.log 4 r.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr1b⟩
        · intro x hx y hy hfst
          exact Prod.ext hfst ((Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm)
      have ht4 : ∑ r ∈ S_pairs,
          (if r.2 = p.1 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.1) else 0) ≤
          ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * 20 := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_inv_filter_prime_bound_fst (a := i₁ / 3) (b := i₁) (by omega) ?_ ?_).trans
          (sum_Icc_four_div_le_down (by omega))
        · intro r hr
          have ⟨hrS, hr2⟩ := Finset.mem_filter.mp hr
          have ⟨_, _, _, _, _, hrlt, hr3, hr1b, _⟩ := semiPairSet_props (Finset.mem_filter.mp hrS).1
          rw [hr2] at hrlt hr3
          exact Finset.mem_biUnion.mpr ⟨Nat.log 4 r.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr1b⟩
        · intro x hx y hy hfst
          exact Prod.ext hfst ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      have ht5 : ∑ r ∈ S_pairs,
          (if r.1 = p.2 then ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / r.2) else 0) ≤
          ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * 12 := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_inv_filter_prime_bound (a := i₂) (b := 3 * i₂) (by omega) ?_ ?_).trans
          (sum_Icc_four_div_le_up (by omega))
        · intro r hr
          have ⟨hrS, hr1⟩ := Finset.mem_filter.mp hr
          have ⟨_, _, _, _, _, hrlt, hr3, _, hr2b⟩ := semiPairSet_props (Finset.mem_filter.mp hrS).1
          rw [hr1] at hrlt hr3
          exact Finset.mem_biUnion.mpr ⟨Nat.log 4 r.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr2b⟩
        · intro x hx y hy hsnd
          exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hsnd
      have ht6 : ∑ r ∈ S_pairs,
          ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * ((1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ)) =
          ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * S := by
        rw [← Finset.mul_sum]
      linarith
    calc ∑ p ∈ S_pairs, ∑ r ∈ S_pairs, ((N / Nat.lcm (p.1 * p.2) (r.1 * r.2) : ℕ) : ℝ)
        ≤ ∑ p ∈ S_pairs, ((N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) * (65 + S) :=
          Finset.sum_le_sum hbound_p
      _ = (N : ℝ) * (65 * S + S ^ 2) := by
          rw [← Finset.sum_mul]
          have hNS : ∑ p ∈ S_pairs, (N : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) = (N : ℝ) * S := by
            simp only [S, Finset.mul_sum, mul_one_div]
          rw [hNS]; ring

-- == Section 6: Strong-Induction Bootstrap and Main Density Gap Theorem ==

/-- A dyadic block `m` is good-prime-rich if its good primes carry reciprocal sum `≥ 1 / (32 m)`. -/
def GoodPrimeRich (N : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
  1 / (32 * (m : ℝ)) ≤ ∑ p ∈ (primeBlock m).filter (IsGood N A), (1 : ℝ) / p

/-- A dyadic block `m` is alive if it is good-prime-rich and every good prime in it is reachable
in at most `2 * m + 1` steps with matching threshold `K`. -/
def Alive (N : ℕ) (A : Finset ℕ) (K m : ℕ) : Prop :=
  GoodPrimeRich N A m ∧
  ∀ p ∈ primeBlock m, IsGood N A p → ∃ t ≤ 2 * m + 1, ReachesIn A K t p

private lemma four_pow_ge_linear : ∀ k : ℕ, 9 ≤ k → 640 * k + 1300 ≤ 4 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]; omega

private lemma two_pow_ge_linear : ∀ L : ℕ, 100 ≤ L → 8 * L + 2 ≤ 2 ^ (L + 19) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [show j + 1 + 19 = (j + 19) + 1 by omega, pow_succ]; omega

private lemma list_prod_two_pow_le (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.length_cons, pow_succ, List.prod_cons]
    have hp : 2 ≤ p := h p (List.mem_cons_self ..)
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    calc 2 ^ l.length * 2 ≤ l.prod * p := Nat.mul_le_mul hl hp
      _ = p * l.prod := mul_comm _ _

private lemma list_prod_four_pow_log_le (l : List ℕ) (h : ∀ p ∈ l, 0 < p) :
    4 ^ (l.map (Nat.log 4)).sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, pow_add, List.prod_cons]
    have hp0 : 0 < p := h p (List.mem_cons_self ..)
    have hlog : 4 ^ Nat.log 4 p ≤ p := by
      by_contra hlt
      have := (Nat.log_lt_iff_lt_pow (by norm_num) hp0.ne').mpr (not_le.mp hlt)
      exact lt_irrefl _ this
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    exact Nat.mul_le_mul hlog hl

private lemma list_map_linear_sum (l : List ℕ) :
    (l.map (fun p => 2 * Nat.log 4 p + 1)).sum = 2 * (l.map (Nat.log 4)).sum + l.length := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- Main theorem: every finite `IsMulCardSet` subset of `{1, ..., N}` misses at least a fixed
positive proportion `η = 2^(-90)` of `{1, ..., N}` for all `N ≥ 4^100`. -/
theorem exists_density_gap :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          Erdos786.Set.IsMulCardSet (A : Set ℕ) →
          (A.card : ℝ) ≤ (1 - η) * (N : ℝ) := by
  refine ⟨(1 : ℝ) / (2 : ℝ) ^ 90, by positivity, by norm_num, 4 ^ 100, ?_⟩
  intro N hN A hAsub hMul
  set η : ℝ := (1 : ℝ) / (2 : ℝ) ^ 90
  by_contra hbig
  push Not at hbig
  have hBcard_nat : A.card + (badSet N A).card = N := by
    have hdisj : Disjoint A (badSet N A) := by
      rw [Finset.disjoint_left]
      intro x hx hxB
      exact (Finset.mem_filter.mp hxB).2 hx
    have hunion : A ∪ badSet N A = Finset.Icc 1 N := by
      ext x
      simp only [Finset.mem_union, badSet, Finset.mem_filter]
      exact ⟨fun h => h.elim (fun hx => hAsub hx) (fun hx => hx.1),
        fun hx => by by_cases hxA : x ∈ A <;> [exact Or.inl hxA; exact Or.inr ⟨hx, hxA⟩]⟩
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Nat.card_Icc] at this
    have h1 : 1 ≤ N := le_trans (by norm_num : 1 ≤ 4 ^ 100) hN
    omega
  have hBcard : ((badSet N A).card : ℝ) ≤ η * (N : ℝ) := by
    have : (A.card : ℝ) + ((badSet N A).card : ℝ) = (N : ℝ) := by exact_mod_cast hBcard_nat
    linarith
  have hη0 : 0 ≤ η := by positivity
  have hη_small : η ≤ 1 / 32768 := by simp only [η]; norm_num
  set L : ℕ := Nat.log 4 N
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h4L_le : 4 ^ L ≤ N := by
    by_contra hlt
    exact lt_irrefl L ((Nat.log_lt_iff_lt_pow (by norm_num) hNpos.ne').mpr (not_le.mp hlt))
  have hN_lt : N < 4 ^ (L + 1) :=
    (Nat.log_lt_iff_lt_pow (by norm_num) hNpos.ne').mp (Nat.lt_succ_self L)
  have hL100 : 100 ≤ L := by
    by_contra hlt
    have h1 : L < 100 := not_le.mp hlt
    have h2 : N < 4 ^ 100 := (Nat.log_lt_iff_lt_pow (by norm_num) hNpos.ne').mp h1
    omega
  set M : ℕ := 9 * L / 10
  have hM90 : 90 ≤ M := by omega
  have hM_bound : 2 * 4 ^ (M + 1) ≤ N := by
    have h1 : M + 2 ≤ L := by omega
    calc 2 * 4 ^ (M + 1) ≤ 4 * 4 ^ (M + 1) := by omega
      _ = 4 ^ (M + 2) := by rw [pow_succ]; ring
      _ ≤ 4 ^ L := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ N := h4L_le
  set K : ℕ := 8 * L + 2
  have hK_step : ∀ u v : ℕ, 0 < u → 0 < v → u ≤ 16 * v → v ≤ 16 * u →
      max u v < 4 ^ (M + 1) → IsGood N A u → IsGood N A v →
      K ≤ (ratioPairs A u v).card := by
    intro u v hu hv h1 h2 hmax hgu hgv
    have hcr := card_ratioPairs_of_isGood hu hv h1 h2 hgu hgv
    have hdiv_ge : 4 ^ (L / 10 - 1) ≤ N / max u v := by
      have hmpos : 0 < max u v := lt_of_lt_of_le hu (le_max_left _ _)
      refine (Nat.le_div_iff_mul_le hmpos).mpr ?_
      calc 4 ^ (L / 10 - 1) * max u v ≤ 4 ^ (L / 10 - 1) * 4 ^ (M + 1) :=
            Nat.mul_le_mul_left _ hmax.le
        _ = 4 ^ (L / 10 - 1 + (M + 1)) := (pow_add 4 _ _).symm
        _ ≤ 4 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ N := h4L_le
    have hpow := four_pow_ge_linear (L / 10 - 1) (by omega)
    omega
  have hsmall_good : ∀ u : ℕ, 0 < u → u < 4 ^ 40 →
      IsGood N A u ∧ K ≤ (ratioPairs A u 1).card := by
    intro u hu hu40
    have hB_le : (badSet N A).card * 2 ^ 90 ≤ N := by
      have h1 : ((badSet N A).card : ℝ) * (2 : ℝ) ^ 90 ≤ (N : ℝ) := by
        have := mul_le_mul_of_nonneg_right hBcard (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 90)
        simp only [η] at this
        linarith [show (1 : ℝ) / (2 : ℝ) ^ 90 * (N : ℝ) * (2 : ℝ) ^ 90 = (N : ℝ) by ring]
      exact_mod_cast h1
    have hNu_ge : N / 4 ^ 40 ≤ N / u := Nat.div_le_div_left hu40.le hu
    have h4L_2 : 2 ^ (2 * L) ≤ N := by
      calc 2 ^ (2 * L) = 4 ^ L := by rw [pow_mul]; norm_num
        _ ≤ N := h4L_le
    have h2_80 : (4 ^ 40 : ℕ) = 2 ^ 80 := by norm_num
    have hgood : IsGood N A u := by
      refine isGood_of_small ?_
      have h1 : 64 * (badSet N A).card ≤ N / 4 ^ 40 := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        calc 64 * (badSet N A).card * 4 ^ 40 = (badSet N A).card * (64 * 2 ^ 80) := by
              rw [h2_80]; ring
          _ ≤ (badSet N A).card * 2 ^ 90 := Nat.mul_le_mul_left _ (by norm_num)
          _ ≤ N := hB_le
      exact h1.trans hNu_ge
    have hpairs : K ≤ (ratioPairs A u 1).card := by
      have h1 := card_ratioPairs_one (N := N) (A := A) hu
      have h2B : 2 * (badSet N A).card ≤ N / (2 * 4 ^ 40) := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        calc 2 * (badSet N A).card * (2 * 4 ^ 40) = (badSet N A).card * (4 * 2 ^ 80) := by
              rw [h2_80]; ring
          _ ≤ (badSet N A).card * 2 ^ 90 := Nat.mul_le_mul_left _ (by norm_num)
          _ ≤ N := hB_le
      have hhalf : 2 ^ (L + 19) ≤ N / 4 ^ 40 - N / (2 * 4 ^ 40) := by
        have hdiv1 : 2 ^ (2 * L - 80) ≤ N / 4 ^ 40 := by
          refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
          rw [h2_80, ← pow_add, show 2 * L - 80 + 80 = 2 * L by omega]
          exact h4L_2
        have hdiv2 : N / (2 * 4 ^ 40) ≤ N / 4 ^ 40 / 2 := by
          rw [Nat.div_div_eq_div_mul, mul_comm]
        have hsub : 2 ^ (2 * L - 81) ≤ N / 4 ^ 40 - N / (2 * 4 ^ 40) := by
          have : 2 * 2 ^ (2 * L - 81) = 2 ^ (2 * L - 80) := by
            rw [← pow_succ', show 2 * L - 81 + 1 = 2 * L - 80 by omega]
          omega
        exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hsub
      have hlin := two_pow_ge_linear L hL100
      omega
    exact ⟨hgood, hpairs⟩
  have hbase_alive : ∀ m : ℕ, 10 ≤ m → m < 40 → Alive N A K m := by
    intro m hm10 hm40
    have hall_good : ∀ p ∈ primeBlock m, IsGood N A p := by
      intro p hp
      have hp_lt : p < 4 ^ 40 := (primeBlock_lt hp).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact (hsmall_good p (mem_primeBlock.mp hp).2.2.pos hp_lt).1
    refine ⟨?_, ?_⟩
    · rw [GoodPrimeRich, Finset.filter_true_of_mem hall_good]
      have hge := sum_inv_primeBlock_ge hm10
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have : 1 / (32 * (m : ℝ)) ≤ 1 / (16 * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact this.trans hge
    · intro p hp _
      have hp_lt : p < 4 ^ 40 := (primeBlock_lt hp).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hpos := (mem_primeBlock.mp hp).2.2.pos
      exact ⟨1, by omega, reachesIn_one hpos (hsmall_good p hpos hp_lt).2⟩
  have hbadP := sum_inv_badPrimes_le (N := N) (M := M) (A := A) hBcard hη0 hη_small hM_bound
  have hbadS := sum_inv_badSemiprimes_le (N := N) (M := M) (A := A) hBcard hη0 hη_small hM_bound
  have hboot : ∀ T : ℕ, 40 ≤ T → T ≤ M + 1 →
      ∑ m ∈ (Finset.Ico 10 T).filter (fun m => ¬ Alive N A K m), (1 : ℝ) / m ≤ 1 / 100 := by
    intro T hT40 hTM
    induction T, hT40 using Nat.le_induction with
    | base =>
      have hemp : (Finset.Ico 10 40).filter (fun m => ¬ Alive N A K m) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun m hm => ?_
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
        exact not_not.mpr (hbase_alive m h1 h2)
      rw [hemp, Finset.sum_empty]; norm_num
    | succ T hT40 ih =>
      have hIH := ih (by omega)
      let Dset := (Finset.Ico 10 (T + 1)).filter (fun m => ¬ Alive N A K m)
      let D1 := Dset.filter (fun m => ¬ GoodPrimeRich N A m)
      let D2 := Dset.filter (fun m => GoodPrimeRich N A m)
      have hD_sub : Dset ⊆ Finset.Ico 40 (T + 1) := by
        intro m hm
        have ⟨hmI, hna⟩ := Finset.mem_filter.mp hm
        have ⟨h10, hlt⟩ := Finset.mem_Ico.mp hmI
        have h40 : 40 ≤ m := by
          by_contra hlt40; exact hna (hbase_alive m h10 (not_le.mp hlt40))
        exact Finset.mem_Ico.mpr ⟨h40, hlt⟩
      have hD_split : ∑ m ∈ Dset, (1 : ℝ) / m =
          (∑ m ∈ D1, (1 : ℝ) / m) + (∑ m ∈ D2, (1 : ℝ) / m) := by
        rw [← Finset.sum_union]
        · congr 1; ext m; simp only [D1, D2, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro m h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hD1_le : ∑ m ∈ D1, (1 : ℝ) / m ≤ 32 * (32768 * η) := by
        have hterm : ∀ m ∈ D1, (1 : ℝ) / m ≤
            32 * ∑ p ∈ (primeBlock m).filter (fun p => ¬ IsGood N A p), (1 : ℝ) / p := by
          intro m hm
          have hmD := (Finset.mem_filter.mp hm).1
          have hng := (Finset.mem_filter.mp hm).2
          have hm40 := (Finset.mem_Ico.mp (hD_sub hmD)).1
          have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have htot := sum_inv_primeBlock_ge (m := m) (by omega)
          have hsplit : ∑ p ∈ primeBlock m, (1 : ℝ) / p =
              (∑ p ∈ (primeBlock m).filter (IsGood N A), (1 : ℝ) / p) +
              (∑ p ∈ (primeBlock m).filter (fun p => ¬ IsGood N A p), (1 : ℝ) / p) := by
            rw [← Finset.sum_union]
            · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
            · rw [Finset.disjoint_left]; intro p h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hlt : ∑ p ∈ (primeBlock m).filter (IsGood N A), (1 : ℝ) / p < 1 / (32 * (m : ℝ)) :=
            lt_of_not_ge hng
          have hbad_ge : 1 / (32 * (m : ℝ)) ≤
              ∑ p ∈ (primeBlock m).filter (fun p => ¬ IsGood N A p), (1 : ℝ) / p := by
            have : 1 / (16 * (m : ℝ)) = 1 / (32 * (m : ℝ)) + 1 / (32 * (m : ℝ)) := by
              field_simp [hmR.ne']; ring
            linarith
          have hmul32 := mul_le_mul_of_nonneg_left hbad_ge (by norm_num : (0 : ℝ) ≤ 32)
          have : 32 * (1 / (32 * (m : ℝ))) = (1 : ℝ) / m := by field_simp [hmR.ne']
          linarith
        calc ∑ m ∈ D1, (1 : ℝ) / m
            ≤ ∑ m ∈ D1, 32 * ∑ p ∈ (primeBlock m).filter (fun p => ¬ IsGood N A p), (1 : ℝ) / p :=
              Finset.sum_le_sum hterm
          _ = 32 * ∑ m ∈ D1, ∑ p ∈ (primeBlock m).filter (fun p => ¬ IsGood N A p), (1 : ℝ) / p := by
              rw [Finset.mul_sum]
          _ = 32 * ∑ p ∈ D1.biUnion (fun m => (primeBlock m).filter (fun p => ¬ IsGood N A p)),
                (1 : ℝ) / p := by
              congr 1; rw [Finset.sum_biUnion]
              intro m₁ _ m₂ _ hne
              exact (primeBlock_disjoint hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          _ ≤ 32 * ∑ p ∈ (Finset.Icc 1 (4 ^ (M + 1))).filter (fun p => p.Prime ∧ ¬ IsGood N A p),
                (1 : ℝ) / p := by
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by norm_num)
              intro p hp
              obtain ⟨m, hmD1, hpF⟩ := Finset.mem_biUnion.mp hp
              have ⟨hpB, hng⟩ := Finset.mem_filter.mp hpF
              have ⟨_, hple, hpr⟩ := mem_primeBlock.mp hpB
              have hmM : m ≤ M := by
                have := (Finset.mem_Ico.mp (hD_sub (Finset.mem_filter.mp hmD1).1)).2; omega
              have hpM : p ≤ 4 ^ (M + 1) := hple.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpM⟩, hpr, hng⟩
          _ ≤ 32 * (32768 * η) := mul_le_mul_of_nonneg_left hbadP (by norm_num)
      let semiBlock : ℕ → Finset (ℕ × ℕ) := fun m =>
        ((pairIdx m).filter (fun i₁ => Alive N A K i₁ ∧ Alive N A K (m - 1 - i₁))).biUnion fun i₁ =>
          ((primeBlock i₁).filter (IsGood N A)) ×ˢ
            ((primeBlock (m - 1 - i₁)).filter (IsGood N A))
      have hsemi_bad : ∀ m ∈ D2, ∀ r ∈ semiBlock m, ¬ IsGood N A (r.1 * r.2) := by
        intro m hmD2 r hr hgood_r
        have hmD := (Finset.mem_filter.mp hmD2).1
        have hrich := (Finset.mem_filter.mp hmD2).2
        have hna := (Finset.mem_filter.mp hmD).2
        have hm40 := (Finset.mem_Ico.mp (hD_sub hmD)).1
        have hmM : m ≤ M := by have := (Finset.mem_Ico.mp (hD_sub hmD)).2; omega
        obtain ⟨i₁, hi₁F, hrP⟩ := Finset.mem_biUnion.mp hr
        have ⟨hi₁, ha1, ha2⟩ := Finset.mem_filter.mp hi₁F
        have ⟨hr1F, hr2F⟩ := Finset.mem_product.mp hrP
        have ⟨hr1B, hg1⟩ := Finset.mem_filter.mp hr1F
        have ⟨hr2B, hg2⟩ := Finset.mem_filter.mp hr2F
        obtain ⟨_, _, _, _, hsum⟩ := pairIdx_props hm40 hi₁
        apply hna
        refine ⟨hrich, fun p hp hg_p => ?_⟩
        obtain ⟨t₁, ht₁, hre1⟩ := ha1.2 r.1 hr1B hg1
        obtain ⟨t₂, ht₂, hre2⟩ := ha2.2 r.2 hr2B hg2
        have hre_prod := reachesIn_mul hre1 hre2
        have hp_pos : 0 < p := (mem_primeBlock.mp hp).2.2.pos
        have hr_pos : 0 < r.1 * r.2 :=
          Nat.mul_pos (mem_primeBlock.mp hr1B).2.2.pos (mem_primeBlock.mp hr2B).2.2.pos
        have hp_lt := primeBlock_lt hp
        have hr_lt : r.1 * r.2 < 4 ^ (m + 1) := by
          calc r.1 * r.2 < 4 ^ (i₁ + 1) * 4 ^ (m - 1 - i₁ + 1) :=
                Nat.mul_lt_mul_of_lt_of_lt (primeBlock_lt hr1B) (primeBlock_lt hr2B)
            _ = 4 ^ (i₁ + 1 + (m - 1 - i₁ + 1)) := (pow_add 4 _ _).symm
            _ = 4 ^ (m + 1) := by congr 1; omega
        have hp_gt := (mem_primeBlock.mp hp).1
        have hr_gt : 4 ^ (m - 1) < r.1 * r.2 := by
          calc 4 ^ (m - 1) = 4 ^ (i₁ + (m - 1 - i₁)) := by rw [hsum]
            _ = 4 ^ i₁ * 4 ^ (m - 1 - i₁) := pow_add 4 _ _
            _ < r.1 * r.2 := Nat.mul_lt_mul_of_lt_of_lt
                (mem_primeBlock.mp hr1B).1 (mem_primeBlock.mp hr2B).1
        have h16a : p ≤ 16 * (r.1 * r.2) := by
          have : 4 ^ (m + 1) = 16 * 4 ^ (m - 1) := by
            rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
          omega
        have h16b : r.1 * r.2 ≤ 16 * p := by
          have : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ]; ring
          omega
        have hmax : max p (r.1 * r.2) < 4 ^ (M + 1) := by
          have hpow : 4 ^ (m + 1) ≤ 4 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact lt_of_lt_of_le (max_lt hp_lt hr_lt) hpow
        have hK := hK_step p (r.1 * r.2) hp_pos hr_pos h16a h16b hmax hg_p hgood_r
        exact ⟨t₁ + t₂ + 1, by omega, reachesIn_step hp_pos hr_pos hre_prod hK⟩
      have hD2_le : ∑ m ∈ D2, (1 : ℝ) / m ≤ 9216 * (32768 * 65 * η) := by
        have hterm : ∀ m ∈ D2, (1 : ℝ) / m ≤
            9216 * ∑ r ∈ semiBlock m, (1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ) := by
          intro m hmD2
          have hmD := (Finset.mem_filter.mp hmD2).1
          have hm40 := (Finset.mem_Ico.mp (hD_sub hmD)).1
          have hmT : m ≤ T := by have := (Finset.mem_Ico.mp (hD_sub hmD)).2; omega
          have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          let P_alive := (pairIdx m).filter (fun i₁ => Alive N A K i₁ ∧ Alive N A K (m - 1 - i₁))
          have hPalive_card : (m : ℝ) / 16 ≤ (P_alive.card : ℝ) := by
            let deadPrev := (Finset.Ico 10 T).filter (fun j => ¬ Alive N A K j)
            let B1 := (pairIdx m).filter (fun i₁ => ¬ Alive N A K i₁)
            let B2 := (pairIdx m).filter (fun i₁ => ¬ Alive N A K (m - 1 - i₁))
            have hsub_pair : pairIdx m ⊆ P_alive ∪ (B1 ∪ B2) := by
              intro i₁ hi₁
              by_cases h1 : Alive N A K i₁
              · by_cases h2 : Alive N A K (m - 1 - i₁)
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi₁, h1, h2⟩)
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hi₁, h2⟩))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hi₁, h1⟩))
            have hB1_sub : B1 ⊆ deadPrev.filter (fun j => j ∈ Finset.Ico (m / 4 + 1) (m / 2)) := by
              intro i₁ hi₁
              have ⟨hiP, hna⟩ := Finset.mem_filter.mp hi₁
              have hlt : i₁ < T := by
                have := (Finset.mem_Ico.mp hiP).2; omega
              have h10 := (pairIdx_props hm40 hiP).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨h10, hlt⟩, hna⟩, hiP⟩
            have hB2_le : B2.card ≤ (deadPrev.filter
                (fun j => j ∈ Finset.Ico (m / 2) (3 * m / 4 + 1))).card := by
              refine Finset.card_le_card_of_injOn (fun i₁ => m - 1 - i₁) ?_ ?_
              · intro i₁ hi₁
                have ⟨hiP, hna⟩ := Finset.mem_filter.mp hi₁
                obtain ⟨h10, hlt, _, h34, _⟩ := pairIdx_props hm40 hiP
                have hjI : m - 1 - i₁ ∈ Finset.Ico (m / 2) (3 * m / 4 + 1) := by
                  simp only [pairIdx, Finset.mem_Ico] at hiP ⊢; omega
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; exact hna⟩, hjI⟩)
              · intro x hx y hy heq
                dsimp only at heq
                have hxP := (Finset.mem_filter.mp hx).1
                have hyP := (Finset.mem_filter.mp hy).1
                simp only [pairIdx, Finset.mem_Ico] at hxP hyP; omega
            have hdisj12 : Disjoint (deadPrev.filter (fun j => j ∈ Finset.Ico (m / 4 + 1) (m / 2)))
                (deadPrev.filter (fun j => j ∈ Finset.Ico (m / 2) (3 * m / 4 + 1))) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              have a := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).2).2
              have b := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).2).1
              omega
            let Dwin := deadPrev.filter (fun j => j ∈ Finset.Ico (m / 4 + 1) (m / 2)) ∪
                deadPrev.filter (fun j => j ∈ Finset.Ico (m / 2) (3 * m / 4 + 1))
            have hB12 : B1.card + B2.card ≤ Dwin.card := by
              rw [Finset.card_union_of_disjoint hdisj12]
              exact Nat.add_le_add (Finset.card_le_card hB1_sub) hB2_le
            have hDwin_card : (Dwin.card : ℝ) ≤ (3 * (m : ℝ) / 4) * (1 / 100) := by
              have h1 : (Dwin.card : ℝ) ≤ (3 * (m : ℝ) / 4) * ∑ j ∈ Dwin, (1 : ℝ) / j := by
                rw [Finset.mul_sum]
                calc (Dwin.card : ℝ) = ∑ _j ∈ Dwin, (1 : ℝ) := by simp
                  _ ≤ ∑ j ∈ Dwin, (3 * (m : ℝ) / 4) * ((1 : ℝ) / j) := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hj_le : j ≤ 3 * m / 4 ∧ 1 ≤ j := by
                        rcases Finset.mem_union.mp hj with h | h <;>
                        · have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp h).2; omega
                      have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_le.2
                      have hjleR : (j : ℝ) ≤ 3 * (m : ℝ) / 4 := by
                        have : 4 * j ≤ 3 * m := by omega
                        have : (4 : ℝ) * (j : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
                        linarith
                      rw [mul_one_div, one_le_div hjR]; exact hjleR
              have h2 : ∑ j ∈ Dwin, (1 : ℝ) / j ≤ ∑ j ∈ deadPrev, (1 : ℝ) / j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro j hj
                rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).1
              have h3 : ∑ j ∈ deadPrev, (1 : ℝ) / j ≤ 1 / 100 := hIH
              exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
            have hpair_ge : m / 8 ≤ (pairIdx m).card := by
              simp only [pairIdx, Nat.card_Ico]; omega
            have hcard_all : (pairIdx m).card ≤ P_alive.card + B1.card + B2.card := by
              have := (Finset.card_le_card hsub_pair).trans
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
              omega
            have hcard_R : (m : ℝ) / 8 - 1 ≤ (P_alive.card : ℝ) + (Dwin.card : ℝ) := by
              have hnat : m / 8 ≤ P_alive.card + Dwin.card := by omega
              have hcast : ((m / 8 : ℕ) : ℝ) ≤ (P_alive.card : ℝ) + (Dwin.card : ℝ) := by
                exact_mod_cast hnat
              have hdiv8 : (m : ℝ) / 8 - 1 ≤ ((m / 8 : ℕ) : ℝ) := by
                have : m ≤ 8 * (m / 8) + 7 := by omega
                have : (m : ℝ) ≤ 8 * ((m / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast this
                linarith
              linarith
            have hm40R : (40 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm40
            linarith
          have hsemi_eq : ∑ r ∈ semiBlock m, (1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ) =
              ∑ i₁ ∈ P_alive,
                (∑ q₁ ∈ (primeBlock i₁).filter (IsGood N A), (1 : ℝ) / q₁) *
                (∑ q₂ ∈ (primeBlock (m - 1 - i₁)).filter (IsGood N A), (1 : ℝ) / q₂) := by
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              push_cast; ring
            · intro a _ b _ hab
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro r hr1 hr2
              have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hr1).1).1
              have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hr2).1).1
              exact Finset.disjoint_left.mp (primeBlock_disjoint hab) h1 h2
          rw [hsemi_eq]
          have hinner_ge : ∀ i₁ ∈ P_alive,
              1 / (576 * (m : ℝ) ^ 2) ≤
                (∑ q₁ ∈ (primeBlock i₁).filter (IsGood N A), (1 : ℝ) / q₁) *
                (∑ q₂ ∈ (primeBlock (m - 1 - i₁)).filter (IsGood N A), (1 : ℝ) / q₂) := by
            intro i₁ hi₁
            have ⟨hiP, ha1, ha2⟩ := Finset.mem_filter.mp hi₁
            obtain ⟨h10, hlt, _, h34, _⟩ := pairIdx_props hm40 hiP
            have h1R : (1 : ℝ) / (32 * (3 * (m : ℝ) / 4)) ≤
                ∑ q₁ ∈ (primeBlock i₁).filter (IsGood N A), (1 : ℝ) / q₁ := by
              refine le_trans ?_ ha1.1
              have hi1_le : (i₁ : ℝ) ≤ 3 * (m : ℝ) / 4 := by
                have : 4 * i₁ ≤ 3 * m := by omega
                have : (4 : ℝ) * (i₁ : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
                linarith
              have hi1_pos : (0 : ℝ) < (i₁ : ℝ) := Nat.cast_pos.mpr (by omega)
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
            have h2R : (1 : ℝ) / (32 * (3 * (m : ℝ) / 4)) ≤
                ∑ q₂ ∈ (primeBlock (m - 1 - i₁)).filter (IsGood N A), (1 : ℝ) / q₂ := by
              refine le_trans ?_ ha2.1
              have hi2_le : ((m - 1 - i₁ : ℕ) : ℝ) ≤ 3 * (m : ℝ) / 4 := by
                have : 4 * (m - 1 - i₁) ≤ 3 * m := by omega
                have : (4 : ℝ) * ((m - 1 - i₁ : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
                linarith
              have hi2_pos : (0 : ℝ) < ((m - 1 - i₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
            have hprod := mul_le_mul h1R h2R (by positivity) (by positivity)
            have heq : (1 : ℝ) / (32 * (3 * (m : ℝ) / 4)) * (1 / (32 * (3 * (m : ℝ) / 4))) =
                1 / (576 * (m : ℝ) ^ 2) := by
              field_simp [hmR.ne']; ring
            linarith
          have hsum_ge : (P_alive.card : ℝ) * (1 / (576 * (m : ℝ) ^ 2)) ≤
              ∑ i₁ ∈ P_alive,
                (∑ q₁ ∈ (primeBlock i₁).filter (IsGood N A), (1 : ℝ) / q₁) *
                (∑ q₂ ∈ (primeBlock (m - 1 - i₁)).filter (IsGood N A), (1 : ℝ) / q₂) := by
            calc (P_alive.card : ℝ) * (1 / (576 * (m : ℝ) ^ 2))
                = ∑ _i₁ ∈ P_alive, (1 : ℝ) / (576 * (m : ℝ) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum hinner_ge
          have hmul_card : ((m : ℝ) / 16) * (1 / (576 * (m : ℝ) ^ 2)) ≤
              (P_alive.card : ℝ) * (1 / (576 * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hPalive_card (by positivity)
          have hsimp : 9216 * (((m : ℝ) / 16) * (1 / (576 * (m : ℝ) ^ 2))) = (1 : ℝ) / m := by
            field_simp [hmR.ne']; ring
          nlinarith
        calc ∑ m ∈ D2, (1 : ℝ) / m
            ≤ ∑ m ∈ D2, 9216 * ∑ r ∈ semiBlock m, (1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ) :=
              Finset.sum_le_sum hterm
          _ = 9216 * ∑ m ∈ D2, ∑ r ∈ semiBlock m, (1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
          _ = 9216 * ∑ r ∈ D2.biUnion semiBlock, (1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ) := by
              congr 1; rw [Finset.sum_biUnion]
              intro m₁ hm₁ m₂ hm₂ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro r hr1 hr2
              obtain ⟨i₁, hi₁, hp1⟩ := Finset.mem_biUnion.mp hr1
              obtain ⟨i₁', hi₁', hp2⟩ := Finset.mem_biUnion.mp hr2
              have hm₁40 := (Finset.mem_Ico.mp (hD_sub (Finset.mem_filter.mp hm₁).1)).1
              have hm₂40 := (Finset.mem_Ico.mp (hD_sub (Finset.mem_filter.mp hm₂).1)).1
              have hl1a := nat_log_four_of_mem_primeBlock
                (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
              have hl1b := nat_log_four_of_mem_primeBlock
                (Finset.mem_filter.mp (Finset.mem_product.mp hp1).2).1
              have hl2a := nat_log_four_of_mem_primeBlock
                (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
              have hl2b := nat_log_four_of_mem_primeBlock
                (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).1
              have hs1 := (pairIdx_props hm₁40 (Finset.mem_filter.mp hi₁).1).2.2.2.2
              have hs2 := (pairIdx_props hm₂40 (Finset.mem_filter.mp hi₁').1).2.2.2.2
              omega
          _ ≤ 9216 * ∑ r ∈ (semiPairSet M).filter (fun r => ¬ IsGood N A (r.1 * r.2)),
                (1 : ℝ) / ((r.1 * r.2 : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by norm_num)
              intro r hr
              obtain ⟨m, hmD2, hrS⟩ := Finset.mem_biUnion.mp hr
              have hmI := hD_sub (Finset.mem_filter.mp hmD2).1
              have hm40 := (Finset.mem_Ico.mp hmI).1
              have hmM : m ≤ M := by have := (Finset.mem_Ico.mp hmI).2; omega
              obtain ⟨i₁, hi₁F, hrP⟩ := Finset.mem_biUnion.mp hrS
              have hmemSP : r ∈ semiPairSet M := mem_semiPairSet.mpr
                ⟨m, Finset.mem_Icc.mpr ⟨hm40, hmM⟩, i₁, (Finset.mem_filter.mp hi₁F).1,
                  (Finset.mem_filter.mp (Finset.mem_product.mp hrP).1).1,
                  (Finset.mem_filter.mp (Finset.mem_product.mp hrP).2).1⟩
              exact Finset.mem_filter.mpr ⟨hmemSP, hsemi_bad m hmD2 r hrS⟩
          _ ≤ 9216 * (32768 * 65 * η) := mul_le_mul_of_nonneg_left hbadS (by norm_num)
      have hnum : 32 * (32768 * η) + 9216 * (32768 * 65 * η) ≤ 1 / 100 := by
        simp only [η]; norm_num
      linarith only [hD_split, hD1_le, hD2_le, hnum]
  have hdead_sum := hboot (M + 1) (by omega) le_rfl
  let P_large := (Finset.Ioc (4 ^ (M + 1)) N).filter Nat.Prime
  let P_bad := (Finset.Icc 1 (4 ^ (M + 1))).filter (fun p => p.Prime ∧ ¬ IsGood N A p)
  let D_blocks := (Finset.Ico 10 (M + 1)).filter (fun m => ¬ Alive N A K m)
  let P_dead := D_blocks.biUnion primeBlock
  let P_avoid := P_large ∪ (P_bad ∪ P_dead)
  have hlarge_sum : ∑ p ∈ P_large, (1 : ℝ) / p ≤ 1 / 2 := by
    have hsub_large : P_large ⊆ (Finset.Icc (M + 1) L).biUnion primeBlock := by
      intro p hp
      have ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
      have ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hI
      let mp := Nat.log 4 p
      have hlt_pow : p < 4 ^ (mp + 1) :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hpr.ne_zero).mp (Nat.lt_succ_self mp)
      have hge_pow : 4 ^ mp ≤ p := by
        by_contra hlt
        exact lt_irrefl mp ((Nat.log_lt_iff_lt_pow (by norm_num) hpr.ne_zero).mpr (not_le.mp hlt))
      have hgt_pow : 4 ^ mp < p :=
        lt_of_le_of_ne hge_pow (fun heq => by
          have hmp1 : 1 ≤ mp := by
            by_contra h0
            have : mp = 0 := by omega
            rw [this, pow_zero] at heq
            exact hpr.ne_one heq.symm
          exact not_prime_four_pow hmp1 (heq ▸ hpr))
      have hmp_ge : M + 1 ≤ mp := by
        by_contra hlt
        have h1 : mp + 1 ≤ M + 1 := by omega
        have h2 : 4 ^ (mp + 1) ≤ 4 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) h1
        omega
      have hmp_le : mp ≤ L := by
        by_contra hlt
        have h1 : L + 1 ≤ mp := by omega
        have h2 : 4 ^ (L + 1) ≤ 4 ^ mp := Nat.pow_le_pow_right (by norm_num) h1
        omega
      exact Finset.mem_biUnion.mpr ⟨mp, Finset.mem_Icc.mpr ⟨hmp_ge, hmp_le⟩,
        mem_primeBlock.mpr ⟨hgt_pow, hlt_pow.le, hpr⟩⟩
    calc ∑ p ∈ P_large, (1 : ℝ) / p
        ≤ ∑ p ∈ (Finset.Icc (M + 1) L).biUnion primeBlock, (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_large (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ Finset.Icc (M + 1) L, ∑ p ∈ primeBlock m, (1 : ℝ) / p :=
          sum_biUnion_le_of_nonneg (fun _ => by positivity)
      _ ≤ ∑ m ∈ Finset.Icc (M + 1) L, (4 : ℝ) / m :=
          Finset.sum_le_sum fun m hm => sum_inv_primeBlock_le (by have := (Finset.mem_Icc.mp hm).1; omega)
      _ ≤ ∑ _m ∈ Finset.Icc (M + 1) L, (4 : ℝ) / ((M + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have h1 : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ = ((Finset.Icc (M + 1) L).card : ℝ) * ((4 : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 := by
          have hc : (Finset.Icc (M + 1) L).card = L - M := by rw [Nat.card_Icc]; omega
          rw [hc]
          have hLM_nat : 10 * (L - M) ≤ L + 9 := by omega
          have hM1_nat : 9 * L ≤ 10 * (M + 1) := by omega
          have hLM_R : (10 : ℝ) * ((L - M : ℕ) : ℝ) ≤ (L : ℝ) + 9 := by exact_mod_cast hLM_nat
          have hM1_R : (9 : ℝ) * (L : ℝ) ≤ (10 : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hM1_nat
          have hL100R : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
          rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
          nlinarith only [hLM_R, hM1_R, hL100R]
  have hdeadP_sum : ∑ p ∈ P_dead, (1 : ℝ) / p ≤ 4 / 100 := by
    calc ∑ p ∈ P_dead, (1 : ℝ) / p
        ≤ ∑ m ∈ D_blocks, ∑ p ∈ primeBlock m, (1 : ℝ) / p :=
          sum_biUnion_le_of_nonneg (fun _ => by positivity)
      _ ≤ ∑ m ∈ D_blocks, (4 : ℝ) / m :=
          Finset.sum_le_sum fun m hm => sum_inv_primeBlock_le
            (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; omega)
      _ = 4 * ∑ m ∈ D_blocks, (1 : ℝ) / m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
      _ ≤ 4 * (1 / 100) := mul_le_mul_of_nonneg_left hdead_sum (by norm_num)
      _ = 4 / 100 := by ring
  have havoid_sum : ∑ p ∈ P_avoid, (1 : ℝ) / p ≤ 1 / 2 + 32768 * η + 4 / 100 := by
    have h1 := sum_union_le_of_nonneg (s₁ := P_large) (s₂ := P_bad ∪ P_dead)
      (f := fun p => (1 : ℝ) / p) (fun _ => by positivity)
    have h2 := sum_union_le_of_nonneg (s₁ := P_bad) (s₂ := P_dead)
      (f := fun p => (1 : ℝ) / p) (fun _ => by positivity)
    linarith
  let E_avoid := P_avoid.biUnion (fun p => mults N p)
  have hE_card : (E_avoid.card : ℝ) ≤ (N : ℝ) * (1 / 2 + 32768 * η + 4 / 100) := by
    have h1 : E_avoid.card ≤ ∑ p ∈ P_avoid, (mults N p).card := Finset.card_biUnion_le
    have h1R : (E_avoid.card : ℝ) ≤ ∑ p ∈ P_avoid, ((mults N p).card : ℝ) := by exact_mod_cast h1
    have h2 : ∑ p ∈ P_avoid, ((mults N p).card : ℝ) ≤ ∑ p ∈ P_avoid, (N : ℝ) / p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : 0 < p := by
        rcases Finset.mem_union.mp hp with h | h
        · exact (Finset.mem_filter.mp h).2.pos
        · rcases Finset.mem_union.mp h with h | h
          · exact (Finset.mem_filter.mp h).2.1.pos
          · obtain ⟨_, _, hpb⟩ := Finset.mem_biUnion.mp h
            exact (mem_primeBlock.mp hpb).2.2.pos
      rw [card_mults hp_pos]
      exact Nat.cast_div_le
    have h3 : ∑ p ∈ P_avoid, (N : ℝ) / p = (N : ℝ) * ∑ p ∈ P_avoid, (1 : ℝ) / p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring
    calc (E_avoid.card : ℝ) ≤ (N : ℝ) * ∑ p ∈ P_avoid, (1 : ℝ) / p := by linarith
      _ ≤ (N : ℝ) * (1 / 2 + 32768 * η + 4 / 100) :=
          mul_le_mul_of_nonneg_left havoid_sum (by positivity)
  have hex_good : ((Finset.Icc 2 N) \ (badSet N A ∪ E_avoid)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.Icc 2 N ⊆ badSet N A ∪ E_avoid :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at hle
    have hleR : ((N - 1 : ℕ) : ℝ) ≤ ((badSet N A).card : ℝ) + (E_avoid.card : ℝ) := by
      exact_mod_cast (show N - 1 ≤ (badSet N A).card + E_avoid.card by omega)
    have hNge : (100 : ℝ) ≤ (N : ℝ) := by
      have : 100 ≤ N := le_trans (by norm_num : 100 ≤ 4 ^ 100) hN
      exact_mod_cast this
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
    rw [hcast] at hleR
    have hcoef : η + (1 / 2 + 32768 * η + 4 / 100) < 3 / 5 := by simp only [η]; norm_num
    have hsum_le : ((badSet N A).card : ℝ) + (E_avoid.card : ℝ) ≤
        (η + (1 / 2 + 32768 * η + 4 / 100)) * (N : ℝ) := by
      calc ((badSet N A).card : ℝ) + (E_avoid.card : ℝ)
          ≤ η * (N : ℝ) + (N : ℝ) * (1 / 2 + 32768 * η + 4 / 100) := add_le_add hBcard hE_card
        _ = (η + (1 / 2 + 32768 * η + 4 / 100)) * (N : ℝ) := by ring
    nlinarith only [hleR, hsum_le, hcoef, hNge]
  obtain ⟨a, ha_mem⟩ := hex_good
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union] at ha_mem
  have ha2 : 2 ≤ a := ha_mem.1.1
  have haN : a ≤ N := ha_mem.1.2
  have haA : a ∈ A := by
    by_contra hna
    exact ha_mem.2 (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, haN⟩, hna⟩))
  have ha_no_avoid : ∀ p ∈ P_avoid, ¬ p ∣ a := by
    intro p hp hdvd
    have hp_pos : 0 < p := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_filter.mp h).2.pos
      · rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_filter.mp h).2.1.pos
        · obtain ⟨_, _, hpb⟩ := Finset.mem_biUnion.mp h
          exact (mem_primeBlock.mp hpb).2.2.pos
    have haM : a ∈ mults N p := (mem_mults_iff hp_pos).mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, haN⟩, hdvd⟩
    exact ha_mem.2 (Or.inr (Finset.mem_biUnion.mpr ⟨p, hp, haM⟩))
  have hfac_reach : ∀ p ∈ a.primeFactorsList,
      ∃ t ≤ 2 * Nat.log 4 p + 1, ReachesIn A K t p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ a := by
      have h1 := List.dvd_prod hp
      rwa [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at h1
    have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans haN
    have hpM : p ≤ 4 ^ (M + 1) := by
      by_contra hgt
      have hpL : p ∈ P_large := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hgt, hpN⟩, hpr⟩
      exact ha_no_avoid p (Finset.mem_union_left _ hpL) hdvd
    have hgp : IsGood N A p := by
      by_contra hng
      have hpB : p ∈ P_bad := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpM⟩, hpr, hng⟩
      exact ha_no_avoid p (Finset.mem_union_right _ (Finset.mem_union_left _ hpB)) hdvd
    by_cases hsmall : p < 4 ^ 40
    · exact ⟨1, by omega, reachesIn_one hpr.pos (hsmall_good p hpr.pos hsmall).2⟩
    · let mp := Nat.log 4 p
      have hlt_pow : p < 4 ^ (mp + 1) :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hpr.ne_zero).mp (Nat.lt_succ_self mp)
      have hge_pow : 4 ^ mp ≤ p := by
        by_contra hlt
        exact lt_irrefl mp ((Nat.log_lt_iff_lt_pow (by norm_num) hpr.ne_zero).mpr (not_le.mp hlt))
      have hmp40 : 40 ≤ mp := by
        by_contra hlt
        have h1 : mp + 1 ≤ 40 := by omega
        have h2 : 4 ^ (mp + 1) ≤ 4 ^ 40 := Nat.pow_le_pow_right (by norm_num) h1
        omega
      have hgt_pow : 4 ^ mp < p :=
        lt_of_le_of_ne hge_pow (fun heq => not_prime_four_pow (by omega) (heq ▸ hpr))
      have hmpM : mp ≤ M := by
        by_contra hlt
        have h1 : M + 1 ≤ mp := by omega
        have h2 : 4 ^ (M + 1) ≤ 4 ^ mp := Nat.pow_le_pow_right (by norm_num) h1
        omega
      have hpb : p ∈ primeBlock mp := mem_primeBlock.mpr ⟨hgt_pow, hlt_pow.le, hpr⟩
      have halive : Alive N A K mp := by
        by_contra hna
        have hmD : mp ∈ D_blocks := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hna⟩
        have hpD : p ∈ P_dead := Finset.mem_biUnion.mpr ⟨mp, hmD, hpb⟩
        exact ha_no_avoid p (Finset.mem_union_right _ (Finset.mem_union_right _ hpD)) hdvd
      exact halive.2 p hpb hgp
  obtain ⟨t, ht_le, hreach⟩ := reachesIn_list_prod (fun p => 2 * Nat.log 4 p + 1)
    a.primeFactorsList hfac_reach
  rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at hreach
  have hlen_le : a.primeFactorsList.length ≤ 2 * L + 1 := by
    have h1 := list_prod_two_pow_le a.primeFactorsList
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at h1
    have h2 : 2 ^ a.primeFactorsList.length < 2 ^ (2 * L + 2) := by
      calc 2 ^ a.primeFactorsList.length ≤ a := h1
        _ ≤ N := haN
        _ < 4 ^ (L + 1) := hN_lt
        _ = 2 ^ (2 * L + 2) := by
            rw [show 2 * L + 2 = 2 * (L + 1) by omega, pow_mul]; norm_num
    have h3 : a.primeFactorsList.length < 2 * L + 2 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  have hlog_sum_le : (a.primeFactorsList.map (Nat.log 4)).sum ≤ L := by
    have h1 := list_prod_four_pow_log_le a.primeFactorsList
      (fun p hp => Nat.pos_of_mem_primeFactorsList hp)
    rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at h1
    have h2 : 4 ^ (a.primeFactorsList.map (Nat.log 4)).sum < 4 ^ (L + 1) :=
      lt_of_le_of_lt (h1.trans haN) hN_lt
    have h3 : (a.primeFactorsList.map (Nat.log 4)).sum < L + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h2
    omega
  have ht_bound : 2 * t ≤ K := by
    rw [list_map_linear_sum] at ht_le
    omega
  exact not_reachesIn_of_isMulCardSet hMul haA ha2 (reachesIn_mono ht_bound hreach)

end OpenProofs.Lib.MulCardUpperBound
