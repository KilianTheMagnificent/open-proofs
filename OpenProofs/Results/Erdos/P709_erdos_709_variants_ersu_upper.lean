import FormalConjectures.ErdosProblems.«709»
import Mathlib.Combinatorics.Hall.Finite

/-!
# `Erdos709.erdos_709.variants.ersu_upper`

Upstream: `Erdos709.erdos_709.variants.ersu_upper` (category research solved), `FormalConjectures/ErdosProblems/709.lean` line 197.
Proof idea: Erdős–Surányi (1959) upper bound `0 ≤ f(n) ≤ 2 * (Nat.sqrt n + 1) ≤ 4 * n^(1/2)` for
`n ≥ 1`. Nonnegativity (`BddBelow` and `0 ≤ sInf`) follows by testing `A = Icc 2 (n + 1)` with
`length = 0`. For admissibility of `c = 2 B` (`B = Nat.sqrt n + 1`, so `n < B²`), given `A` of size
`n` with `2 ≤ a ≤ M = A.sup id` and `2 B M ≤ length`, let `t a` be the multiples of `a` in
`Icc (start + 1) (start + 2 B M)` and split this interval into `B` disjoint blocks `I_j` of length
`2 M`. For any nonempty `S ⊆ A` with `U = S.biUnion t`, pick `j₀ < B` minimizing `|U ∩ I_{j₀}|`,
so `B |U_{j₀}| ≤ |U|`. Every `a ∈ S` has a multiple `x_a` in the first half of `I_{j₀}`, hence two
multiples `x_a, x_a + a ∈ U_{j₀}`, injecting `S` into `U_{j₀} ×ˢ U_{j₀}` (`a = (x_a + a) - x_a`).
Thus `|S| * B² ≤ (B |U_{j₀}|)² ≤ |U|²`, which forces `|S| ≤ |U|` since `|S| ≤ n < B²`. Hall's
marriage theorem then yields distinct multiples in `Icc (start + 1) (start + length)`.
-/

open Filter Asymptotics
open Erdos709

namespace OpenProofs.Erdos709

private lemma e709_f_bounds {n : ℕ} {c : ℝ}
    (hge0 : ∀ x, IsAdmissible n x → 0 ≤ x)
    (hadm : IsAdmissible n c) :
    0 ≤ Erdos709.f n ∧ Erdos709.f n ≤ c :=
  ⟨le_csInf ⟨c, hadm⟩ hge0, csInf_le ⟨0, hge0⟩ hadm⟩

private lemma e709_mk_hasDistinct {A : Finset ℕ} {start length : ℕ} {choice : ℕ → ℕ}
    (hinj : Set.InjOn choice (A : Set ℕ))
    (hmem : ∀ a ∈ A, choice a ∈ Finset.Icc (start + 1) (start + length) ∧ a ∣ choice a) :
    HasDistinctMultiples A start length :=
  ⟨choice, hinj, hmem⟩

private lemma e709_not_mem_window_zero {x : ℕ} (h : x ∈ window 0 0) : False := by
  have hx : x ∈ Finset.Icc (0 + 1) (0 + 0) := h
  have := Finset.mem_Icc.mp hx
  omega

private lemma e709_adm_nonneg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : IsAdmissible n x) : 0 ≤ x := by
  by_contra hneg
  push Not at hneg
  let A : Finset ℕ := Finset.Icc 2 (n + 1)
  have hAc : A.card = n := by dsimp only [A]; rw [Nat.card_Icc]; omega
  have hA2 : ∀ a ∈ A, 2 ≤ a := fun a ha => (Finset.mem_Icc.mp ha).1
  have hle : x * ((A.sup id : ℕ) : ℝ) ≤ (0 : ℝ) :=
    mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
  obtain ⟨choice, _, hch⟩ := hx A hAc hA2 0 0 (by rwa [Nat.cast_zero])
  exact e709_not_mem_window_zero (hch 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1

private lemma e709_exists_mult {a M st : ℕ} (ha : 0 < a) (haM : a ≤ M) :
    ∃ x ∈ Finset.Icc (st + 1) (st + M), a ∣ x := by
  let x := st + (a - st % a)
  have hr : st % a < a := Nat.mod_lt st ha
  have hdiv : a * (st / a) + st % a = st := Nat.div_add_mod st a
  refine ⟨x, Finset.mem_Icc.mpr ⟨by dsimp only [x]; omega, by dsimp only [x]; omega⟩,
    ⟨st / a + 1, by dsimp only [x]; rw [mul_add, mul_one]; omega⟩⟩

private lemma e709_exists_matching {n : ℕ} (hn : 1 ≤ n) (A : Finset ℕ) (hAc : A.card = n)
    (hA2 : ∀ a ∈ A, 2 ≤ a) (start length : ℕ)
    (hlen : 2 * (Nat.sqrt n + 1) * A.sup id ≤ length) :
    ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
      ∀ a ∈ A, choice a ∈ Finset.Icc (start + 1) (start + length) ∧ a ∣ choice a := by
  classical
  set B : ℕ := Nat.sqrt n + 1
  set M : ℕ := A.sup id
  have hB_pos : 0 < B := by omega
  have hn_lt : n < B * B := Nat.lt_succ_sqrt n
  let W : Finset ℕ := Finset.Icc (start + 1) (start + 2 * B * M)
  let t : ℕ → Finset ℕ := fun a => W.filter (a ∣ ·)
  have hhall : ∀ S : Finset ℕ, S ⊆ A → S.card ≤ (S.biUnion t).card := by
    intro S hSA
    rcases Nat.eq_zero_or_pos S.card with h0 | hS_pos
    · omega
    let U : Finset ℕ := S.biUnion t
    let I : ℕ → Finset ℕ := fun j =>
      Finset.Icc (start + j * (2 * M) + 1) (start + (j + 1) * (2 * M))
    have hI_disj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) fun j => U ∩ I j := by
      intro i _ j _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hi := Finset.mem_Icc.mp (Finset.mem_inter.mp hx1).2
      have hj := Finset.mem_Icc.mp (Finset.mem_inter.mp hx2).2
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have hsum_le : ∑ j ∈ Finset.range B, (U ∩ I j).card ≤ U.card := by
      rw [← Finset.card_biUnion hI_disj]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxj).1
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
      Finset.exists_min_image (Finset.range B) (fun j => (U ∩ I j).card)
        (Finset.nonempty_range_iff.mpr hB_pos.ne')
    have hj₀_lt : j₀ < B := Finset.mem_range.mp hj₀_mem
    let U₀ : Finset ℕ := U ∩ I j₀
    have hBU0_le : B * U₀.card ≤ U.card := by
      calc B * U₀.card = ∑ _j ∈ Finset.range B, U₀.card := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range B, (U ∩ I j).card := Finset.sum_le_sum hj₀_min
        _ ≤ U.card := hsum_le
    have hex_pair : ∀ a ∈ S, ∃ x : ℕ, x ∈ U₀ ∧ x + a ∈ U₀ := by
      intro a haS
      have haA : a ∈ A := hSA haS
      have ha2 : 2 ≤ a := hA2 a haA
      have haM : a ≤ M := Finset.le_sup (f := id) haA
      obtain ⟨x, hxI, hdx⟩ := e709_exists_mult (by omega) haM (st := start + j₀ * (2 * M))
      have hxb := Finset.mem_Icc.mp hxI
      have hblk_le : (j₀ + 1) * (2 * M) ≤ 2 * B * M := by nlinarith
      have hmul_step : (j₀ + 1) * (2 * M) = j₀ * (2 * M) + 2 * M := by ring
      have hxIj : x ∈ I j₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hyIj : x + a ∈ I j₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hxW : x ∈ W := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hyW : x + a ∈ W := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haS,
          Finset.mem_filter.mpr ⟨hxW, hdx⟩⟩, hxIj⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haS,
          Finset.mem_filter.mpr ⟨hyW, dvd_add hdx dvd_rfl⟩⟩, hyIj⟩⟩
    let φ : ℕ → ℕ × ℕ := fun a =>
      if h : a ∈ S then (Classical.choose (hex_pair a h), Classical.choose (hex_pair a h) + a)
      else (0, 0)
    have hφ_sub : S.image φ ⊆ U₀ ×ˢ U₀ := by
      intro p hp
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hp
      dsimp only [φ]
      rw [dif_pos haS]
      exact Finset.mem_product.mpr (Classical.choose_spec (hex_pair a haS))
    have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
      intro a ha b hb heq
      dsimp only [φ] at heq
      rw [dif_pos (Finset.mem_coe.mp ha), dif_pos (Finset.mem_coe.mp hb)] at heq
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      omega
    have hS_sq : S.card ≤ U₀.card * U₀.card :=
      calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ (U₀ ×ˢ U₀).card := Finset.card_le_card hφ_sub
        _ = U₀.card * U₀.card := Finset.card_product U₀ U₀
    have hS_le_n : S.card ≤ n := (Finset.card_le_card hSA).trans hAc.le
    by_contra hlt
    push Not at hlt
    have h1 : S.card * (B * B) ≤ (B * U₀.card) * (B * U₀.card) := by nlinarith
    have h2 : (B * U₀.card) * (B * U₀.card) ≤ U.card * U.card := by nlinarith
    nlinarith
  have hhall' : ∀ s' : Finset A, s'.card ≤ (s'.biUnion fun i : A => t i.1).card := by
    intro s'
    have hsub : s'.image Subtype.val ⊆ A := fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact i.2
    have hc := hhall (s'.image Subtype.val) hsub
    rw [Finset.card_image_of_injective _ Subtype.coe_injective, Finset.image_biUnion] at hc
    exact hc
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : A => t i.1)).mp hhall'
  let choice : ℕ → ℕ := fun a => if h : a ∈ A then f ⟨a, h⟩ else 0
  refine ⟨choice, ?_, ?_⟩
  · intro a ha b hb heq
    dsimp only [choice] at heq
    rw [dif_pos (Finset.mem_coe.mp ha), dif_pos (Finset.mem_coe.mp hb)] at heq
    exact congrArg Subtype.val (hf_inj heq)
  · intro a ha
    dsimp only [choice]
    rw [dif_pos ha]
    have hmf := Finset.mem_filter.mp (hf_mem ⟨a, ha⟩)
    have hwb := Finset.mem_Icc.mp hmf.1
    exact ⟨Finset.mem_Icc.mpr ⟨hwb.1, by omega⟩, hmf.2⟩

private lemma e709_adm_upper {n : ℕ} (hn : 1 ≤ n) :
    IsAdmissible n ((2 * (Nat.sqrt n + 1) : ℕ) : ℝ) := by
  intro A hAc hA2 start length hlenR
  have hlen : 2 * (Nat.sqrt n + 1) * A.sup id ≤ length := by
    exact_mod_cast (show ((2 * (Nat.sqrt n + 1) * A.sup id : ℕ) : ℝ) ≤ (length : ℝ) by
      rw [Nat.cast_mul]; exact hlenR)
  obtain ⟨choice, hinj, hmem⟩ := e709_exists_matching hn A hAc hA2 start length hlen
  exact e709_mk_hasDistinct hinj hmem

private lemma e709_norm_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y ≤ ((2 * (Nat.sqrt n + 1) : ℕ) : ℝ)) :
    ‖y‖ ≤ 4 * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ := by
  rw [Real.norm_of_nonneg hy0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← Real.sqrt_eq_rpow]
  have hs1 : 1 ≤ Nat.sqrt n := by
    have := Nat.lt_succ_sqrt n
    nlinarith
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hsR : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsqR : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ),
      Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)]
  have h24 : 2 * (Nat.sqrt n + 1) ≤ 4 * Nat.sqrt n := by omega
  have h24R : ((2 * (Nat.sqrt n + 1) : ℕ) : ℝ) ≤ 4 * (Nat.sqrt n : ℝ) := by exact_mod_cast h24
  linarith

theorem erdos_709.variants.ersu_upper :
    f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) :=
  Asymptotics.isBigO_iff.mpr ⟨4, Filter.eventually_atTop.mpr ⟨1, fun _n hn =>
    let hb := e709_f_bounds (e709_adm_nonneg hn) (e709_adm_upper hn)
    e709_norm_le hn hb.1 hb.2⟩⟩

end OpenProofs.Erdos709
