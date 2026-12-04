import FormalConjectures.ErdosProblems.«41»

/-!
# `Erdos41.erdos_41.variants.pairwise`

Upstream: `Erdos41.erdos_41.variants.pairwise` (category research solved), `FormalConjectures/ErdosProblems/41.lean` line 65.
Proof idea: Erdős's 1953 proof that every Sidon set `A ⊆ ℕ` satisfies
`liminf_{N → ∞} |A ∩ [1, N]| / √N = 0`. First, `NtupleCondition A 2` ensures all positive
differences `b - a` (`a < b`, `a, b ∈ A`) are distinct, giving `|A ∩ [1, N]| ≤ 2 √N` for all `N`,
so the ratio lies in `[0, 2]` and `0 ≤ liminf`. If `liminf > 0`, pick `0 < c < liminf` so
`|A ∩ [1, N]| > c √N` for all `N ≥ N₀`. Partition `[1, K²]` into `K` blocks
`B_j = (j K, (j + 1) K]` (`0 ≤ j < K`) of counts `m_j = |A ∩ B_j|`. Distinct positive differences
`≤ K` across all blocks yield `∑ m_j (m_j - 1) / 2 ≤ K`, hence `∑ m_j² ≤ 2 K + |A ∩ [1, K²]| ≤ 4 K`.
Summation by parts on `∑ m_j / √(j + 1)` with `1 / √a - 1 / √(a + 1) ≥ 1 / (6 a √a)` gives
`∑ m_j / √(j + 1) ≥ (c / 6) √K (H_K - H_{N₁})`. Cauchy–Schwarz then yields
`c² (H_K - H_{N₁})² ≤ 144 H_K`, contradicting `H_K ≥ log(K + 1) → ∞`.
-/

open Filter Set
open Erdos41

namespace OpenProofs.Erdos41

variable {α : Type} [AddCommMonoid α]

private lemma e41_pair_eq {A : Set ℕ} (hA₂ : NtupleCondition A 2)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hsum : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hms : (a ::ₘ ({b} : Multiset ℕ)) = (c ::ₘ ({d} : Multiset ℕ)) :=
    hA₂ (a ::ₘ {b}) (c ::ₘ {d})
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ ha)
        (fun h => (Multiset.mem_singleton.mp h) ▸ hb))
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ hc)
        (fun h => (Multiset.mem_singleton.mp h) ▸ hd))
      (by rw [Multiset.card_cons, Multiset.card_singleton])
      (by rw [Multiset.card_cons, Multiset.card_singleton])
      (by rw [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_cons,
        Multiset.sum_singleton]; exact hsum)
  have ha_mem : a ∈ (c ::ₘ ({d} : Multiset ℕ)) := hms ▸ Multiset.mem_cons_self a {b}
  rcases Multiset.mem_cons.mp ha_mem with rfl | ha_d
  · exact Or.inl ⟨rfl, Nat.add_left_cancel hsum⟩
  · have had : a = d := Multiset.mem_singleton.mp ha_d
    subst had
    rw [add_comm c a] at hsum
    exact Or.inr ⟨rfl, Nat.add_left_cancel hsum⟩

private lemma e41_diff_inj {A : Set ℕ} (hA₂ : NtupleCondition A 2) :
    ∀ {a b c d : ℕ}, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a < b → c < d → b - a = d - c → a = c ∧ b = d := by
  intro a b c d ha hb hc hd hab hcd hdiff
  have hsum : b + c = d + a := by omega
  rcases e41_pair_eq hA₂ hb hc hd ha hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨h2.symm, h1⟩
  · omega

private lemma e41_pairs_card (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter fun p => p.1 < p.2).card + S.card = S.card * S.card := by
  let P_lt := (S ×ˢ S).filter fun p => p.1 < p.2
  let P_gt := (S ×ˢ S).filter fun p => p.2 < p.1
  let P_eq := (S ×ˢ S).filter fun p => p.1 = p.2
  have hgt : P_gt = P_lt.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨b, a, ⟨⟨hb, ha⟩, h⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, h⟩, rfl, rfl⟩; exact ⟨⟨hy, hx⟩, h⟩
  have heq : P_eq = S.image fun x => (x, x) := by
    ext ⟨a, b⟩
    simp only [P_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
  have hunion : (P_lt ∪ P_gt) ∪ P_eq = S ×ˢ S := by
    ext ⟨a, b⟩
    simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl (Or.inr ⟨h, h1⟩)
  have hd1 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hd2 : Disjoint (P_lt ∪ P_gt) P_eq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hcard_tot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hgt, heq,
    Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_product] at hcard_tot
  dsimp only [P_lt] at hcard_tot
  omega

private lemma e41_sum_by_parts (S w : ℕ → ℝ) (hS0 : S 0 = 0) (K : ℕ) :
    ∑ j ∈ Finset.range K, (S (j + 1) - S j) * w j =
      S K * w K + ∑ j ∈ Finset.range K, S (j + 1) * (w j - w (j + 1)) := by
  induction K with
  | zero => simp [hS0]
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private noncomputable def e41_H (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 / ((j + 1 : ℕ) : ℝ))

private lemma e41_log_le_harmonic (K : ℕ) :
    Real.log ((K + 1 : ℕ) : ℝ) ≤ e41_H K := by
  induction K with
  | zero => simp [e41_H]
  | succ K ih =>
    unfold e41_H at ih ⊢
    rw [Finset.sum_range_succ]
    set x : ℝ := ((K + 1 : ℕ) : ℝ)
    have hxpos : 0 < x := by positivity
    have hx1 : ((K + 2 : ℕ) : ℝ) = x + 1 := by push_cast [x]; ring
    have hstep : Real.log ((K + 2 : ℕ) : ℝ) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div (by positivity) hxpos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [hx1, add_div, div_self hxpos.ne', add_sub_cancel_left]
    linarith

private lemma e41_inv_sqrt_diff {a : ℝ} (ha : 1 ≤ a) :
    1 / (6 * a * Real.sqrt a) ≤ 1 / Real.sqrt a - 1 / Real.sqrt (a + 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsa1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr ha1
  have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hsq_a1 : Real.sqrt (a + 1) ^ 2 = a + 1 := Real.sq_sqrt ha1.le
  have hle2 : Real.sqrt (a + 1) ≤ 2 * Real.sqrt a := by nlinarith
  have hprod : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
    nlinarith
  have hdiff_eq : 1 / Real.sqrt a - 1 / Real.sqrt (a + 1) =
      (Real.sqrt (a + 1) - Real.sqrt a) / (Real.sqrt a * Real.sqrt (a + 1)) := by
    field_simp
  rw [hdiff_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hden : Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a) ≤
      6 * a * Real.sqrt a := by
    have h1 : Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a) ≤ 6 * a := by nlinarith
    nlinarith
  have hsub_nn : 0 ≤ Real.sqrt (a + 1) - Real.sqrt a :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hmul := mul_le_mul_of_nonneg_left hden hsub_nn
  have hlhs : (Real.sqrt (a + 1) - Real.sqrt a) *
      (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)) =
      1 * (Real.sqrt a * Real.sqrt (a + 1)) := by
    calc (Real.sqrt (a + 1) - Real.sqrt a) *
          (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))
        = (Real.sqrt a * Real.sqrt (a + 1)) *
          ((Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a)) := by ring
      _ = 1 * (Real.sqrt a * Real.sqrt (a + 1)) := by rw [hprod]; ring
  rwa [hlhs] at hmul

private def e41_F (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (· ∈ A)

private def e41_B (A : Set ℕ) [DecidablePred (· ∈ A)] (K j : ℕ) : Finset ℕ :=
  (Finset.Ioc (j * K) ((j + 1) * K)).filter (· ∈ A)

private lemma e41_ncard_eq (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    (A ∩ Icc 1 N).ncard = (e41_F A N).card := by
  have hs : A ∩ Icc 1 N = (e41_F A N : Set ℕ) := by
    ext x
    simp only [e41_F, Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, and_comm]
  rw [hs, Set.ncard_coe_finset]

private lemma e41_card_le_two_sqrt {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hdiff : ∀ {a b c d : ℕ}, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a < b → c < d → b - a = d - c → a = c ∧ b = d)
    (N : ℕ) : ((e41_F A N).card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have : e41_F A 0 = ∅ := by simp [e41_F]
    rw [this]; simp
  let P := (e41_F A N ×ˢ e41_F A N).filter fun p => p.1 < p.2
  have hP_le : P.card ≤ N := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hp'.1).1
      have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hp'.1).2
      have hq1 := Finset.mem_filter.mp (Finset.mem_product.mp hq'.1).1
      have hq2 := Finset.mem_filter.mp (Finset.mem_product.mp hq'.1).2
      obtain ⟨h1, h2⟩ := hdiff hp1.2 hp2.2 hq1.2 hq2.2 hp'.2 hq'.2 heq
      exact Prod.ext h1 h2
    have hsub : P.image (fun p : ℕ × ℕ => p.2 - p.1) ⊆ Finset.Icc 1 N := by
      intro d hd
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
      have hab' := Finset.mem_filter.mp hab
      have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab'.1).1).1
      have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab'.1).2).1
      dsimp only at hab' ha hb ⊢
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc P.card = (P.image fun p : ℕ × ℕ => p.2 - p.1).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N := by simp [Nat.card_Icc]
  have hsq := e41_pairs_card (e41_F A N)
  change 2 * P.card + (e41_F A N).card = (e41_F A N).card * (e41_F A N).card at hsq
  by_cases hm : (e41_F A N).card ≤ 2
  · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN_pos)
    have hmR : ((e41_F A N).card : ℝ) ≤ 2 := by exact_mod_cast hm
    linarith
  · have hm4 : (e41_F A N).card * (e41_F A N).card ≤ 4 * N := by nlinarith
    have hm4R : ((e41_F A N).card : ℝ) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      have : ((e41_F A N).card : ℝ) * ((e41_F A N).card : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast hm4
      linarith
    nlinarith [Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) (e41_F A N).card]

private lemma e41_F_step (A : Set ℕ) [DecidablePred (· ∈ A)] (K j : ℕ) :
    (e41_F A ((j + 1) * K)).card = (e41_F A (j * K)).card + (e41_B A K j).card := by
  have hmul : (j + 1) * K = j * K + K := by ring
  have hunion : e41_F A ((j + 1) * K) = e41_F A (j * K) ∪ e41_B A K j := by
    ext x
    simp only [e41_F, e41_B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hxA⟩
      by_cases hx : x ≤ j * K
      · exact Or.inl ⟨⟨h1, hx⟩, hxA⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hxA⟩
    · rintro (⟨⟨h1, h2⟩, hxA⟩ | ⟨⟨h1, h2⟩, hxA⟩)
      · exact ⟨⟨h1, by omega⟩, hxA⟩
      · exact ⟨⟨by omega, h2⟩, hxA⟩
  have hdisj : Disjoint (e41_F A (j * K)) (e41_B A K j) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma e41_B_sum (A : Set ℕ) [DecidablePred (· ∈ A)] (K t : ℕ) :
    ∑ j ∈ Finset.range t, (e41_B A K j).card = (e41_F A (t * K)).card := by
  induction t with
  | zero => simp [e41_F]
  | succ t ih => rw [Finset.sum_range_succ, ih, e41_F_step A K t]

private lemma e41_block_sq_sum_le {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hdiff : ∀ {a b c d : ℕ}, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a < b → c < d → b - a = d - c → a = c ∧ b = d)
    (K : ℕ) :
    ∑ j ∈ Finset.range K, ((e41_B A K j).card : ℝ) ^ 2 ≤ 4 * (K : ℝ) := by
  let BP : ℕ → Finset (ℕ × ℕ) := fun j => (e41_B A K j ×ˢ e41_B A K j).filter fun p => p.1 < p.2
  have hBP_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) BP := by
    intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    have ha1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp h1).1).1).1
    have ha2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp h2).1).1).1
    dsimp only at ha1 ha2
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  have hBP_sum_le : ∑ j ∈ Finset.range K, (BP j).card ≤ K := by
    let U := (Finset.range K).biUnion BP
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (U : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp hq
      have hpi' := Finset.mem_filter.mp hpi
      have hqj' := Finset.mem_filter.mp hqj
      have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hpi'.1).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hpi'.1).2).2
      have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqj'.1).1).2
      have hq2 := (Finset.mem_filter.mp (Finset.mem_product.mp hqj'.1).2).2
      obtain ⟨h1, h2⟩ := hdiff hp1 hp2 hq1 hq2 hpi'.2 hqj'.2 heq
      exact Prod.ext h1 h2
    have hsub : U.image (fun p : ℕ × ℕ => p.2 - p.1) ⊆ Finset.Icc 1 K := by
      intro d hd
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨j, _, hbj⟩ := Finset.mem_biUnion.mp hab
      have hbj' := Finset.mem_filter.mp hbj
      have ha := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hbj'.1).1).1
      have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hbj'.1).2).1
      have hmul : (j + 1) * K = j * K + K := by ring
      dsimp only at hbj' ha hb ⊢
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ j ∈ Finset.range K, (BP j).card = U.card := (Finset.card_biUnion hBP_disj).symm
      _ = (U.image fun p : ℕ × ℕ => p.2 - p.1).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 K).card := Finset.card_le_card hsub
      _ = K := by simp [Nat.card_Icc]
  have hnat : ∑ j ∈ Finset.range K, (e41_B A K j).card ^ 2 =
      2 * ∑ j ∈ Finset.range K, (BP j).card + (e41_F A (K * K)).card := by
    rw [← e41_B_sum A K K, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    exact (e41_pairs_card (e41_B A K j)).symm
  have hR : ∑ j ∈ Finset.range K, ((e41_B A K j).card : ℝ) ^ 2 =
      2 * ((∑ j ∈ Finset.range K, (BP j).card : ℕ) : ℝ) + ((e41_F A (K * K)).card : ℝ) := by
    have hcast : ((∑ j ∈ Finset.range K, (e41_B A K j).card ^ 2 : ℕ) : ℝ) =
        ((2 * ∑ j ∈ Finset.range K, (BP j).card + (e41_F A (K * K)).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [← Nat.cast_sum (Finset.range K) (fun j => (BP j).card)] at hcast
    exact hcast
  have hFK2 : ((e41_F A (K * K)).card : ℝ) ≤ 2 * (K : ℝ) := by
    have h := e41_card_le_two_sqrt hdiff (K * K)
    have hsq : Real.sqrt ((K * K : ℕ) : ℝ) = (K : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg K)]
    rwa [hsq] at h
  have hBP_R : ((∑ j ∈ Finset.range K, (BP j).card : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hBP_sum_le
  linarith

private lemma e41_weighted_sum_ge (A : Set ℕ) [DecidablePred (· ∈ A)]
    {c : ℝ} {N₀ N₁ K : ℕ} (hN0_le : N₀ ≤ N₁) (hN1_K : N₁ ≤ K) (hK_pos : 0 < K)
    (hlow : ∀ N, N₀ ≤ N → c < ((e41_F A N).card : ℝ) / Real.sqrt (N : ℝ)) :
    (c / 6) * Real.sqrt (K : ℝ) * (e41_H K - e41_H N₁) ≤
      ∑ j ∈ Finset.range K, ((e41_B A K j).card : ℝ) * (1 / Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
  let S : ℕ → ℝ := fun i => ((e41_F A (i * K)).card : ℝ)
  let w : ℕ → ℝ := fun j => 1 / Real.sqrt ((j + 1 : ℕ) : ℝ)
  have hS0 : S 0 = 0 := by simp [S, e41_F]
  have hmw_eq : ∑ j ∈ Finset.range K, ((e41_B A K j).card : ℝ) * w j =
      S K * w K + ∑ j ∈ Finset.range K, S (j + 1) * (w j - w (j + 1)) := by
    have hm_diff : ∀ j : ℕ, ((e41_B A K j).card : ℝ) = S (j + 1) - S j := fun j => by
      have h : S (j + 1) = S j + ((e41_B A K j).card : ℝ) := by
        dsimp only [S]
        exact_mod_cast e41_F_step A K j
      linarith
    simp_rw [hm_diff]
    exact e41_sum_by_parts S w hS0 K
  have hw_anti : ∀ j : ℕ, 0 ≤ w j - w (j + 1) := fun j => by
    dsimp only [w]
    have h1 : (0 : ℝ) < Real.sqrt ((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ Real.sqrt ((j + 2 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast show j + 1 ≤ j + 2 by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 hle)
  have hIco : ∑ j ∈ Finset.Ico N₁ K, (1 / ((j + 1 : ℕ) : ℝ)) = e41_H K - e41_H N₁ := by
    have h := Finset.sum_range_add_sum_Ico (fun j => 1 / ((j + 1 : ℕ) : ℝ)) hN1_K
    unfold e41_H
    linarith
  rw [← hIco, Finset.mul_sum]
  change _ ≤ ∑ j ∈ Finset.range K, ((e41_B A K j).card : ℝ) * w j
  rw [hmw_eq]
  have hSK_nn : 0 ≤ S K * w K := by dsimp only [S, w]; positivity
  have hsub : Finset.Ico N₁ K ⊆ Finset.range K := fun j hj =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hterm_ge : ∀ j ∈ Finset.Ico N₁ K,
      (c / 6) * Real.sqrt (K : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
        S (j + 1) * (w j - w (j + 1)) := by
    intro j hj
    have hj_lo : N₁ ≤ j := (Finset.mem_Ico.mp hj).1
    have hidx : N₀ ≤ (j + 1) * K :=
      calc N₀ ≤ j + 1 := by omega
        _ = (j + 1) * 1 := (mul_one _).symm
        _ ≤ (j + 1) * K := Nat.mul_le_mul_left _ hK_pos
    have hu_gt := hlow ((j + 1) * K) hidx
    set a : ℝ := ((j + 1 : ℕ) : ℝ)
    have ha1 : 1 ≤ a := by
      dsimp only [a]
      exact_mod_cast show 1 ≤ j + 1 by omega
    have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_prod : Real.sqrt (((j + 1) * K : ℕ) : ℝ) = Real.sqrt a * Real.sqrt (K : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (by linarith)]
    have hS_ge : c * Real.sqrt a * Real.sqrt (K : ℝ) ≤ S (j + 1) := by
      have hpos : 0 < Real.sqrt (((j + 1) * K : ℕ) : ℝ) := by
        rw [hsqrt_prod]; exact mul_pos hsa_pos (Real.sqrt_pos.mpr (by positivity))
      have hlt := (lt_div_iff₀ hpos).mp hu_gt
      dsimp only [S]
      rw [hsqrt_prod] at hlt
      linarith
    have hwd_ge : 1 / (6 * a * Real.sqrt a) ≤ w j - w (j + 1) := by
      have ha_succ : ((j + 1 + 1 : ℕ) : ℝ) = a + 1 := by push_cast [a]; ring
      dsimp only [w]
      rw [ha_succ]
      exact e41_inv_sqrt_diff ha1
    calc (c / 6) * Real.sqrt (K : ℝ) * (1 / a)
        = (c * Real.sqrt a * Real.sqrt (K : ℝ)) * (1 / (6 * a * Real.sqrt a)) := by field_simp
      _ ≤ S (j + 1) * (w j - w (j + 1)) :=
          mul_le_mul hS_ge hwd_ge (by positivity) (Nat.cast_nonneg _)
  calc ∑ j ∈ Finset.Ico N₁ K, (c / 6) * Real.sqrt (K : ℝ) * (1 / ((j + 1 : ℕ) : ℝ))
      ≤ ∑ j ∈ Finset.Ico N₁ K, S (j + 1) * (w j - w (j + 1)) := Finset.sum_le_sum hterm_ge
    _ ≤ ∑ j ∈ Finset.range K, S (j + 1) * (w j - w (j + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (hw_anti j)
    _ ≤ S K * w K + ∑ j ∈ Finset.range K, S (j + 1) * (w j - w (j + 1)) := by linarith

private lemma e41_no_pos_lower_bound {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hdiff : ∀ {a b c d : ℕ}, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a < b → c < d → b - a = d - c → a = c ∧ b = d)
    {c : ℝ} (hc_pos : 0 < c) {N₀ : ℕ}
    (hlow : ∀ N, N₀ ≤ N → c < ((e41_F A N).card : ℝ) / Real.sqrt (N : ℝ)) : False := by
  let N₁ : ℕ := max N₀ 1
  let M : ℝ := max (2 * e41_H N₁) (600 / c ^ 2 + 1)
  let K : ℕ := Nat.ceil (Real.exp M) + N₁ + 1
  have hK_pos : 0 < K := by dsimp only [K]; omega
  have hN1_K : N₁ ≤ K := by dsimp only [K]; omega
  have hHK_ge : M ≤ e41_H K := by
    have hexp : Real.exp M ≤ ((K + 1 : ℕ) : ℝ) := by
      have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
        exact_mod_cast show Nat.ceil (Real.exp M) ≤ K + 1 by dsimp only [K]; omega
      linarith
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log ((K + 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos M) hexp
      _ ≤ e41_H K := e41_log_le_harmonic K
  have hH_ge_2 : 2 * e41_H N₁ ≤ e41_H K := le_trans (le_max_left _ _) hHK_ge
  have hH_ge_c : 600 / c ^ 2 + 1 ≤ e41_H K := le_trans (le_max_right _ _) hHK_ge
  have hHK_pos : 0 < e41_H K := lt_of_lt_of_le (by positivity) hH_ge_c
  have hdiff_H : e41_H K / 2 ≤ e41_H K - e41_H N₁ := by linarith
  have hdiff_nn : 0 ≤ e41_H K - e41_H N₁ := by linarith
  let m : ℕ → ℝ := fun j => ((e41_B A K j).card : ℝ)
  let w : ℕ → ℝ := fun j => 1 / Real.sqrt ((j + 1 : ℕ) : ℝ)
  have hw_sq : ∑ j ∈ Finset.range K, w j ^ 2 = e41_H K := by
    unfold e41_H
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [w]
    rw [one_div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hmw_ge := e41_weighted_sum_ge A (le_max_left N₀ 1) hN1_K hK_pos hlow
  have hm_sq_le := e41_block_sq_sum_le hdiff K
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) m w
  rw [hw_sq] at hcs
  have hLHS_nn : 0 ≤ (c / 6) * Real.sqrt (K : ℝ) * (e41_H K - e41_H N₁) := by positivity
  have hLHS_sq : ((c / 6) * Real.sqrt (K : ℝ) * (e41_H K - e41_H N₁)) ^ 2 ≤
      (∑ j ∈ Finset.range K, m j * w j) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hmw_ge hmw_ge hLHS_nn (hLHS_nn.trans hmw_ge)
  have hsq_le : ((c / 6) * Real.sqrt (K : ℝ) * (e41_H K - e41_H N₁)) ^ 2 ≤
      4 * (K : ℝ) * e41_H K :=
    hLHS_sq.trans (hcs.trans (mul_le_mul_of_nonneg_right hm_sq_le hHK_pos.le))
  have hsq_simp : ((c / 6) * Real.sqrt (K : ℝ) * (e41_H K - e41_H N₁)) ^ 2 =
      (K : ℝ) * (c ^ 2 / 36 * (e41_H K - e41_H N₁) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    ring
  rw [hsq_simp, show 4 * (K : ℝ) * e41_H K = (K : ℝ) * (4 * e41_H K) by ring] at hsq_le
  have hcancel_K : c ^ 2 / 36 * (e41_H K - e41_H N₁) ^ 2 ≤ 4 * e41_H K :=
    le_of_mul_le_mul_left hsq_le (by exact_mod_cast hK_pos)
  have hH_half_sq : (e41_H K / 2) ^ 2 ≤ (e41_H K - e41_H N₁) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hdiff_H hdiff_H (by positivity) hdiff_nn
  have hstep1 : e41_H K * (c ^ 2 * e41_H K) ≤ e41_H K * 576 := by
    have h1 := mul_le_mul_of_nonneg_left hH_half_sq (show 0 ≤ c ^ 2 / 36 by positivity)
    have h2 : c ^ 2 / 36 * (e41_H K / 2) ^ 2 ≤ 4 * e41_H K := h1.trans hcancel_K
    linarith
  have hcancel_H : c ^ 2 * e41_H K ≤ 576 := le_of_mul_le_mul_left hstep1 hHK_pos
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have hcontra : 600 + c ^ 2 ≤ c ^ 2 * e41_H K := by
    have h1 := mul_le_mul_of_nonneg_left hH_ge_c hc2_pos.le
    have heq : c ^ 2 * (600 / c ^ 2 + 1) = 600 + c ^ 2 := by field_simp
    linarith
  linarith

private lemma e41_main {A : Set ℕ}
    (hdiff : ∀ {a b c d : ℕ}, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a < b → c < d → b - a = d - c → a = c ∧ b = d) :
    Filter.atTop.liminf (fun N => ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ).sqrt) = 0 := by
  classical
  let u : ℕ → ℝ := fun N => ((A ∩ Icc 1 N).ncard : ℝ) / Real.sqrt (N : ℝ)
  have hu_ge0 : ∀ N : ℕ, 0 ≤ u N := fun N => by dsimp only [u]; positivity
  have hu_le2 : ∀ N : ℕ, u N ≤ 2 := fun N => by
    dsimp only [u]
    rw [e41_ncard_eq A N]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      exact e41_card_le_two_sqrt hdiff N
  have hbdd_ge : Filter.atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_ge0)⟩
  have hcobdd_ge : Filter.atTop.IsCoboundedUnder (· ≥ ·) u :=
    Filter.IsCoboundedUnder.of_frequently_le (a := (2 : ℝ))
      (Filter.Eventually.of_forall hu_le2).frequently
  apply le_antisymm
  · by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ N : ℕ in Filter.atTop, Filter.atTop.liminf u / 2 < u N :=
      Filter.eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd_ge
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    exact e41_no_pos_lower_bound hdiff (half_pos hpos) fun N hN => by
      have h := hN₀ N hN
      dsimp only [u] at h
      rwa [← e41_ncard_eq A N]
  · rw [Filter.le_liminf_iff hcobdd_ge hbdd_ge]
    intro y hy
    exact Filter.Eventually.of_forall fun N => lt_of_lt_of_le hy (hu_ge0 N)

theorem erdos_41.variants.pairwise (A : Set ℕ) (hA₂ : NtupleCondition A 2) (hA : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ).sqrt) = 0 :=
  let _ := hA
  e41_main (e41_diff_inj hA₂)

end OpenProofs.Erdos41
