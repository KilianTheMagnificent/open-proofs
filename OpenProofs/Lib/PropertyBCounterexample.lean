import Mathlib
import FormalConjectures.ErdosProblems.«1022»

/-!
Finite hypergraph counterexamples with strict density below two.
The mathematical construction is described in the Erdős 1022 discussion by KoishiChan
and in the formalization by Boris Alexeev and Aristotle. This implementation uses
finite families of pairs and tagged sum types, with proofs developed here.
Reference: https://www.erdosproblems.com/forum/thread/1022#post-2004
-/

namespace OpenProofs.Lib.PropertyBCounterexample

open Finset

abbrev Base (t : ℕ) := Fin (3 * t)
abbrev VPair (t : ℕ) := Finset (Base t) × Finset (Base t)
abbrev WPair (t : ℕ) := Finset (Base t) × Finset (VPair t)
abbrev Vertex (t : ℕ) := Base t ⊕ (VPair t ⊕ WPair t)

def g (t : ℕ) : Base t ↪ Vertex t :=
  ⟨Sum.inl, Sum.inl_injective⟩

def v (t : ℕ) : VPair t ↪ Vertex t :=
  ⟨fun p => Sum.inr (Sum.inl p), Sum.inr_injective.comp Sum.inl_injective⟩

def w (t : ℕ) : WPair t ↪ Vertex t :=
  ⟨fun p => Sum.inr (Sum.inr p), Sum.inr_injective.comp Sum.inr_injective⟩

def baseSets (t : ℕ) : Finset (Finset (Base t)) := univ.powersetCard t

def vPairs (t : ℕ) : Finset (VPair t) := (baseSets t).product (baseSets t)

def wPairs (t : ℕ) : Finset (WPair t) :=
  (baseSets t).product ((vPairs t).powersetCard t)

def family (t : ℕ) : Finset (Finset (Vertex t)) :=
  ((vPairs t).biUnion fun p =>
    {insert (v t p) (p.1.map (g t)), insert (v t p) (p.2.map (g t))}) ∪
  ((wPairs t).biUnion fun p =>
    {insert (w t p) (p.1.map (g t)), insert (w t p) (p.2.map (v t))})

theorem baseSets_card {t : ℕ} {A : Finset (Base t)} (h : A ∈ baseSets t) : A.card = t :=
  (mem_powersetCard.mp h).2

theorem family_uniform (t : ℕ) {A : Finset (Vertex t)} (h : A ∈ family t) :
    A.card = t + 1 := by
  simp only [family, mem_union, mem_biUnion, mem_insert, mem_singleton] at h
  rcases h with ⟨p, hp, rfl | rfl⟩ | ⟨p, hp, rfl | rfl⟩
  · have hc := baseSets_card (mem_product.mp hp).1
    rw [card_insert_of_notMem, card_map, hc]
    simp [g, v]
  · have hc := baseSets_card (mem_product.mp hp).2
    rw [card_insert_of_notMem, card_map, hc]
    simp [g, v]
  · have hc := baseSets_card (mem_product.mp hp).1
    rw [card_insert_of_notMem, card_map, hc]
    simp [g, w]
  · have hc := (mem_powersetCard.mp (mem_product.mp hp).2).2
    rw [card_insert_of_notMem, card_map, hc]
    simp [v, w]

theorem v_left {t : ℕ} {p : VPair t} (hp : p ∈ vPairs t) :
    insert (v t p) (p.1.map (g t)) ∈ family t :=
  mem_union_left _ (mem_biUnion.mpr ⟨p, hp, by simp⟩)

theorem v_right {t : ℕ} {p : VPair t} (hp : p ∈ vPairs t) :
    insert (v t p) (p.2.map (g t)) ∈ family t :=
  mem_union_left _ (mem_biUnion.mpr ⟨p, hp, by simp⟩)

theorem w_left {t : ℕ} {p : WPair t} (hp : p ∈ wPairs t) :
    insert (w t p) (p.1.map (g t)) ∈ family t :=
  mem_union_right _ (mem_biUnion.mpr ⟨p, hp, by simp⟩)

theorem w_right {t : ℕ} {p : WPair t} (hp : p ∈ wPairs t) :
    insert (w t p) (p.2.map (v t)) ∈ family t :=
  mem_union_right _ (mem_biUnion.mpr ⟨p, hp, by simp⟩)

theorem forced_ne {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (col : α → Fin 2)
    (hcol : ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, col x ≠ col y)
    (A : Finset α) (x : α) (d : Fin 2) (he : insert x A ∈ F)
    (hm : ∀ y ∈ A, col y = d) : col x ≠ d := by
  intro hx
  obtain ⟨a, ha, b, hb, hne⟩ := hcol _ he
  have hall : ∀ y ∈ insert x A, col y = d := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hm y hy
  exact hne ((hall a ha).trans (hall b hb).symm)

theorem mem_baseSets_of_card {t : ℕ} {A : Finset (Base t)} (h : A.card = t) :
    A ∈ baseSets t := mem_powersetCard.mpr ⟨subset_univ _, h⟩

theorem family_not_propertyB (t : ℕ) (ht : 0 < t) : ¬ (family t).HasPropertyB := by
  classical
  rintro ⟨col, hcol⟩
  let Z := (univ : Finset (Base t)).filter (fun x => col (g t x) = 0)
  let O := (univ : Finset (Base t)).filter (fun x => col (g t x) ≠ 0)
  have hsum : Z.card + O.card = 3 * t := by
    simpa [Z, O, ne_eq] using
      (univ : Finset (Base t)).card_filter_add_card_filter_not (fun x => col (g t x) = 0)
  have hnot : ¬ (t ≤ Z.card ∧ t ≤ O.card) := by
    rintro ⟨hZ, hO⟩
    obtain ⟨A, hAZ, hAc⟩ := exists_subset_card_eq hZ
    obtain ⟨B, hBO, hBc⟩ := exists_subset_card_eq hO
    have hp : (A, B) ∈ vPairs t :=
      mem_product.mpr ⟨mem_baseSets_of_card hAc, mem_baseSets_of_card hBc⟩
    have hn0 := forced_ne col hcol (A.map (g t)) (v t (A, B)) 0 (v_left hp) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp (hAZ hx)).2)
    have hn1 := forced_ne col hcol (B.map (g t)) (v t (A, B)) 1 (v_right hp) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      have hn := (mem_filter.mp (hBO hx)).2
      omega)
    omega
  have hdom : ∃ (d : Fin 2) (S : Finset (Base t)), S.card = 2 * t ∧
      ∀ x ∈ S, col (g t x) = d := by
    by_cases hZ : t ≤ Z.card
    · have hOc : O.card < t := by omega
      obtain ⟨S, hSZ, hSc⟩ := exists_subset_card_eq (show 2 * t ≤ Z.card by omega)
      exact ⟨0, S, hSc, fun x hx => (mem_filter.mp (hSZ hx)).2⟩
    · obtain ⟨S, hSO, hSc⟩ := exists_subset_card_eq (show 2 * t ≤ O.card by omega)
      refine ⟨1, S, hSc, ?_⟩
      intro x hx
      have hn := (mem_filter.mp (hSO hx)).2
      omega
  obtain ⟨d, S, hSc, hSmono⟩ := hdom
  let P := (S.powersetCard t).image (fun A => (A, A))
  have hPc : P.card = (2 * t).choose t := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_powersetCard, hSc]
  have hlarge : t ≤ P.card := by
    have hh := Nat.choose_le_choose t (show t + 1 ≤ 2 * t by omega)
    rw [Nat.choose_succ_self_right] at hh
    omega
  obtain ⟨R, hRP, hRc⟩ := exists_subset_card_eq hlarge
  have hPv : P ⊆ vPairs t := by
    intro p hp
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
    have hAc := (mem_powersetCard.mp hA).2
    exact mem_product.mpr ⟨mem_baseSets_of_card hAc, mem_baseSets_of_card hAc⟩
  have hPcolor : ∀ p ∈ P, col (v t p) ≠ d := by
    intro p hp
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
    have hAS := (mem_powersetCard.mp hA).1
    apply forced_ne col hcol (A.map (g t)) (v t (A, A)) d
      (v_left (hPv (mem_image.mpr ⟨A, hA, rfl⟩)))
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact hSmono a (hAS ha)
  obtain ⟨Q, hQS, hQc⟩ := exists_subset_card_eq (show t ≤ S.card by omega)
  have hpw : (Q, R) ∈ wPairs t :=
    mem_product.mpr ⟨mem_baseSets_of_card hQc, mem_powersetCard.mpr ⟨hRP.trans hPv, hRc⟩⟩
  have hwd := forced_ne col hcol (Q.map (g t)) (w t (Q, R)) d (w_left hpw) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact hSmono a (hQS ha))
  have hww := forced_ne col hcol (R.map (v t)) (w t (Q, R))
    (col (w t (Q, R))) (w_right hpw) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
      have hn := hPcolor p (hRP hp)
      omega)
  exact hww rfl

def level (t : ℕ) : Vertex t → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

def rootEdges (t : ℕ) : Vertex t → Finset (Finset (Vertex t))
  | Sum.inl _ => ∅
  | Sum.inr (Sum.inl p) =>
    {insert (v t p) (p.1.map (g t)), insert (v t p) (p.2.map (g t))}
  | Sum.inr (Sum.inr p) =>
    {insert (w t p) (p.1.map (g t)), insert (w t p) (p.2.map (v t))}

theorem rootEdges_card (t : ℕ) (x : Vertex t) : (rootEdges t x).card ≤ 2 := by
  rcases x with x | (x | x)
  · simp [rootEdges]
  all_goals
    dsimp [rootEdges]
    exact (card_insert_le _ _).trans (by simp)

theorem edge_root (t : ℕ) (ht : 0 < t) {A : Finset (Vertex t)} (hA : A ∈ family t) :
    ∃ r ∈ A, A ∈ rootEdges t r ∧ ∃ y ∈ A, level t y < level t r := by
  simp only [family, mem_union, mem_biUnion, mem_insert, mem_singleton] at hA
  rcases hA with ⟨p, hp, rfl | rfl⟩ | ⟨p, hp, rfl | rfl⟩
  · have hc : p.1.card = t := baseSets_card (mem_product.mp hp).1
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < p.1.card by omega)
    refine ⟨v t p, by simp, ?_, g t b, ?_, ?_⟩
    · simp [rootEdges, v]
    · exact mem_insert_of_mem (mem_map.mpr ⟨b, hb, rfl⟩)
    · simp [level, v, g]
  · have hc : p.2.card = t := baseSets_card (mem_product.mp hp).2
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < p.2.card by omega)
    refine ⟨v t p, by simp, ?_, g t b, ?_, ?_⟩
    · simp [rootEdges, v]
    · exact mem_insert_of_mem (mem_map.mpr ⟨b, hb, rfl⟩)
    · simp [level, v, g]
  · have hc : p.1.card = t := baseSets_card (mem_product.mp hp).1
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < p.1.card by omega)
    refine ⟨w t p, by simp, ?_, g t b, ?_, ?_⟩
    · simp [rootEdges, w]
    · exact mem_insert_of_mem (mem_map.mpr ⟨b, hb, rfl⟩)
    · simp [level, w, g]
  · have hc : p.2.card = t := (mem_powersetCard.mp (mem_product.mp hp).2).2
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < p.2.card by omega)
    refine ⟨w t p, by simp, ?_, v t b, ?_, ?_⟩
    · simp [rootEdges, w]
    · exact mem_insert_of_mem (mem_map.mpr ⟨b, hb, rfl⟩)
    · simp [level, w, v]

theorem family_strict_density (t : ℕ) (ht : 0 < t) (X : Finset (Vertex t))
    (hX : X.Nonempty) : ((family t).hypergraphInduce X).card < 2 * X.card := by
  obtain ⟨x, hx, hmin⟩ := X.exists_min_image (level t) hX
  have hcover : (family t).hypergraphInduce X ⊆ (X.erase x).biUnion (rootEdges t) := by
    intro A hA
    obtain ⟨hAF, hAX⟩ := mem_filter.mp hA
    obtain ⟨r, hrA, hAr, y, hyA, hyr⟩ := edge_root t ht hAF
    have hrX := hAX hrA
    have hyX := hAX hyA
    have hne : r ≠ x := by
      intro he
      have hm := hmin y hyX
      rw [he] at hyr
      omega
    exact mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨hne, hrX⟩, hAr⟩
  have hcount : ((family t).hypergraphInduce X).card ≤ 2 * (X.erase x).card := by
    calc
      _ ≤ ((X.erase x).biUnion (rootEdges t)).card := card_le_card hcover
      _ ≤ ∑ r ∈ X.erase x, (rootEdges t r).card := card_biUnion_le
      _ ≤ ∑ r ∈ X.erase x, 2 := sum_le_sum (fun r _ => rootEdges_card t r)
      _ = _ := by simp [Nat.mul_comm]
  rw [card_erase_of_mem hx] at hcount
  have hpos := card_pos.mpr hX
  omega

theorem op_pullback_propertyB {α : Type*} [DecidableEq α]
    (e : α ↪ ℕ) (F : Finset (Finset α))
    (h : (F.image (fun A => A.map e)).HasPropertyB) : F.HasPropertyB := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x => f (e x), ?_⟩
  intro A hA
  obtain ⟨x, hx, y, hy, hne⟩ := hf (A.map e) (mem_image.mpr ⟨A, hA, rfl⟩)
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  exact ⟨a, ha, b, hb, hne⟩

theorem op_induce_map {α : Type*} [DecidableEq α]
    (e : α ↪ ℕ) (F : Finset (Finset α)) (X : Finset ℕ) :
    (F.image (fun A => A.map e)).hypergraphInduce X =
      (F.hypergraphInduce (X.preimage e e.injective.injOn)).image (fun A => A.map e) := by
  ext A
  simp only [hypergraphInduce, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨B, hBF, rfl⟩, hBX⟩
    refine ⟨B, ⟨hBF, ?_⟩, rfl⟩
    intro b hb
    exact mem_preimage.mpr (hBX (mem_map.mpr ⟨b, hb, rfl⟩))
  · rintro ⟨B, ⟨hBF, hBX⟩, rfl⟩
    refine ⟨⟨B, hBF, rfl⟩, ?_⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    exact mem_preimage.mp (hBX ha)

theorem op_map_strict_density {α : Type*} [DecidableEq α]
    (e : α ↪ ℕ) (F : Finset (Finset α))
    (hne : ∀ A ∈ F, A.Nonempty)
    (hd : ∀ Y : Finset α, Y.Nonempty → (F.hypergraphInduce Y).card < 2 * Y.card)
    (X : Finset ℕ) (hX : X.Nonempty) :
    ((F.image (fun A => A.map e)).hypergraphInduce X).card < 2 * X.card := by
  classical
  rw [op_induce_map]
  let Y := X.preimage e e.injective.injOn
  change ((F.hypergraphInduce Y).image (fun A => A.map e)).card < 2 * X.card
  by_cases hY : Y.Nonempty
  · have hcard : Y.card ≤ X.card := by
      dsimp [Y]
      rw [card_preimage]
      exact card_le_card (filter_subset _ _)
    exact card_image_le.trans_lt ((hd Y hY).trans_le (Nat.mul_le_mul_left 2 hcard))
  · have hYe : Y = ∅ := not_nonempty_iff_eq_empty.mp hY
    have he : F.hypergraphInduce Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨hAF, hAY⟩ := mem_filter.mp hA
      have hAe : A = ∅ := subset_empty.mp (hYe ▸ hAY)
      exact (hne A hAF).ne_empty hAe
    rw [he]
    simp only [image_empty, card_empty]
    have hp := card_pos.mpr hX
    omega

end OpenProofs.Lib.PropertyBCounterexample

