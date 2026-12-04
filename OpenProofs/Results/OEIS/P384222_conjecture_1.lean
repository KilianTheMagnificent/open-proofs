import FormalConjectures.OEIS.«384222»
import Mathlib.Data.List.SplitBy

/-!
# `OeisA384222.conjecture_1`

Upstream: `OeisA384222.conjecture_1` (category research solved), `FormalConjectures/OEIS/384222.lean` line 81.
Proof idea: Every block in `denseSublists n` is nonempty by `List.ne_nil_of_mem_splitBy`, giving
positivity of every entry in `row n`. Flattening `denseSublists n` recovers `divisorList n`, which
is strictly increasing (hence duplicate-free) and has `n.divisors` as its underlying finset, so
`(row n).sum = n.divisors.card`. For palindromicity, the involution `d ↦ n / d` reverses
`divisorList n` and preserves the splitting predicate `d' ≤ 2 * d` in reverse order on divisors of
`n`, so by `List.splitBy_eq_iff` mapping each block `B` to `(B.map (n / ·)).reverse` and reversing
the list of blocks leaves `denseSublists n` unchanged; taking block lengths yields
`(row n).reverse = row n`.
-/

open OeisA384222

namespace OpenProofs.OeisA384222

private lemma o384222c1_mem_divisorList {n d : ℕ} (hn : 0 < n) :
    d ∈ divisorList n ↔ d ∣ n := by
  unfold divisorList
  simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hd
    have hle := Nat.le_of_dvd hn hd
    have hpos := Nat.pos_of_dvd_of_pos hd hn
    exact ⟨⟨hpos, by omega⟩, hd⟩

private lemma o384222c1_pairwise_lt_range' (s k : ℕ) :
    (List.range' s k).Pairwise (· < ·) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (s + 1)⟩
    rw [List.mem_range'_1] at hy
    omega

private lemma o384222c1_divisorList_pairwise (n : ℕ) :
    (divisorList n).Pairwise (· < ·) :=
  (o384222c1_pairwise_lt_range' 1 n).filter _

private lemma o384222c1_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have : b ∈ ([] : List ℕ) := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List ℕ) := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha : a = b ∨ b < a := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (h₂.1 a h)
      have hb : b = a ∨ a < b := by
        rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (h₁.1 b h)
      have hab : a = b := by omega
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxt₂
        · have := h₁.1 _ hx; omega
        · exact hxt₂
      · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxt₁
        · have := h₂.1 _ hx; omega
        · exact hxt₁

private lemma o384222c1_div_lt_div {n d₁ d₂ : ℕ} (hn : 0 < n)
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂) :
    n / d₂ < n / d₁ := by
  have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁
  have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂
  have hq2 : 0 < n / d₂ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd₂) hn
  by_contra h
  have hle : n / d₁ ≤ n / d₂ := Nat.le_of_not_lt h
  have : d₁ * (n / d₁) < d₂ * (n / d₂) := by
    calc d₁ * (n / d₁) ≤ d₁ * (n / d₂) := Nat.mul_le_mul_left d₁ hle
      _ < d₂ * (n / d₂) := Nat.mul_lt_mul_of_pos_right hlt hq2
  omega

private lemma o384222c1_divisorList_map_div_reverse {n : ℕ} (hn : 0 < n) :
    ((divisorList n).map (n / ·)).reverse = divisorList n := by
  refine o384222c1_eq_of_pairwise_lt_of_mem_iff ?_ (o384222c1_divisorList_pairwise n) ?_
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact (o384222c1_divisorList_pairwise n).imp_of_mem fun {d₁ d₂} h₁ h₂ hlt =>
      o384222c1_div_lt_div hn ((o384222c1_mem_divisorList hn).mp h₁)
        ((o384222c1_mem_divisorList hn).mp h₂) hlt
  · intro x
    simp only [List.mem_reverse, List.mem_map, o384222c1_mem_divisorList hn]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact Nat.div_dvd_of_dvd hd
    · intro hx
      exact ⟨n / x, Nat.div_dvd_of_dvd hx, Nat.div_div_self hx hn.ne'⟩

private lemma o384222c1_rel_div_iff {n d d' : ℕ} (hn : 0 < n)
    (hd : d ∣ n) (hd' : d' ∣ n) :
    decide (n / d ≤ 2 * (n / d')) = decide (d' ≤ 2 * d) := by
  have hiff : n / d ≤ 2 * (n / d') ↔ d' ≤ 2 * d := by
    have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd
    have h2 : d' * (n / d') = n := Nat.mul_div_cancel' hd'
    have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd' hn
    have hq_pos : 0 < n / d := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hn
    constructor
    · intro hle
      refine Nat.le_of_mul_le_mul_left ?_ hq_pos
      calc (n / d) * d' ≤ (2 * (n / d')) * d' := Nat.mul_le_mul_right d' hle
        _ = 2 * (d' * (n / d')) := by ring
        _ = 2 * (d * (n / d)) := by rw [h2, h1]
        _ = (n / d) * (2 * d) := by ring
    · intro hle
      refine Nat.le_of_mul_le_mul_right ?_ hd'_pos
      calc (n / d) * d' ≤ (n / d) * (2 * d) := Nat.mul_le_mul_left (n / d) hle
        _ = 2 * (d * (n / d)) := by ring
        _ = 2 * (d' * (n / d')) := by rw [h1, h2]
        _ = (2 * (n / d')) * d' := by ring
  simp [hiff]

private lemma o384222c1_isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (h : l.IsChain R) (himp : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b t' =>
      rw [List.isChain_cons_cons] at h ⊢
      refine ⟨himp a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self) h.1, ?_⟩
      exact ih h.2 fun x hx y hy =>
        himp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)

private lemma o384222c1_isChain_map {α β : Type*} {R : β → β → Prop} {f : α → β} {l : List α}
    (h : l.IsChain fun a b => R (f a) (f b)) : (l.map f).IsChain R := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton (f a)
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨h.1, ih h.2⟩

private lemma o384222c1_denseSublists_symm {n : ℕ} (hn : 0 < n) :
    ((denseSublists n).map fun B => (B.map (n / ·)).reverse).reverse = denseSublists n := by
  let r : ℕ → ℕ → Bool := fun d d' => decide (d' ≤ 2 * d)
  let g : List ℕ → List ℕ := fun B => (B.map (n / ·)).reverse
  have h_mem_dvd : ∀ B ∈ denseSublists n, ∀ d ∈ B, d ∣ n := by
    intro B hB d hd
    have hmem : d ∈ divisorList n := by
      rw [← List.flatten_splitBy r (divisorList n)]
      exact List.mem_flatten.mpr ⟨B, hB, hd⟩
    exact (o384222c1_mem_divisorList hn).mp hmem
  symm
  change (divisorList n).splitBy r = ((denseSublists n).map g).reverse
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmap : (denseSublists n).map g =
        ((denseSublists n).map (List.map (n / ·))).map List.reverse := by
      rw [List.map_map]
      rfl
    rw [hmap, ← List.reverse_flatten, ← List.map_flatten]
    change divisorList n = (((divisorList n).splitBy r).flatten.map (n / ·)).reverse
    rw [List.flatten_splitBy, o384222c1_divisorList_map_div_reverse hn]
  · intro hnil
    simp only [g, List.mem_reverse, List.mem_map] at hnil
    obtain ⟨B, hB, hBeq⟩ := hnil
    have hBnil : B = [] := by simpa using hBeq
    subst hBnil
    exact List.nil_notMem_splitBy r (divisorList n) hB
  · intro C hC
    simp only [g, List.mem_reverse, List.mem_map] at hC
    obtain ⟨B, hB, rfl⟩ := hC
    apply List.isChain_reverse.mpr
    apply o384222c1_isChain_map
    refine o384222c1_isChain_imp_of_mem (List.isChain_of_mem_splitBy hB) fun x hx y hy hxy => ?_
    rw [show r (n / y) (n / x) = r x y from
      o384222c1_rel_div_iff hn (h_mem_dvd B hB x hx) (h_mem_dvd B hB y hy)]
    exact hxy
  · apply List.isChain_reverse.mpr
    apply o384222c1_isChain_map
    refine o384222c1_isChain_imp_of_mem
      (List.isChain_getLast_head_splitBy r (divisorList n)) fun A hA B hB hAB => ?_
    obtain ⟨hAne, hBne, hgap⟩ := hAB
    have hgA : g A ≠ [] := by simp [g, hAne]
    have hgB : g B ≠ [] := by simp [g, hBne]
    refine ⟨hgB, hgA, ?_⟩
    have hlast : (g B).getLast hgB = n / B.head hBne := by
      simp [g, List.getLast_reverse, List.head_map]
    have hhead : (g A).head hgA = n / A.getLast hAne := by
      simp [g, List.head_reverse, List.getLast_map]
    rw [hlast, hhead]
    rw [show r (n / B.head hBne) (n / A.getLast hAne) = r (A.getLast hAne) (B.head hBne) from
      o384222c1_rel_div_iff hn (h_mem_dvd A hA _ (List.getLast_mem hAne))
        (h_mem_dvd B hB _ (List.head_mem hBne))]
    exact hgap

theorem conjecture_1 (n : ℕ) (hn : 0 < n) :
    (∀ k ∈ row n, 0 < k) ∧ (row n).sum = n.divisors.card ∧ (row n).reverse = row n := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold row at hk
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hk
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem_splitBy hB)
  · unfold row denseSublists
    rw [← List.length_flatten, List.flatten_splitBy]
    have hnodup : (divisorList n).Nodup :=
      (o384222c1_divisorList_pairwise n).imp fun h => Nat.ne_of_lt h
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext d
    simp only [List.mem_toFinset, Nat.mem_divisors]
    exact ⟨fun h => ⟨(o384222c1_mem_divisorList hn).mp h, hn.ne'⟩,
      fun h => (o384222c1_mem_divisorList hn).mpr h.1⟩
  · have hsym := congrArg (List.map List.length) (o384222c1_denseSublists_symm hn)
    simpa [row, List.map_reverse, Function.comp_def] using hsym

end OpenProofs.OeisA384222
