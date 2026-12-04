import FormalConjectures.ErdosProblems.«58»

/-!
# `OpenProofs.Lib.Erdos58Aux`

Reusable list-walk, path, cycle, De Bruijn–Erdős compactness, minimal non-colorable induced
subgraph, sumset/difference-set (`e58_miracle_lemma`), ear-Menger, and odd-parity ear lemmas
supporting `Erdos58.erdos_58` (Gyárfás 1992).
-/

open Erdos58

namespace OpenProofs.Lib

-- ============================================================================
-- Section A: List-based walks, simple paths, slices, cycles, and parity coloring
-- ============================================================================

def e58_isWalk {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  1 ≤ l.length ∧ ∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]

def e58_isPath {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  e58_isWalk G l ∧ l.Nodup

def e58_isClosedWalk {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  e58_isWalk G l ∧ ∀ (h : 0 < l.length), G.Adj l[l.length - 1] l[0]

def e58_seg {V : Type*} (l : List V) (a b : ℕ) : List V :=
  (l.drop a).take (b - a)

theorem e58_getElem_eq {V : Type*} (l : List V) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

theorem e58_getElem_inj {V : Type*} {l : List V} (h : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega : j' < t.length)) h.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < t.length)) h.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih h.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem e58_exists_dup_of_not_nodup {V : Type*} {l : List V} (h : ¬ l.Nodup) :
    ∃ i j, i < j ∧ ∃ (hi : i < l.length) (hj : j < l.length), l[i] = l[j] := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a t ih =>
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
      exact ⟨0, k + 1, by omega, by simp, by simp; omega, by simpa using hka.symm⟩
    · have hnt : ¬ t.Nodup := fun ht => h ⟨ha, ht⟩
      obtain ⟨i, j, hij, hi, hj, heq⟩ := ih hnt
      exact ⟨i + 1, j + 1, by omega, by simp; omega, by simp; omega, by simpa using heq⟩

theorem e58_mem_tail_of_nodup {V : Type*} {l : List V} (h : l.Nodup)
    (hlen : 0 < l.length) {x : V} : x ∈ l.tail ↔ x ∈ l ∧ x ≠ l[0] := by
  cases l with
  | nil => simp at hlen
  | cons a t =>
    rw [List.nodup_cons] at h
    simp only [List.tail_cons, List.mem_cons, List.getElem_cons_zero]
    constructor
    · intro hx
      exact ⟨Or.inr hx, fun heq => h.1 (heq ▸ hx)⟩
    · rintro ⟨rfl | hx, hne⟩
      · exact absurd rfl hne
      · exact hx

theorem e58_seg_length {V : Type*} (l : List V) {a b : ℕ} (hb : b ≤ l.length) :
    (e58_seg l a b).length = b - a := by
  simp only [e58_seg, List.length_take, List.length_drop]
  omega

theorem e58_seg_getElem {V : Type*} (l : List V) {a b i : ℕ}
    (hi : i < (e58_seg l a b).length) :
    (e58_seg l a b)[i] = l[a + i]'(by
      simp only [e58_seg, List.length_take, List.length_drop] at hi; omega) := by
  simp only [e58_seg, List.getElem_take, List.getElem_drop]

theorem e58_seg_mem {V : Type*} (l : List V) {a b : ℕ} (hb : b ≤ l.length) {x : V} :
    x ∈ e58_seg l a b ↔ ∃ i, a ≤ i ∧ ∃ (_ : i < b), l[i]'(by omega) = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hkx⟩
    have hlen : (e58_seg l a b).length = b - a := e58_seg_length l hb
    refine ⟨a + k, by omega, by omega, ?_⟩
    rw [e58_seg_getElem] at hkx
    exact hkx
  · rintro ⟨i, hai, hib, hix⟩
    have hlen : (e58_seg l a b).length = b - a := e58_seg_length l hb
    refine ⟨i - a, by omega, ?_⟩
    rw [e58_seg_getElem, e58_getElem_eq l (by omega) (by omega) (show a + (i - a) = i by omega)]
    exact hix

theorem e58_seg_mem_orig {V : Type*} {l : List V} {a b : ℕ} {x : V}
    (hx : x ∈ e58_seg l a b) : x ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem e58_seg_nodup {V : Type*} {l : List V} (h : l.Nodup) (a b : ℕ) :
    (e58_seg l a b).Nodup :=
  h.drop.take

theorem e58_seg_isWalk {V : Type*} {G : SimpleGraph V} {l : List V}
    (hw : e58_isWalk G l) {a b : ℕ} (hab : a < b) (hb : b ≤ l.length) :
    e58_isWalk G (e58_seg l a b) := by
  have hlen : (e58_seg l a b).length = b - a := e58_seg_length l hb
  refine ⟨by omega, fun i hi => ?_⟩
  rw [e58_seg_getElem, e58_seg_getElem,
    e58_getElem_eq l (by omega) (by omega) (show a + (i + 1) = (a + i) + 1 by omega)]
  exact hw.2 (a + i) (by omega)

theorem e58_seg_isPath {V : Type*} {G : SimpleGraph V} {l : List V}
    (hp : e58_isPath G l) {a b : ℕ} (hab : a < b) (hb : b ≤ l.length) :
    e58_isPath G (e58_seg l a b) :=
  ⟨e58_seg_isWalk hp.1 hab hb, e58_seg_nodup hp.2 a b⟩

theorem e58_isWalk_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    e58_isWalk G [v] :=
  ⟨by simp, fun i hi => by simp at hi⟩

theorem e58_isPath_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    e58_isPath G [v] :=
  ⟨e58_isWalk_singleton G v, List.nodup_singleton v⟩

theorem e58_isWalk_tail {V : Type*} {G : SimpleGraph V} {l : List V}
    (hw : e58_isWalk G l) (h2 : 2 ≤ l.length) : e58_isWalk G l.tail := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.length_tail] at hi
  rw [List.getElem_tail, List.getElem_tail]
  exact hw.2 (i + 1) (by omega)

theorem e58_isWalk_reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (hw : e58_isWalk G l) : e58_isWalk G l.reverse := by
  refine ⟨by simp [hw.1], fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h := hw.2 (l.length - 1 - (i + 1)) (by omega)
  rw [e58_getElem_eq l _ _ (show l.length - 1 - (i + 1) + 1 = l.length - 1 - i by omega)] at h
  exact h.symm

theorem e58_isPath_reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (hp : e58_isPath G l) : e58_isPath G l.reverse :=
  ⟨e58_isWalk_reverse hp.1, List.nodup_reverse.mpr hp.2⟩

theorem e58_isWalk_append {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : e58_isWalk G l₁) (h₂ : e58_isWalk G l₂)
    (hadj : G.Adj (l₁[l₁.length - 1]'(by have := h₁.1; omega))
      (l₂[0]'(by have := h₂.1; omega))) :
    e58_isWalk G (l₁ ++ l₂) := by
  have h1 := h₁.1
  have h2 := h₂.1
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h₁.2 i hlt
  · by_cases heq : i + 1 = l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      rw [e58_getElem_eq l₁ (by omega) (by omega) (show i = l₁.length - 1 by omega),
        e58_getElem_eq l₂ (by omega) (by omega) (show i + 1 - l₁.length = 0 by omega)]
      exact hadj
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      rw [e58_getElem_eq l₂ (by omega) (by omega) (show i + 1 - l₁.length = (i - l₁.length) + 1 by omega)]
      exact h₂.2 (i - l₁.length) (by omega)

theorem e58_isPath_append {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : e58_isPath G l₁) (h₂ : e58_isPath G l₂)
    (hadj : G.Adj (l₁[l₁.length - 1]'(by have := h₁.1.1; omega))
      (l₂[0]'(by have := h₂.1.1; omega)))
    (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    e58_isPath G (l₁ ++ l₂) :=
  ⟨e58_isWalk_append h₁.1 h₂.1 hadj,
    List.nodup_append.mpr ⟨h₁.2, h₂.2, fun a ha _ hb hab => hdisj a ha (hab ▸ hb)⟩⟩

theorem e58_append_getElem_zero {V : Type*} (l₁ l₂ : List V) (h1 : 0 < l₁.length) :
    (l₁ ++ l₂)[0]'(by simp; omega) = l₁[0] :=
  List.getElem_append_left h1

theorem e58_append_getElem_last {V : Type*} (l₁ l₂ : List V) (h2 : 0 < l₂.length) :
    (l₁ ++ l₂)[(l₁ ++ l₂).length - 1]'(by simp; omega) = l₂[l₂.length - 1] := by
  rw [List.getElem_append_right (by simp; omega)]
  exact e58_getElem_eq l₂ _ _ (by simp; omega)

theorem e58_isWalk_append_eq {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : e58_isWalk G l₁) (h₂ : e58_isWalk G l₂)
    (heq : l₁[l₁.length - 1]'(by have := h₁.1; omega) = l₂[0]'(by have := h₂.1; omega)) :
    e58_isWalk G (l₁ ++ l₂.tail) := by
  by_cases h21 : l₂.length = 1
  · have ht : l₂.tail = [] := List.eq_nil_of_length_eq_zero (by simp [h21])
    simpa [ht] using h₁
  · have h22 : 2 ≤ l₂.length := by have := h₂.1; omega
    refine e58_isWalk_append h₁ (e58_isWalk_tail h₂ h22) ?_
    rw [List.getElem_tail, heq]
    exact h₂.2 0 (by omega)

theorem e58_isPath_append_eq {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : e58_isPath G l₁) (h₂ : e58_isPath G l₂)
    (heq : l₁[l₁.length - 1]'(by have := h₁.1.1; omega) = l₂[0]'(by have := h₂.1.1; omega))
    (hinter : ∀ x, x ∈ l₁ → x ∈ l₂ → x = l₂[0]'(by have := h₂.1.1; omega)) :
    e58_isPath G (l₁ ++ l₂.tail) := by
  refine ⟨e58_isWalk_append_eq h₁.1 h₂.1 heq, List.nodup_append.mpr ⟨h₁.2, h₂.2.tail, ?_⟩⟩
  intro a ha b hb hab
  subst hab
  rw [e58_mem_tail_of_nodup h₂.2 (by have := h₂.1.1; omega)] at hb
  exact hb.2 (hinter a ha hb.1)

theorem e58_append_tail_length {V : Type*} (l₁ l₂ : List V) (h2 : 1 ≤ l₂.length) :
    (l₁ ++ l₂.tail).length = l₁.length + l₂.length - 1 := by
  simp only [List.length_append, List.length_tail]
  omega

theorem e58_append_tail_getElem_last {V : Type*} (l₁ l₂ : List V)
    (h1 : 1 ≤ l₁.length) (h2 : 1 ≤ l₂.length)
    (heq : l₁[l₁.length - 1] = l₂[0]) :
    (l₁ ++ l₂.tail)[(l₁ ++ l₂.tail).length - 1]'(by simp; omega) = l₂[l₂.length - 1] := by
  by_cases h21 : l₂.length = 1
  · have ht : l₂.tail = [] := List.eq_nil_of_length_eq_zero (by simp [h21])
    simp only [ht, List.append_nil]
    rw [heq]
    exact e58_getElem_eq l₂ _ _ (by omega)
  · rw [e58_append_getElem_last l₁ l₂.tail (by simp; omega), List.getElem_tail]
    exact e58_getElem_eq l₂ _ _ (by simp; omega)

theorem e58_append_tail_mem {V : Type*} {l₁ l₂ : List V}
    (h1 : 1 ≤ l₁.length) (h2 : 1 ≤ l₂.length) (hnd : l₂.Nodup)
    (heq : l₁[l₁.length - 1] = l₂[0]) {x : V} :
    x ∈ l₁ ++ l₂.tail ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  rw [List.mem_append, e58_mem_tail_of_nodup hnd (by omega)]
  constructor
  · rintro (hx | ⟨hx, _⟩)
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl hx
    · by_cases hx0 : x = l₂[0]
      · exact Or.inl (hx0 ▸ heq ▸ List.getElem_mem (by omega))
      · exact Or.inr ⟨hx, hx0⟩

theorem e58_support_getElem_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support[0]'(by simp) = u := by
  cases p <;> simp

theorem e58_support_getElem_last {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support[p.support.length - 1]'(by simp) = v := by
  induction p with
  | nil => simp
  | cons _ q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.length_cons, Nat.add_sub_cancel]
    have hpos : 0 < q.support.length := by simp
    rw [e58_getElem_eq _ (by simp) (by rw [List.length_cons]; omega)
        (show q.support.length = (q.support.length - 1) + 1 by omega),
      List.getElem_cons_succ]
    exact ih

theorem e58_isWalk_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : e58_isWalk G p.support := by
  induction p with
  | nil => exact e58_isWalk_singleton G _
  | cons h q ih =>
    refine ⟨by simp, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [e58_support_getElem_zero q]
      exact h
    | succ i' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih.2 i' (by simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi; omega)

theorem e58_exists_walk_of_list {V : Type*} {G : SimpleGraph V} (l : List V)
    (hw : e58_isWalk G l) :
    ∃ q : G.Walk (l[0]'(by have := hw.1; omega)) (l[l.length - 1]'(by have := hw.1; omega)),
      q.support = l ∧ q.length = l.length - 1 := by
  induction l with
  | nil => have := hw.1; simp at this
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
    | cons b t =>
      have hadj : G.Adj a b := hw.2 0 (by simp)
      have hwt : e58_isWalk G (b :: t) := ⟨by simp, fun i hi => by
        have h := hw.2 (i + 1) (by simp at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h⟩
      obtain ⟨q, hsupp, hlen⟩ := ih hwt
      have hlast : (b :: t)[(b :: t).length - 1]'(by simp) =
          (a :: b :: t)[(a :: b :: t).length - 1]'(by simp) := by
        simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
      refine ⟨SimpleGraph.Walk.cons hadj (q.copy rfl hlast), ?_, ?_⟩
      · simp [hsupp]
      · simp [hlen]

theorem e58_cycle_of_list {V : Type*} {G : SimpleGraph V} {l : List V}
    (hp : e58_isPath G l) (h3 : 3 ≤ l.length)
    (hclose : G.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega))) :
    l.length ∈ G.cycleLengths := by
  obtain ⟨q, hsupp, hlen⟩ := e58_exists_walk_of_list l hp.1
  let w : G.Walk (l[l.length - 1]'(by omega)) (l[l.length - 1]'(by omega)) :=
    SimpleGraph.Walk.cons hclose q
  have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hsupp.symm ▸ hp.2)
  have hwlen : w.length = l.length := by simp [w, hlen]; omega
  have hwcyc : w.IsCycle :=
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [w] using hqpath, by omega⟩
  exact ⟨l[l.length - 1]'(by omega), w, hwcyc, hwlen⟩

theorem e58_closed_walk_of_two_walks {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : e58_isWalk G l₁) (h₂ : e58_isWalk G l₂)
    (h1 : 2 ≤ l₁.length) (h2 : 2 ≤ l₂.length)
    (hs : l₁[l₁.length - 1]'(by omega) = l₂[0]'(by omega))
    (he : l₂[l₂.length - 1]'(by omega) = l₁[0]'(by omega)) :
    let c := e58_seg l₁ 0 (l₁.length - 1) ++ e58_seg l₂ 0 (l₂.length - 1)
    e58_isClosedWalk G c ∧ c.length = (l₁.length - 1) + (l₂.length - 1) ∧
      ∀ x ∈ c, x ∈ l₁ ∨ x ∈ l₂ := by
  set s₁ := e58_seg l₁ 0 (l₁.length - 1)
  set s₂ := e58_seg l₂ 0 (l₂.length - 1)
  have hs₁_len : s₁.length = l₁.length - 1 := e58_seg_length l₁ (by omega)
  have hs₂_len : s₂.length = l₂.length - 1 := e58_seg_length l₂ (by omega)
  have hs₁_w : e58_isWalk G s₁ := e58_seg_isWalk h₁ (by omega) (by omega)
  have hs₂_w : e58_isWalk G s₂ := e58_seg_isWalk h₂ (by omega) (by omega)
  have hjoin : G.Adj (s₁[s₁.length - 1]'(by omega)) (s₂[0]'(by omega)) := by
    rw [e58_seg_getElem, e58_seg_getElem,
      e58_getElem_eq l₁ (by omega) (by omega) (show 0 + (s₁.length - 1) = l₁.length - 2 by omega),
      e58_getElem_eq l₂ (by omega) (by omega) (show 0 + 0 = 0 by omega), ← hs]
    simpa [show l₁.length - 2 + 1 = l₁.length - 1 by omega] using h₁.2 (l₁.length - 2) (by omega)
  have hclose : G.Adj (s₂[s₂.length - 1]'(by omega)) (s₁[0]'(by omega)) := by
    rw [e58_seg_getElem, e58_seg_getElem,
      e58_getElem_eq l₂ (by omega) (by omega) (show 0 + (s₂.length - 1) = l₂.length - 2 by omega),
      e58_getElem_eq l₁ (by omega) (by omega) (show 0 + 0 = 0 by omega), ← he]
    simpa [show l₂.length - 2 + 1 = l₂.length - 1 by omega] using h₂.2 (l₂.length - 2) (by omega)
  refine ⟨⟨e58_isWalk_append hs₁_w hs₂_w hjoin, fun _ => ?_⟩, ?_, ?_⟩
  · rw [e58_append_getElem_last s₁ s₂ (by omega), e58_append_getElem_zero s₁ s₂ (by omega)]
    exact hclose
  · simp [hs₁_len, hs₂_len]
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Or.inl (e58_seg_mem_orig h)
    · exact Or.inr (e58_seg_mem_orig h)

theorem e58_cycle_of_two_disj_paths {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : e58_isPath G l₁) (h₂ : e58_isPath G l₂)
    (h1 : 2 ≤ l₁.length) (h2 : 2 ≤ l₂.length)
    (hs : l₁[l₁.length - 1]'(by omega) = l₂[0]'(by omega))
    (he : l₂[l₂.length - 1]'(by omega) = l₁[0]'(by omega))
    (hinter : ∀ x, x ∈ l₁ → x ∈ l₂ →
      x = l₁[0]'(by omega) ∨ x = l₂[0]'(by omega))
    (h3 : 3 ≤ (l₁.length - 1) + (l₂.length - 1)) :
    (l₁.length - 1) + (l₂.length - 1) ∈ G.cycleLengths := by
  have hcw := e58_closed_walk_of_two_walks h₁.1 h₂.1 h1 h2 hs he
  set s₁ := e58_seg l₁ 0 (l₁.length - 1)
  set s₂ := e58_seg l₂ 0 (l₂.length - 1)
  have hnd : (s₁ ++ s₂).Nodup := by
    refine List.nodup_append.mpr ⟨e58_seg_nodup h₁.2 _ _, e58_seg_nodup h₂.2 _ _, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases hinter a (e58_seg_mem_orig ha) (e58_seg_mem_orig hb) with h0 | h0
    · obtain ⟨j, _, hj, hja⟩ := (e58_seg_mem l₂ (by omega)).mp hb
      have := e58_getElem_inj h₂.2 (by omega) (by omega) (hja.trans (h0.trans he.symm))
      omega
    · obtain ⟨i, _, hi, hia⟩ := (e58_seg_mem l₁ (by omega)).mp ha
      have := e58_getElem_inj h₁.2 (by omega) (by omega) (hia.trans (h0.trans hs.symm))
      omega
  have hmem := e58_cycle_of_list ⟨hcw.1.1, hnd⟩ (by omega) (hcw.1.2 (by omega))
  rwa [hcw.2.1] at hmem

theorem e58_odd_closed_walk_to_cycle {V : Type*} {G : SimpleGraph V} :
    ∀ n (w : List V), w.length = n → e58_isClosedWalk G w → Odd w.length →
      ∃ c : List V, e58_isPath G c ∧ e58_isClosedWalk G c ∧ 3 ≤ c.length ∧ Odd c.length ∧
        ∀ x ∈ c, x ∈ w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hwn hcw hodd
    by_cases hnd : w.Nodup
    · have hlen1 := hcw.1.1
      have hne1 : w.length ≠ 1 := by
        intro h1
        have hadj := hcw.2 (by omega)
        rw [e58_getElem_eq w (by omega) (by omega) (by omega : w.length - 1 = 0)] at hadj
        exact hadj.ne rfl
      have hne2 : w.length ≠ 2 := by
        intro h2
        rw [h2, Nat.odd_iff] at hodd
        omega
      exact ⟨w, ⟨hcw.1, hnd⟩, hcw, by omega, hodd, fun _ hx => hx⟩
    · obtain ⟨i, j, hij, hi, hj, heq⟩ := e58_exists_dup_of_not_nodup hnd
      set w₁ := e58_seg w i j
      set w₂ := e58_seg w 0 i ++ e58_seg w j w.length
      have hw₁_len : w₁.length = j - i := e58_seg_length w (by omega)
      have hw₂_len : w₂.length = i + (w.length - j) := by
        dsimp only [w₂]
        rw [List.length_append, e58_seg_length w (by omega), e58_seg_length w (le_refl _)]
        omega
      have hw₁_cw : e58_isClosedWalk G w₁ := by
        refine ⟨e58_seg_isWalk hcw.1 hij (by omega), fun _ => ?_⟩
        rw [e58_seg_getElem, e58_seg_getElem,
          e58_getElem_eq w (by omega) (by omega) (show i + (w₁.length - 1) = j - 1 by omega),
          e58_getElem_eq w (by omega) (by omega) (show i + 0 = i by omega), heq]
        have hstep := hcw.1.2 (j - 1) (by omega)
        rwa [e58_getElem_eq w (by omega) (by omega) (show j - 1 + 1 = j by omega)] at hstep
      have hw₂_cw : e58_isClosedWalk G w₂ := by
        by_cases hi0 : i = 0
        · have he : e58_seg w 0 i = [] :=
            List.eq_nil_of_length_eq_zero (by rw [e58_seg_length w (by omega)]; omega)
          have hw₂eq : w₂ = e58_seg w j w.length := by simp [w₂, he]
          rw [hw₂eq]
          refine ⟨e58_seg_isWalk hcw.1 hj (le_refl _), fun _ => ?_⟩
          have hl : (e58_seg w j w.length).length = w.length - j :=
            e58_seg_length w (le_refl w.length)
          rw [e58_seg_getElem, e58_seg_getElem,
            e58_getElem_eq w (by omega) (by omega)
              (show j + ((e58_seg w j w.length).length - 1) = w.length - 1 by omega),
            e58_getElem_eq w (by omega) (by omega) (show j + 0 = j by omega), ← heq,
            e58_getElem_eq w (by omega) (by omega) (show i = 0 by omega)]
          exact hcw.2 (by omega)
        · set a := e58_seg w 0 i
          set b := e58_seg w j w.length
          have hal : a.length = i := e58_seg_length w (by omega)
          have hbl : b.length = w.length - j := e58_seg_length w (le_refl _)
          have hjoin : G.Adj (a[a.length - 1]'(by omega)) (b[0]'(by omega)) := by
            rw [e58_seg_getElem, e58_seg_getElem,
              e58_getElem_eq w (by omega) (by omega) (show 0 + (a.length - 1) = i - 1 by omega),
              e58_getElem_eq w (by omega) (by omega) (show j + 0 = j by omega), ← heq]
            have hstep := hcw.1.2 (i - 1) (by omega)
            rwa [e58_getElem_eq w (by omega) (by omega) (show i - 1 + 1 = i by omega)] at hstep
          refine ⟨e58_isWalk_append (e58_seg_isWalk hcw.1 (by omega) (by omega))
            (e58_seg_isWalk hcw.1 hj (le_refl _)) hjoin, fun _ => ?_⟩
          rw [e58_append_getElem_last a b (by omega), e58_append_getElem_zero a b (by omega),
            e58_seg_getElem, e58_seg_getElem,
            e58_getElem_eq w _ _ (show j + (b.length - 1) = w.length - 1 by omega),
            e58_getElem_eq w _ _ (show 0 + 0 = 0 by omega)]
          exact hcw.2 (by omega)
      rw [Nat.odd_iff] at hodd
      by_cases h1odd : w₁.length % 2 = 1
      · obtain ⟨c, hcp, hccw, hc3, hcodd, hcsub⟩ :=
          ih w₁.length (by omega) w₁ rfl hw₁_cw (Nat.odd_iff.mpr h1odd)
        exact ⟨c, hcp, hccw, hc3, hcodd, fun x hx => e58_seg_mem_orig (hcsub x hx)⟩
      · have h2odd : w₂.length % 2 = 1 := by omega
        obtain ⟨c, hcp, hccw, hc3, hcodd, hcsub⟩ :=
          ih w₂.length (by omega) w₂ rfl hw₂_cw (Nat.odd_iff.mpr h2odd)
        refine ⟨c, hcp, hccw, hc3, hcodd, fun x hx => ?_⟩
        rcases List.mem_append.mp (hcsub x hx) with hm | hm
        · exact e58_seg_mem_orig hm
        · exact e58_seg_mem_orig hm

theorem e58_colorable_two_of_no_odd_cycle {V : Type*} (G : SimpleGraph V)
    (hno : G.oddCycleLengths = ∅) : G.Colorable 2 := by
  classical
  let root : V → V := fun v => (Quot.exists_rep (G.connectedComponentMk v)).choose
  have hroot_mk : ∀ v, G.connectedComponentMk (root v) = G.connectedComponentMk v :=
    fun v => (Quot.exists_rep (G.connectedComponentMk v)).choose_spec
  have hreach : ∀ v, G.Reachable (root v) v :=
    fun v => SimpleGraph.ConnectedComponent.exact (hroot_mk v)
  let wk : ∀ v, G.Walk (root v) v := fun v => Classical.choice (hreach v)
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨(wk v).length % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u v hadj hcol
  have hpar : (wk u).length % 2 = (wk v).length % 2 := congrArg Fin.val hcol
  have hmk : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound hadj.reachable
  have hreq : root u = root v := by simp only [root, hmk]
  let cw : G.Walk (root u) (root u) :=
    (wk u).append (SimpleGraph.Walk.cons hadj ((wk v).reverse.copy rfl hreq.symm))
  have hcw_len : cw.length = (wk u).length + (wk v).length + 1 := by
    simp [cw]; omega
  have hcw_tail : ∃ w : List V, e58_isClosedWalk G w ∧ w.length = cw.length := by
    cases hcw : cw with
    | nil =>
      rw [hcw, SimpleGraph.Walk.length_nil] at hcw_len
      omega
    | cons h q =>
      refine ⟨q.support, ⟨e58_isWalk_support q, fun _ => ?_⟩, by simp⟩
      rw [e58_support_getElem_last q, e58_support_getElem_zero q]
      exact h
  obtain ⟨w, hwcw, hwlen⟩ := hcw_tail
  have hwodd : Odd w.length := Nat.odd_iff.mpr (by omega)
  obtain ⟨c, hcp, hccw, hc3, hcodd, _⟩ := e58_odd_closed_walk_to_cycle w.length w rfl hwcw hwodd
  have hmem : c.length ∈ G.oddCycleLengths :=
    ⟨e58_cycle_of_list hcp hc3 (hccw.2 (by omega)), hcodd⟩
  rw [hno] at hmem
  exact Set.notMem_empty _ hmem

theorem e58_exists_shortest_path {V : Type*} {G : SimpleGraph V} {T A B : Set V}
    (hconn : (G.induce T).Connected) (hA : (A ∩ T).Nonempty) (hB : (B ∩ T).Nonempty) :
    ∃ (p : List V) (hp : e58_isPath G p),
      (∀ x ∈ p, x ∈ T) ∧
      p[0]'(by have := hp.1.1; omega) ∈ A ∧
      p[p.length - 1]'(by have := hp.1.1; omega) ∈ B ∧
      (∀ i (hi : i < p.length), p[i] ∈ A → i = 0) ∧
      (∀ i (hi : i < p.length), p[i] ∈ B → i = p.length - 1) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ (p : List V) (hw : e58_isWalk G p), p.length = n ∧
      (∀ x ∈ p, x ∈ T) ∧
      p[0]'(by have := hw.1; omega) ∈ A ∧
      p[p.length - 1]'(by have := hw.1; omega) ∈ B
  have hex : ∃ n, P n := by
    obtain ⟨a, haA, haT⟩ := hA
    obtain ⟨b, hbB, hbT⟩ := hB
    obtain ⟨q⟩ := hconn ⟨a, haT⟩ ⟨b, hbT⟩
    let l : List V := q.support.map Subtype.val
    have hwl : e58_isWalk G l := by
      have hqs := e58_isWalk_support q
      refine ⟨by simp [l], fun i hi => ?_⟩
      simp only [l, List.length_map] at hi
      simp only [l, List.getElem_map]
      exact hqs.2 i hi
    refine ⟨l.length, l, hwl, rfl, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.2
    · simp only [l, List.getElem_map]
      have := e58_support_getElem_zero q
      exact (congrArg Subtype.val this).symm ▸ haA
    · simp only [l, List.length_map, List.getElem_map]
      have := e58_support_getElem_last q
      exact (congrArg Subtype.val this).symm ▸ hbB
  let n₀ := Nat.find hex
  obtain ⟨p, hw, hpn, hpT, hp0, hplast⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < n₀ → ¬ P m := fun m hm => Nat.find_min hex hm
  have hnd : p.Nodup := by
    by_contra hnot
    obtain ⟨i, j, hij, hi, hj, heq⟩ := e58_exists_dup_of_not_nodup hnot
    set s₁ := e58_seg p 0 (i + 1)
    set s₂ := e58_seg p j p.length
    have hs₁l : s₁.length = i + 1 := e58_seg_length p (by omega)
    have hs₂l : s₂.length = p.length - j := e58_seg_length p (le_refl _)
    have hjoin : s₁[s₁.length - 1]'(by omega) = s₂[0]'(by omega) := by
      rw [e58_seg_getElem, e58_seg_getElem,
        e58_getElem_eq p _ _ (by omega : 0 + (s₁.length - 1) = i),
        e58_getElem_eq p _ _ (by omega : j + 0 = j)]
      exact heq
    set q := s₁ ++ s₂.tail
    have hqw : e58_isWalk G q :=
      e58_isWalk_append_eq (e58_seg_isWalk hw (by omega) (by omega))
        (e58_seg_isWalk hw hj (le_refl _)) hjoin
    have hql : q.length = i + 1 + (p.length - j) - 1 := by
      rw [e58_append_tail_length s₁ s₂ (by omega), hs₁l, hs₂l]
    refine hmin q.length (by omega) ⟨q, hqw, rfl, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hpT x (e58_seg_mem_orig h)
      · exact hpT x (e58_seg_mem_orig (List.mem_of_mem_tail h))
    · rw [e58_append_getElem_zero s₁ s₂.tail (by omega), e58_seg_getElem]
      simpa using hp0
    · rw [e58_append_tail_getElem_last s₁ s₂ (by omega) (by omega) hjoin, e58_seg_getElem,
        e58_getElem_eq p _ _ (by omega : j + (s₂.length - 1) = p.length - 1)]
      exact hplast
  refine ⟨p, ⟨hw, hnd⟩, hpT, hp0, hplast, ?_, ?_⟩
  · intro i hi hiA
    by_contra hi0
    set q := e58_seg p i p.length
    have hql : q.length = p.length - i := e58_seg_length p (le_refl _)
    refine hmin q.length (by omega) ⟨q, e58_seg_isWalk hw hi (le_refl _), rfl,
      fun x hx => hpT x (e58_seg_mem_orig hx), ?_, ?_⟩
    · rw [e58_seg_getElem, e58_getElem_eq p _ _ (by omega : i + 0 = i)]
      exact hiA
    · rw [e58_seg_getElem, e58_getElem_eq p _ _ (by omega : i + (q.length - 1) = p.length - 1)]
      exact hplast
  · intro i hi hiB
    by_contra hil
    set q := e58_seg p 0 (i + 1)
    have hql : q.length = i + 1 := e58_seg_length p (by omega)
    refine hmin q.length (by omega) ⟨q, e58_seg_isWalk hw (by omega) (by omega), rfl,
      fun x hx => hpT x (e58_seg_mem_orig hx), ?_, ?_⟩
    · rw [e58_seg_getElem]
      simpa using hp0
    · rw [e58_seg_getElem, e58_getElem_eq p _ _ (by omega : 0 + (q.length - 1) = i)]
      exact hiB

-- ============================================================================
-- Section B: De Bruijn–Erdős compactness and odd-cycle monotonicity
-- ============================================================================

theorem e58_debruijn_erdos_aux {V : Type*} {α : Type} [Finite α] [Nonempty α]
    [TopologicalSpace α] [DiscreteTopology α] (G : SimpleGraph V)
    (hfin : ∀ S : Finset V, Nonempty ((G.induce (S : Set V)).Coloring α)) :
    Nonempty (G.Coloring α) := by
  classical
  let U : {e : V × V // G.Adj e.1 e.2} → Set (V → α) := fun e => {c | c e.1.1 = c e.1.2}
  have hUo : ∀ e, IsOpen (U e) := fun e => by
    have heq : U e = ⋃ a : α, ((fun c : V → α => c e.1.1) ⁻¹' {a}) ∩
        ((fun c : V → α => c e.1.2) ⁻¹' {a}) := by
      ext c
      simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h => ⟨c e.1.1, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
    rw [heq]
    exact isOpen_iUnion fun a =>
      ((isOpen_discrete {a}).preimage (continuous_apply e.1.1)).inter
        ((isOpen_discrete {a}).preimage (continuous_apply e.1.2))
  by_contra hnot
  have hcov : (Set.univ : Set (V → α)) ⊆ ⋃ e, U e := by
    intro c _
    by_contra hc
    simp only [Set.mem_iUnion, not_exists, U, Set.mem_ofPred_eq] at hc
    exact hnot ⟨SimpleGraph.Coloring.mk c (fun {u v} hadj => hc ⟨(u, v), hadj⟩)⟩
  obtain ⟨t, ht⟩ := (isCompact_univ (X := V → α)).elim_finite_subcover U hUo hcov
  let S : Finset V := t.image (fun e => e.1.1) ∪ t.image (fun e => e.1.2)
  obtain ⟨cS⟩ := hfin S
  let a₀ : α := Classical.arbitrary α
  let c : V → α := fun v => if hv : v ∈ S then cS ⟨v, hv⟩ else a₀
  have hcmem := ht (Set.mem_univ c)
  simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq] at hcmem
  obtain ⟨e, het, heq⟩ := hcmem
  have h1 : e.1.1 ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ het)
  have h2 : e.1.2 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ het)
  simp only [c, dif_pos h1, dif_pos h2] at heq
  exact cS.valid (v := ⟨e.1.1, h1⟩) (w := ⟨e.1.2, h2⟩) e.2 heq

theorem e58_debruijn_erdos {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (hfin : ∀ S : Finset V, (G.induce (S : Set V)).Colorable m) :
    G.Colorable m := by
  cases m with
  | zero =>
    have hempty : IsEmpty V := ⟨fun v => by
      obtain ⟨c⟩ := hfin {v}
      exact Fin.elim0 (c ⟨v, by simp⟩)⟩
    exact ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {v} => isEmptyElim v)⟩
  | succ n =>
    exact @e58_debruijn_erdos_aux V (Fin (n + 1)) inferInstance ⟨0⟩ ⊥ ⟨rfl⟩ G hfin

theorem e58_oddCycleLengths_mono {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) :
    H.oddCycleLengths ⊆ G.oddCycleLengths := by
  rintro n ⟨⟨a, w, hw, rfl⟩, hodd⟩
  exact ⟨⟨f a, w.map f, hw.map hf, w.length_map f⟩, hodd⟩

theorem e58_oddCycleLengths_finite_of_fintype {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H.oddCycleLengths.Finite := by
  refine (Set.finite_Iic (Fintype.card W)).subset ?_
  rintro n ⟨⟨a, w, hw, rfl⟩, _⟩
  rw [Set.mem_Iic]
  cases w with
  | nil => exact absurd rfl hw.ne_nil
  | cons _ q =>
    have hnd := hw.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
    have hlt := (SimpleGraph.Walk.IsPath.mk' hnd).length_lt
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem e58_finset_card_le_oddCycleLengths {W : Type*} [Fintype W] (H : SimpleGraph W)
    (S : Finset ℕ) (hsub : ∀ n ∈ S, n ∈ H.oddCycleLengths) :
    S.card ≤ H.oddCycleLengths.ncard := by
  rw [← Set.ncard_coe_finset S]
  exact Set.ncard_le_ncard (fun n hn => hsub n (Finset.mem_coe.mp hn))
    (e58_oddCycleLengths_finite_of_fintype H)

-- ============================================================================
-- Section C: Minimal non-m-colorable finite induced subgraph
-- ============================================================================

theorem e58_exists_minimal_non_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm : 2 ≤ m) (hnc : ¬ G.Colorable m) :
    ∃ S : Finset V,
      ¬ (G.induce (S : Set V)).Colorable m ∧
      m + 1 ≤ S.card ∧
      ¬ (G.induce (S : Set V)).Colorable 2 ∧
      (∀ v : S, m ≤ (Finset.univ.filter (fun w : S => (G.induce (S : Set V)).Adj v w)).card) ∧
      (G.induce (S : Set V)).Connected ∧
      ∀ v : S, ((G.induce (S : Set V)).induce ({v}ᶜ : Set S)).Connected := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ S : Finset V, S.card = n ∧ ¬ (G.induce (S : Set V)).Colorable m
  have hex : ∃ n, P n := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, fun hc => hnc ?_⟩
    exact hc.of_hom ⟨fun v => ⟨v, by simp⟩, fun h => h⟩
  obtain ⟨S, hScard, hSnc⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset V, T.card < S.card → (G.induce (T : Set V)).Colorable m := by
    intro T hT
    by_contra hTnc
    exact Nat.find_min hex (hScard ▸ hT) ⟨T, rfl, hTnc⟩
  let H := G.induce (S : Set V)
  have hsub_col : ∀ A : Finset S, A.card < S.card → (H.induce (A : Set S)).Colorable m := by
    intro A hA
    let A' : Finset V := A.image Subtype.val
    have hA'card : A'.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hc' := hmin A' (hA'card ▸ hA)
    exact hc'.of_hom ⟨fun x => ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩, fun h => h⟩
  have hcard_ge : m + 1 ≤ S.card := by
    by_contra hlt
    have hc : H.Colorable (Fintype.card S) := H.colorable_of_fintype
    rw [Fintype.card_coe] at hc
    exact hSnc (hc.mono (by omega))
  have hnc2 : ¬ H.Colorable 2 := fun h2 => hSnc (h2.mono hm)
  have hdeg : ∀ v : S, m ≤ (Finset.univ.filter (fun w : S => H.Adj v w)).card := by
    intro v
    by_contra hlt
    let A : Finset S := Finset.univ.erase v
    have hAcard : A.card < S.card := by
      have : A.card = Fintype.card S - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      rw [Fintype.card_coe] at this; omega
    obtain ⟨cA⟩ := hsub_col A hAcard
    let nb : Finset S := Finset.univ.filter (fun w : S => H.Adj v w)
    let used : Finset (Fin m) :=
      nb.attach.image (fun w => cA ⟨w.1, Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp w.2).2.ne', Finset.mem_univ _⟩⟩)
    have hused_lt : used.card < (Finset.univ : Finset (Fin m)).card := by
      calc used.card ≤ nb.attach.card := Finset.card_image_le
        _ = nb.card := Finset.card_attach
        _ < m := by dsimp only [nb]; omega
        _ = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let c : S → Fin m := fun x =>
      if hx : x = v then c₀ else cA ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
    refine hSnc ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y hxy
    by_cases hx : x = v
    · subst hx
      have hy : y ≠ x := hxy.ne'
      simp only [c, dif_pos rfl, dif_neg hy]
      intro heq
      apply hc₀
      refine Finset.mem_image.mpr ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩,
        Finset.mem_attach _ _, heq.symm⟩
    · by_cases hy : y = v
      · subst hy
        simp only [c, dif_neg hx, dif_pos rfl]
        intro heq
        apply hc₀
        refine Finset.mem_image.mpr ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩⟩,
          Finset.mem_attach _ _, heq⟩
      · simp only [c, dif_neg hx, dif_neg hy]
        exact cA.valid hxy
  have hneS : Nonempty S := by
    have : 0 < S.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp this
    exact ⟨⟨x, hx⟩⟩
  have hconn : H.Connected := by
    refine SimpleGraph.connected_iff H |>.mpr ⟨?_, hneS⟩
    intro u v
    by_contra hnr
    let A : Finset S := Finset.univ.filter (fun x => H.Reachable u x)
    let B : Finset S := Finset.univ.filter (fun x => ¬ H.Reachable u x)
    have hA_lt : A.card < S.card := by
      rw [← Fintype.card_coe S, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hnr (Finset.mem_filter.mp (h ▸ Finset.mem_univ v)).2⟩)
    have hB_lt : B.card < S.card := by
      rw [← Fintype.card_coe S, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => by
          have huB : u ∈ B := h ▸ Finset.mem_univ u
          exact (Finset.mem_filter.mp huB).2 SimpleGraph.Reachable.rfl⟩)
    obtain ⟨cA⟩ := hsub_col A hA_lt
    obtain ⟨cB⟩ := hsub_col B hB_lt
    refine hSnc ⟨SimpleGraph.Coloring.mk (fun x =>
      if hx : x ∈ A then cA ⟨x, hx⟩
      else cB ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hr => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩⟩) ?_⟩
    intro x y hxy
    by_cases hx : x ∈ A
    · have hy : y ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩
      simp only [dif_pos hx, dif_pos hy]
      exact cA.valid hxy
    · have hy : y ∉ A := fun hyA =>
        hx (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyA).2.trans hxy.symm.reachable⟩)
      simp only [dif_neg hx, dif_neg hy]
      exact cB.valid hxy
  have h2conn : ∀ v : S, (H.induce ({v}ᶜ : Set S)).Connected := by
    intro v
    have hne' : Nonempty (↥({v}ᶜ : Set S)) := by
      have : 0 < (Finset.univ.erase v : Finset S).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_coe]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp this
      exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩
    refine SimpleGraph.connected_iff _ |>.mpr ⟨?_, hne'⟩
    intro u₁ u₂
    by_contra hnr
    let Hv := H.induce ({v}ᶜ : Set S)
    let A₀ : Finset S :=
      (Finset.univ.filter (fun x : ↥({v}ᶜ : Set S) => Hv.Reachable u₁ x)).image Subtype.val
    let A : Finset S := insert v A₀
    let B : Finset S := insert v ((Finset.univ.erase v).filter (fun x => x ∉ A₀))
    have hvA : v ∈ A := Finset.mem_insert_self v A₀
    have hvB : v ∈ B := Finset.mem_insert_self v _
    have hu₁A₀ : u₁.1 ∈ A₀ := Finset.mem_image.mpr
      ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩, rfl⟩
    have hu₂nA : u₂.1 ∉ A := by
      intro h
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact u₂.2 h1
      · obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp h1
        have : x = u₂ := Subtype.ext hxu
        exact hnr (this ▸ (Finset.mem_filter.mp hx).2)
    have hu₁nB : u₁.1 ∉ B := by
      intro h
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact u₁.2 h1
      · exact (Finset.mem_filter.mp h1).2 hu₁A₀
    have hA_lt : A.card < S.card := by
      rw [← Fintype.card_coe S, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hu₂nA (h ▸ Finset.mem_univ u₂.1)⟩)
    have hB_lt : B.card < S.card := by
      rw [← Fintype.card_coe S, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hu₁nB (h ▸ Finset.mem_univ u₁.1)⟩)
    obtain ⟨cA⟩ := hsub_col A hA_lt
    obtain ⟨cB⟩ := hsub_col B hB_lt
    let σ := Equiv.swap (cA ⟨v, hvA⟩) (cB ⟨v, hvB⟩)
    have hσv : σ (cB ⟨v, hvB⟩) = cA ⟨v, hvA⟩ := Equiv.swap_apply_right _ _
    have hmemB : ∀ {x : S}, x ∉ A → x ∈ B := fun {x} hx =>
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hvA), Finset.mem_univ _⟩,
          fun h => hx (Finset.mem_insert_of_mem h)⟩)
    have hnocross : ∀ {x y : S}, x ∈ A₀ → y ∉ A → ¬ H.Adj x y := by
      intro x y hx hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      have hyv : y ≠ v := fun h => hy (h ▸ hvA)
      have hreachy : Hv.Reachable u₁ ⟨y, hyv⟩ :=
        (Finset.mem_filter.mp hx').2.trans (SimpleGraph.Adj.reachable (G := Hv) hxy)
      exact hy (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨y, hyv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreachy⟩, rfl⟩))
    refine hSnc ⟨SimpleGraph.Coloring.mk
      (fun x => if hx : x ∈ A then cA ⟨x, hx⟩ else σ (cB ⟨x, hmemB hx⟩)) ?_⟩
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [dif_pos hx, dif_pos hy]; exact cA.valid hxy
    · simp only [dif_pos hx, dif_neg hy]
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · rw [← hσv]; exact σ.injective.ne (cB.valid hxy)
      · exact absurd hxy (hnocross hx₀ hy)
    · simp only [dif_neg hx, dif_pos hy]
      rcases Finset.mem_insert.mp hy with rfl | hy₀
      · rw [← hσv]; exact σ.injective.ne (cB.valid hxy)
      · exact absurd hxy.symm (hnocross hy₀ hx)
    · simp only [dif_neg hx, dif_neg hy]; exact σ.injective.ne (cB.valid hxy)
  exact ⟨S, hSnc, hcard_ge, hnc2, hdeg, hconn, h2conn⟩

-- ============================================================================
-- Section D: Ordered sumset bound and the difference-set miracle lemma
-- ============================================================================

theorem e58_sumset_card_ge {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A.biUnion fun a => B.image (a + ·)).card := by
  let a₀ := A.min' hA
  let b₁ := B.max' hB
  let S₁ := B.image (a₀ + ·)
  let S₂ := (A.erase a₀).image (· + b₁)
  have hsub : S₁ ∪ S₂ ⊆ A.biUnion (fun a => B.image (a + ·)) := by
    intro x hx
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a₀, Finset.min'_mem A hA, Finset.mem_image_of_mem _ hb⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a, (Finset.mem_erase.mp ha).2, Finset.mem_image_of_mem _ (Finset.max'_mem B hB)⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp h2
    have hle1 : b ≤ b₁ := Finset.le_max' B b hb
    have hle2 : a₀ ≤ a := Finset.min'_le A a (Finset.mem_erase.mp ha).2
    have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    omega
  have hc1 : S₁.card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => by omega)
  have hc2 : S₂.card = A.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_erase_of_mem (Finset.min'_mem A hA)]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
  have : 1 ≤ A.card := Finset.card_pos.mpr hA
  omega

def e58_diffSet (X Y : Finset ℕ) : Finset ℕ :=
  X.biUnion fun x => Y.image fun y => if x < y then y - x else x - y

theorem e58_miracle_lemma {X Y : Finset ℕ} (hdisj : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hxy : X.max' hX < Y.max' hY)
    {k : ℕ} (hsum : 2 * k + 1 ≤ X.card + Y.card)
    (hD_le : (e58_diffSet X Y).card ≤ k) :
    let D := e58_diffSet X Y
    let x₁ := X.min' hX
    let x_p := X.max' hX
    let y₁ := Y.min' hY
    let y_max := Y.max' hY
    let Y_L := Y.filter (· < x₁)
    let Y_R := Y.filter (x₁ < ·)
    ∃ hD : D.Nonempty,
      D.card = k ∧
      X.card + Y.card = 2 * k + 1 ∧
      Y_L.Nonempty ∧
      y₁ < x₁ ∧
      X.card + Y_L.card = k + 1 ∧
      y_max - x₁ = D.max' hD ∧
      x_p - y₁ = D.max' hD ∧
      Y_R.image (· - x₁) = D ∧
      Y_L.image (x₁ - ·) ∪ (X.erase x₁).image (· - y₁) = D := by
  set D := e58_diffSet X Y
  set x₁ := X.min' hX
  set x_p := X.max' hX
  set y₁ := Y.min' hY
  set y_max := Y.max' hY
  set Y_L := Y.filter (· < x₁)
  set Y_R := Y.filter (x₁ < ·)
  have hx₁X : x₁ ∈ X := Finset.min'_mem X hX
  have hxpX : x_p ∈ X := Finset.max'_mem X hX
  have hy₁Y : y₁ ∈ Y := Finset.min'_mem Y hY
  have hymaxY : y_max ∈ Y := Finset.max'_mem Y hY
  have hx₁_le : x₁ ≤ x_p := Finset.min'_le X x_p hxpX
  have hmemD : ∀ {x y : ℕ}, x ∈ X → y ∈ Y → (if x < y then y - x else x - y) ∈ D := by
    intro x y hx hy
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hy⟩
  have hD : D.Nonempty := ⟨y_max - x₁, by
    have h := hmemD hx₁X hymaxY
    rwa [if_pos (show x₁ < y_max by omega)] at h⟩
  have hx₁nY : x₁ ∉ Y := Finset.disjoint_left.mp hdisj (Finset.min'_mem X hX)
  have hY_split : Y.card = Y_L.card + Y_R.card := by
    have hu : Y_L ∪ Y_R = Y := by
      ext y
      simp only [Y_L, Y_R, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      · intro hy
        have hne : y ≠ x₁ := fun h => hx₁nY (h ▸ hy)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
    have hd : Disjoint Y_L Y_R := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hYR_sub : Y_R.image (· - x₁) ⊆ D := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hyY, hgt⟩ := Finset.mem_filter.mp hy
    have h := hmemD hx₁X hyY
    rwa [if_pos hgt] at h
  have hYR_card : (Y_R.image (· - x₁)).card = Y_R.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  have hYR_le : Y_R.card ≤ D.card := hYR_card ▸ Finset.card_le_card hYR_sub
  have hX_sub : X.image (y_max - ·) ⊆ D := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    have hlt : x < y_max := lt_of_le_of_lt (Finset.le_max' X x hx) hxy
    have h := hmemD hx hymaxY
    rwa [if_pos hlt] at h
  have hX_card : (X.image (y_max - ·)).card = X.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have := lt_of_le_of_lt (Finset.le_max' X a ha) hxy
    have := lt_of_le_of_lt (Finset.le_max' X b hb) hxy
    omega
  have hX_le : X.card ≤ D.card := hX_card ▸ Finset.card_le_card hX_sub
  have hYL : Y_L.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : Y_L.card = 0 := by simp [hne]
    omega
  have hy₁_lt : y₁ < x₁ := by
    obtain ⟨y, hy⟩ := hYL
    obtain ⟨hyY, hlt⟩ := Finset.mem_filter.mp hy
    exact lt_of_le_of_lt (Finset.min'_le Y y hyY) hlt
  set A := Y_L.image (x₁ - ·)
  set B := (X.erase x₁).image (· - y₁)
  have hA_sub : A ⊆ D := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hyY, hlt⟩ := Finset.mem_filter.mp hy
    have hnot : ¬ x₁ < y := by omega
    have h := hmemD hx₁X hyY
    rwa [if_neg hnot] at h
  have hB_sub : B ⊆ D := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    have hxX : x ∈ X := (Finset.mem_erase.mp hx).2
    have hnot : ¬ x < y₁ := by have := Finset.min'_le X x hxX; omega
    have h := hmemD hxX hy₁Y
    rwa [if_neg hnot] at h
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x, hx, hxy'⟩ := Finset.mem_image.mp h2
    have := Finset.min'_le Y y (Finset.mem_filter.mp hy).1
    have := Finset.min'_le X x (Finset.mem_erase.mp hx).2
    have := (Finset.mem_erase.mp hx).1
    omega
  have hA_card : A.card = Y_L.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  have hB_card : B.card = X.card - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.min'_mem X hX)]
    intro a ha b hb hab
    have := Finset.min'_le X a (Finset.mem_erase.mp ha).2
    have := Finset.min'_le X b (Finset.mem_erase.mp hb).2
    dsimp only at hab; omega
  have hAB_le : Y_L.card + (X.card - 1) ≤ D.card := by
    have := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
    rwa [Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card] at this
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hX
  have hDk : D.card = k := by omega
  have hsum_eq : X.card + Y.card = 2 * k + 1 := by omega
  have hYR_eq_k : Y_R.card = k := by omega
  have hXYL : X.card + Y_L.card = k + 1 := by omega
  have hYR_eq : Y_R.image (· - x₁) = D :=
    Finset.eq_of_subset_of_card_le hYR_sub (by omega)
  have hAB_eq : A ∪ B = D :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hA_sub hB_sub)
      (by rw [Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card]; omega)
  have hmax1 : y_max - x₁ = D.max' hD := by
    refine le_antisymm ?_ ?_
    · exact Finset.le_max' D _ (by
        have h := hmemD hx₁X hymaxY
        rwa [if_pos (show x₁ < y_max by omega)] at h)
    · have hm : D.max' hD ∈ Y_R.image (· - x₁) := hYR_eq.symm ▸ Finset.max'_mem D hD
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
      have := Finset.le_max' Y y (Finset.mem_filter.mp hy).1
      omega
  have hmax2 : x_p - y₁ = D.max' hD := by
    refine le_antisymm ?_ ?_
    · exact Finset.le_max' D _ (by
        have h := hmemD hxpX hy₁Y
        rwa [if_neg (show ¬ x_p < y₁ by omega)] at h)
    · have hm : D.max' hD ∈ A ∪ B := hAB_eq.symm ▸ Finset.max'_mem D hD
      rcases Finset.mem_union.mp hm with h | h
      · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
        have := Finset.min'_le Y y (Finset.mem_filter.mp hy).1
        omega
      · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
        have := Finset.le_max' X x (Finset.mem_erase.mp hx).2
        omega
  exact ⟨hD, hDk, hsum_eq, hYL, hy₁_lt, hXYL, hmax1, hmax2, hYR_eq, hAB_eq⟩
-- ============================================================================
-- Section E: 2-path ear-Menger lemma and odd-parity ears on cycles
-- ============================================================================

theorem e58_induce_univ_connected {W : Type*} {H : SimpleGraph W} (h : H.Connected) :
    (H.induce (Set.univ : Set W)).Connected := by
  refine SimpleGraph.connected_iff _ |>.mpr ⟨fun u v => ?_, ⟨⟨h.nonempty.some, trivial⟩⟩⟩
  obtain ⟨p⟩ := h u.1 v.1
  exact ⟨p.map (⟨fun x => ⟨x, trivial⟩, fun hadj => hadj⟩ : H →g H.induce (Set.univ : Set W))⟩

theorem e58_rotate_cycle {W : Type*} {H : SimpleGraph W} {o : List W}
    (hop : e58_isPath H o) (hocw : e58_isClosedWalk H o) {r₀ : ℕ} (hr₀ : r₀ < o.length) :
    ∃ o' : List W, e58_isPath H o' ∧ e58_isClosedWalk H o' ∧ ∃ (_ : o'.length = o.length),
      o'[0]'(by have := hop.1.1; omega) = o[r₀] ∧ ∀ x, x ∈ o' ↔ x ∈ o := by
  by_cases hz : r₀ = 0
  · subst hz
    exact ⟨o, hop, hocw, rfl, rfl, fun _ => Iff.rfl⟩
  · set s₁ := e58_seg o r₀ o.length
    set s₂ := e58_seg o 0 r₀
    have hl₁ : s₁.length = o.length - r₀ := e58_seg_length o (le_refl _)
    have hl₂ : s₂.length = r₀ := e58_seg_length o (by omega)
    have hjoin : H.Adj (s₁[s₁.length - 1]'(by omega)) (s₂[0]'(by omega)) := by
      rw [e58_seg_getElem, e58_seg_getElem,
        e58_getElem_eq o _ _ (show r₀ + (s₁.length - 1) = o.length - 1 by omega),
        e58_getElem_eq o _ _ (show 0 + 0 = 0 by omega)]
      exact hocw.2 (by omega)
    have hdisj : ∀ x, x ∈ s₁ → x ∉ s₂ := by
      intro x h1 h2
      obtain ⟨i, hi1, hi2, hix⟩ := (e58_seg_mem o (le_refl _)).mp h1
      obtain ⟨j, _, hj2, hjx⟩ := (e58_seg_mem o (by omega)).mp h2
      have := e58_getElem_inj hop.2 (by omega) (by omega) (hix.trans hjx.symm)
      omega
    have hp' : e58_isPath H (s₁ ++ s₂) :=
      e58_isPath_append (e58_seg_isPath hop hr₀ (le_refl _))
        (e58_seg_isPath hop (by omega) (by omega)) hjoin hdisj
    have hclose : ∀ (h : 0 < (s₁ ++ s₂).length),
        H.Adj (s₁ ++ s₂)[(s₁ ++ s₂).length - 1] (s₁ ++ s₂)[0] := by
      intro _
      rw [e58_append_getElem_last s₁ s₂ (by omega), e58_append_getElem_zero s₁ s₂ (by omega),
        e58_seg_getElem, e58_seg_getElem,
        e58_getElem_eq o (by omega) (by omega) (show 0 + (s₂.length - 1) = r₀ - 1 by omega),
        e58_getElem_eq o (by omega) (by omega) (show r₀ + 0 = r₀ by omega)]
      have hs := hop.1.2 (r₀ - 1) (by omega)
      rwa [e58_getElem_eq o (by omega) (by omega) (show r₀ - 1 + 1 = r₀ by omega)] at hs
    refine ⟨s₁ ++ s₂, hp', ⟨hp'.1, hclose⟩, by simp [hl₁, hl₂]; omega, ?_, ?_⟩
    · rw [e58_append_getElem_zero s₁ s₂ (by omega), e58_seg_getElem]
      exact e58_getElem_eq o _ _ (by omega)
    · intro x
      rw [List.mem_append, e58_seg_mem o (le_refl _), e58_seg_mem o (by omega), List.mem_iff_getElem]
      constructor
      · rintro (⟨i, _, hi, rfl⟩ | ⟨i, _, hi, rfl⟩)
        · exact ⟨i, hi, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hir : r₀ ≤ i
        · exact Or.inl ⟨i, hir, hi, rfl⟩
        · exact Or.inr ⟨i, by omega, by omega, rfl⟩

theorem e58_cycle_two_arcs {W : Type*} {H : SimpleGraph W} {o : List W}
    (hop : e58_isPath H o) (hocw : e58_isClosedWalk H o)
    {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (h2 : r₂ < o.length) :
    ∃ a₁ a₂ : List W,
      e58_isPath H a₁ ∧ e58_isPath H a₂ ∧
      ∃ (_ : a₁.length = r₂ - r₁ + 1) (_ : a₂.length = o.length - (r₂ - r₁) + 1),
      a₁[0]'(by omega) = o[r₁] ∧
      a₁[a₁.length - 1]'(by omega) = o[r₂] ∧
      a₂[0]'(by omega) = o[r₁] ∧
      a₂[a₂.length - 1]'(by omega) = o[r₂] ∧
      (∀ x ∈ a₁, x ∈ o) ∧ (∀ x ∈ a₂, x ∈ o) := by
  set a₁ := e58_seg o r₁ (r₂ + 1)
  set l₁ := (e58_seg o 0 (r₁ + 1)).reverse
  set l₂ := (e58_seg o r₂ o.length).reverse
  have ha₁_len : a₁.length = r₂ - r₁ + 1 := by
    dsimp only [a₁]; rw [e58_seg_length o (by omega)]; omega
  have hs₁_len : (e58_seg o 0 (r₁ + 1)).length = r₁ + 1 := by
    rw [e58_seg_length o (by omega)]; omega
  have hs₂_len : (e58_seg o r₂ o.length).length = o.length - r₂ :=
    e58_seg_length o (le_refl _)
  have hl₁_len : l₁.length = r₁ + 1 := by dsimp only [l₁]; rw [List.length_reverse, hs₁_len]
  have hl₂_len : l₂.length = o.length - r₂ := by dsimp only [l₂]; rw [List.length_reverse, hs₂_len]
  have hl₁_p : e58_isPath H l₁ := e58_isPath_reverse (e58_seg_isPath hop (by omega) (by omega))
  have hl₂_p : e58_isPath H l₂ := e58_isPath_reverse (e58_seg_isPath hop h2 (le_refl _))
  have hjoin : H.Adj (l₁[l₁.length - 1]'(by omega)) (l₂[0]'(by omega)) := by
    simp only [l₁, l₂, List.getElem_reverse, e58_seg_getElem, List.length_reverse]
    rw [e58_getElem_eq o (by omega) (by omega)
          (show 0 + ((e58_seg o 0 (r₁ + 1)).length - 1 - ((e58_seg o 0 (r₁ + 1)).length - 1)) = 0 by omega),
      e58_getElem_eq o (by omega) (by omega)
          (show r₂ + ((e58_seg o r₂ o.length).length - 1 - 0) = o.length - 1 by omega)]
    exact (hocw.2 (by omega)).symm
  have hdisj : ∀ x, x ∈ l₁ → x ∉ l₂ := by
    intro x h1 h2m
    rw [List.mem_reverse, e58_seg_mem o (by omega)] at h1
    rw [List.mem_reverse, e58_seg_mem o (le_refl _)] at h2m
    obtain ⟨i, _, hi, hix⟩ := h1
    obtain ⟨j, hj, _, hjx⟩ := h2m
    have := e58_getElem_inj hop.2 (by omega) (by omega) (hix.trans hjx.symm)
    omega
  refine ⟨a₁, l₁ ++ l₂, e58_seg_isPath hop (by omega) (by omega),
    e58_isPath_append hl₁_p hl₂_p hjoin hdisj, ha₁_len, by simp [hl₁_len, hl₂_len]; omega,
    ?_, ?_, ?_, ?_, fun _ hx => e58_seg_mem_orig hx, ?_⟩
  · rw [e58_seg_getElem]; exact e58_getElem_eq o _ _ (by omega)
  · rw [e58_seg_getElem]; exact e58_getElem_eq o _ _ (by omega)
  · rw [e58_append_getElem_zero l₁ l₂ (by omega)]
    simp only [l₁, List.getElem_reverse, e58_seg_getElem]
    exact e58_getElem_eq o _ _ (by rw [e58_seg_length o (by omega)]; omega)
  · rw [e58_append_getElem_last l₁ l₂ (by omega)]
    simp only [l₂, List.getElem_reverse, e58_seg_getElem]
    exact e58_getElem_eq o _ _ (by
      rw [List.length_reverse, e58_seg_length o (le_refl _)]; omega)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact e58_seg_mem_orig (List.mem_reverse.mp h)
    · exact e58_seg_mem_orig (List.mem_reverse.mp h)

theorem e58_trim_path {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {O C : Finset W} (hOC : Disjoint O C) {p : List W} (hp : e58_isPath H p)
    (hp0 : p[0]'(by have := hp.1.1; omega) ∈ O)
    (hpl : p[p.length - 1]'(by have := hp.1.1; omega) ∈ C) :
    ∃ (q : List W) (hq : e58_isPath H q),
      2 ≤ q.length ∧ (∀ x ∈ q, x ∈ p) ∧
      q[0]'(by have := hq.1.1; omega) ∈ O ∧
      q[q.length - 1]'(by have := hq.1.1; omega) ∈ C ∧
      (∀ i (hi : i < q.length), q[i] ∈ O → i = 0) ∧
      (∀ i (hi : i < q.length), q[i] ∈ C → i = q.length - 1) := by
  classical
  have hplen := hp.1.1
  let JC := (Finset.range p.length).filter (fun j => ∃ hj : j < p.length, p[j] ∈ C)
  have hJC : JC.Nonempty := ⟨p.length - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, hpl⟩⟩
  let j₀ := JC.min' hJC
  have hj₀_spec := Finset.mem_filter.mp (Finset.min'_mem JC hJC)
  have hj₀_lt : j₀ < p.length := Finset.mem_range.mp hj₀_spec.1
  have hj₀_C : p[j₀] ∈ C := hj₀_spec.2.2
  have hj₀_min : ∀ j (hj : j < p.length), p[j] ∈ C → j₀ ≤ j := fun j hj hjC =>
    Finset.min'_le JC j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hjC⟩)
  let IO := (Finset.range (j₀ + 1)).filter (fun i => ∃ hi : i < p.length, p[i] ∈ O)
  have hIO : IO.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, hp0⟩⟩
  let i₀ := IO.max' hIO
  have hi₀_spec := Finset.mem_filter.mp (Finset.max'_mem IO hIO)
  have hi₀_le : i₀ ≤ j₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_spec.1)
  have hi₀_O : p[i₀]'(by omega) ∈ O := hi₀_spec.2.2
  have hi₀_max : ∀ i (_ : i ≤ j₀), p[i]'(by omega) ∈ O → i ≤ i₀ := fun i hij hiO =>
    Finset.le_max' IO i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hiO⟩)
  have hi₀_lt : i₀ < j₀ := by
    by_contra hge
    have heq : i₀ = j₀ := by omega
    exact Finset.disjoint_left.mp hOC hi₀_O (e58_getElem_eq p _ _ heq ▸ hj₀_C)
  set q := e58_seg p i₀ (j₀ + 1)
  have hql : q.length = j₀ + 1 - i₀ := e58_seg_length p (by omega)
  refine ⟨q, e58_seg_isPath hp (by omega) (by omega), by omega, fun _ hx => e58_seg_mem_orig hx,
    ?_, ?_, ?_, ?_⟩
  · rw [e58_seg_getElem, e58_getElem_eq p _ _ (by omega : i₀ + 0 = i₀)]; exact hi₀_O
  · rw [e58_seg_getElem, e58_getElem_eq p _ _ (by omega : i₀ + (q.length - 1) = j₀)]; exact hj₀_C
  · intro i hi hiO
    rw [e58_seg_getElem] at hiO
    have := hi₀_max (i₀ + i) (by omega) hiO
    omega
  · intro i hi hiC
    rw [e58_seg_getElem] at hiC
    have := hj₀_min (i₀ + i) (by omega) hiC
    omega

theorem e58_ear_menger {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hconn : H.Connected) (h2conn : ∀ v : W, (H.induce ({v}ᶜ : Set W)).Connected)
    {O C : Finset W} (hOC : Disjoint O C) (hO : 2 ≤ O.card) (hC : 2 ≤ C.card) :
    ∃ (q₁ q₂ : List W) (h₁ : e58_isPath H q₁) (h₂ : e58_isPath H q₂),
      2 ≤ q₁.length ∧ 2 ≤ q₂.length ∧
      (∀ x, x ∈ q₁ → x ∉ q₂) ∧
      q₁[0]'(by have := h₁.1.1; omega) ∈ O ∧
      q₂[0]'(by have := h₂.1.1; omega) ∈ O ∧
      q₁[q₁.length - 1]'(by have := h₁.1.1; omega) ∈ C ∧
      q₂[q₂.length - 1]'(by have := h₂.1.1; omega) ∈ C ∧
      (∀ i (hi : i < q₁.length), q₁[i] ∈ O → i = 0) ∧
      (∀ i (hi : i < q₂.length), q₂[i] ∈ O → i = 0) ∧
      (∀ i (hi : i < q₁.length), q₁[i] ∈ C → i = q₁.length - 1) ∧
      (∀ i (hi : i < q₂.length), q₂[i] ∈ C → i = q₂.length - 1) := by
  classical
  let Inv : Finset W → Prop := fun S =>
    ∀ u v : W, u ∈ S → v ∈ S → u ≠ v →
      ∃ (p₁ p₂ : List W) (h₁ : e58_isPath H p₁) (h₂ : e58_isPath H p₂),
        (∀ x, x ∈ p₁ → x ∉ p₂) ∧
        (∀ x ∈ p₁, x ∈ S) ∧ (∀ x ∈ p₂, x ∈ S) ∧
        p₁[0]'(by have := h₁.1.1; omega) ∈ O ∧
        p₂[0]'(by have := h₂.1.1; omega) ∈ O ∧
        p₁[p₁.length - 1]'(by have := h₁.1.1; omega) = u ∧
        p₂[p₂.length - 1]'(by have := h₂.1.1; omega) = v
  have hstep : ∀ n (S : Finset W), Fintype.card W - S.card = n → O ⊆ S → Inv S →
      Inv Finset.univ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSn hOS hInv
      by_cases hfull : S = Finset.univ
      · exact hfull ▸ hInv
      · have hSlt : S.card < Fintype.card W := by
          rw [← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hfull⟩)
        obtain ⟨w, _, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by simpa [Finset.card_univ] using hSlt : S.card < (Finset.univ : Finset W).card)
        have hS2 : 2 ≤ S.card := le_trans hO (Finset.card_le_card hOS)
        have hSne : ((S : Set W) ∩ Set.univ).Nonempty := by
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          exact ⟨s, hs, trivial⟩
        obtain ⟨r₁, hr₁p, _, hr₁0, hr₁l, _, hr₁_only⟩ :=
          e58_exists_shortest_path (A := {w}) (e58_induce_univ_connected hconn)
            ⟨w, Set.mem_singleton w, trivial⟩ hSne
        have hr₁0' : r₁[0]'(by have := hr₁p.1.1; omega) = w := Set.mem_singleton_iff.mp hr₁0
        set s₁ : W := r₁[r₁.length - 1]'(by have := hr₁p.1.1; omega)
        have hs₁S : s₁ ∈ S := hr₁l
        have hr₁_ge2 : 2 ≤ r₁.length := by
          have := hr₁p.1.1
          by_contra hlt
          have heq : s₁ = w := (e58_getElem_eq r₁ _ _ (by omega : r₁.length - 1 = 0)).trans hr₁0'
          exact hwS (heq ▸ hs₁S)
        have hr₁_out : ∀ i (hi : i + 1 < r₁.length), r₁[i] ∉ S := fun i hi hiS => by
          have := hr₁_only i (by omega) hiS; omega
        have hS'ne : (((S.erase s₁ : Finset W) : Set W) ∩ ({s₁}ᶜ : Set W)).Nonempty := by
          have : 0 < (S.erase s₁).card := by rw [Finset.card_erase_of_mem hs₁S]; omega
          obtain ⟨s, hs⟩ := Finset.card_pos.mp this
          exact ⟨s, hs, (Finset.mem_erase.mp hs).1⟩
        have hws₁ : w ≠ s₁ := fun h => hwS (h ▸ hs₁S)
        obtain ⟨r₂, hr₂p, hr₂_ns₁, hr₂0, hr₂l, _, hr₂_only⟩ :=
          e58_exists_shortest_path (A := {w}) (h2conn s₁) ⟨w, Set.mem_singleton w, hws₁⟩ hS'ne
        have hr₂0' : r₂[0]'(by have := hr₂p.1.1; omega) = w := Set.mem_singleton_iff.mp hr₂0
        set s₂ : W := r₂[r₂.length - 1]'(by have := hr₂p.1.1; omega)
        have hs₂_ne : s₂ ≠ s₁ := (Finset.mem_erase.mp hr₂l).1
        have hs₂S : s₂ ∈ S := (Finset.mem_erase.mp hr₂l).2
        have hr₂_ge2 : 2 ≤ r₂.length := by
          have := hr₂p.1.1
          by_contra hlt
          have heq : s₂ = w := (e58_getElem_eq r₂ _ _ (by omega : r₂.length - 1 = 0)).trans hr₂0'
          exact hwS (heq ▸ hs₂S)
        have hr₂_out : ∀ i (hi : i + 1 < r₂.length), r₂[i] ∉ S := by
          intro i hi hiS
          have hns : r₂[i] ≠ s₁ := hr₂_ns₁ _ (List.getElem_mem _)
          have := hr₂_only i (by omega) (Finset.mem_erase.mpr ⟨hns, hiS⟩)
          omega
        let K := (Finset.range r₁.length).filter (fun i => ∃ hi : i < r₁.length, r₁[i] ∈ r₂)
        have hKne : K.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega,
            hr₁0'.symm ▸ hr₂0'.symm ▸ List.getElem_mem (by omega)⟩⟩
        let idx := K.max' hKne
        have hidx_sp := Finset.mem_filter.mp (Finset.max'_mem K hKne)
        have hidx_lt : idx < r₁.length := Finset.mem_range.mp hidx_sp.1
        have hidx_mem : r₁[idx] ∈ r₂ := hidx_sp.2.2
        have hidx_max : ∀ i (hi : i < r₁.length), r₁[i] ∈ r₂ → i ≤ idx := fun i hi him =>
          Finset.le_max' K i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, him⟩)
        have hidx_lt' : idx + 1 < r₁.length := by
          by_contra hge
          have heq : idx = r₁.length - 1 := by omega
          have : s₁ ∈ r₂ := by
            rwa [show s₁ = r₁[idx] from (e58_getElem_eq r₁ (by omega) (by omega) heq).symm]
          exact hr₂_ns₁ s₁ this rfl
        obtain ⟨jdx, hjdx_lt, hjdx_eq⟩ := List.mem_iff_getElem.mp hidx_mem
        have hjdx_lt' : jdx + 1 < r₂.length := by
          by_contra hge
          have heq : jdx = r₂.length - 1 := by omega
          have : r₁[idx] = s₂ := hjdx_eq.symm.trans (e58_getElem_eq r₂ _ _ heq)
          exact hr₁_out idx hidx_lt' (this ▸ hs₂S)
        set e₁ := (e58_seg r₁ idx r₁.length).reverse
        set e₂ := e58_seg r₂ jdx r₂.length
        have he₁l : e₁.length = r₁.length - idx := by simp [e₁, e58_seg_length r₁ (le_refl _)]
        have he₂l : e₂.length = r₂.length - jdx := e58_seg_length r₂ (le_refl _)
        have he₁_last : e₁[e₁.length - 1]'(by omega) = r₁[idx] := by
          simp only [e₁, List.getElem_reverse, e58_seg_getElem]
          exact e58_getElem_eq r₁ _ _ (by
            rw [List.length_reverse, e58_seg_length r₁ (le_refl _)]; omega)
        have he₂_zero : e₂[0]'(by omega) = r₁[idx] := by
          rw [e58_seg_getElem, e58_getElem_eq r₂ _ _ (by omega : jdx + 0 = jdx)]
          exact hjdx_eq
        have he_inter : ∀ x, x ∈ e₁ → x ∈ e₂ → x = e₂[0]'(by omega) := by
          intro x h1 h2
          rw [List.mem_reverse, e58_seg_mem r₁ (le_refl _)] at h1
          obtain ⟨i, hi1, hi2, rfl⟩ := h1
          have := hidx_max i hi2 (e58_seg_mem_orig h2)
          rw [he₂_zero]
          exact e58_getElem_eq r₁ _ _ (by omega)
        set ear := e₁ ++ e₂.tail
        have hear_p : e58_isPath H ear :=
          e58_isPath_append_eq
            (e58_isPath_reverse (e58_seg_isPath hr₁p hidx_lt (le_refl _)))
            (e58_seg_isPath hr₂p hjdx_lt (le_refl _))
            (he₁_last.trans he₂_zero.symm) he_inter
        have hear_l : ear.length = (r₁.length - idx) + (r₂.length - jdx) - 1 := by
          rw [e58_append_tail_length e₁ e₂ (by omega), he₁l, he₂l]
        have hear_ge3 : 3 ≤ ear.length := by omega
        have hear_0 : ear[0]'(by omega) = s₁ := by
          rw [e58_append_getElem_zero e₁ e₂.tail (by omega)]
          simp only [e₁, List.getElem_reverse, e58_seg_getElem]
          exact e58_getElem_eq r₁ _ _ (by rw [e58_seg_length r₁ (le_refl _)]; omega)
        have hear_last : ear[ear.length - 1]'(by omega) = s₂ := by
          rw [e58_append_tail_getElem_last e₁ e₂ (by omega) (by omega)
            (he₁_last.trans he₂_zero.symm), e58_seg_getElem]
          exact e58_getElem_eq r₂ _ _ (by omega)
        have hear_int : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < ear.length), ear[i] ∉ S := by
          intro i hi1 hi2
          by_cases hlt : i < e₁.length
          · rw [List.getElem_append_left hlt]
            simp only [e₁, List.getElem_reverse, e58_seg_getElem]
            have : (e58_seg r₁ idx r₁.length).length = r₁.length - idx :=
              e58_seg_length r₁ (le_refl r₁.length)
            exact hr₁_out _ (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_tail, e58_seg_getElem]
            exact hr₂_out _ (by omega)
        set I : Finset W := (e58_seg ear 1 (ear.length - 1)).toFinset
        have hI_mem : ∀ x, x ∈ I ↔ ∃ i, 1 ≤ i ∧ ∃ (_ : i + 1 < ear.length), ear[i]'(by omega) = x := by
          intro x
          rw [List.mem_toFinset, e58_seg_mem ear (by omega)]
          constructor <;> rintro ⟨i, h1, h2, rfl⟩ <;> exact ⟨i, by omega, by omega, rfl⟩
        have hI_disj : ∀ x, x ∈ I → x ∉ S := by
          intro x hx
          obtain ⟨i, h1, h2, rfl⟩ := (hI_mem x).mp hx
          exact hear_int i (by omega) h2
        have hI_ne : I.Nonempty := ⟨ear[1]'(by omega), (hI_mem _).mpr ⟨1, le_refl 1, by omega, rfl⟩⟩
        set S' : Finset W := S ∪ I
        have hS'_gt : S.card < S'.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxS hxI =>
            hI_disj x hxI hxS)]
          have := Finset.card_pos.mpr hI_ne; omega
        have hext_left : ∀ {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 < ear.length)
            {p : List W} (hp : e58_isPath H p), (∀ x ∈ p, x ∈ S) →
            p[p.length - 1]'(by have := hp.1.1; omega) = s₁ →
            let sg := e58_seg ear 0 (t + 1)
            e58_isPath H (p ++ sg.tail) ∧
            (p ++ sg.tail)[0]'(by simp; have := hp.1.1; omega) =
              p[0]'(by have := hp.1.1; omega) ∧
            (p ++ sg.tail)[(p ++ sg.tail).length - 1]'(by simp; have := hp.1.1; omega) =
              ear[t]'(by omega) ∧
            (∀ x ∈ p ++ sg.tail, x ∈ S') ∧
            (∀ x ∈ sg.tail, ∃ i, 1 ≤ i ∧ ∃ (_ : i ≤ t), ear[i]'(by omega) = x) := by
          intro t ht1 ht2 p hp hpS hpl
          set sg := e58_seg ear 0 (t + 1)
          have hsgl : sg.length = t + 1 := e58_seg_length ear (by omega)
          have hsgp : e58_isPath H sg := e58_seg_isPath hear_p (by omega) (by omega)
          have hsg0 : sg[0]'(by omega) = s₁ := by
            rw [e58_seg_getElem, e58_getElem_eq ear _ _ (by omega : 0 + 0 = 0)]; exact hear_0
          have hsglast : sg[sg.length - 1]'(by omega) = ear[t]'(by omega) := by
            rw [e58_seg_getElem]; exact e58_getElem_eq ear _ _ (by omega)
          have htail_mem : ∀ x ∈ sg.tail, ∃ i, 1 ≤ i ∧ ∃ (_ : i ≤ t), ear[i]'(by omega) = x := by
            intro x hx
            rw [e58_mem_tail_of_nodup hsgp.2 (by omega), e58_seg_mem ear (by omega)] at hx
            obtain ⟨⟨i, _, hi, rfl⟩, hne⟩ := hx
            refine ⟨i, ?_, by omega, rfl⟩
            by_contra hi0
            exact hne (by rw [hsg0, ← hear_0]; exact e58_getElem_eq ear _ _ (by omega))
          have hint : ∀ x, x ∈ p → x ∈ sg → x = sg[0]'(by omega) := by
            intro x hxp hxsg
            obtain ⟨i, _, hi, rfl⟩ := (e58_seg_mem ear (by omega)).mp hxsg
            by_cases hi0 : i = 0
            · rw [hsg0, ← hear_0]; exact e58_getElem_eq ear _ _ hi0
            · exact absurd (hpS _ hxp) (hear_int i (by omega) (by omega))
          refine ⟨e58_isPath_append_eq hp hsgp (hpl.trans hsg0.symm) hint,
            e58_append_getElem_zero p sg.tail (by have := hp.1.1; omega), ?_, ?_, htail_mem⟩
          · rw [e58_append_tail_getElem_last p sg hp.1.1 (by omega) (hpl.trans hsg0.symm)]
            exact hsglast
          · intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact Finset.mem_union_left _ (hpS x h)
            · obtain ⟨i, hi1, hi2, rfl⟩ := htail_mem x h
              exact Finset.mem_union_right _ ((hI_mem _).mpr ⟨i, hi1, by omega, rfl⟩)
        have hext_right : ∀ {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 < ear.length)
            {p : List W} (hp : e58_isPath H p), (∀ x ∈ p, x ∈ S) →
            p[p.length - 1]'(by have := hp.1.1; omega) = s₂ →
            let sg := (e58_seg ear t ear.length).reverse
            e58_isPath H (p ++ sg.tail) ∧
            (p ++ sg.tail)[0]'(by simp; have := hp.1.1; omega) =
              p[0]'(by have := hp.1.1; omega) ∧
            (p ++ sg.tail)[(p ++ sg.tail).length - 1]'(by simp; have := hp.1.1; omega) =
              ear[t]'(by omega) ∧
            (∀ x ∈ p ++ sg.tail, x ∈ S') ∧
            (∀ x ∈ sg.tail, ∃ i, t ≤ i ∧ ∃ (_ : i + 1 < ear.length), ear[i]'(by omega) = x) := by
          intro t ht1 ht2 p hp hpS hpl
          set sg := (e58_seg ear t ear.length).reverse
          have hsgl : sg.length = ear.length - t := by
            simp [sg, e58_seg_length ear (le_refl _)]
          have hsgp : e58_isPath H sg :=
            e58_isPath_reverse (e58_seg_isPath hear_p (by omega) (le_refl _))
          have hsg0 : sg[0]'(by omega) = s₂ := by
            simp only [sg, List.getElem_reverse, e58_seg_getElem]
            rw [← hear_last]
            exact e58_getElem_eq ear _ _ (by rw [e58_seg_length ear (le_refl _)]; omega)
          have hsglast : sg[sg.length - 1]'(by omega) = ear[t]'(by omega) := by
            simp only [sg, List.getElem_reverse, e58_seg_getElem]
            exact e58_getElem_eq ear _ _ (by
              rw [List.length_reverse, e58_seg_length ear (le_refl _)]; omega)
          have htail_mem : ∀ x ∈ sg.tail,
              ∃ i, t ≤ i ∧ ∃ (_ : i + 1 < ear.length), ear[i]'(by omega) = x := by
            intro x hx
            rw [e58_mem_tail_of_nodup hsgp.2 (by omega)] at hx
            rw [List.mem_reverse, e58_seg_mem ear (le_refl _)] at hx
            obtain ⟨⟨i, hi1, hi2, rfl⟩, hne⟩ := hx
            refine ⟨i, hi1, ?_, rfl⟩
            by_contra hil
            exact hne (by rw [hsg0, ← hear_last]; exact e58_getElem_eq ear _ _ (by omega))
          have hint : ∀ x, x ∈ p → x ∈ sg → x = sg[0]'(by omega) := by
            intro x hxp hxsg
            rw [List.mem_reverse, e58_seg_mem ear (le_refl _)] at hxsg
            obtain ⟨i, hi1, hi2, rfl⟩ := hxsg
            by_cases hil : i = ear.length - 1
            · rw [hsg0, ← hear_last]; exact e58_getElem_eq ear _ _ hil
            · exact absurd (hpS _ hxp) (hear_int i (by omega) (by omega))
          refine ⟨e58_isPath_append_eq hp hsgp (hpl.trans hsg0.symm) hint,
            e58_append_getElem_zero p sg.tail (by have := hp.1.1; omega), ?_, ?_, htail_mem⟩
          · rw [e58_append_tail_getElem_last p sg hp.1.1 (by omega) (hpl.trans hsg0.symm)]
            exact hsglast
          · intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact Finset.mem_union_left _ (hpS x h)
            · obtain ⟨i, hi1, hi2, rfl⟩ := htail_mem x h
              exact Finset.mem_union_right _ ((hI_mem _).mpr ⟨i, by omega, hi2, rfl⟩)
        have hcase_SI : ∀ u v : W, u ∈ S → v ∈ I →
            ∃ (p₁ p₂ : List W) (h₁ : e58_isPath H p₁) (h₂ : e58_isPath H p₂),
              (∀ x, x ∈ p₁ → x ∉ p₂) ∧
              (∀ x ∈ p₁, x ∈ S') ∧ (∀ x ∈ p₂, x ∈ S') ∧
              p₁[0]'(by have := h₁.1.1; omega) ∈ O ∧
              p₂[0]'(by have := h₂.1.1; omega) ∈ O ∧
              p₁[p₁.length - 1]'(by have := h₁.1.1; omega) = u ∧
              p₂[p₂.length - 1]'(by have := h₂.1.1; omega) = v := by
          intro u v hu hv
          obtain ⟨t, ht1, ht2, rfl⟩ := (hI_mem v).mp hv
          by_cases hus : u ≠ s₁
          · obtain ⟨p₁, p₂, h₁, h₂, hdj, h1S, h2S, h1O, h2O, h1l, h2l⟩ :=
              hInv u s₁ hu hs₁S hus
            have he := hext_left ht1 ht2 h₂ h2S h2l
            refine ⟨p₁, p₂ ++ (e58_seg ear 0 (t + 1)).tail, h₁, he.1, ?_,
              fun x hx => Finset.mem_union_left _ (h1S x hx), he.2.2.2.1, h1O,
              by rw [he.2.1]; exact h2O, h1l, he.2.2.1⟩
            intro x hx1 hx2
            rcases List.mem_append.mp hx2 with hm | hm
            · exact hdj x hx1 hm
            · obtain ⟨i, hi1, hi2, rfl⟩ := he.2.2.2.2 x hm
              exact hear_int i (by omega) (by omega) (h1S _ hx1)
          · push Not at hus
            have hus₂ : u ≠ s₂ := hus ▸ hs₂_ne.symm
            obtain ⟨p₁, p₂, h₁, h₂, hdj, h1S, h2S, h1O, h2O, h1l, h2l⟩ :=
              hInv u s₂ hu hs₂S hus₂
            have he := hext_right ht1 ht2 h₂ h2S h2l
            refine ⟨p₁, p₂ ++ (e58_seg ear t ear.length).reverse.tail, h₁, he.1, ?_,
              fun x hx => Finset.mem_union_left _ (h1S x hx), he.2.2.2.1, h1O,
              by rw [he.2.1]; exact h2O, h1l, he.2.2.1⟩
            intro x hx1 hx2
            rcases List.mem_append.mp hx2 with hm | hm
            · exact hdj x hx1 hm
            · obtain ⟨i, hi1, hi2, rfl⟩ := he.2.2.2.2 x hm
              exact hear_int i (by omega) hi2 (h1S _ hx1)
        have hcase_II : ∀ {t₁ t₂ : ℕ} (_ : 1 ≤ t₁) (_ : t₁ < t₂) (_ : t₂ + 1 < ear.length),
            ∃ (p₁ p₂ : List W) (h₁ : e58_isPath H p₁) (h₂ : e58_isPath H p₂),
              (∀ x, x ∈ p₁ → x ∉ p₂) ∧
              (∀ x ∈ p₁, x ∈ S') ∧ (∀ x ∈ p₂, x ∈ S') ∧
              p₁[0]'(by have := h₁.1.1; omega) ∈ O ∧
              p₂[0]'(by have := h₂.1.1; omega) ∈ O ∧
              p₁[p₁.length - 1]'(by have := h₁.1.1; omega) = ear[t₁]'(by omega) ∧
              p₂[p₂.length - 1]'(by have := h₂.1.1; omega) = ear[t₂]'(by omega) := by
          intro t₁ t₂ ht₁ h12 ht₂
          obtain ⟨p₁, p₂, h₁, h₂, hdj, h1S, h2S, h1O, h2O, h1l, h2l⟩ :=
            hInv s₁ s₂ hs₁S hs₂S hs₂_ne.symm
          have he₁ := hext_left ht₁ (by omega) h₁ h1S h1l
          have he₂ := hext_right (by omega) ht₂ h₂ h2S h2l
          refine ⟨_, _, he₁.1, he₂.1, ?_, he₁.2.2.2.1, he₂.2.2.2.1,
            by rw [he₁.2.1]; exact h1O, by rw [he₂.2.1]; exact h2O, he₁.2.2.1, he₂.2.2.1⟩
          intro x hx1 hx2
          rcases List.mem_append.mp hx1 with h1a | h1b <;>
            rcases List.mem_append.mp hx2 with h2a | h2b
          · exact hdj x h1a h2a
          · obtain ⟨j, hj1, hj2, rfl⟩ := he₂.2.2.2.2 x h2b
            exact hear_int j (by omega) hj2 (h1S _ h1a)
          · obtain ⟨i, hi1, hi2, rfl⟩ := he₁.2.2.2.2 x h1b
            exact hear_int i (by omega) (by omega) (h2S _ h2a)
          · obtain ⟨i, _, hi2, rfl⟩ := he₁.2.2.2.2 x h1b
            obtain ⟨j, hj1, _, hjx⟩ := he₂.2.2.2.2 _ h2b
            have := e58_getElem_inj hear_p.2 (by omega) (by omega) hjx.symm
            omega
        refine ih (Fintype.card W - S'.card) (by omega) S' rfl
          (hOS.trans Finset.subset_union_left) ?_
        intro u v hu hv huv
        rcases Finset.mem_union.mp hu with huS | huI <;>
          rcases Finset.mem_union.mp hv with hvS | hvI
        · obtain ⟨p₁, p₂, h₁, h₂, hdj, h1S, h2S, h1O, h2O, h1l, h2l⟩ := hInv u v huS hvS huv
          exact ⟨p₁, p₂, h₁, h₂, hdj, fun x hx => Finset.mem_union_left _ (h1S x hx),
            fun x hx => Finset.mem_union_left _ (h2S x hx), h1O, h2O, h1l, h2l⟩
        · exact hcase_SI u v huS hvI
        · obtain ⟨p₁, p₂, h₁, h₂, hdj, h1S, h2S, h1O, h2O, h1l, h2l⟩ := hcase_SI v u hvS huI
          exact ⟨p₂, p₁, h₂, h₁, fun x hx2 hx1 => hdj x hx1 hx2, h2S, h1S, h2O, h1O, h2l, h1l⟩
        · obtain ⟨t₁, ht₁a, ht₁b, rfl⟩ := (hI_mem u).mp huI
          obtain ⟨t₂, ht₂a, ht₂b, rfl⟩ := (hI_mem v).mp hvI
          have hne : t₁ ≠ t₂ := fun h => huv (e58_getElem_eq ear _ _ h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hcase_II ht₁a hlt ht₂b
          · obtain ⟨p₁, p₂, h₁, h₂, hdj, h1S, h2S, h1O, h2O, h1l, h2l⟩ :=
              hcase_II ht₂a hgt ht₁b
            exact ⟨p₂, p₁, h₂, h₁, fun x hx2 hx1 => hdj x hx1 hx2, h2S, h1S, h2O, h1O, h2l, h1l⟩
  have hInvO : Inv O := fun u v hu hv huv =>
    ⟨[u], [v], e58_isPath_singleton H u, e58_isPath_singleton H v,
      fun x h1 h2 => huv (by simp_all), by simpa, by simpa, hu, hv, rfl, rfl⟩
  have hInvU := hstep (Fintype.card W - O.card) O rfl (Finset.Subset.refl O) hInvO
  obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  obtain ⟨p₁, p₂, hp₁, hp₂, hdj, _, _, h1O, h2O, h1l, h2l⟩ :=
    hInvU c₁ c₂ (Finset.mem_univ _) (Finset.mem_univ _) hcne
  obtain ⟨q₁, hq₁, hq₁2, hq₁s, hq₁O, hq₁C, hq₁oO, hq₁oC⟩ :=
    e58_trim_path hOC hp₁ h1O (h1l ▸ hc₁)
  obtain ⟨q₂, hq₂, hq₂2, hq₂s, hq₂O, hq₂C, hq₂oO, hq₂oC⟩ :=
    e58_trim_path hOC hp₂ h2O (h2l ▸ hc₂)
  exact ⟨q₁, q₂, hq₁, hq₂, hq₁2, hq₂2,
    fun x hx1 hx2 => hdj x (hq₁s x hx1) (hq₂s x hx2),
    hq₁O, hq₂O, hq₁C, hq₂C, hq₁oO, hq₂oO, hq₁oC, hq₂oC⟩
theorem e58_odd_parity_ear {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hconn : H.Connected) (h2conn : ∀ v : W, (H.induce ({v}ᶜ : Set W)).Connected)
    (hnot2 : ¬ H.Colorable 2) {w : List W} (hwp : e58_isPath H w) (hw4 : 4 ≤ w.length) :
    ∃ (b a : ℕ) (_ : b < a) (ha : a < w.length) (R : List W) (hRp : e58_isPath H R),
      2 ≤ R.length ∧
      R[0]'(by have := hRp.1.1; omega) = w[b]'(by omega) ∧
      R[R.length - 1]'(by have := hRp.1.1; omega) = w[a]'(by omega) ∧
      (∀ i (_ : 0 < i) (hi2 : i + 1 < R.length), R[i] ∉ w) ∧
      ((R.length - 1) + (a - b)) % 2 = 1 := by
  classical
  by_contra hno
  have hno_sym : ∀ {j₁ j₂ : ℕ} (hj₁ : j₁ < w.length) (hj₂ : j₂ < w.length), j₁ ≠ j₂ →
      ∀ (R : List W) (hRp : e58_isPath H R), 2 ≤ R.length →
      R[0]'(by have := hRp.1.1; omega) = w[j₁] →
      R[R.length - 1]'(by have := hRp.1.1; omega) = w[j₂] →
      (∀ i (hi1 : 0 < i) (hi2 : i + 1 < R.length), R[i] ∉ w) →
      ((R.length - 1) + j₁ + j₂) % 2 = 0 := by
    intro j₁ j₂ hj₁ hj₂ hne R hRp hR2 hR0 hRl hRint
    by_contra hodd
    have h1 : ((R.length - 1) + j₁ + j₂) % 2 = 1 := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno ⟨j₁, j₂, hlt, hj₂, R, hRp, hR2, hR0, hRl, hRint, by omega⟩
    · refine hno ⟨j₂, j₁, hgt, hj₁, R.reverse, e58_isPath_reverse hRp, by simp [hR2],
        ?_, ?_, ?_, by simp; omega⟩
      · simp only [List.getElem_reverse]; simpa using hRl
      · simp only [List.getElem_reverse, List.length_reverse]
        rw [e58_getElem_eq R _ _ (by omega : R.length - 1 - (R.length - 1) = 0)]
        exact hR0
      · intro i hi1 hi2
        rw [List.length_reverse] at hi2
        rw [List.getElem_reverse]
        exact hRint _ (by omega) (by omega)
  have hno_disj : ∀ (o : List W), e58_isPath H o → e58_isClosedWalk H o →
      3 ≤ o.length → Odd o.length → (∀ x ∈ o, x ∉ w) → False := by
    intro o hop hocw ho3 hoodd hodisj
    have hOC : Disjoint o.toFinset w.toFinset :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        hodisj x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    have hOc : 2 ≤ o.toFinset.card := by rw [List.toFinset_card_of_nodup hop.2]; omega
    have hWc : 2 ≤ w.toFinset.card := by rw [List.toFinset_card_of_nodup hwp.2]; omega
    obtain ⟨q₁, q₂, hq₁, hq₂, hq₁2, hq₂2, hqdj, hq₁O, hq₂O, hq₁C, hq₂C,
      hq₁oO, hq₂oO, hq₁oC, hq₂oC⟩ := e58_ear_menger hconn h2conn hOC hOc hWc
    have hbuild : ∀ (p₁ p₂ : List W) (hp₁ : e58_isPath H p₁) (hp₂ : e58_isPath H p₂),
        2 ≤ p₁.length → 2 ≤ p₂.length → (∀ x, x ∈ p₁ → x ∉ p₂) →
        ∀ {r₁ r₂ j₁ j₂ : ℕ} (hr₁ : r₁ < o.length) (hr₂ : r₂ < o.length)
          (hj₁ : j₁ < w.length) (hj₂ : j₂ < w.length),
        r₁ < r₂ → j₁ ≠ j₂ →
        p₁[0]'(by have := hp₁.1.1; omega) = o[r₁] →
        p₂[0]'(by have := hp₂.1.1; omega) = o[r₂] →
        p₁[p₁.length - 1]'(by have := hp₁.1.1; omega) = w[j₁] →
        p₂[p₂.length - 1]'(by have := hp₂.1.1; omega) = w[j₂] →
        (∀ i (hi : i < p₁.length), p₁[i] ∈ o → i = 0) →
        (∀ i (hi : i < p₂.length), p₂[i] ∈ o → i = 0) →
        (∀ i (hi : i < p₁.length), p₁[i] ∈ w → i = p₁.length - 1) →
        (∀ i (hi : i < p₂.length), p₂[i] ∈ w → i = p₂.length - 1) → False := by
      intro p₁ p₂ hp₁ hp₂ hp₁2 hp₂2 hpdj r₁ r₂ j₁ j₂ hr₁ hr₂ hj₁ hj₂ h12 hjne
        h10 h20 h1l h2l h1oO h2oO h1oC h2oC
      obtain ⟨a₁, a₂, ha₁, ha₂, ha₁l, ha₂l, ha₁0, ha₁e, ha₂0, ha₂e, ha₁s, ha₂s⟩ :=
        e58_cycle_two_arcs hop hocw h12 hr₂
      have hpar_arc : ∀ (a : List W) (ha : e58_isPath H a), 2 ≤ a.length →
          a[0]'(by have := ha.1.1; omega) = o[r₁] →
          a[a.length - 1]'(by have := ha.1.1; omega) = o[r₂] →
          (∀ x ∈ a, x ∈ o) →
          ((p₁.length - 1) + (a.length - 1) + (p₂.length - 1) + j₁ + j₂) % 2 = 0 := by
        intro a ha ha2 ha0 hae has
        have hrev_last : p₁.reverse[p₁.reverse.length - 1]'(by simp; omega) = o[r₁] := by
          simp only [List.getElem_reverse, List.length_reverse]
          rw [e58_getElem_eq p₁ _ _ (by omega : p₁.length - 1 - (p₁.length - 1) = 0)]
          exact h10
        have hm1_p : e58_isPath H (p₁.reverse ++ a.tail) := by
          refine e58_isPath_append_eq (e58_isPath_reverse hp₁) ha (hrev_last.trans ha0.symm) ?_
          intro x hx1 hxa
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hx1)
          have hi0 := h1oO i hi (has _ hxa)
          rw [ha0, ← h10]; exact e58_getElem_eq p₁ _ _ hi0
        have hm1_l : (p₁.reverse ++ a.tail).length = p₁.length + a.length - 1 := by
          rw [e58_append_tail_length _ _ (by omega), List.length_reverse]
        have hm1_last : (p₁.reverse ++ a.tail)[(p₁.reverse ++ a.tail).length - 1]'(by omega) =
            o[r₂] := by
          rw [e58_append_tail_getElem_last p₁.reverse a (by simp; omega) (by omega)
            (hrev_last.trans ha0.symm)]
          exact hae
        set R := (p₁.reverse ++ a.tail) ++ p₂.tail
        have hRp : e58_isPath H R := by
          refine e58_isPath_append_eq hm1_p hp₂ (hm1_last.trans h20.symm) ?_
          intro x hxm hx2
          rw [e58_append_tail_mem (by simp; omega) (by omega) ha.2 (hrev_last.trans ha0.symm)] at hxm
          rcases hxm with hx1 | hxa
          · exact absurd hx2 (hpdj x (List.mem_reverse.mp hx1))
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx2
            exact e58_getElem_eq p₂ _ _ (h2oO i hi (has _ hxa))
        have hRl : R.length = p₁.length + a.length + p₂.length - 2 := by
          rw [e58_append_tail_length _ _ (by omega), hm1_l]; omega
        have hR0 : R[0]'(by omega) = w[j₁] := by
          rw [e58_append_getElem_zero _ _ (by omega), e58_append_getElem_zero _ _ (by simp; omega)]
          simp only [List.getElem_reverse]; simpa using h1l
        have hRe : R[R.length - 1]'(by omega) = w[j₂] := by
          rw [e58_append_tail_getElem_last _ p₂ (by omega) (by omega) (hm1_last.trans h20.symm)]
          exact h2l
        have hRint : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < R.length), R[i] ∉ w := by
          intro i hi1 hi2 hiw
          have hne0 : R[i] ≠ w[j₁] := fun h => by
            have := e58_getElem_inj hRp.2 (by omega) (by omega) (h.trans hR0.symm); omega
          have hnel : R[i] ≠ w[j₂] := fun h => by
            have := e58_getElem_inj hRp.2 (by omega) (by omega) (h.trans hRe.symm); omega
          have hm : R[i] ∈ R := List.getElem_mem _
          rw [e58_append_tail_mem (by omega) (by omega) hp₂.2 (hm1_last.trans h20.symm),
            e58_append_tail_mem (by simp; omega) (by omega) ha.2 (hrev_last.trans ha0.symm)] at hm
          rcases hm with (h1m | ham) | h2m
          · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp h1m)
            have hkl := h1oC k hk (hke.symm ▸ hiw)
            exact hne0 (hke.symm.trans ((e58_getElem_eq p₁ _ _ hkl).trans h1l))
          · exact hodisj _ (has _ ham) hiw
          · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp h2m
            have hkl := h2oC k hk (hke.symm ▸ hiw)
            exact hnel (hke.symm.trans ((e58_getElem_eq p₂ _ _ hkl).trans h2l))
        have hev := hno_sym hj₁ hj₂ hjne R hRp (by omega) hR0 hRe hRint
        omega
      have he1 := hpar_arc a₁ ha₁ (by omega) ha₁0 ha₁e ha₁s
      have he2 := hpar_arc a₂ ha₂ (by omega) ha₂0 ha₂e ha₂s
      rw [Nat.odd_iff] at hoodd
      omega
    obtain ⟨r₁, hr₁, hr₁e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₁O)
    obtain ⟨r₂, hr₂, hr₂e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₂O)
    obtain ⟨j₁, hj₁, hj₁e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₁C)
    obtain ⟨j₂, hj₂, hj₂e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₂C)
    have hrne : r₁ ≠ r₂ := fun h => by
      have hm1 : o[r₁] ∈ q₁ := hr₁e ▸ List.getElem_mem (show 0 < q₁.length by omega)
      have hm2 : o[r₁] ∈ q₂ := (e58_getElem_eq o hr₁ hr₂ h).trans hr₂e ▸
        List.getElem_mem (show 0 < q₂.length by omega)
      exact hqdj _ hm1 hm2
    have hjne : j₁ ≠ j₂ := fun h => by
      have hm1 : w[j₁] ∈ q₁ := hj₁e ▸ List.getElem_mem (show q₁.length - 1 < q₁.length by omega)
      have hm2 : w[j₁] ∈ q₂ := (e58_getElem_eq w hj₁ hj₂ h).trans hj₂e ▸
        List.getElem_mem (show q₂.length - 1 < q₂.length by omega)
      exact hqdj _ hm1 hm2
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · exact hbuild q₁ q₂ hq₁ hq₂ hq₁2 hq₂2 hqdj hr₁ hr₂ hj₁ hj₂ hlt hjne
        hr₁e.symm hr₂e.symm hj₁e.symm hj₂e.symm
        (fun i hi hm => hq₁oO i hi (List.mem_toFinset.mpr hm))
        (fun i hi hm => hq₂oO i hi (List.mem_toFinset.mpr hm))
        (fun i hi hm => hq₁oC i hi (List.mem_toFinset.mpr hm))
        (fun i hi hm => hq₂oC i hi (List.mem_toFinset.mpr hm))
    · exact hbuild q₂ q₁ hq₂ hq₁ hq₂2 hq₁2 (fun x h2 h1 => hqdj x h1 h2)
        hr₂ hr₁ hj₂ hj₁ hgt hjne.symm
        hr₂e.symm hr₁e.symm hj₂e.symm hj₁e.symm
        (fun i hi hm => hq₂oO i hi (List.mem_toFinset.mpr hm))
        (fun i hi hm => hq₁oO i hi (List.mem_toFinset.mpr hm))
        (fun i hi hm => hq₂oC i hi (List.mem_toFinset.mpr hm))
        (fun i hi hm => hq₁oC i hi (List.mem_toFinset.mpr hm))
  have hno_touch : ∀ {j : ℕ} (hj : j < w.length) (o : List W),
      e58_isPath H o → e58_isClosedWalk H o → 3 ≤ o.length → Odd o.length →
      (∀ x ∈ o, x ∉ w ∨ x = w[j]) → False := by
    intro j hj o hop hocw ho3 hoodd hosub
    by_cases hmem : w[j] ∈ o
    · obtain ⟨r₀, hr₀, hr₀e⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨o', ho'p, ho'cw, ho'l, ho'0, ho'mem⟩ := e58_rotate_cycle hop hocw hr₀
      have ho'0w : o'[0]'(by omega) = w[j] := ho'0.trans hr₀e
      have hAne : (((o'.toFinset.erase w[j] : Finset W) : Set W) ∩ ({w[j]}ᶜ : Set W)).Nonempty := by
        have : 0 < (o'.toFinset.erase w[j]).card := by
          rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr ((ho'mem _).mpr hmem)),
            List.toFinset_card_of_nodup ho'p.2]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp this
        exact ⟨x, hx, (Finset.mem_erase.mp hx).1⟩
      have hBne : (((w.toFinset.erase w[j] : Finset W) : Set W) ∩ ({w[j]}ᶜ : Set W)).Nonempty := by
        have : 0 < (w.toFinset.erase w[j]).card := by
          rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem hj)),
            List.toFinset_card_of_nodup hwp.2]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp this
        exact ⟨x, hx, (Finset.mem_erase.mp hx).1⟩
      obtain ⟨q, hqp, hqnwj, hq0, hql, hqoA, hqoB⟩ :=
        e58_exists_shortest_path (h2conn w[j]) hAne hBne
      obtain ⟨hq0ne, hq0o'⟩ := Finset.mem_erase.mp hq0
      obtain ⟨hqlne, hqlw⟩ := Finset.mem_erase.mp hql
      obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq0o')
      obtain ⟨j₂, hj₂, hj₂e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hqlw)
      have hrpos : 0 < r := by
        by_contra h0
        exact hq0ne (hre.symm.trans ((e58_getElem_eq o' _ _ (by omega : r = 0)).trans ho'0w))
      have hjne : j ≠ j₂ := fun h => hqlne (hj₂e.symm.trans (e58_getElem_eq w _ _ h.symm))
      have hq2 : 2 ≤ q.length := by
        have := hqp.1.1
        by_contra hlt
        have hq0w : q[0]'(by omega) ∈ w :=
          (e58_getElem_eq q _ _ (by omega : 0 = q.length - 1)) ▸ List.mem_toFinset.mp hqlw
        rcases hosub _ ((ho'mem _).mp (List.mem_toFinset.mp hq0o')) with hnw | heq
        · exact hnw hq0w
        · exact hq0ne heq
      obtain ⟨a₁, a₂, ha₁, ha₂, ha₁l, ha₂l, ha₁0, ha₁e, ha₂0, ha₂e, ha₁s, ha₂s⟩ :=
        e58_cycle_two_arcs ho'p ho'cw hrpos hr
      have hpar_arc : ∀ (a : List W) (ha : e58_isPath H a), 2 ≤ a.length →
          a[0]'(by have := ha.1.1; omega) = w[j] →
          a[a.length - 1]'(by have := ha.1.1; omega) = o'[r] →
          (∀ x ∈ a, x ∈ o') →
          ((a.length - 1) + (q.length - 1) + j + j₂) % 2 = 0 := by
        intro a ha ha2 ha0 hae has
        set R := a ++ q.tail
        have hRp : e58_isPath H R := by
          refine e58_isPath_append_eq ha hqp (hae.trans hre) ?_
          intro x hxa hxq
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxq
          have hne : q[i] ≠ w[j] := hqnwj _ (List.getElem_mem hi)
          have hi0 := hqoA i hi (Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr (has _ hxa)⟩)
          exact e58_getElem_eq q _ _ hi0
        have hRl : R.length = a.length + q.length - 1 := e58_append_tail_length a q (by omega)
        have hR0 : R[0]'(by omega) = w[j] := by
          rw [e58_append_getElem_zero a q.tail (by omega)]; exact ha0
        have hRe : R[R.length - 1]'(by omega) = w[j₂] := by
          rw [e58_append_tail_getElem_last a q (by omega) (by omega) (hae.trans hre)]
          exact hj₂e.symm
        have hRint : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < R.length), R[i] ∉ w := by
          intro i hi1 hi2 hiw
          have hne0 : R[i] ≠ w[j] := fun h => by
            have := e58_getElem_inj hRp.2 (by omega) (by omega) (h.trans hR0.symm); omega
          have hnel : R[i] ≠ w[j₂] := fun h => by
            have := e58_getElem_inj hRp.2 (by omega) (by omega) (h.trans hRe.symm); omega
          have hm : R[i] ∈ R := List.getElem_mem _
          rw [e58_append_tail_mem (by omega) (by omega) hqp.2 (hae.trans hre)] at hm
          rcases hm with ham | hqm
          · rcases hosub _ ((ho'mem _).mp (has _ ham)) with hnw | heq
            · exact hnw hiw
            · exact hne0 heq
          · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hqm
            have hkl := hqoB k hk (Finset.mem_erase.mpr
              ⟨hqnwj _ (List.getElem_mem hk), List.mem_toFinset.mpr (hke.symm ▸ hiw)⟩)
            exact hnel (hke.symm.trans ((e58_getElem_eq q _ _ hkl).trans hj₂e.symm))
        have hev := hno_sym hj hj₂ hjne R hRp (by omega) hR0 hRe hRint
        omega
      have he1 := hpar_arc a₁ ha₁ (by omega) (ha₁0.trans ho'0w) ha₁e ha₁s
      have he2 := hpar_arc a₂ ha₂ (by omega) (ha₂0.trans ho'0w) ha₂e ha₂s
      rw [Nat.odd_iff] at hoodd
      omega
    · refine hno_disj o hop hocw ho3 hoodd fun x hx hxw => ?_
      rcases hosub x hx with hnw | rfl
      · exact hnw hxw
      · exact hmem hx
  have hpar_uniq : ∀ {z : W} (_ : z ∉ w)
      {r₁ r₂ : List W} (h₁ : e58_isPath H r₁) (h₂ : e58_isPath H r₂)
      {j₁ j₂ : ℕ} (hj₁ : j₁ < w.length) (hj₂ : j₂ < w.length),
      r₁[0]'(by have := h₁.1.1; omega) = z →
      r₂[0]'(by have := h₂.1.1; omega) = z →
      r₁[r₁.length - 1]'(by have := h₁.1.1; omega) = w[j₁] →
      r₂[r₂.length - 1]'(by have := h₂.1.1; omega) = w[j₂] →
      (∀ i (hi : i + 1 < r₁.length), r₁[i] ∉ w) →
      (∀ i (hi : i + 1 < r₂.length), r₂[i] ∉ w) →
      ((r₁.length - 1) + j₁) % 2 = ((r₂.length - 1) + j₂) % 2 := by
    intro z hzw r₁ r₂ h₁ h₂ j₁ j₂ hj₁ hj₂ h10 h20 h1l h2l h1o h2o
    have hr₁2 : 2 ≤ r₁.length := by
      have := h₁.1.1
      by_contra hlt
      exact hzw (h10 ▸ (e58_getElem_eq r₁ _ _ (by omega : 0 = r₁.length - 1)) ▸
        h1l ▸ List.getElem_mem hj₁)
    have hr₂2 : 2 ≤ r₂.length := by
      have := h₂.1.1
      by_contra hlt
      exact hzw (h20 ▸ (e58_getElem_eq r₂ _ _ (by omega : 0 = r₂.length - 1)) ▸
        h2l ▸ List.getElem_mem hj₂)
    by_contra hne_par
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      have hcw := e58_closed_walk_of_two_walks h₁.1 (e58_isWalk_reverse h₂.1) hr₁2
        (by simp [hr₂2])
        (by rw [List.getElem_reverse]; simpa [h1l] using h2l.symm)
        (by simp only [List.getElem_reverse, List.length_reverse]
            rw [e58_getElem_eq r₂ _ _ (by omega : r₂.length - 1 - (r₂.length - 1) = 0)]
            exact h20.trans h10.symm)
      set cw := e58_seg r₁ 0 (r₁.length - 1) ++ e58_seg r₂.reverse 0 (r₂.reverse.length - 1)
      have hcw_odd : Odd cw.length := Nat.odd_iff.mpr (by rw [hcw.2.1, List.length_reverse]; omega)
      obtain ⟨o, hop, hocw, ho3, hoodd, hosub⟩ :=
        e58_odd_closed_walk_to_cycle cw.length cw rfl hcw.1 hcw_odd
      refine hno_touch hj₁ o hop hocw ho3 hoodd fun x hx => ?_
      rcases hcw.2.2 x (hosub x hx) with hm | hm
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
        by_cases hil : i + 1 < r₁.length
        · exact Or.inl (h1o i hil)
        · exact Or.inr ((e58_getElem_eq r₁ _ _ (by omega)).trans h1l)
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hm)
        by_cases hil : i + 1 < r₂.length
        · exact Or.inl (h2o i hil)
        · exact Or.inr ((e58_getElem_eq r₂ _ _ (by omega)).trans h2l)
    · let K := (Finset.range r₁.length).filter (fun i => ∃ hi : i < r₁.length, r₁[i] ∈ r₂)
      have hKne : K.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega,
          h10.symm ▸ h20.symm ▸ List.getElem_mem (by omega)⟩⟩
      let idx := K.max' hKne
      have hidx_sp := Finset.mem_filter.mp (Finset.max'_mem K hKne)
      have hidx_lt : idx < r₁.length := Finset.mem_range.mp hidx_sp.1
      have hidx_mem : r₁[idx] ∈ r₂ := hidx_sp.2.2
      have hidx_max : ∀ i (hi : i < r₁.length), r₁[i] ∈ r₂ → i ≤ idx := fun i hi him =>
        Finset.le_max' K i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, him⟩)
      have hidx_lt' : idx + 1 < r₁.length := by
        by_contra hge
        have : w[j₁] ∈ r₂ := h1l ▸ (e58_getElem_eq r₁ _ _ (by omega : r₁.length - 1 = idx)) ▸ hidx_mem
        obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp this
        by_cases hkl : k + 1 < r₂.length
        · exact h2o k hkl (hke ▸ List.getElem_mem hj₁)
        · have heq : w[j₁] = w[j₂] := hke.symm.trans ((e58_getElem_eq r₂ _ _ (by omega)).trans h2l)
          exact hjeq (e58_getElem_inj hwp.2 hj₁ hj₂ heq)
      obtain ⟨jdx, hjdx_lt, hjdx_eq⟩ := List.mem_iff_getElem.mp hidx_mem
      have hjdx_lt' : jdx + 1 < r₂.length := by
        by_contra hge
        have : r₁[idx] = w[j₂] := hjdx_eq.symm.trans ((e58_getElem_eq r₂ _ _ (by omega)).trans h2l)
        exact h1o idx hidx_lt' (this ▸ List.getElem_mem hj₂)
      by_cases hpeq : idx % 2 = jdx % 2
      · set e₁ := (e58_seg r₁ idx r₁.length).reverse
        set e₂ := e58_seg r₂ jdx r₂.length
        have he₁l : e₁.length = r₁.length - idx := by simp [e₁, e58_seg_length r₁ (le_refl _)]
        have he₂l : e₂.length = r₂.length - jdx := e58_seg_length r₂ (le_refl _)
        have he₁_last : e₁[e₁.length - 1]'(by omega) = r₁[idx] := by
          simp only [e₁, List.getElem_reverse, e58_seg_getElem]
          exact e58_getElem_eq r₁ _ _ (by
            rw [List.length_reverse, e58_seg_length r₁ (le_refl _)]; omega)
        have he₂_zero : e₂[0]'(by omega) = r₁[idx] := by
          rw [e58_seg_getElem, e58_getElem_eq r₂ _ _ (by omega : jdx + 0 = jdx)]; exact hjdx_eq
        set R := e₁ ++ e₂.tail
        have hRp : e58_isPath H R := by
          refine e58_isPath_append_eq
            (e58_isPath_reverse (e58_seg_isPath h₁ hidx_lt (le_refl _)))
            (e58_seg_isPath h₂ hjdx_lt (le_refl _)) (he₁_last.trans he₂_zero.symm) ?_
          intro x hx1 hx2
          rw [List.mem_reverse, e58_seg_mem r₁ (le_refl _)] at hx1
          obtain ⟨i, hi1, hi2, rfl⟩ := hx1
          have := hidx_max i hi2 (e58_seg_mem_orig hx2)
          rw [he₂_zero]; exact e58_getElem_eq r₁ _ _ (by omega)
        have hRl : R.length = (r₁.length - idx) + (r₂.length - jdx) - 1 := by
          rw [e58_append_tail_length e₁ e₂ (by omega), he₁l, he₂l]
        have hR0 : R[0]'(by omega) = w[j₁] := by
          rw [e58_append_getElem_zero e₁ e₂.tail (by omega)]
          simp only [e₁, List.getElem_reverse, e58_seg_getElem]
          exact (e58_getElem_eq r₁ _ _ (by rw [e58_seg_length r₁ (le_refl _)]; omega)).trans h1l
        have hRe : R[R.length - 1]'(by omega) = w[j₂] := by
          rw [e58_append_tail_getElem_last e₁ e₂ (by omega) (by omega)
            (he₁_last.trans he₂_zero.symm), e58_seg_getElem]
          exact (e58_getElem_eq r₂ _ _ (by omega)).trans h2l
        have hRint : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < R.length), R[i] ∉ w := by
          intro i hi1 hi2
          by_cases hlt : i < e₁.length
          · rw [List.getElem_append_left hlt]
            simp only [e₁, List.getElem_reverse, e58_seg_getElem]
            have : (e58_seg r₁ idx r₁.length).length = r₁.length - idx :=
              e58_seg_length r₁ (le_refl r₁.length)
            exact h1o _ (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_tail, e58_seg_getElem]
            exact h2o _ (by omega)
        have hev := hno_sym hj₁ hj₂ hjeq R hRp (by omega) hR0 hRe hRint
        omega
      · have hidx_pos : 1 ≤ idx := by
          by_contra h0
          have hj0 := e58_getElem_inj h₂.2 hjdx_lt (by omega)
            (hjdx_eq.trans ((e58_getElem_eq r₁ _ _ (by omega : idx = 0)).trans (h10.trans h20.symm)))
          omega
        have hjdx_pos : 1 ≤ jdx := by
          by_contra h0
          have hi0 := e58_getElem_inj h₁.2 hidx_lt (by omega)
            (hjdx_eq.symm.trans ((e58_getElem_eq r₂ _ _ (by omega : jdx = 0)).trans (h20.trans h10.symm)))
          omega
        set f₁ := e58_seg r₁ 0 (idx + 1)
        set f₂ := (e58_seg r₂ 0 (jdx + 1)).reverse
        have hf₁l : f₁.length = idx + 1 := e58_seg_length r₁ (by omega)
        have hf₂l : f₂.length = jdx + 1 := by
          dsimp only [f₂]; rw [List.length_reverse, e58_seg_length r₂ (by omega)]; omega
        have hf₁w : e58_isWalk H f₁ := e58_seg_isWalk h₁.1 (by omega) (by omega)
        have hf₂w : e58_isWalk H f₂ :=
          e58_isWalk_reverse (e58_seg_isWalk h₂.1 (by omega) (by omega))
        have hsf₁ : (e58_seg r₁ 0 (idx + 1)).length = idx + 1 := by
          rw [e58_seg_length r₁ (by omega)]; omega
        have hsf₂ : (e58_seg r₂ 0 (jdx + 1)).length = jdx + 1 := by
          rw [e58_seg_length r₂ (by omega)]; omega
        have hcw := e58_closed_walk_of_two_walks hf₁w hf₂w (by omega) (by omega)
          (by simp only [f₁, f₂, List.getElem_reverse, e58_seg_getElem]
              rw [e58_getElem_eq r₁ (by omega) (by omega)
                    (show 0 + ((e58_seg r₁ 0 (idx + 1)).length - 1) = idx by omega),
                e58_getElem_eq r₂ (by omega) (by omega)
                    (show 0 + ((e58_seg r₂ 0 (jdx + 1)).length - 1 - 0) = jdx by omega)]
              exact hjdx_eq.symm)
          (by simp only [f₁, f₂, List.getElem_reverse, e58_seg_getElem, List.length_reverse]
              rw [e58_getElem_eq r₂ (by omega) (by omega)
                    (show 0 + ((e58_seg r₂ 0 (jdx + 1)).length - 1 -
                      ((e58_seg r₂ 0 (jdx + 1)).length - 1)) = 0 by omega),
                e58_getElem_eq r₁ (by omega) (by omega) (show 0 + 0 = 0 by omega)]
              exact h20.trans h10.symm)
        set cw := e58_seg f₁ 0 (f₁.length - 1) ++ e58_seg f₂ 0 (f₂.length - 1)
        have hcw_odd : Odd cw.length := Nat.odd_iff.mpr (by rw [hcw.2.1, hf₁l, hf₂l]; omega)
        obtain ⟨o, hop, hocw, ho3, hoodd, hosub⟩ :=
          e58_odd_closed_walk_to_cycle cw.length cw rfl hcw.1 hcw_odd
        refine hno_disj o hop hocw ho3 hoodd fun x hx => ?_
        rcases hcw.2.2 x (hosub x hx) with hm | hm
        · obtain ⟨i, _, hi, rfl⟩ := (e58_seg_mem r₁ (by omega)).mp hm
          exact h1o i (by omega)
        · rw [List.mem_reverse, e58_seg_mem r₂ (by omega)] at hm
          obtain ⟨i, _, hi, rfl⟩ := hm
          exact h2o i (by omega)
  have hex_path : ∀ z : W, z ∉ w →
      ∃ (r : List W) (hr : e58_isPath H r) (j : ℕ) (_ : j < w.length),
        r[0]'(by have := hr.1.1; omega) = z ∧
        r[r.length - 1]'(by have := hr.1.1; omega) = w[j] ∧
        ∀ i (hi : i + 1 < r.length), r[i] ∉ w := by
    intro z _
    have hWne : ((w.toFinset : Set W) ∩ Set.univ).Nonempty :=
      ⟨w[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega)), trivial⟩
    obtain ⟨r, hrp, _, hr0, hrl, _, hro⟩ :=
      e58_exists_shortest_path (A := {z}) (e58_induce_univ_connected hconn)
        ⟨z, Set.mem_singleton z, trivial⟩ hWne
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hrl)
    exact ⟨r, hrp, j, hj, Set.mem_singleton_iff.mp hr0, hje.symm, fun i hi hiw => by
      have := hro i (by omega) (List.mem_toFinset.mpr hiw); omega⟩
  let colNat : W → ℕ := fun z =>
    if hz : z ∈ w then (List.mem_iff_getElem.mp hz).choose % 2
    else
      let r := (hex_path z hz).choose
      let j := (hex_path z hz).choose_spec.choose_spec.choose
      ((r.length - 1) + j) % 2
  have hcol_in : ∀ {j : ℕ} (hj : j < w.length), colNat w[j] = j % 2 := by
    intro j hj
    have hm : w[j] ∈ w := List.getElem_mem hj
    simp only [colNat, dif_pos hm]
    have hsp := (List.mem_iff_getElem.mp hm).choose_spec
    have := e58_getElem_inj hwp.2 hsp.1 hj hsp.2
    rw [this]
  have hcol_out : ∀ {z : W} (hz : z ∉ w) {r : List W} (hr : e58_isPath H r)
      {j : ℕ} (hj : j < w.length),
      r[0]'(by have := hr.1.1; omega) = z →
      r[r.length - 1]'(by have := hr.1.1; omega) = w[j] →
      (∀ i (hi : i + 1 < r.length), r[i] ∉ w) →
      colNat z = ((r.length - 1) + j) % 2 := by
    intro z hz r hr j hj hr0 hrl hro
    simp only [colNat, dif_neg hz]
    have h1 := (hex_path z hz).choose_spec
    have h2 := h1.choose_spec.choose_spec
    exact hpar_uniq hz h1.choose hr h2.choose hj h2.choose_spec.1 hr0
      h2.choose_spec.2.1 hrl h2.choose_spec.2.2 hro
  refine hnot2 ⟨SimpleGraph.Coloring.mk
    (fun z => ⟨colNat z % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u v huv heq
  have hmod : colNat u % 2 = colNat v % 2 := congrArg Fin.val heq
  by_cases hu : u ∈ w <;> by_cases hv : v ∈ w
  · obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j₂, hj₂, rfl⟩ := List.mem_iff_getElem.mp hv
    have hjne : j₁ ≠ j₂ := fun h => huv.ne (e58_getElem_eq w _ _ h)
    have hp2 : e58_isPath H [w[j₁], w[j₂]] :=
      ⟨⟨by simp, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; exact huv⟩, by simp [huv.ne]⟩
    have hev := hno_sym hj₁ hj₂ hjne [w[j₁], w[j₂]] hp2 (by simp) rfl rfl
      (fun i hi1 hi2 => by simp at hi2; omega)
    rw [hcol_in hj₁, hcol_in hj₂] at hmod
    simp at hev; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
    have hp2 : e58_isPath H [v, w[j]] :=
      ⟨⟨by simp, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; exact huv.symm⟩, by simp [huv.ne']⟩
    have hcv := hcol_out hv hp2 hj rfl rfl (fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; exact hv)
    rw [hcol_in hj, hcv] at hmod; simp at hmod; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hp2 : e58_isPath H [u, w[j]] :=
      ⟨⟨by simp, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; exact huv⟩, by simp [huv.ne]⟩
    have hcu := hcol_out hu hp2 hj rfl rfl (fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; exact hu)
    rw [hcol_in hj, hcu] at hmod; simp at hmod; omega
  · obtain ⟨r₁, hr₁, j₁, hj₁, hr₁0, hr₁l, hr₁o⟩ := hex_path u hu
    have hcu := hcol_out hu hr₁ hj₁ hr₁0 hr₁l hr₁o
    by_cases hvr : v ∈ r₁
    · obtain ⟨idx, hidx, hidxe⟩ := List.mem_iff_getElem.mp hvr
      have hidx_pos : 1 ≤ idx := by
        by_contra h0
        exact huv.ne' (hidxe.symm.trans ((e58_getElem_eq r₁ _ _ (by omega : idx = 0)).trans hr₁0))
      have hidx_lt : idx + 1 < r₁.length := by
        by_contra hge
        exact hv (hidxe.symm.trans ((e58_getElem_eq r₁ _ _ (by omega)).trans hr₁l) ▸
          List.getElem_mem hj₁)
      by_cases hip : idx % 2 = 0
      · set cyc := e58_seg r₁ 0 (idx + 1)
        have hcl : cyc.length = idx + 1 := e58_seg_length r₁ (by omega)
        have hcp : e58_isPath H cyc := e58_seg_isPath hr₁ (by omega) (by omega)
        have hccw : e58_isClosedWalk H cyc := ⟨hcp.1, fun _ => by
          rw [e58_seg_getElem, e58_seg_getElem,
            e58_getElem_eq r₁ (by omega) (by omega) (by omega : 0 + (cyc.length - 1) = idx),
            e58_getElem_eq r₁ (by omega) (by omega) (by omega : 0 + 0 = 0), hidxe, hr₁0]
          exact huv.symm⟩
        exact hno_disj cyc hcp hccw (by omega) (Nat.odd_iff.mpr (by omega)) fun x hx => by
          obtain ⟨i, _, hi, rfl⟩ := (e58_seg_mem r₁ (by omega)).mp hx
          exact hr₁o i (by omega)
      · set r₂ := e58_seg r₁ idx r₁.length
        have hr₂l : r₂.length = r₁.length - idx := e58_seg_length r₁ (le_refl _)
        have hr₂p : e58_isPath H r₂ := e58_seg_isPath hr₁ hidx (le_refl _)
        have hcv := hcol_out hv hr₂p hj₁
          (by rw [e58_seg_getElem,
                e58_getElem_eq r₁ (by omega) (by omega) (by omega : idx + 0 = idx)]
              exact hidxe)
          (by rw [e58_seg_getElem,
                e58_getElem_eq r₁ (by omega) (by omega)
                  (show idx + (r₂.length - 1) = r₁.length - 1 by omega)]
              exact hr₁l)
          (fun i hi => by rw [e58_seg_getElem]; exact hr₁o _ (by omega))
        rw [hcu, hcv, hr₂l] at hmod; omega
    · have hvp : e58_isPath H (v :: r₁) :=
        ⟨⟨by simp, fun i hi => by
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hr₁0]; exact huv.symm
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hr₁.1.2 i' (by simp at hi; omega)⟩,
          List.nodup_cons.mpr ⟨hvr, hr₁.2⟩⟩
      have hcv := hcol_out hv hvp hj₁ rfl
        (by have := hr₁.1.1
            simp only [List.length_cons, Nat.add_sub_cancel]
            rw [e58_getElem_eq (v :: r₁) (by simp) (by simp; omega)
                (show r₁.length = (r₁.length - 1) + 1 by omega),
              List.getElem_cons_succ]
            exact hr₁l)
        (fun i hi => by
          cases i with
          | zero => exact hv
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hr₁o i' (by simp at hi; omega))
      have := hr₁.1.1
      rw [hcu, hcv] at hmod; simp at hmod; omega
-- ============================================================================
-- Section F: Nonemptiness of X(q) for every longest simple path q
-- ============================================================================

theorem e58_longest_path_nb {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {q : List W} (hqp : e58_isPath H q)
    (hqmax : ∀ r : List W, e58_isPath H r → r.length ≤ q.length) :
    let m := q.length - 1
    let N := (Finset.range m).filter
      (fun i => ∃ hi : i < q.length, H.Adj q[i] (q[m]'(by have := hqp.1.1; omega)))
    (∀ u : W, H.Adj (q[m]'(by have := hqp.1.1; omega)) u → u ∈ q) ∧
    N.card = (Finset.univ.filter (H.Adj (q[m]'(by have := hqp.1.1; omega)))).card ∧
    (Finset.univ.filter (H.Adj (q[m]'(by have := hqp.1.1; omega)))).card ≤ m := by
  have hql := hqp.1.1
  set m := q.length - 1
  have hin : ∀ u : W, H.Adj (q[m]'(by omega)) u → u ∈ q := by
    intro u hu
    by_contra hun
    have hpp : e58_isPath H (q ++ [u]) :=
      e58_isPath_append hqp (e58_isPath_singleton H u) hu (fun x hx hxu => by
        rw [List.mem_singleton] at hxu; exact hun (hxu ▸ hx))
    have := hqmax (q ++ [u]) hpp
    simp at this
  set N := (Finset.range m).filter (fun i => ∃ hi : i < q.length, H.Adj q[i] (q[m]'(by omega)))
  set NB := Finset.univ.filter (H.Adj (q[m]'(by omega)))
  have hcard : N.card = NB.card := by
    refine Finset.card_bij (fun i hi => q[i]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2.symm⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      exact e58_getElem_inj hqp.2 (by omega) (by omega) heq
    · intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hin u hadj)
      have him : i < m := by
        by_contra hge
        exact hadj.ne' (e58_getElem_eq q _ _ (by omega))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hi, hadj.symm⟩, rfl⟩
  have hle : NB.card ≤ m := by
    rw [← hcard]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  exact ⟨hin, hcard, hle⟩


end OpenProofs.Lib
