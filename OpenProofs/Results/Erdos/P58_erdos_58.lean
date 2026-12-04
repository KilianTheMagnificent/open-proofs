import FormalConjectures.ErdosProblems.«58»
import OpenProofs.Lib.Erdos58Aux

/-!
# `Erdos58.erdos_58`

Upstream: `Erdos58.erdos_58` (category research solved), `FormalConjectures/ErdosProblems/58.lean` line 42.
Proof idea: Gyárfás (1992). Handle `k = 0` by parity coloring odd-cycle-free graphs, then reduce to
finite graphs via De Bruijn–Erdős compactness (Tychonoff on `V → Fin m` with discrete topology). Any
minimal non-`m`-colorable finite induced subgraph `H` (`m ≥ 2`) is 2-connected, non-bipartite, has at
least `m + 1` vertices, and has minimum degree at least `m`. For `k ≥ 1`, we prove directly that any
finite 2-connected non-bipartite graph `H` of minimum degree at least `2k + 1` with at most `k` odd
cycle lengths must be complete on `2k + 2` vertices: take a longest simple path `p` (`m` edges), split
`N_H(p[m])` by index parity into `X(p)` and `Y(p)`, show `X(q)` is nonempty for every longest path `q`
via an odd-parity ear (using a 2-path ear-Menger lemma) and three sumset odd-cycle families (plus a
4-cycle check at `k = 1`), and analyze equality in the difference-set bound `|X| + |Y| ≤ 2|D| + 1` via
suffix rotations (`x₁ ≥ 3` yields an odd cycle strictly longer than `d_max + 2`; `x₁ = 1` forces
`c = 2k + 2`, `V(H) = C`, and `H = K_{2k+2}`). Applying this at `m = 2k + 2` gives `χ(G) ≤ 2k + 2`,
and at `m = 2k + 1` yields `χ(G) = 2k + 2 ↔ K_{2k+2} ⊑ G`.
-/

open Erdos58
open OpenProofs.Lib

namespace OpenProofs.Erdos58

private theorem e58_fam1 {W : Type*} {H : SimpleGraph W} {w R : List W} {c b a ℓ y₁ y₃ : ℕ}
    (hwp : e58_isPath H w) (hwl : w.length = c)
    (hba : b < a) (ha_le : a ≤ c - 2)
    (hRp : e58_isPath H R) (hR2 : 2 ≤ R.length) (hℓ : ℓ = R.length - 1)
    (hR0 : R[0]'(by omega) = w[b]'(by omega))
    (hRl : R[R.length - 1]'(by omega) = w[a]'(by omega))
    (hRpar : ((R.length - 1) + (a - b)) % 2 = 1)
    (hR_mem_w : ∀ x ∈ R, x ∈ w → x = w[b]'(by omega) ∨ x = w[a]'(by omega))
    (hy₁b : y₁ ≤ b) (hy₁ev : y₁ % 2 = 0)
    (hy₁adj : H.Adj (w[y₁]'(by omega)) (w[c - 1]'(by omega)))
    (hay₃ : a ≤ y₃) (hy₃le : y₃ ≤ c - 2) (hy₃ev : y₃ % 2 = 0)
    (hy₃adj : H.Adj (w[y₃]'(by omega)) (w[c - 1]'(by omega))) :
    (b - y₁) + (ℓ + (y₃ - a) + 2) ∈ H.oddCycleLengths := by
  set s₁ := e58_seg w y₁ (b + 1)
  set s₃ := e58_seg w a (y₃ + 1)
  have hs₁l : s₁.length = b - y₁ + 1 := by
    dsimp only [s₁]; rw [e58_seg_length w (by omega)]; omega
  have hs₃l : s₃.length = y₃ - a + 1 := by
    dsimp only [s₃]; rw [e58_seg_length w (by omega)]; omega
  have hs₁e : s₁[s₁.length - 1]'(by omega) = w[b]'(by omega) := by
    rw [e58_seg_getElem]; exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hs₃0 : s₃[0]'(by omega) = w[a]'(by omega) := by
    rw [e58_seg_getElem]; exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hp12 : e58_isPath H (s₁ ++ R.tail) := by
    refine e58_isPath_append_eq (e58_seg_isPath hwp (by omega) (by omega)) hRp
      (hs₁e.trans hR0.symm) ?_
    intro x hx1 hxR
    rcases hR_mem_w x hxR (e58_seg_mem_orig hx1) with rfl | rfl
    · exact hR0.symm
    · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp hx1
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
  have hl12 : (s₁ ++ R.tail).length = b - y₁ + 1 + ℓ := by
    rw [e58_append_tail_length s₁ R (by omega), hs₁l]; omega
  have he12 : (s₁ ++ R.tail)[(s₁ ++ R.tail).length - 1]'(by omega) = w[a]'(by omega) := by
    rw [e58_append_tail_getElem_last s₁ R (by omega) (by omega) (hs₁e.trans hR0.symm)]; exact hRl
  set p123 := (s₁ ++ R.tail) ++ s₃.tail
  have hp123 : e58_isPath H p123 := by
    refine e58_isPath_append_eq hp12 (e58_seg_isPath hwp (by omega) (by omega))
      (he12.trans hs₃0.symm) ?_
    intro x hxm hx3
    rw [e58_append_tail_mem (by omega) (by omega) hRp.2 (hs₁e.trans hR0.symm)] at hxm
    obtain ⟨j, hj1, _, hje⟩ := (e58_seg_mem w (by omega)).mp hx3
    rcases hxm with hx1 | hxR
    · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp hx1
      have := e58_getElem_inj hwp.2 (by omega) (by omega) (hie.trans hje.symm); omega
    · rcases hR_mem_w x hxR (e58_seg_mem_orig hx3) with rfl | rfl
      · have := e58_getElem_inj hwp.2 (by omega) (by omega) hje; omega
      · exact hs₃0.symm
  have hl123 : p123.length = b - y₁ + 1 + ℓ + (y₃ - a) := by
    rw [e58_append_tail_length _ s₃ (by omega), hl12, hs₃l]; omega
  have he123 : p123[p123.length - 1]'(by omega) = w[y₃]'(by omega) := by
    rw [e58_append_tail_getElem_last _ s₃ (by omega) (by omega) (he12.trans hs₃0.symm),
      e58_seg_getElem]
    exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have h0123 : p123[0]'(by omega) = w[y₁]'(by omega) := by
    rw [e58_append_getElem_zero _ _ (by omega), e58_append_getElem_zero _ _ (by omega),
      e58_seg_getElem]
    exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hcm1_out : ∀ x ∈ p123, x ∉ ([w[c - 1]'(by omega)] : List W) := by
    intro x hxm hxc
    rw [List.mem_singleton] at hxc; subst hxc
    rw [e58_append_tail_mem (by omega) (show 0 < s₃.length by omega)
        (e58_seg_nodup hwp.2 _ _ : s₃.Nodup) (he12.trans hs₃0.symm),
      e58_append_tail_mem (by omega) (by omega) hRp.2 (hs₁e.trans hR0.symm)] at hxm
    rcases hxm with (h1 | hR) | h3
    · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp h1
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
    · rcases hR_mem_w _ hR (List.getElem_mem (by omega)) with h | h <;>
        (have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega)
    · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp h3
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
  set cyc := p123 ++ [w[c - 1]'(by omega)]
  have hcycp : e58_isPath H cyc :=
    e58_isPath_append hp123 (e58_isPath_singleton H _) (he123.symm ▸ hy₃adj) hcm1_out
  have hcycl : cyc.length = (b - y₁) + (ℓ + (y₃ - a) + 2) := by
    dsimp only [cyc]; rw [List.length_append, List.length_singleton, hl123]; omega
  have hmem := e58_cycle_of_list hcycp (by omega) (by
    rw [e58_append_getElem_last p123 _ (by simp), e58_append_getElem_zero p123 _ (by omega), h0123]
    exact hy₁adj.symm)
  rw [hcycl] at hmem
  exact ⟨hmem, Nat.odd_iff.mpr (by omega)⟩

private theorem e58_fam2 {W : Type*} {H : SimpleGraph W} {w R : List W} {c b a ℓ y₂ y₃ : ℕ}
    (hwp : e58_isPath H w) (hwl : w.length = c)
    (hba : b < a) (ha_le : a ≤ c - 2)
    (hRp : e58_isPath H R) (hR2 : 2 ≤ R.length) (hℓ : ℓ = R.length - 1)
    (hR0 : R[0]'(by omega) = w[b]'(by omega))
    (hRl : R[R.length - 1]'(by omega) = w[a]'(by omega))
    (hRpar : ((R.length - 1) + (a - b)) % 2 = 1)
    (hR_mem_w : ∀ x ∈ R, x ∈ w → x = w[b]'(by omega) ∨ x = w[a]'(by omega))
    (hby₂ : b < y₂) (hy₂a : y₂ < a) (hy₂ev : y₂ % 2 = 0)
    (hy₂adj : H.Adj (w[y₂]'(by omega)) (w[c - 1]'(by omega)))
    (hay₃ : a ≤ y₃) (hy₃le : y₃ ≤ c - 2) (hy₃ev : y₃ % 2 = 0)
    (hy₃adj : H.Adj (w[y₃]'(by omega)) (w[c - 1]'(by omega))) :
    (y₂ - b) + (ℓ + (y₃ - a) + 2) ∈ H.oddCycleLengths := by
  set s₃ := e58_seg w a (y₃ + 1)
  have hs₃l : s₃.length = y₃ - a + 1 := by
    dsimp only [s₃]; rw [e58_seg_length w (by omega)]; omega
  have hs₃0 : s₃[0]'(by omega) = w[a]'(by omega) := by
    rw [e58_seg_getElem]; exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hp1 : e58_isPath H (R ++ s₃.tail) := by
    refine e58_isPath_append_eq hRp (e58_seg_isPath hwp (by omega) (by omega))
      (hRl.trans hs₃0.symm) ?_
    intro x hxR hx3
    rcases hR_mem_w x hxR (e58_seg_mem_orig hx3) with rfl | rfl
    · obtain ⟨i, hi1, _, hie⟩ := (e58_seg_mem w (by omega)).mp hx3
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
    · exact hs₃0.symm
  have hl1 : (R ++ s₃.tail).length = ℓ + 1 + (y₃ - a) := by
    rw [e58_append_tail_length R s₃ (by omega), hs₃l]; omega
  have he1 : (R ++ s₃.tail)[(R ++ s₃.tail).length - 1]'(by omega) = w[y₃]'(by omega) := by
    rw [e58_append_tail_getElem_last R s₃ (by omega) (by omega) (hRl.trans hs₃0.symm),
      e58_seg_getElem]
    exact e58_getElem_eq w (by omega) (by omega) (by omega)
  set s₂ := (e58_seg w (b + 1) (y₂ + 1)).reverse
  have hs₂_seg : (e58_seg w (b + 1) (y₂ + 1)).length = y₂ - b := by
    rw [e58_seg_length w (by omega)]; omega
  have hs₂l : s₂.length = y₂ - b := by dsimp only [s₂]; rw [List.length_reverse, hs₂_seg]
  have hs₂p : e58_isPath H (w[c - 1]'(by omega) :: s₂) := by
    refine ⟨⟨by simp, fun i hi => ?_⟩,
      List.nodup_cons.mpr ⟨?_, List.nodup_reverse.mpr (e58_seg_nodup hwp.2 _ _)⟩⟩
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, s₂, List.getElem_reverse,
          e58_seg_getElem]
        rw [e58_getElem_eq w (by omega) (by omega)
          (show b + 1 + ((e58_seg w (b + 1) (y₂ + 1)).length - 1 - 0) = y₂ by omega)]
        exact hy₂adj.symm
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact (e58_isPath_reverse (e58_seg_isPath hwp (by omega) (by omega))).1.2 i'
          (by rw [List.length_cons] at hi; rw [List.length_reverse, hs₂_seg]; omega)
    · intro hm
      rw [List.mem_reverse, e58_seg_mem w (by omega)] at hm
      obtain ⟨i, _, hi, hie⟩ := hm
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
  have hdj : ∀ x ∈ R ++ s₃.tail, x ∉ w[c - 1]'(by omega) :: s₂ := by
    intro x hx1 hx2
    rw [e58_append_tail_mem (by omega) (show 0 < s₃.length by omega)
        (e58_seg_nodup hwp.2 _ _ : s₃.Nodup) (hRl.trans hs₃0.symm)] at hx1
    rw [List.mem_cons] at hx2
    rcases hx2 with rfl | hxs₂
    · rcases hx1 with hR | h3
      · rcases hR_mem_w _ hR (List.getElem_mem (by omega)) with h | h <;>
          (have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega)
      · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp h3
        have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
    · rw [List.mem_reverse, e58_seg_mem w (by omega)] at hxs₂
      obtain ⟨j, hj1, hj2, rfl⟩ := hxs₂
      rcases hx1 with hR | h3
      · rcases hR_mem_w _ hR (List.getElem_mem (by omega)) with h | h <;>
          (have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega)
      · obtain ⟨i, hi1, _, hie⟩ := (e58_seg_mem w (by omega)).mp h3
        have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
  set cyc := (R ++ s₃.tail) ++ (w[c - 1]'(by omega) :: s₂)
  have hcycp : e58_isPath H cyc :=
    e58_isPath_append hp1 hs₂p (by rw [he1, List.getElem_cons_zero]; exact hy₃adj) hdj
  have hcycl : cyc.length = (y₂ - b) + (ℓ + (y₃ - a) + 2) := by
    dsimp only [cyc]; rw [List.length_append, List.length_cons, hl1, hs₂l]; omega
  have hmem := e58_cycle_of_list hcycp (by omega) (by
    rw [e58_append_getElem_last _ _ (by simp), e58_append_getElem_zero _ _ (by omega),
      e58_append_getElem_zero R _ (by omega), hR0]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [e58_getElem_eq (w[c - 1]'(by omega) :: s₂) (by rw [List.length_cons]; omega)
          (by rw [List.length_cons]; omega) (show s₂.length = (s₂.length - 1) + 1 by omega),
      List.getElem_cons_succ]
    simp only [s₂, List.getElem_reverse, e58_seg_getElem, List.length_reverse]
    rw [e58_getElem_eq w (by omega) (by omega)
      (show b + 1 + ((e58_seg w (b + 1) (y₂ + 1)).length - 1 -
        ((e58_seg w (b + 1) (y₂ + 1)).length - 1)) = b + 1 by omega)]
    exact (hwp.1.2 b (by omega)).symm)
  rw [hcycl] at hmem
  exact ⟨hmem, Nat.odd_iff.mpr (by omega)⟩

private theorem e58_fam3 {W : Type*} {H : SimpleGraph W} {w R : List W} {c b a ℓ y₁ y₂ : ℕ}
    (hwp : e58_isPath H w) (hwl : w.length = c)
    (hba : b < a) (ha_le : a ≤ c - 2)
    (hRp : e58_isPath H R) (hR2 : 2 ≤ R.length) (hℓ : ℓ = R.length - 1)
    (hR0 : R[0]'(by omega) = w[b]'(by omega))
    (hRl : R[R.length - 1]'(by omega) = w[a]'(by omega))
    (hRpar : ((R.length - 1) + (a - b)) % 2 = 1)
    (hR_mem_w : ∀ x ∈ R, x ∈ w → x = w[b]'(by omega) ∨ x = w[a]'(by omega))
    (hy₁b : y₁ ≤ b) (hy₁ev : y₁ % 2 = 0)
    (hy₁adj : H.Adj (w[y₁]'(by omega)) (w[c - 1]'(by omega)))
    (hby₂ : b < y₂) (hy₂a : y₂ < a) (hy₂ev : y₂ % 2 = 0)
    (hy₂adj : H.Adj (w[y₂]'(by omega)) (w[c - 1]'(by omega))) :
    (b - y₁) + (ℓ + (a - y₂) + 2) ∈ H.oddCycleLengths := by
  set s₁ := e58_seg w y₁ (b + 1)
  set s₂ := (e58_seg w y₂ (a + 1)).reverse
  have hs₁l : s₁.length = b - y₁ + 1 := by
    dsimp only [s₁]; rw [e58_seg_length w (by omega)]; omega
  have hs₂_seg : (e58_seg w y₂ (a + 1)).length = a - y₂ + 1 := by
    rw [e58_seg_length w (by omega)]; omega
  have hs₂l : s₂.length = a - y₂ + 1 := by dsimp only [s₂]; rw [List.length_reverse, hs₂_seg]
  have hs₁e : s₁[s₁.length - 1]'(by omega) = w[b]'(by omega) := by
    rw [e58_seg_getElem]; exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hs₂0 : s₂[0]'(by omega) = w[a]'(by omega) := by
    simp only [s₂, List.getElem_reverse, e58_seg_getElem]
    exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hs₂e : s₂[s₂.length - 1]'(by omega) = w[y₂]'(by omega) := by
    simp only [s₂, List.getElem_reverse, e58_seg_getElem, List.length_reverse]
    exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hp12 : e58_isPath H (s₁ ++ R.tail) := by
    refine e58_isPath_append_eq (e58_seg_isPath hwp (by omega) (by omega)) hRp
      (hs₁e.trans hR0.symm) ?_
    intro x hx1 hxR
    rcases hR_mem_w x hxR (e58_seg_mem_orig hx1) with rfl | rfl
    · exact hR0.symm
    · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp hx1
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
  have hl12 : (s₁ ++ R.tail).length = b - y₁ + 1 + ℓ := by
    rw [e58_append_tail_length s₁ R (by omega), hs₁l]; omega
  have he12 : (s₁ ++ R.tail)[(s₁ ++ R.tail).length - 1]'(by omega) = w[a]'(by omega) := by
    rw [e58_append_tail_getElem_last s₁ R (by omega) (by omega) (hs₁e.trans hR0.symm)]; exact hRl
  set p123 := (s₁ ++ R.tail) ++ s₂.tail
  have hp123 : e58_isPath H p123 := by
    refine e58_isPath_append_eq hp12
      (e58_isPath_reverse (e58_seg_isPath hwp (by omega) (by omega)))
      (he12.trans hs₂0.symm) ?_
    intro x hxm hx2
    rw [e58_append_tail_mem (by omega) (by omega) hRp.2 (hs₁e.trans hR0.symm)] at hxm
    rw [List.mem_reverse, e58_seg_mem w (by omega)] at hx2
    obtain ⟨j, hj1, _, hje⟩ := hx2
    rcases hxm with hx1 | hxR
    · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp hx1
      have := e58_getElem_inj hwp.2 (by omega) (by omega) (hie.trans hje.symm); omega
    · rcases hR_mem_w x hxR (hje ▸ List.getElem_mem (by omega)) with rfl | rfl
      · have := e58_getElem_inj hwp.2 (by omega) (by omega) hje; omega
      · exact hs₂0.symm
  have hl123 : p123.length = b - y₁ + 1 + ℓ + (a - y₂) := by
    rw [e58_append_tail_length _ s₂ (by omega), hl12, hs₂l]; omega
  have he123 : p123[p123.length - 1]'(by omega) = w[y₂]'(by omega) := by
    rw [e58_append_tail_getElem_last _ s₂ (by omega) (by omega) (he12.trans hs₂0.symm)]
    exact hs₂e
  have h0123 : p123[0]'(by omega) = w[y₁]'(by omega) := by
    rw [e58_append_getElem_zero _ _ (by omega), e58_append_getElem_zero _ _ (by omega),
      e58_seg_getElem]
    exact e58_getElem_eq w (by omega) (by omega) (by omega)
  have hcm1_out : ∀ x ∈ p123, x ∉ ([w[c - 1]'(by omega)] : List W) := by
    intro x hxm hxc
    rw [List.mem_singleton] at hxc; subst hxc
    rw [e58_append_tail_mem (by omega) (show 0 < s₂.length by omega)
        (List.nodup_reverse.mpr (e58_seg_nodup hwp.2 _ _) : s₂.Nodup)
        (he12.trans hs₂0.symm),
      e58_append_tail_mem (by omega) (by omega) hRp.2 (hs₁e.trans hR0.symm)] at hxm
    rcases hxm with (h1 | hR) | h2
    · obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp h1
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
    · rcases hR_mem_w _ hR (List.getElem_mem (by omega)) with h | h <;>
        (have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega)
    · rw [List.mem_reverse, e58_seg_mem w (by omega)] at h2
      obtain ⟨i, _, hi, hie⟩ := h2
      have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
  set cyc := p123 ++ [w[c - 1]'(by omega)]
  have hcycp : e58_isPath H cyc :=
    e58_isPath_append hp123 (e58_isPath_singleton H _) (he123.symm ▸ hy₂adj) hcm1_out
  have hcycl : cyc.length = (b - y₁) + (ℓ + (a - y₂) + 2) := by
    dsimp only [cyc]; rw [List.length_append, List.length_singleton, hl123]; omega
  have hmem := e58_cycle_of_list hcycp (by omega) (by
    rw [e58_append_getElem_last p123 _ (by simp), e58_append_getElem_zero p123 _ (by omega), h0123]
    exact hy₁adj.symm)
  rw [hcycl] at hmem
  exact ⟨hmem, Nat.odd_iff.mpr (by omega)⟩

private theorem e58_longest_path_X_nonempty {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : H.Connected) (h2conn : ∀ v : W, (H.induce ({v}ᶜ : Set W)).Connected)
    (hnot2 : ¬ H.Colorable 2)
    (hdeg : ∀ v : W, 2 * k + 1 ≤ (Finset.univ.filter (H.Adj v)).card)
    (hodd : H.oddCycleLengths.ncard ≤ k)
    {q : List W} (hqp : e58_isPath H q)
    (hqmax : ∀ r : List W, e58_isPath H r → r.length ≤ q.length) :
    let m := q.length - 1
    let N := (Finset.range m).filter
      (fun i => ∃ hi : i < q.length, H.Adj q[i] (q[m]'(by have := hqp.1.1; omega)))
    (N.filter (fun i => i % 2 = m % 2)).Nonempty := by
  classical
  have hql := hqp.1.1
  set m := q.length - 1
  set N := (Finset.range m).filter (fun i => ∃ hi : i < q.length, H.Adj q[i] (q[m]'(by omega)))
  set X := N.filter (fun i => i % 2 = m % 2)
  set Y := N.filter (fun i => i % 2 ≠ m % 2)
  have hnb := e58_longest_path_nb hqp hqmax
  have hNcard : 2 * k + 1 ≤ N.card := by rw [hnb.2.1]; exact hdeg _
  have hm_ge : 2 * k + 1 ≤ m := le_trans (hdeg _) hnb.2.2
  by_contra hXe
  rw [Finset.not_nonempty_iff_eq_empty] at hXe
  have hNY : N = Y := by
    ext i
    simp only [Y, Finset.mem_filter, iff_self_and]
    intro hi heq
    have : i ∈ X := Finset.mem_filter.mpr ⟨hi, heq⟩
    dsimp only [X, N, m] at this
    rw [hXe] at this; exact Finset.notMem_empty _ this
  have hYcard : 2 * k + 1 ≤ Y.card := hNY ▸ hNcard
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hm1_N : m - 1 ∈ N := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, by
      have hs := hqp.1.2 (m - 1) (by omega)
      rwa [e58_getElem_eq q (by omega) (by omega) (show m - 1 + 1 = m by omega)] at hs⟩
  have hm1_Y : m - 1 ∈ Y := hNY ▸ hm1_N
  let i₁ := Y.min' hYne
  have hi₁_Y : i₁ ∈ Y := Finset.min'_mem Y hYne
  have hi₁_lt : i₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁_Y).1).1
  have hi₁_par : i₁ % 2 ≠ m % 2 := (Finset.mem_filter.mp hi₁_Y).2
  have hi₁_adj : H.Adj q[i₁] (q[m]'(by omega)) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁_Y).1).2.2
  set c := m - i₁ + 1
  have hc_even : c % 2 = 0 := by omega
  have hc_ge4 : 4 ≤ c := by
    have hYsub : Y ⊆ Finset.Ico i₁ m := fun i hi =>
      Finset.mem_Ico.mpr ⟨Finset.min'_le Y i hi,
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1⟩
    have := Finset.card_le_card hYsub
    rw [Nat.card_Ico] at this
    omega
  set w := e58_seg q i₁ (m + 1)
  have hwl : w.length = c := by dsimp only [w]; rw [e58_seg_length q (by omega)]; omega
  have hwp : e58_isPath H w := e58_seg_isPath hqp (by omega) (by omega)
  have hwc : e58_isClosedWalk H w := ⟨hwp.1, fun _ => by
    rw [e58_seg_getElem, e58_seg_getElem,
      e58_getElem_eq q (by omega) (by omega) (by omega : i₁ + (w.length - 1) = m),
      e58_getElem_eq q (by omega) (by omega) (by omega : i₁ + 0 = i₁)]
    exact hi₁_adj.symm⟩
  obtain ⟨b, a, hba, ha, R, hRp, hR2, hR0, hRl, hRint, hRpar⟩ :=
    e58_odd_parity_ear hconn h2conn hnot2 hwp (by omega)
  set ℓ := R.length - 1
  have hℓ1 : 1 ≤ ℓ := by omega
  have hac : a < c := by omega
  have hnb_w : ∀ u : W, H.Adj (w[c - 1]'(by omega)) u →
      ∃ (y : ℕ) (_ : y ≤ c - 2), y % 2 = 0 ∧ w[y]'(by omega) = u := by
    intro u hu
    have huq : H.Adj (q[m]'(by omega)) u := by
      rw [e58_seg_getElem,
        e58_getElem_eq q (by omega) (by omega) (by omega : i₁ + (c - 1) = m)] at hu
      exact hu
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (hnb.1 u huq)
    have hrm : r < m := by
      by_contra hge
      exact huq.ne' (e58_getElem_eq q (by omega) (by omega) (by omega))
    have hrY : r ∈ Y := hNY ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hr, huq.symm⟩
    have hri₁ : i₁ ≤ r := Finset.min'_le Y r hrY
    have hrpar : r % 2 ≠ m % 2 := (Finset.mem_filter.mp hrY).2
    refine ⟨r - i₁, by omega, by omega, ?_⟩
    rw [e58_seg_getElem]; exact e58_getElem_eq q (by omega) (by omega) (by omega)
  have ha_le : a ≤ c - 2 := by
    by_contra hgt
    have hae : a = c - 1 := by omega
    have hadj : H.Adj (w[c - 1]'(by omega)) (R[ℓ - 1]'(by omega)) := by
      have hs := (hRp.1.2 (ℓ - 1) (by omega)).symm
      rw [e58_getElem_eq R (by omega) (by omega) (show ℓ - 1 + 1 = R.length - 1 by omega), hRl] at hs
      rwa [e58_getElem_eq w (by omega) (by omega) hae] at hs
    obtain ⟨y, _, hyev, hyw⟩ := hnb_w _ hadj
    have hℓeq : ℓ = 1 := by
      by_contra hne
      exact hRint (ℓ - 1) (by omega) (by omega) (hyw ▸ List.getElem_mem (by omega))
    have hby : b = y := e58_getElem_inj hwp.2 (by omega) (by omega)
      (hR0.symm.trans
        ((e58_getElem_eq R (by omega) (by omega) (by omega : 0 = ℓ - 1)).trans hyw.symm))
    omega
  set Y' := Y.image (· - i₁)
  have hY'_card : 2 * k + 1 ≤ Y'.card := by
    have : Y'.card = Y.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
      have := Finset.min'_le Y x hx; have := Finset.min'_le Y y hy; omega
    omega
  have hY'_prop : ∀ y ∈ Y', ∃ (_ : y ≤ c - 2), y % 2 = 0 ∧
      H.Adj (w[y]'(by omega)) (w[c - 1]'(by omega)) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have hri := Finset.min'_le Y r hr
    have hrm := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    have hrp := (Finset.mem_filter.mp hr).2
    have hra := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
    refine ⟨by omega, by omega, ?_⟩
    rw [e58_seg_getElem, e58_seg_getElem,
      e58_getElem_eq q (by omega) (by omega) (by omega : i₁ + (r - i₁) = r),
      e58_getElem_eq q (by omega) (by omega) (by omega : i₁ + (c - 1) = m)]
    exact hra
  have h0_Y' : 0 ∈ Y' := Finset.mem_image.mpr ⟨i₁, hi₁_Y, by omega⟩
  have hcm2_Y' : c - 2 ∈ Y' := Finset.mem_image.mpr ⟨m - 1, hm1_Y, by omega⟩
  set Y₁ := Y'.filter (· ≤ b)
  set Y₂ := Y'.filter (fun y => b < y ∧ y < a)
  set Y₃ := Y'.filter (a ≤ ·)
  have h0_Y₁ : 0 ∈ Y₁ := Finset.mem_filter.mpr ⟨h0_Y', by omega⟩
  have hcm2_Y₃ : c - 2 ∈ Y₃ := Finset.mem_filter.mpr ⟨hcm2_Y', by omega⟩
  have hY_part : Y'.card = Y₁.card + Y₂.card + Y₃.card := by
    have hu : Y₁ ∪ Y₂ ∪ Y₃ = Y' := by
      ext y; simp only [Y₁, Y₂, Y₃, Finset.mem_union, Finset.mem_filter]
      by_cases hy : y ∈ Y' <;> simp [hy]; omega
    have hd12 : Disjoint Y₁ Y₂ := Finset.disjoint_left.mpr fun y h1 h2 => by
      simp only [Y₁, Y₂, Finset.mem_filter] at h1 h2; omega
    have hd123 : Disjoint (Y₁ ∪ Y₂) Y₃ := Finset.disjoint_left.mpr fun y h1 h3 => by
      simp only [Y₁, Y₂, Y₃, Finset.mem_union, Finset.mem_filter] at h1 h3; omega
    rw [← hu, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hR_mem_w : ∀ x ∈ R, x ∈ w → x = w[b]'(by omega) ∨ x = w[a]'(by omega) := by
    intro x hxR hxw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxR
    by_cases hi0 : i = 0
    · exact Or.inl ((e58_getElem_eq R (by omega) (by omega) hi0).trans hR0)
    · by_cases hil : i = R.length - 1
      · exact Or.inr ((e58_getElem_eq R (by omega) (by omega) hil).trans hRl)
      · exact absurd hxw (hRint i (by omega) (by omega))
  have hfam1 : ∀ y₁ ∈ Y₁, ∀ y₃ ∈ Y₃,
      (b - y₁) + (ℓ + (y₃ - a) + 2) ∈ H.oddCycleLengths := by
    intro y₁ hy₁ y₃ hy₃
    obtain ⟨hy₁', hy₁b⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hy₃', hay₃⟩ := Finset.mem_filter.mp hy₃
    obtain ⟨_, hy₁ev, hy₁adj⟩ := hY'_prop y₁ hy₁'
    obtain ⟨hy₃le, hy₃ev, hy₃adj⟩ := hY'_prop y₃ hy₃'
    exact e58_fam1 hwp hwl hba ha_le hRp hR2 rfl hR0 hRl hRpar hR_mem_w
      hy₁b hy₁ev hy₁adj hay₃ hy₃le hy₃ev hy₃adj
  have hfam2 : ∀ y₂ ∈ Y₂, ∀ y₃ ∈ Y₃,
      (y₂ - b) + (ℓ + (y₃ - a) + 2) ∈ H.oddCycleLengths := by
    intro y₂ hy₂ y₃ hy₃
    obtain ⟨hy₂', hby₂, hy₂a⟩ := Finset.mem_filter.mp hy₂
    obtain ⟨hy₃', hay₃⟩ := Finset.mem_filter.mp hy₃
    obtain ⟨_, hy₂ev, hy₂adj⟩ := hY'_prop y₂ hy₂'
    obtain ⟨hy₃le, hy₃ev, hy₃adj⟩ := hY'_prop y₃ hy₃'
    exact e58_fam2 hwp hwl hba ha_le hRp hR2 rfl hR0 hRl hRpar hR_mem_w
      hby₂ hy₂a hy₂ev hy₂adj hay₃ hy₃le hy₃ev hy₃adj
  have hfam3 : ∀ y₁ ∈ Y₁, ∀ y₂ ∈ Y₂,
      (b - y₁) + (ℓ + (a - y₂) + 2) ∈ H.oddCycleLengths := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨hy₁', hy₁b⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hy₂', hby₂, hy₂a⟩ := Finset.mem_filter.mp hy₂
    obtain ⟨_, hy₁ev, hy₁adj⟩ := hY'_prop y₁ hy₁'
    obtain ⟨_, hy₂ev, hy₂adj⟩ := hY'_prop y₂ hy₂'
    exact e58_fam3 hwp hwl hba ha_le hRp hR2 rfl hR0 hRl hRpar hR_mem_w
      hy₁b hy₁ev hy₁adj hby₂ hy₂a hy₂ev hy₂adj
  have hY₁_ne : Y₁.Nonempty := ⟨0, h0_Y₁⟩
  have hY₃_ne : Y₃.Nonempty := ⟨c - 2, hcm2_Y₃⟩
  have hsum1 : Y₁.card + Y₃.card - 1 ≤ k := by
    let A := Y₁.image (b - ·)
    let B := Y₃.image (fun y₃ => ℓ + (y₃ - a) + 2)
    have hAc : A.card = Y₁.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
    have hBc : B.card = Y₃.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
    have hge := e58_sumset_card_ge (hY₁_ne.image _ : A.Nonempty) (hY₃_ne.image _ : B.Nonempty)
    change A.card + B.card - 1 ≤ (A.biUnion fun u => B.image (u + ·)).card at hge
    have hle := e58_finset_card_le_oddCycleLengths H (A.biUnion fun u => B.image (u + ·)) (by
      intro n hn
      obtain ⟨u, hu, hnv⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hnv
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_image.mp hv
      exact hfam1 y₁ hy₁ y₃ hy₃)
    exact le_trans (by rw [← hAc, ← hBc]; exact le_trans hge hle) hodd
  by_cases hY₂_ne : Y₂.Nonempty
  · by_cases hk2 : 2 ≤ k
    · have hsum2 : Y₂.card + Y₃.card - 1 ≤ k := by
        let A := Y₂.image (· - b)
        let B := Y₃.image (fun y₃ => ℓ + (y₃ - a) + 2)
        have hAc : A.card = Y₂.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
          have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
        have hBc : B.card = Y₃.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
          have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
        have hge := e58_sumset_card_ge (hY₂_ne.image _ : A.Nonempty) (hY₃_ne.image _ : B.Nonempty)
        change A.card + B.card - 1 ≤ (A.biUnion fun u => B.image (u + ·)).card at hge
        have hle := e58_finset_card_le_oddCycleLengths H (A.biUnion fun u => B.image (u + ·)) (by
          intro n hn
          obtain ⟨u, hu, hnv⟩ := Finset.mem_biUnion.mp hn
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hnv
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_image.mp hv
          exact hfam2 y₂ hy₂ y₃ hy₃)
        exact le_trans (by rw [← hAc, ← hBc]; exact le_trans hge hle) hodd
      have hsum3 : Y₁.card + Y₂.card - 1 ≤ k := by
        let A := Y₁.image (b - ·)
        let B := Y₂.image (fun y₂ => ℓ + (a - y₂) + 2)
        have hAc : A.card = Y₁.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
          have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
        have hBc : B.card = Y₂.card := Finset.card_image_of_injOn fun x hx y hy hxy => by
          have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
        have hge := e58_sumset_card_ge (hY₁_ne.image _ : A.Nonempty) (hY₂_ne.image _ : B.Nonempty)
        change A.card + B.card - 1 ≤ (A.biUnion fun u => B.image (u + ·)).card at hge
        have hle := e58_finset_card_le_oddCycleLengths H (A.biUnion fun u => B.image (u + ·)) (by
          intro n hn
          obtain ⟨u, hu, hnv⟩ := Finset.mem_biUnion.mp hn
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hnv
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hv
          exact hfam3 y₁ hy₁ y₂ hy₂)
        exact le_trans (by rw [← hAc, ← hBc]; exact le_trans hge hle) hodd
      have := Finset.card_pos.mpr hY₁_ne
      have := Finset.card_pos.mpr hY₂_ne
      have := Finset.card_pos.mpr hY₃_ne
      omega
    · have hk1 : k = 1 := by omega
      obtain ⟨y₂, hy₂⟩ := hY₂_ne
      obtain ⟨_, hby₂, hy₂a⟩ := Finset.mem_filter.mp hy₂
      obtain ⟨a₁, a₂, ha₁, ha₂, ha₁l, ha₂l, ha₁0, ha₁e, ha₂0, ha₂e, ha₁s, ha₂s⟩ :=
        e58_cycle_two_arcs hwp hwc hba ha
      have hcomb : ∀ (arc : List W) (harc : e58_isPath H arc), 2 ≤ arc.length →
          arc[0]'(by have := harc.1.1; omega) = w[b]'(by omega) →
          arc[arc.length - 1]'(by have := harc.1.1; omega) = w[a]'(by omega) →
          (∀ x ∈ arc, x ∈ w) →
          (ℓ + (arc.length - 1)) % 2 = 1 →
          ℓ + (arc.length - 1) ∈ H.oddCycleLengths := by
        intro arc harc h2 h0 he hs hodd'
        have hmem := e58_cycle_of_two_disj_paths hRp (e58_isPath_reverse harc) hR2 (by simp [h2])
          (by rw [List.getElem_reverse]; simpa [hRl] using he.symm)
          (by simp only [List.getElem_reverse, List.length_reverse]
              rw [e58_getElem_eq arc (by omega) (by omega)
                (by omega : arc.length - 1 - (arc.length - 1) = 0)]
              exact h0.trans hR0.symm)
          (fun x hxR hxa => by
            rcases hR_mem_w x hxR (hs x (List.mem_reverse.mp hxa)) with rfl | rfl
            · exact Or.inl hR0.symm
            · exact Or.inr (by rw [List.getElem_reverse]; simpa using he.symm))
          (by rw [List.length_reverse]; omega)
        rw [List.length_reverse] at hmem
        exact ⟨hmem, Nat.odd_iff.mpr hodd'⟩
      have hc₁ : ℓ + (a - b) ∈ H.oddCycleLengths := by
        have := hcomb a₁ ha₁ (by omega) ha₁0 ha₁e ha₁s (by rw [ha₁l]; omega)
        rwa [ha₁l, Nat.add_sub_cancel] at this
      have hc₂ : ℓ + (c - (a - b)) ∈ H.oddCycleLengths := by
        have := hcomb a₂ ha₂ (by omega) ha₂0 ha₂e ha₂s (by rw [ha₂l, hwl]; omega)
        rwa [ha₂l, hwl, Nat.add_sub_cancel] at this
      have hc₃ : (y₂ - b) + (ℓ + (c - 2 - a) + 2) ∈ H.oddCycleLengths :=
        hfam2 y₂ hy₂ (c - 2) hcm2_Y₃
      have hc₄ : (b - 0) + (ℓ + (a - y₂) + 2) ∈ H.oddCycleLengths :=
        hfam3 0 h0_Y₁ y₂ hy₂
      have heq_all : ∀ x y : ℕ, x ∈ H.oddCycleLengths → y ∈ H.oddCycleLengths → x = y := by
        intro x y hx hy
        have hle := e58_finset_card_le_oddCycleLengths H {x, y} (fun n hn => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn
          rcases hn with rfl | rfl <;> assumption)
        have h1 : ({x, y} : Finset ℕ).card ≤ 1 := by omega
        exact Finset.card_le_one.mp h1
          x (Finset.mem_insert_self x {y})
          y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have h12 := heq_all _ _ hc₁ hc₂
      have h32 := heq_all _ _ hc₃ hc₂
      have h42 := heq_all _ _ hc₄ hc₂
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hY₂_ne
    have : Y₂.card = 0 := by simp [hY₂_ne]
    omega
-- ============================================================================
-- Section G: Suffix rotation and the main finite minimum-degree theorem
-- ============================================================================

private theorem e58_rotate_suffix {W : Type*} {H : SimpleGraph W} {p : List W}
    (hp : e58_isPath H p) {r : ℕ} (hr : r + 1 < p.length)
    (hadj : H.Adj (p[r]'(by omega)) (p[p.length - 1]'(by omega))) :
    let q := e58_seg p 0 (r + 1) ++ (e58_seg p (r + 1) p.length).reverse
    e58_isPath H q ∧ q.length = p.length ∧
    (∀ j (hj : j ≤ r), q[j]'(by
      dsimp only [q]
      rw [List.length_append, List.length_reverse, e58_seg_length p (by omega),
        e58_seg_length p (le_refl _)]; omega) = p[j]'(by omega)) ∧
    (∀ j (hj1 : 1 ≤ j) (hj2 : r + j < p.length), q[r + j]'(by
      dsimp only [q]
      rw [List.length_append, List.length_reverse, e58_seg_length p (by omega),
        e58_seg_length p (le_refl _)]; omega) = p[p.length - j]'(by omega)) := by
  have hs₁ : (e58_seg p 0 (r + 1)).length = r + 1 := by
    rw [e58_seg_length p (by omega)]; omega
  have hs₂ : (e58_seg p (r + 1) p.length).length = p.length - (r + 1) :=
    e58_seg_length p (le_refl _)
  let s₁ := e58_seg p 0 (r + 1)
  let s₂ := (e58_seg p (r + 1) p.length).reverse
  have hl₁ : s₁.length = r + 1 := hs₁
  have hl₂ : s₂.length = p.length - (r + 1) := by dsimp only [s₂]; rw [List.length_reverse, hs₂]
  have hjoin : H.Adj (s₁[s₁.length - 1]'(by omega)) (s₂[0]'(by omega)) := by
    simp only [s₁, s₂, List.getElem_reverse, e58_seg_getElem]
    rw [e58_getElem_eq p (by omega) (by omega)
          (show 0 + ((e58_seg p 0 (r + 1)).length - 1) = r by omega),
      e58_getElem_eq p (by omega) (by omega)
          (show r + 1 + ((e58_seg p (r + 1) p.length).length - 1 - 0) = p.length - 1 by omega)]
    exact hadj
  have hdisj : ∀ x ∈ s₁, x ∉ s₂ := by
    intro x h1 h2
    obtain ⟨i, _, hi, hix⟩ := (e58_seg_mem p (by omega)).mp h1
    dsimp only [s₂] at h2
    rw [List.mem_reverse, e58_seg_mem p (le_refl _)] at h2
    obtain ⟨j, hj, _, hjx⟩ := h2
    have := e58_getElem_inj hp.2 (by omega) (by omega) (hix.trans hjx.symm)
    omega
  refine ⟨e58_isPath_append (e58_seg_isPath hp (by omega) (by omega))
      (e58_isPath_reverse (e58_seg_isPath hp hr (le_refl _))) hjoin hdisj,
    by rw [List.length_append, List.length_reverse, hs₁, hs₂]; omega, ?_, ?_⟩
  · intro j hj
    rw [List.getElem_append_left (by omega), e58_seg_getElem]
    exact e58_getElem_eq p (by omega) (by omega) (by omega)
  · intro j hj1 hj2
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_reverse, e58_seg_getElem]
    exact e58_getElem_eq p (by omega) (by omega) (by omega)

private theorem e58_longest_path_miracle {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k m : ℕ} (hk : 1 ≤ k)
    (hconn : H.Connected) (h2conn : ∀ v : W, (H.induce ({v}ᶜ : Set W)).Connected)
    (hnot2 : ¬ H.Colorable 2)
    (hdeg : ∀ v : W, 2 * k + 1 ≤ (Finset.univ.filter (H.Adj v)).card)
    (hodd : H.oddCycleLengths.ncard ≤ k)
    (hm_ge : 2 * k + 1 ≤ m)
    (hmax : ∀ r : List W, e58_isPath H r → r.length ≤ m + 1)
    (q : List W) (hqp : e58_isPath H q) (hql : q.length = m + 1) :
    let N := (Finset.range m).filter
      (fun i => ∃ hi : i < q.length, H.Adj q[i] (q[m]'(by omega)))
    let X := N.filter (fun i => i % 2 = m % 2)
    let Y := N.filter (fun i => i % 2 ≠ m % 2)
    let D := e58_diffSet X Y
    ∃ (hX : X.Nonempty) (hY : Y.Nonempty) (hD : D.Nonempty),
      D.card = k ∧
      Y.max' hY = m - 1 ∧
      X.max' hX < m - 1 ∧
      Y.min' hY < X.min' hX ∧
      X.card + (Y.filter (· < X.min' hX)).card = k + 1 ∧
      (m - 1) - X.min' hX = D.max' hD ∧
      X.max' hX - Y.min' hY = D.max' hD ∧
      (Y.filter (X.min' hX < ·)).image (· - X.min' hX) = D ∧
      (Y.filter (· < X.min' hX)).image (X.min' hX - ·) ∪
        (X.erase (X.min' hX)).image (· - Y.min' hY) = D ∧
      (∀ s : ℕ, s ∈ H.oddCycleLengths ↔ s ∈ D.image (· + 2)) := by
    have hqmax : ∀ r : List W, e58_isPath H r → r.length ≤ q.length := fun r hr => by
      have := hmax r hr; omega
    set N := (Finset.range m).filter (fun i => ∃ hi : i < q.length, H.Adj q[i] (q[m]'(by omega)))
    set X := N.filter (fun i => i % 2 = m % 2)
    set Y := N.filter (fun i => i % 2 ≠ m % 2)
    set D := e58_diffSet X Y
    have hqnb := e58_longest_path_nb hqp hqmax
    have hN_eq : N = (Finset.range (q.length - 1)).filter
        (fun i => ∃ hi : i < q.length, H.Adj q[i] (q[q.length - 1]'(by omega))) := by
      ext i; simp only [N, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi1, hi2, ha⟩
        refine ⟨by omega, hi2, ?_⟩
        rwa [e58_getElem_eq q _ _ (show m = q.length - 1 by omega)] at ha
      · rintro ⟨hi1, hi2, ha⟩
        refine ⟨by omega, hi2, ?_⟩
        rwa [e58_getElem_eq q _ _ (show q.length - 1 = m by omega)] at ha
    have hNcard : 2 * k + 1 ≤ N.card := by
      rw [hN_eq, hqnb.2.1]; exact hdeg _
    have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : 2 * k + 1 ≤ X.card + Y.card := by
      have hu : X ∪ Y = N := by
        ext i; simp only [X, Y, Finset.mem_union, Finset.mem_filter]
        by_cases h : i % 2 = m % 2 <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj, hu]; exact hNcard
    have hX : X.Nonempty := by
      obtain ⟨i, hi⟩ := e58_longest_path_X_nonempty hk hconn h2conn hnot2 hdeg hodd hqp hqmax
      obtain ⟨hiN, hipar⟩ := Finset.mem_filter.mp hi
      exact ⟨i, Finset.mem_filter.mpr ⟨hN_eq.symm ▸ hiN, by omega⟩⟩
    have hm1_N : m - 1 ∈ N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, by
        have hs := hqp.1.2 (m - 1) (by omega)
        rwa [e58_getElem_eq q _ _ (show m - 1 + 1 = m by omega)] at hs⟩
    have hm1_Y : m - 1 ∈ Y := Finset.mem_filter.mpr ⟨hm1_N, by omega⟩
    have hY : Y.Nonempty := ⟨m - 1, hm1_Y⟩
    have hYmax : Y.max' hY = m - 1 := by
      refine le_antisymm ?_ (Finset.le_max' Y _ hm1_Y)
      refine Finset.max'_le Y hY _ fun y hy => ?_
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      omega
    have hXmax_lt : X.max' hX < m - 1 := by
      have hmX := Finset.max'_mem X hX
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmX).1).1
      have hpar := (Finset.mem_filter.mp hmX).2
      omega
    have hD_sub : ∀ d ∈ D, d + 2 ∈ H.oddCycleLengths := by
      intro d hd
      obtain ⟨x, hx, hdy⟩ := Finset.mem_biUnion.mp hd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdy
      have hxm := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hym := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      have hxpar := (Finset.mem_filter.mp hx).2
      have hypar := (Finset.mem_filter.mp hy).2
      have hxadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
      have hyadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2
      have hmkcyc : ∀ {a b : ℕ} (hab : a < b) (hbm : b < m), (b - a) % 2 = 1 →
          H.Adj (q[a]'(by omega)) (q[m]'(by omega)) →
          H.Adj (q[b]'(by omega)) (q[m]'(by omega)) →
          (b - a) + 2 ∈ H.oddCycleLengths := by
        intro a b hab hbm hpar ha hb
        set s := e58_seg q a (b + 1)
        have hsl : s.length = b - a + 1 := by
          dsimp only [s]; rw [e58_seg_length q (by omega)]; omega
        have hdj : ∀ v ∈ s, v ∉ ([q[m]'(by omega)] : List W) := by
          intro v hvs hvm
          rw [List.mem_singleton] at hvm; subst hvm
          obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem q (by omega)).mp hvs
          have := e58_getElem_inj hqp.2 (by omega) (by omega) hie; omega
        have hjoin : H.Adj (s[s.length - 1]'(by omega)) (q[m]'(by omega)) := by
          rw [e58_seg_getElem, e58_getElem_eq q _ _ (by omega : a + (s.length - 1) = b)]; exact hb
        have hcp : e58_isPath H (s ++ [q[m]'(by omega)]) :=
          e58_isPath_append (e58_seg_isPath hqp (by omega) (by omega))
            (e58_isPath_singleton H _) hjoin hdj
        have hcl : (s ++ [q[m]'(by omega)]).length = (b - a) + 2 := by
          rw [List.length_append, List.length_singleton, hsl]
        have hmem := e58_cycle_of_list hcp (by omega) (by
          rw [e58_append_getElem_last s _ (by simp), e58_append_getElem_zero s _ (by omega),
            e58_seg_getElem, e58_getElem_eq q (by omega) (by omega) (by omega : a + 0 = a)]
          exact ha.symm)
        rw [hcl] at hmem
        exact ⟨hmem, Nat.odd_iff.mpr (by omega)⟩
      by_cases hlt : x < y
      · simp only [if_pos hlt]
        exact hmkcyc hlt hym (by omega) hxadj hyadj
      · have hgt : y < x := by omega
        simp only [if_neg hlt]
        exact hmkcyc hgt hxm (by omega) hyadj hxadj
    have hDimg_sub : ∀ s ∈ D.image (· + 2), s ∈ H.oddCycleLengths := by
      intro s hs
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
      exact hD_sub d hd
    have hD_le : D.card ≤ k := by
      have hc := e58_finset_card_le_oddCycleLengths H (D.image (· + 2)) hDimg_sub
      rw [Finset.card_image_of_injective D (fun _ _ h => by omega)] at hc
      omega
    obtain ⟨hD, hDk, _, _, hy1_lt, hXYL, hm1, hm2, hYR_eq, hAB_eq⟩ :=
      e58_miracle_lemma hdisj hX hY (hYmax.symm ▸ hXmax_lt) hsum hD_le
    rw [hYmax] at hm1
    have hiff : ∀ s : ℕ, s ∈ H.oddCycleLengths ↔ s ∈ D.image (· + 2) := by
      intro s
      refine ⟨fun hs => ?_, hDimg_sub s⟩
      by_contra hns
      have hle := e58_finset_card_le_oddCycleLengths H (insert s (D.image (· + 2))) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hs
        · exact hDimg_sub x hx')
      rw [Finset.card_insert_of_notMem hns,
        Finset.card_image_of_injective D (fun _ _ h => by omega), hDk] at hle
      omega
    exact ⟨hX, hY, hD, hDk, hYmax, hXmax_lt, hy1_lt, hXYL, hm1, hm2, hYR_eq, hAB_eq, hiff⟩

private theorem e58_case_4B_i1_zero {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {k m i₁ c : ℕ} {p w : List W}
    (hk : 1 ≤ k)
    (h2conn : ∀ v : W, (H.induce ({v}ᶜ : Set W)).Connected)
    (hpp : e58_isPath H p) (hplen_eq : p.length = m + 1)
    (hi₁_lt : i₁ < m) (hw_def : w = e58_seg p i₁ (m + 1))
    (hwp : e58_isPath H w) (hwl : w.length = c) (hcm : c = m - i₁ + 1) (hc_eq : c = 2 * k + 2)
    (hw_get : ∀ j (hj : j < c), w[j]'(by omega) = p[i₁ + j]'(by omega))
    (hall_adj : ∀ j (hj : j < 2 * k + 1),
      H.Adj (w[j]'(by omega)) (w[2 * k + 1]'(by omega)))
    (hnb_last_in_w : ∀ u : W, H.Adj (w[2 * k + 1]'(by omega)) u → u ∈ w)
    (hodd_le : ∀ s ∈ H.oddCycleLengths, s ≤ 2 * k + 1) :
    i₁ = 0 := by
  by_contra hpos
  have hi₁pos : 0 < i₁ := by omega
  let pre := (e58_seg p 0 i₁).toFinset
  have hpre_ne : ((pre : Set W) ∩ ({w[0]'(by omega)}ᶜ : Set W)).Nonempty := by
    have h0in : p[0]'(by omega) ∈ pre :=
      List.mem_toFinset.mpr ((e58_seg_mem p (by omega)).mpr ⟨0, le_refl 0, hi₁pos, rfl⟩)
    have h0ne : p[0]'(by omega) ≠ w[0]'(by omega) := by
      rw [hw_get 0 (by omega)]
      intro heq
      have := e58_getElem_inj hpp.2 (by omega) (by omega) heq; omega
    exact ⟨p[0]'(by omega), h0in, h0ne⟩
  have hW_ne : (((w.toFinset.erase (w[0]'(by omega)) : Finset W) : Set W) ∩
      ({w[0]'(by omega)}ᶜ : Set W)).Nonempty := by
    have h1ne : w[1]'(by omega) ≠ w[0]'(by omega) := fun heq => by
      have := e58_getElem_inj hwp.2 (by omega) (by omega) heq; omega
    exact ⟨w[1]'(by omega),
      Finset.mem_erase.mpr ⟨h1ne, List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩, h1ne⟩
  obtain ⟨R, hRp, hRnw0, hR0, hRl, hRoA, hRoB⟩ :=
    e58_exists_shortest_path (h2conn (w[0]'(by omega))) hpre_ne hW_ne
  obtain ⟨r, _, hri₁, hre⟩ := (e58_seg_mem p (by omega)).mp (List.mem_toFinset.mp hR0)
  obtain ⟨hRl_ne, hRl_w⟩ := Finset.mem_erase.mp hRl
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hRl_w)
  have hjpos : 1 ≤ j := by
    by_contra h0
    exact hRl_ne (hje.symm.trans (e58_getElem_eq w (by omega) (by omega) (by omega : j = 0)))
  have hpre_disj_w : ∀ x ∈ pre, x ∉ w := by
    intro x hxp hxw
    obtain ⟨a, _, ha, hax⟩ := (e58_seg_mem p (by omega)).mp (List.mem_toFinset.mp hxp)
    obtain ⟨b, hb, _, hbx⟩ := (e58_seg_mem p (by omega)).mp (hw_def ▸ hxw)
    have := e58_getElem_inj hpp.2 (by omega) (by omega) (hax.trans hbx.symm); omega
  have hR2 : 2 ≤ R.length := by
    have := hRp.1.1
    by_contra hlt
    exact hpre_disj_w _ hR0
      ((e58_getElem_eq R (by omega) (by omega) (by omega : 0 = R.length - 1)) ▸
        List.mem_toFinset.mp hRl_w)
  have hR_out_w : ∀ i (hi : i + 1 < R.length), R[i] ∉ w := fun i hi hiw => by
    have := hRoB i (by omega)
      (Finset.mem_erase.mpr ⟨hRnw0 _ (List.getElem_mem _), List.mem_toFinset.mpr hiw⟩)
    omega
  have hjle : j ≤ 2 * k := by
    by_contra hgt
    have hjeq : j = 2 * k + 1 := by omega
    have hadj : H.Adj (w[2 * k + 1]'(by omega)) (R[R.length - 2]'(by omega)) := by
      have hs := (hRp.1.2 (R.length - 2) (by omega)).symm
      rw [e58_getElem_eq R (by omega) (by omega)
            (show R.length - 2 + 1 = R.length - 1 by omega), ← hje] at hs
      rwa [e58_getElem_eq w (by omega) (by omega) hjeq] at hs
    exact hR_out_w (R.length - 2) (by omega) (hnb_last_in_w _ hadj)
  have hpref_seg : (e58_seg p r (i₁ + 1)).length = i₁ - r + 1 := by
    rw [e58_seg_length p (by omega)]; omega
  let pref := (e58_seg p r (i₁ + 1)).reverse
  have hprefl : pref.length = i₁ - r + 1 := by
    dsimp only [pref]; rw [List.length_reverse, hpref_seg]
  have hpref0 : pref[0]'(by omega) = w[0]'(by omega) := by
    simp only [pref, List.getElem_reverse, e58_seg_getElem, hw_get 0 (by omega)]
    exact e58_getElem_eq p (by omega) (by omega) (by omega)
  have hprefe : pref[pref.length - 1]'(by omega) = R[0]'(by omega) := by
    simp only [pref, List.getElem_reverse, e58_seg_getElem, List.length_reverse]
    exact (e58_getElem_eq p (by omega) (by omega) (by omega)).trans hre
  let Q := pref ++ R.tail
  have hQp : e58_isPath H Q := by
    refine e58_isPath_append_eq
      (e58_isPath_reverse (e58_seg_isPath hpp (by omega) (by omega))) hRp hprefe ?_
    intro x hxp hxR
    dsimp only [pref] at hxp
    rw [List.mem_reverse, e58_seg_mem p (by omega)] at hxp
    obtain ⟨a, _, ha2, rfl⟩ := hxp
    by_cases hai : a = i₁
    · exfalso
      exact hRnw0 (p[a]'(by omega)) hxR
        (by rw [hw_get 0 (by omega)]; exact e58_getElem_eq p (by omega) (by omega) (by omega))
    · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hxR
      have hi0 := hRoA i hi (hie.symm ▸
        List.mem_toFinset.mpr ((e58_seg_mem p (by omega)).mpr ⟨a, Nat.zero_le a, by omega, rfl⟩))
      exact hie.symm.trans (e58_getElem_eq R (by omega) (by omega) hi0)
  have hQl : Q.length = (i₁ - r) + R.length := by
    dsimp only [Q]; rw [e58_append_tail_length pref R (by omega), hprefl]; omega
  let s := Q.length - 1
  have hs2 : 2 ≤ s := by omega
  have hQ0 : Q[0]'(by omega) = w[0]'(by omega) := by
    dsimp only [Q]; rw [e58_append_getElem_zero pref R.tail (by omega)]; exact hpref0
  have hQe : Q[Q.length - 1]'(by omega) = w[j]'(by omega) := by
    dsimp only [Q]; rw [e58_append_tail_getElem_last pref R (by omega) (by omega) hprefe]
    exact hje.symm
  have hQ_inter_w : ∀ x ∈ Q, x ∈ w → x = w[0]'(by omega) ∨ x = w[j]'(by omega) := by
    intro x hxQ hxw
    dsimp only [Q] at hxQ
    rw [e58_append_tail_mem (by omega) (by omega) hRp.2 hprefe] at hxQ
    rcases hxQ with hxp | hxR
    · dsimp only [pref] at hxp
      rw [List.mem_reverse, e58_seg_mem p (by omega)] at hxp
      obtain ⟨a, _, ha, rfl⟩ := hxp
      by_cases hai : a = i₁
      · exact Or.inl (by
          rw [hw_get 0 (by omega)]; exact e58_getElem_eq p (by omega) (by omega) (by omega))
      · exact absurd hxw (hpre_disj_w _
          (List.mem_toFinset.mpr ((e58_seg_mem p (by omega)).mpr ⟨a, Nat.zero_le _, by omega, rfl⟩)))
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxR
      by_cases hil : i + 1 < R.length
      · exact absurd hxw (hR_out_w i hil)
      · exact Or.inr ((e58_getElem_eq R (by omega) (by omega) (by omega)).trans hje.symm)
  have hmk : ∀ (P : List W) (hPp : e58_isPath H P), 2 ≤ P.length →
      P[0]'(by have := hPp.1.1; omega) = w[j]'(by omega) →
      P[P.length - 1]'(by have := hPp.1.1; omega) = w[0]'(by omega) →
      (∀ x ∈ P, x ∈ w) → s + (P.length - 1) ∈ H.cycleLengths := by
    intro P hPp hP2 hP0 hPe hPw
    exact e58_cycle_of_two_disj_paths hQp hPp (by omega) hP2
      (hQe.trans hP0.symm) (hPe.trans hQ0.symm)
      (fun x hxQ hxP => by
        rcases hQ_inter_w x hxQ (hPw x hxP) with rfl | rfl
        · exact Or.inl hQ0.symm
        · exact Or.inr hP0.symm)
      (by omega)
  -- Path P₁ inside w from w[j] to w[0] of length c = 2k + 2 (edge-length 2k + 1)
  have hcyc1 : s + (2 * k + 1) ∈ H.cycleLengths := by
    have hsa : (e58_seg w j c).length = c - j := e58_seg_length w (by omega)
    have hsb : (e58_seg w 0 j).length = j := by rw [e58_seg_length w (by omega)]; omega
    let a := e58_seg w j c
    let b := (e58_seg w 0 j).reverse
    have hal : a.length = c - j := hsa
    have hbl : b.length = j := by dsimp only [b]; rw [List.length_reverse, hsb]
    have hPp : e58_isPath H (a ++ b) := by
      dsimp only [a, b]
      refine e58_isPath_append (e58_seg_isPath hwp (by omega) (by omega))
        (e58_isPath_reverse (e58_seg_isPath hwp (by omega) (by omega))) ?_ ?_
      · simp only [List.getElem_reverse, e58_seg_getElem]
        rw [e58_getElem_eq w (by omega) (by omega)
              (show j + ((e58_seg w j c).length - 1) = 2 * k + 1 by omega),
          e58_getElem_eq w (by omega) (by omega)
              (show 0 + ((e58_seg w 0 j).length - 1 - 0) = j - 1 by omega)]
        exact (hall_adj (j - 1) (by omega)).symm
      · intro x h1 h2
        obtain ⟨u, hu, _, hux⟩ := (e58_seg_mem w (by omega)).mp h1
        rw [List.mem_reverse, e58_seg_mem w (by omega)] at h2
        obtain ⟨v, _, hv, hvx⟩ := h2
        have := e58_getElem_inj hwp.2 (by omega) (by omega) (hux.trans hvx.symm); omega
    have hmem := hmk (a ++ b) hPp (by rw [List.length_append, hal, hbl]; omega)
      (by rw [e58_append_getElem_zero a b (by omega)]
          dsimp only [a]; rw [e58_seg_getElem]
          exact e58_getElem_eq w (by omega) (by omega) (by omega))
      (by rw [e58_append_getElem_last a b (by omega)]
          simp only [b, List.getElem_reverse, e58_seg_getElem, List.length_reverse]
          exact e58_getElem_eq w (by omega) (by omega) (by omega))
      (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact e58_seg_mem_orig h
        · exact e58_seg_mem_orig (List.mem_reverse.mp h))
    rwa [show (a ++ b).length - 1 = 2 * k + 1 by rw [List.length_append, hal, hbl]; omega] at hmem
  -- Path P₂ inside w from w[j] to w[0] of length 2k + 1 (edge-length 2k)
  have hcyc2 : s + 2 * k ∈ H.cycleLengths := by
    by_cases hj2 : 2 ≤ j
    · have hsa : (e58_seg w j c).length = c - j := e58_seg_length w (by omega)
      have hsb : (e58_seg w 0 (j - 1)).length = j - 1 := by
        rw [e58_seg_length w (by omega)]; omega
      let a := e58_seg w j c
      let b := (e58_seg w 0 (j - 1)).reverse
      have hal : a.length = c - j := hsa
      have hbl : b.length = j - 1 := by dsimp only [b]; rw [List.length_reverse, hsb]
      have hPp : e58_isPath H (a ++ b) := by
        dsimp only [a, b]
        refine e58_isPath_append (e58_seg_isPath hwp (by omega) (by omega))
          (e58_isPath_reverse (e58_seg_isPath hwp (by omega) (by omega))) ?_ ?_
        · simp only [List.getElem_reverse, e58_seg_getElem]
          rw [e58_getElem_eq w (by omega) (by omega)
                (show j + ((e58_seg w j c).length - 1) = 2 * k + 1 by omega),
            e58_getElem_eq w (by omega) (by omega)
                (show 0 + ((e58_seg w 0 (j - 1)).length - 1 - 0) = j - 2 by omega)]
          exact (hall_adj (j - 2) (by omega)).symm
        · intro x h1 h2
          obtain ⟨u, hu, _, hux⟩ := (e58_seg_mem w (by omega)).mp h1
          rw [List.mem_reverse, e58_seg_mem w (by omega)] at h2
          obtain ⟨v, _, hv, hvx⟩ := h2
          have := e58_getElem_inj hwp.2 (by omega) (by omega) (hux.trans hvx.symm); omega
      have hmem := hmk (a ++ b) hPp (by rw [List.length_append, hal, hbl]; omega)
        (by rw [e58_append_getElem_zero a b (by omega)]
            dsimp only [a]; rw [e58_seg_getElem]
            exact e58_getElem_eq w (by omega) (by omega) (by omega))
        (by rw [e58_append_getElem_last a b (by omega)]
            simp only [b, List.getElem_reverse, e58_seg_getElem, List.length_reverse]
            exact e58_getElem_eq w (by omega) (by omega) (by omega))
        (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact e58_seg_mem_orig h
          · exact e58_seg_mem_orig (List.mem_reverse.mp h))
      rwa [show (a ++ b).length - 1 = 2 * k by rw [List.length_append, hal, hbl]; omega] at hmem
    · have hj1 : j = 1 := by omega
      let a := e58_seg w 1 (2 * k)
      let b : List W := [w[2 * k + 1]'(by omega), w[0]'(by omega)]
      have hal : a.length = 2 * k - 1 := by
        dsimp only [a]; rw [e58_seg_length w (by omega)]
      have hbl : b.length = 2 := rfl
      have hbp : e58_isPath H b :=
        ⟨⟨by rw [hbl]; omega, fun i hi => by
          have hi0 : i = 0 := by rw [hbl] at hi; omega
          subst hi0; exact (hall_adj 0 (by omega)).symm⟩,
         by dsimp only [b]; simp [(hall_adj 0 (by omega)).ne']⟩
      have hPp : e58_isPath H (a ++ b) := by
        refine e58_isPath_append (e58_seg_isPath hwp (by omega) (by omega)) hbp ?_ ?_
        · have hsa : (e58_seg w 1 (2 * k)).length = 2 * k - 1 := hal
          rw [e58_seg_getElem,
            e58_getElem_eq w (by omega) (by omega)
              (show 1 + ((e58_seg w 1 (2 * k)).length - 1) = 2 * k - 1 by omega)]
          exact hall_adj (2 * k - 1) (by omega)
        · intro x h1 h2
          obtain ⟨u, hu1, hu2, rfl⟩ := (e58_seg_mem w (by omega)).mp h1
          simp only [b, List.mem_cons] at h2
          rcases h2 with h | h | h
          · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
          · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
          · exact nomatch h
      have hmem := hmk (a ++ b) hPp (by rw [List.length_append, hal, hbl]; omega)
        (by rw [e58_append_getElem_zero a b (by omega)]
            dsimp only [a]; rw [e58_seg_getElem]
            exact e58_getElem_eq w (by omega) (by omega) (by omega))
        (by rw [e58_append_getElem_last a b (by rw [hbl]; omega)]; rfl)
        (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact e58_seg_mem_orig h
          · simp only [b, List.mem_cons] at h
            rcases h with rfl | rfl | h
            · exact List.getElem_mem _
            · exact List.getElem_mem _
            · exact nomatch h)
      rwa [show (a ++ b).length - 1 = 2 * k by rw [List.length_append, hal, hbl]; omega] at hmem
  by_cases hsp : s % 2 = 0
  · have := hodd_le (s + (2 * k + 1)) ⟨hcyc1, Nat.odd_iff.mpr (by omega)⟩; omega
  · have := hodd_le (s + 2 * k) ⟨hcyc2, Nat.odd_iff.mpr (by omega)⟩; omega

private theorem e58_case_4A_absurd {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {k m i₁ c x₁ x_p d_max : ℕ} {p w : List W}
    (hk : 1 ≤ k)
    (hconn : H.Connected) (h2conn : ∀ v : W, (H.induce ({v}ᶜ : Set W)).Connected)
    (hnot2 : ¬ H.Colorable 2)
    (hdeg : ∀ v : W, 2 * k + 1 ≤ (Finset.univ.filter (H.Adj v)).card)
    (hodd : H.oddCycleLengths.ncard ≤ k)
    (hm_ge : 2 * k + 1 ≤ m) (hm_max : ∀ r : List W, e58_isPath H r → r.length ≤ m + 1)
    (hpp : e58_isPath H p) (hplen_eq : p.length = m + 1)
    (hi₁_lt : i₁ < m) (hi₁_par : i₁ % 2 ≠ m % 2)
    (hi₁_adj : H.Adj (p[i₁]'(by omega)) (p[m]'(by omega)))
    (hcm : c = m - i₁ + 1)
    (hwp : e58_isPath H w) (hwl : w.length = c)
    (hw_get : ∀ j (hj : j < c), w[j]'(by omega) = p[i₁ + j]'(by omega))
    (hw_close : H.Adj (w[c - 1]'(by omega)) (w[0]'(by omega)))
    (hx1_ge3 : 3 ≤ x₁) (hxp_odd : x_p % 2 = 1) (hsum_x : x₁ + x_p = c - 2)
    (hd_eq2 : d_max = x_p)
    (hw_xp_adj : H.Adj (w[x_p]'(by omega)) (w[c - 1]'(by omega)))
    (hodd_le : ∀ s ∈ H.oddCycleLengths, s ≤ d_max + 2)
    (hDmax_eq : ∀ {D : Finset ℕ} (hD : D.Nonempty),
      (∀ s, s ∈ H.oddCycleLengths ↔ s ∈ D.image (· + 2)) → D.max' hD = d_max) :
    False := by
  have hadj_1 : H.Adj (w[x_p + 2]'(by omega)) (w[1]'(by omega)) := by
    have hr₁ := e58_rotate_suffix hpp (r := i₁) (by omega) (by
      rwa [e58_getElem_eq p (by omega) (by omega) (show p.length - 1 = m by omega)])
    set p₁ := e58_seg p 0 (i₁ + 1) ++ (e58_seg p (i₁ + 1) p.length).reverse
    have hp₁l : p₁.length = m + 1 := by
      change (e58_seg p 0 (i₁ + 1) ++ (e58_seg p (i₁ + 1) p.length).reverse).length = m + 1
      rw [hr₁.2.1, hplen_eq]
    obtain ⟨hX₁, _, hD₁, _, _, _, _, _, h1m1, _, _, _, h1iff⟩ :=
      e58_longest_path_miracle hk hconn h2conn hnot2 hdeg hodd hm_ge hm_max p₁ hr₁.1 hp₁l
    have hD₁max := hDmax_eq hD₁ h1iff
    set X₁ := ((Finset.range m).filter
      (fun i => ∃ hi : i < p₁.length, H.Adj p₁[i] (p₁[m]'(by omega)))).filter
      (fun i => i % 2 = m % 2)
    rw [hD₁max] at h1m1
    change (m - 1) - X₁.min' hX₁ = d_max at h1m1
    have hX₁min_lt : X₁.min' hX₁ < m :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem X₁ hX₁)).1).1
    have hX₁min_eq : X₁.min' hX₁ = i₁ + x₁ := by omega
    have h1adj_raw : H.Adj (p₁[i₁ + x₁]'(by omega)) (p₁[m]'(by omega)) := by
      have hm := Finset.min'_mem X₁ hX₁
      rw [hX₁min_eq] at hm
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
    have hL : p₁[i₁ + x₁]'(by omega) = w[x_p + 2]'(by omega) := by
      rw [hr₁.2.2.2 x₁ (by omega) (by omega), hw_get (x_p + 2) (by omega)]
      exact e58_getElem_eq p (by omega) (by omega) (by omega)
    have hR : p₁[m]'(by omega) = w[1]'(by omega) := by
      rw [e58_getElem_eq p₁ (by omega) (by omega) (show m = i₁ + (m - i₁) by omega),
        hr₁.2.2.2 (m - i₁) (by omega) (by omega), hw_get 1 (by omega)]
      exact e58_getElem_eq p (by omega) (by omega) (by omega)
    rwa [hL, hR] at h1adj_raw
  have hrot2 : H.Adj (w[0]'(by omega)) (w[x_p + 1]'(by omega)) ∨
      ∃ (t : ℕ) (_ : 2 ≤ t) (_ : t % 2 = 0) (_ : x_p + 2 < c - t),
        H.Adj (w[c - t]'(by omega)) (w[x_p + 1]'(by omega)) := by
    have hr₂ := e58_rotate_suffix hpp (r := i₁ + x_p) (by omega) (by
      have h := hw_xp_adj
      rw [hw_get x_p (by omega), hw_get (c - 1) (by omega),
        e58_getElem_eq p (by omega) (by omega) (show i₁ + (c - 1) = p.length - 1 by omega)] at h
      exact h)
    set p₂ := e58_seg p 0 (i₁ + x_p + 1) ++ (e58_seg p (i₁ + x_p + 1) p.length).reverse
    have hp₂l : p₂.length = m + 1 := by
      change (e58_seg p 0 (i₁ + x_p + 1) ++
        (e58_seg p (i₁ + x_p + 1) p.length).reverse).length = m + 1
      rw [hr₂.2.1, hplen_eq]
    obtain ⟨hX₂, hY₂, hD₂, _, _, hX₂lt, _, _, _, h2m2, _, _, h2iff⟩ :=
      e58_longest_path_miracle hk hconn h2conn hnot2 hdeg hodd hm_ge hm_max p₂ hr₂.1 hp₂l
    have hD₂max := hDmax_eq hD₂ h2iff
    set N₂ := (Finset.range m).filter
      (fun i => ∃ hi : i < p₂.length, H.Adj p₂[i] (p₂[m]'(by omega)))
    set X₂ := N₂.filter (fun i => i % 2 = m % 2)
    set Y₂ := N₂.filter (fun i => i % 2 ≠ m % 2)
    rw [hD₂max] at h2m2
    change X₂.max' hX₂ < m - 1 at hX₂lt
    change X₂.max' hX₂ - Y₂.min' hY₂ = d_max at h2m2
    have hp₂m : p₂[m]'(by omega) = w[x_p + 1]'(by omega) := by
      rw [e58_getElem_eq p₂ (by omega) (by omega)
            (show m = (i₁ + x_p) + (m - (i₁ + x_p)) by omega),
        hr₂.2.2.2 (m - (i₁ + x_p)) (by omega) (by omega), hw_get (x_p + 1) (by omega)]
      exact e58_getElem_eq p (by omega) (by omega) (by omega)
    have hixp_X₂ : i₁ + x_p ∈ X₂ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      rw [hr₂.2.2.1 (i₁ + x_p) (le_refl _), hp₂m, ← hw_get x_p (by omega)]
      exact hwp.1.2 x_p (by omega)
    have hX₂_ge : i₁ + x_p ≤ X₂.max' hX₂ := Finset.le_max' X₂ _ hixp_X₂
    have hX₂_par : X₂.max' hX₂ % 2 = m % 2 := (Finset.mem_filter.mp (Finset.max'_mem X₂ hX₂)).2
    set t := X₂.max' hX₂ - (i₁ + x_p)
    have ht_ev : t % 2 = 0 := by omega
    by_cases ht0 : t = 0
    · left
      have hY₂min : Y₂.min' hY₂ = i₁ := by omega
      have h0adj_raw : H.Adj (p₂[i₁]'(by omega)) (p₂[m]'(by omega)) := by
        have hm := Finset.min'_mem Y₂ hY₂
        rw [hY₂min] at hm
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
      rw [hr₂.2.2.1 i₁ (by omega), hp₂m] at h0adj_raw
      simpa [hw_get 0 (by omega)] using h0adj_raw
    · right
      have ht2 : 2 ≤ t := by omega
      have ht_adj_raw : H.Adj (p₂[i₁ + x_p + t]'(by omega)) (p₂[m]'(by omega)) := by
        have hm := Finset.max'_mem X₂ hX₂
        rw [show X₂.max' hX₂ = i₁ + x_p + t by omega] at hm
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
      have ht_adj : H.Adj (w[c - t]'(by omega)) (w[x_p + 1]'(by omega)) := by
        rw [hr₂.2.2.2 t (by omega) (by omega), hp₂m] at ht_adj_raw
        rw [hw_get (c - t) (by omega),
          e58_getElem_eq p (by omega) (by omega) (by omega : i₁ + (c - t) = p.length - t)]
        exact ht_adj_raw
      exact ⟨t, ht2, ht_ev, by omega, ht_adj⟩
  rcases hrot2 with h0adj | ⟨t, ht2, ht_ev, hct, ht_adj⟩
  · set seg := e58_seg w 1 (x_p + 1)
    have hsegl : seg.length = x_p := by
      dsimp only [seg]; rw [e58_seg_length w (by omega)]; omega
    have hhd_p : e58_isPath H [w[0]'(by omega), w[x_p + 1]'(by omega), w[x_p + 2]'(by omega)] := by
      refine ⟨⟨by simp, fun i hi => ?_⟩, ?_⟩
      · have : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases this with rfl | rfl
        · exact h0adj
        · exact hwp.1.2 (x_p + 1) (by omega)
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · intro hm
          simp only [List.mem_cons] at hm
          rcases hm with h | h | h
          · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
          · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
          · exact nomatch h
        · intro hm
          rw [List.mem_singleton] at hm
          have := e58_getElem_inj hwp.2 (by omega) (by omega) hm; omega
    have htl_p : e58_isPath H (seg ++ [w[c - 1]'(by omega)]) := by
      refine e58_isPath_append (e58_seg_isPath hwp (by omega) (by omega))
        (e58_isPath_singleton H _) ?_ ?_
      · rw [e58_seg_getElem,
          e58_getElem_eq w (by omega) (by omega) (by omega : 1 + (seg.length - 1) = x_p)]
        exact hw_xp_adj
      · intro x hxs hxc
        rw [List.mem_singleton] at hxc; subst hxc
        obtain ⟨i, _, hi, hie⟩ := (e58_seg_mem w (by omega)).mp hxs
        have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
    have hdj : ∀ x ∈ [w[0]'(by omega), w[x_p + 1]'(by omega), w[x_p + 2]'(by omega)],
        x ∉ seg ++ [w[c - 1]'(by omega)] := by
      intro x hx1 hx2
      simp only [List.mem_cons, List.mem_append] at hx1 hx2
      rcases hx2 with hxs | rfl | h
      · obtain ⟨i, hi1, hi2, rfl⟩ := (e58_seg_mem w (by omega)).mp hxs
        rcases hx1 with h | h | h | h
        · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
        · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
        · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
        · exact nomatch h
      · rcases hx1 with h | h | h | h
        · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
        · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
        · have := e58_getElem_inj hwp.2 (by omega) (by omega) h; omega
        · exact nomatch h
      · exact nomatch h
    have hjoin : H.Adj (w[x_p + 2]'(by omega))
        ((seg ++ [w[c - 1]'(by omega)])[0]'(by simp)) := by
      rw [e58_append_getElem_zero seg _ (by omega), e58_seg_getElem,
        e58_getElem_eq w (by omega) (by omega) (by omega : 1 + 0 = 1)]
      exact hadj_1
    set cyc := [w[0]'(by omega), w[x_p + 1]'(by omega), w[x_p + 2]'(by omega)] ++
      (seg ++ [w[c - 1]'(by omega)])
    have hcycp : e58_isPath H cyc := e58_isPath_append hhd_p htl_p hjoin hdj
    have hcycl : cyc.length = x_p + 4 := by
      dsimp only [cyc]; rw [List.length_append, List.length_append, hsegl]; simp; omega
    have hmem := e58_cycle_of_list hcycp (by omega) (by
      rw [e58_append_getElem_last _ _ (by simp), e58_append_getElem_last seg _ (by simp),
        e58_append_getElem_zero _ _ (by simp)]
      exact hw_close)
    rw [hcycl] at hmem
    have := hodd_le (x_p + 4) ⟨hmem, Nat.odd_iff.mpr (by omega)⟩
    omega
  · set s₁ := e58_seg w (c - t) c
    set s₂ := e58_seg w 0 (x_p + 1)
    have hs₁l : s₁.length = t := by dsimp only [s₁]; rw [e58_seg_length w (by omega)]; omega
    have hs₂l : s₂.length = x_p + 1 := by dsimp only [s₂]; rw [e58_seg_length w (by omega)]; omega
    have hs12_p : e58_isPath H (s₁ ++ s₂) := by
      refine e58_isPath_append (e58_seg_isPath hwp (by omega) (by omega))
        (e58_seg_isPath hwp (by omega) (by omega)) ?_ ?_
      · rw [e58_seg_getElem, e58_seg_getElem,
          e58_getElem_eq w (by omega) (by omega) (by omega : (c - t) + (s₁.length - 1) = c - 1),
          e58_getElem_eq w (by omega) (by omega) (by omega : 0 + 0 = 0)]
        exact hw_close
      · intro x h1 h2
        obtain ⟨i, hi1, _, hix⟩ := (e58_seg_mem w (by omega)).mp h1
        obtain ⟨j, _, hj2, hjx⟩ := (e58_seg_mem w (by omega)).mp h2
        have := e58_getElem_inj hwp.2 (by omega) (by omega) (hix.trans hjx.symm); omega
    have hjoin : H.Adj (w[x_p + 1]'(by omega))
        ((s₁ ++ s₂)[0]'(by rw [List.length_append, hs₁l]; omega)) := by
      rw [e58_append_getElem_zero s₁ s₂ (by omega), e58_seg_getElem,
        e58_getElem_eq w (by omega) (by omega) (by omega : (c - t) + 0 = c - t)]
      exact ht_adj.symm
    have hdj : ∀ x ∈ ([w[x_p + 1]'(by omega)] : List W), x ∉ s₁ ++ s₂ := by
      intro x hx1 hx2
      rw [List.mem_singleton] at hx1; subst hx1
      rcases List.mem_append.mp hx2 with h | h
      · obtain ⟨i, hi1, _, hie⟩ := (e58_seg_mem w (by omega)).mp h
        have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
      · obtain ⟨i, _, hi2, hie⟩ := (e58_seg_mem w (by omega)).mp h
        have := e58_getElem_inj hwp.2 (by omega) (by omega) hie; omega
    set cyc := [w[x_p + 1]'(by omega)] ++ (s₁ ++ s₂)
    have hcycp : e58_isPath H cyc :=
      e58_isPath_append (e58_isPath_singleton H _) hs12_p hjoin hdj
    have hcycl : cyc.length = x_p + t + 2 := by
      dsimp only [cyc]; rw [List.length_append, List.length_append, List.length_singleton,
        hs₁l, hs₂l]; omega
    have hmem := e58_cycle_of_list hcycp (by omega) (by
      rw [e58_append_getElem_last _ _ (by rw [List.length_append, hs₂l]; omega),
        e58_append_getElem_last s₁ s₂ (by omega),
        e58_append_getElem_zero _ _ (by simp), e58_seg_getElem,
        e58_getElem_eq w (by omega) (by omega) (by omega : 0 + (s₂.length - 1) = x_p)]
      exact hwp.1.2 x_p (by omega))
    rw [hcycl] at hmem
    have := hodd_le (x_p + t + 2) ⟨hmem, Nat.odd_iff.mpr (by omega)⟩
    omega

private theorem e58_finite_main {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : H.Connected) (h2conn : ∀ v : W, (H.induce ({v}ᶜ : Set W)).Connected)
    (hnot2 : ¬ H.Colorable 2)
    (hdeg : ∀ v : W, 2 * k + 1 ≤ (Finset.univ.filter (H.Adj v)).card)
    (hodd : H.oddCycleLengths.ncard ≤ k) :
    Fintype.card W = 2 * k + 2 ∧ ∀ u v : W, u ≠ v → H.Adj u v := by
  classical
  let L := (Finset.range (Fintype.card W + 1)).filter
    (fun n => ∃ q : List W, e58_isPath H q ∧ q.length = n)
  have hLne : L.Nonempty := by
    have v₀ := hconn.nonempty.some
    have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩
    exact ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), [v₀], e58_isPath_singleton H v₀, rfl⟩⟩
  obtain ⟨p, hpp, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem L hLne)).2
  have hpmax : ∀ r : List W, e58_isPath H r → r.length ≤ p.length := by
    intro r hr
    have hrle : r.length ≤ Fintype.card W := by
      rw [← List.toFinset_card_of_nodup hr.2]; exact Finset.card_le_univ _
    have hrmem : r.length ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), r, hr, rfl⟩
    rw [hplen]; exact Finset.le_max' L r.length hrmem
  have hp_pos : 1 ≤ p.length := hpp.1.1
  set m := p.length - 1
  have hpnb := e58_longest_path_nb hpp hpmax
  have hm_ge : 2 * k + 1 ≤ m := le_trans (hdeg _) hpnb.2.2
  have hplen_eq : p.length = m + 1 := by omega
  have hm_max : ∀ r : List W, e58_isPath H r → r.length ≤ m + 1 := fun r hr =>
    hplen_eq ▸ hpmax r hr
  set Np := (Finset.range m).filter (fun i => ∃ hi : i < p.length, H.Adj p[i] (p[m]'(by omega)))
  set Xp := Np.filter (fun i => i % 2 = m % 2)
  set Yp := Np.filter (fun i => i % 2 ≠ m % 2)
  set Dp := e58_diffSet Xp Yp
  obtain ⟨hXp, hYp, hDp, hDpk, hYpmax, hXpmax_lt, hy1_lt, hXYLp, hpm1, hpm2, hYRp_eq, hABp_eq,
    hp_iff⟩ := e58_longest_path_miracle hk hconn h2conn hnot2 hdeg hodd hm_ge hm_max p hpp hplen_eq
  set d_max := Dp.max' hDp
  have hodd_le : ∀ s ∈ H.oddCycleLengths, s ≤ d_max + 2 := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ((hp_iff s).mp hs)
    have := Finset.le_max' Dp d hd; omega
  have hDmax_eq : ∀ {D : Finset ℕ} (hD : D.Nonempty),
      (∀ s, s ∈ H.oddCycleLengths ↔ s ∈ D.image (· + 2)) → D.max' hD = d_max := by
    intro D hD hiff
    refine le_antisymm ?_ ?_
    · have := hodd_le (D.max' hD + 2) ((hiff _).mpr (Finset.mem_image_of_mem _ (Finset.max'_mem D hD)))
      omega
    · have hm : d_max + 2 ∈ D.image (· + 2) :=
        (hiff _).mp ((hp_iff _).mpr (Finset.mem_image_of_mem _ (Finset.max'_mem Dp hDp)))
      obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hm
      have := Finset.le_max' D d hd; omega
  set i₁ := Yp.min' hYp
  change Xp.max' hXp < m - 1 at hXpmax_lt
  change i₁ < Xp.min' hXp at hy1_lt
  change (m - 1) - Xp.min' hXp = d_max at hpm1
  change Xp.max' hXp - i₁ = d_max at hpm2
  have hi₁_Yp : i₁ ∈ Yp := Finset.min'_mem Yp hYp
  have hi₁_lt : i₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁_Yp).1).1
  have hi₁_adj : H.Adj (p[i₁]'(by omega)) (p[m]'(by omega)) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁_Yp).1).2.2
  have hi₁_par : i₁ % 2 ≠ m % 2 := (Finset.mem_filter.mp hi₁_Yp).2
  set c := m - i₁ + 1
  have hx1_mem : Xp.min' hXp ∈ Xp := Finset.min'_mem Xp hXp
  have hxp_mem : Xp.max' hXp ∈ Xp := Finset.max'_mem Xp hXp
  have hx1_le_xp : Xp.min' hXp ≤ Xp.max' hXp := Finset.min'_le Xp _ hxp_mem
  have hx1_par : Xp.min' hXp % 2 = m % 2 := (Finset.mem_filter.mp hx1_mem).2
  have hxp_par : Xp.max' hXp % 2 = m % 2 := (Finset.mem_filter.mp hxp_mem).2
  have hxp_adj : H.Adj (p[Xp.max' hXp]'(by omega)) (p[m]'(by omega)) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hxp_mem).1).2.2
  have hc_ge4 : 4 ≤ c := by omega
  have hc_even : c % 2 = 0 := by omega
  set x₁ := Xp.min' hXp - i₁
  set x_p := Xp.max' hXp - i₁
  have hx₁_odd : x₁ % 2 = 1 := by omega
  have hxp_odd : x_p % 2 = 1 := by omega
  have hd_eq1 : d_max = (c - 2) - x₁ := by omega
  have hd_eq2 : d_max = x_p := by omega
  have hsum_x : x₁ + x_p = c - 2 := by omega
  set w := e58_seg p i₁ (m + 1)
  have hwl : w.length = c := by dsimp only [w]; rw [e58_seg_length p (by omega)]; omega
  have hwp : e58_isPath H w := e58_seg_isPath hpp (by omega) (by omega)
  have hw_get : ∀ j (hj : j < c), w[j]'(by omega) = p[i₁ + j]'(by omega) := fun j hj => by
    rw [e58_seg_getElem]
  have hw_close : H.Adj (w[c - 1]'(by omega)) (w[0]'(by omega)) := by
    rw [hw_get (c - 1) (by omega), hw_get 0 (by omega),
      e58_getElem_eq p _ _ (show i₁ + (c - 1) = m by omega),
      e58_getElem_eq p _ _ (show i₁ + 0 = i₁ by omega)]
    exact hi₁_adj.symm
  have hw_xp_adj : H.Adj (w[x_p]'(by omega)) (w[c - 1]'(by omega)) := by
    rw [hw_get x_p (by omega), hw_get (c - 1) (by omega),
      e58_getElem_eq p _ _ (show i₁ + x_p = Xp.max' hXp by omega),
      e58_getElem_eq p _ _ (show i₁ + (c - 1) = m by omega)]
    exact hxp_adj
  by_cases hx1_ge3 : 3 ≤ x₁
  · exact False.elim (e58_case_4A_absurd hk hconn h2conn hnot2 hdeg hodd hm_ge hm_max
      hpp hplen_eq hi₁_lt hi₁_par hi₁_adj rfl hwp hwl hw_get hw_close
      hx1_ge3 hxp_odd hsum_x hd_eq2 hw_xp_adj hodd_le hDmax_eq)
  · -- Case 4B: x₁ = 1 -> force c = 2k + 2, V(H) = C, and H = K_{2k+2}
    change Xp.card + (Yp.filter (· < Xp.min' hXp)).card = k + 1 at hXYLp
    change (Yp.filter (Xp.min' hXp < ·)).image (· - Xp.min' hXp) = Dp at hYRp_eq
    change (Yp.filter (· < Xp.min' hXp)).image (Xp.min' hXp - ·) ∪
      (Xp.erase (Xp.min' hXp)).image (· - i₁) = Dp at hABp_eq
    have hx1_eq : x₁ = 1 := by omega
    have hXmin_eq : Xp.min' hXp = i₁ + 1 := by omega
    have hYL_eq : Yp.filter (· < Xp.min' hXp) = {i₁} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hlt⟩
        have := Finset.min'_le Yp y hy; omega
      · rintro rfl; exact ⟨hi₁_Yp, by omega⟩
    have hXp_card : Xp.card = k := by
      rw [hYL_eq, Finset.card_singleton] at hXYLp; omega
    set X' := Xp.image (· - i₁)
    have hX'_card : X'.card = k := by
      rw [← hXp_card]
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have := Finset.min'_le Xp a ha; have := Finset.min'_le Xp b hb
      omega
    have hX'_eq_Dp : X' = Dp := by
      rw [← hABp_eq, hYL_eq, Finset.image_singleton, hXmin_eq]
      ext d
      simp only [X', Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxeq : x = i₁ + 1
        · exact Or.inl (by omega)
        · exact Or.inr ⟨x, ⟨hxeq, hx⟩, rfl⟩
      · rintro (rfl | ⟨x, ⟨_, hx⟩, rfl⟩)
        · exact ⟨i₁ + 1, hXmin_eq ▸ hx1_mem, by omega⟩
        · exact ⟨x, hx, rfl⟩
    have h1_X' : 1 ∈ X' := Finset.mem_image.mpr ⟨i₁ + 1, hXmin_eq ▸ hx1_mem, by omega⟩
    have hxp_X' : x_p ∈ X' := Finset.mem_image.mpr ⟨Xp.max' hXp, hxp_mem, rfl⟩
    have hX'_prop : ∀ x ∈ X', 1 ≤ x ∧ x ≤ x_p ∧ x % 2 = 1 ∧ i₁ + x ∈ Xp := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have h1 := Finset.min'_le Xp u hu
      have h2 := Finset.le_max' Xp u hu
      have hp := (Finset.mem_filter.mp hu).2
      exact ⟨by omega, by omega, by omega, by simpa [show i₁ + (u - i₁) = u by omega] using hu⟩
    have h2_Yp : i₁ + 2 ∈ Yp := by
      have h1Dp : 1 ∈ (Yp.filter (Xp.min' hXp < ·)).image (· - Xp.min' hXp) := by
        rw [hYRp_eq, ← hX'_eq_Dp]; exact h1_X'
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h1Dp
      obtain ⟨hyY, hgt⟩ := Finset.mem_filter.mp hy
      have : y = i₁ + 2 := by omega
      exact this ▸ hyY
    have hxp_eq : x_p = 2 * k - 1 := by
      by_cases hk1 : k = 1
      · have hle : X'.card ≤ 1 := by omega
        have := Finset.card_le_one.mp hle x_p hxp_X' 1 h1_X'
        omega
      · have hk2 : 2 ≤ k := by omega
        have hsub : (X'.erase 1).image (· - 2) ⊆ X'.erase x_p := by
          intro d hd
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨hxne, hxX'⟩ := Finset.mem_erase.mp hx
          obtain ⟨hx1, hxxp, hxodd, hixXp⟩ := hX'_prop x hxX'
          have hx3 : 3 ≤ x := by omega
          refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
          rw [hX'_eq_Dp]
          have hmd : (if i₁ + x < i₁ + 2 then (i₁ + 2) - (i₁ + x) else (i₁ + x) - (i₁ + 2)) ∈ Dp :=
            Finset.mem_biUnion.mpr ⟨i₁ + x, hixXp, Finset.mem_image_of_mem _ h2_Yp⟩
          have hnot : ¬ i₁ + x < i₁ + 2 := by omega
          rwa [if_neg hnot, show (i₁ + x) - (i₁ + 2) = x - 2 by omega] at hmd
        have hinj : Set.InjOn (· - 2) ((X'.erase 1 : Finset ℕ) : Set ℕ) := by
          intro a ha b hb hab
          have ha' := Finset.mem_erase.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_erase.mp (Finset.mem_coe.mp hb)
          have := hX'_prop a ha'.2; have := hX'_prop b hb'.2
          dsimp only at hab; omega
        have heq_img : (X'.erase 1).image (· - 2) = X'.erase x_p :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem h1_X',
              Finset.card_erase_of_mem hxp_X'])
        have hsum_img : ∑ x ∈ X'.erase x_p, x = ∑ x ∈ X'.erase 1, (x - 2) := by
          rw [← heq_img, Finset.sum_image hinj]
        have hsum_add : (∑ x ∈ X'.erase 1, (x - 2)) + 2 * (X'.erase 1).card =
            ∑ x ∈ X'.erase 1, x := by
          rw [show 2 * (X'.erase 1).card = ∑ _ ∈ X'.erase 1, (2 : ℕ) by
                rw [Finset.sum_const, smul_eq_mul, mul_comm],
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' := Finset.mem_erase.mp hx
          have := hX'_prop x hx'.2; omega
        have hs1 := Finset.sum_erase_add X' (fun x => x) h1_X'
        have hs2 := Finset.sum_erase_add X' (fun x => x) hxp_X'
        have hce : (X'.erase 1).card = k - 1 := by
          rw [Finset.card_erase_of_mem h1_X', hX'_card]
        omega
    have hc_eq : c = 2 * k + 2 := by omega
    have hd_val : d_max = 2 * k - 1 := by omega
    have hNp_ge : ∀ i ∈ Np, i₁ ≤ i := by
      intro i hi
      by_cases hp : i % 2 = m % 2
      · have := Finset.min'_le Xp i (Finset.mem_filter.mpr ⟨hi, hp⟩); omega
      · exact Finset.min'_le Yp i (Finset.mem_filter.mpr ⟨hi, hp⟩)
    have hall_adj : ∀ j (hj : j < 2 * k + 1),
        H.Adj (w[j]'(by omega)) (w[2 * k + 1]'(by omega)) := by
      let Nw := (Finset.range (2 * k + 1)).filter
        (fun j => ∃ hj : j < c, H.Adj (w[j]'(by omega)) (w[2 * k + 1]'(by omega)))
      have hsub : Np.image (· - i₁) ⊆ Nw := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have h1 := hNp_ge i hi
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have ha := (Finset.mem_filter.mp hi).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        rw [hw_get (i - i₁) (by omega), hw_get (2 * k + 1) (by omega),
          e58_getElem_eq p (by omega) (by omega) (by omega : i₁ + (i - i₁) = i),
          e58_getElem_eq p (by omega) (by omega) (by omega : i₁ + (2 * k + 1) = m)]
        exact ha
      have hNw_card : 2 * k + 1 ≤ Nw.card := by
        have hinj : (Np.image (· - i₁)).card = Np.card :=
          Finset.card_image_of_injOn fun a ha b hb hab => by
            have := hNp_ge a ha; have := hNp_ge b hb; omega
        have hNpc : 2 * k + 1 ≤ Np.card := by
          have hc := hpnb.2.1
          change Np.card = (Finset.univ.filter (H.Adj (p[m]'(by omega)))).card at hc
          rw [hc]; exact hdeg _
        exact le_trans hNpc (hinj ▸ Finset.card_le_card hsub)
      have hNw_eq : Nw = Finset.range (2 * k + 1) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hNw_card)
      intro j hj
      have hm : j ∈ Nw := hNw_eq ▸ Finset.mem_range.mpr hj
      exact (Finset.mem_filter.mp hm).2.2
    have hnb_last_in_w : ∀ u : W, H.Adj (w[2 * k + 1]'(by omega)) u → u ∈ w := by
      intro u hu
      rw [hw_get (2 * k + 1) (by omega),
        e58_getElem_eq p (by omega) (by omega) (by omega : i₁ + (2 * k + 1) = m)] at hu
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp (hpnb.1 u hu)
      have hsm : s < m := by
        by_contra hge; exact hu.ne' (e58_getElem_eq p (by omega) (by omega) (by omega))
      have hsNp : s ∈ Np := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsm, hs, hu.symm⟩
      exact (e58_seg_mem p (by omega)).mpr ⟨s, hNp_ge s hsNp, by omega, rfl⟩
    have hi₁_zero : i₁ = 0 :=
      e58_case_4B_i1_zero hk h2conn hpp hplen_eq hi₁_lt rfl hwp hwl rfl hc_eq
        hw_get hall_adj hnb_last_in_w (fun s hs => by have := hodd_le s hs; omega)
    have hw_univ : w.toFinset = Finset.univ := by
      by_contra hne
      have hlt : w.toFinset.card < (Finset.univ : Finset W).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
      obtain ⟨u, _, huw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hWne : ((w.toFinset : Set W) ∩ Set.univ).Nonempty :=
        ⟨w[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega)), trivial⟩
      obtain ⟨r, hrp, _, hr0, hrl, _, hro⟩ :=
        e58_exists_shortest_path (A := {u}) (e58_induce_univ_connected hconn)
          ⟨u, Set.mem_singleton u, trivial⟩ hWne
      have hr0' : r[0]'(by have := hrp.1.1; omega) = u := Set.mem_singleton_iff.mp hr0
      have hr2 : 2 ≤ r.length := by
        have := hrp.1.1
        by_contra hlt'
        exact huw (hr0' ▸ (e58_getElem_eq r (by omega) (by omega) (by omega : 0 = r.length - 1)) ▸
          hrl)
      set u' := r[r.length - 2]'(by omega)
      have hu'nw : u' ∉ w := fun hm => by
        have := hro (r.length - 2) (by omega) (List.mem_toFinset.mpr hm); omega
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hrl)
      have hadj : H.Adj (w[j]'(by omega)) u' := by
        have hs := (hrp.1.2 (r.length - 2) (by omega)).symm
        rwa [e58_getElem_eq r (by omega) (by omega)
              (show r.length - 2 + 1 = r.length - 1 by omega), ← hje] at hs
      have hp_len_c : p.length = c := by omega
      by_cases hjl : j + 1 = c
      · have hpp' := e58_isPath_append hwp (e58_isPath_singleton H u')
          (by rw [e58_getElem_eq w (by omega) (by omega) (by omega : w.length - 1 = j)]; exact hadj)
          (fun x hx hxu => by rw [List.mem_singleton] at hxu; exact hu'nw (hxu ▸ hx))
        have := hpmax _ hpp'
        rw [List.length_append, List.length_singleton, hwl] at this; omega
      · set s₁ := e58_seg w (j + 1) c
        set s₂ := e58_seg w 0 (j + 1)
        have hs₁l : s₁.length = c - (j + 1) := e58_seg_length w (by omega)
        have hs₂l : s₂.length = j + 1 := by
          dsimp only [s₂]; rw [e58_seg_length w (by omega)]; omega
        have hrot : e58_isPath H (s₁ ++ s₂) := by
          refine e58_isPath_append (e58_seg_isPath hwp (by omega) (by omega))
            (e58_seg_isPath hwp (by omega) (by omega)) ?_ ?_
          · have h1 : s₁[s₁.length - 1]'(by omega) = w[c - 1]'(by omega) := by
              rw [e58_seg_getElem]
              exact e58_getElem_eq w (by omega) (by omega) (by omega)
            have h2 : s₂[0]'(by omega) = w[0]'(by omega) := by
              rw [e58_seg_getElem]
            rw [h1, h2]; exact hw_close
          · intro x h1 h2
            obtain ⟨a, ha, _, hax⟩ := (e58_seg_mem w (by omega)).mp h1
            obtain ⟨b, _, hb, hbx⟩ := (e58_seg_mem w (by omega)).mp h2
            have := e58_getElem_inj hwp.2 (by omega) (by omega) (hax.trans hbx.symm); omega
        have hpp' := e58_isPath_append hrot (e58_isPath_singleton H u')
          (by rw [e58_append_getElem_last s₁ s₂ (by omega), e58_seg_getElem,
                e58_getElem_eq w (by omega) (by omega) (by omega : 0 + (s₂.length - 1) = j)]
              exact hadj)
          (fun x hx hxu => by
            rw [List.mem_singleton] at hxu; subst hxu
            rcases List.mem_append.mp hx with h | h
            · exact hu'nw (e58_seg_mem_orig h)
            · exact hu'nw (e58_seg_mem_orig h))
        have := hpmax _ hpp'
        rw [List.length_append, List.length_append, List.length_singleton, hs₁l, hs₂l] at this
        omega
    have hcardW : Fintype.card W = 2 * k + 2 := by
      rw [← Finset.card_univ, ← hw_univ, List.toFinset_card_of_nodup hwp.2, hwl, hc_eq]
    refine ⟨hcardW, fun u v huv => ?_⟩
    have hsub : Finset.univ.filter (H.Adj u) ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne', Finset.mem_univ _⟩
    have heq : Finset.univ.filter (H.Adj u) = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcardW]
        have := hdeg u; omega)
    have hv_mem : v ∈ Finset.univ.filter (H.Adj u) :=
      heq ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp hv_mem).2

-- ============================================================================
-- Section H: Main theorem
-- ============================================================================

theorem erdos_58 :
    ∀ {V : Type*} (G : SimpleGraph V) (k : ℕ),
      G.oddCycleLengths.Finite →
      G.oddCycleLengths.ncard ≤ k →
        G.chromaticNumber ≤ (2 * k + 2 : ℕ∞) ∧
        (G.chromaticNumber = (2 * k + 2 : ℕ∞) ↔
          (SimpleGraph.completeGraph (Fin (2 * k + 2))).IsContained G) := by
  intro V G k hfin hncard
  classical
  have hcast : (2 * k + 2 : ℕ∞) = ((2 * k + 2 : ℕ) : ℕ∞) := by push_cast; rfl
  have hcol : G.Colorable (2 * k + 2) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hemp : G.oddCycleLengths = ∅ :=
        (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hncard)
      simpa using e58_colorable_two_of_no_odd_cycle G hemp
    · have hk1 : 1 ≤ k := by omega
      refine e58_debruijn_erdos G (2 * k + 2) fun S => ?_
      by_contra hncS
      obtain ⟨T, _, hTcard, hTnc2, hTdeg, hTconn, hT2conn⟩ :=
        e58_exists_minimal_non_colorable (G.induce (S : Set V)) (2 * k + 2) (by omega) hncS
      let H := (G.induce (S : Set V)).induce (T : Set S)
      have hHodd : H.oddCycleLengths.ncard ≤ k := by
        have hsub : H.oddCycleLengths ⊆ G.oddCycleLengths :=
          e58_oddCycleLengths_mono ⟨fun x => x.1.1, fun h => h⟩
            (fun a b h => Subtype.ext (Subtype.ext h))
        exact (Set.ncard_le_ncard hsub hfin).trans hncard
      have hcard_eq := (e58_finite_main H hk1 hTconn hT2conn hTnc2
        (fun v => le_trans (by omega) (hTdeg v)) hHodd).1
      simp only [Finset.coe_sort_coe, Fintype.card_coe] at hcard_eq
      omega
  have hle : G.chromaticNumber ≤ (2 * k + 2 : ℕ∞) := by
    rw [hcast]; exact hcol.chromaticNumber_le
  refine ⟨hle, ⟨fun heq => ?_, fun ⟨f⟩ => ?_⟩⟩
  · have hcast1 : (2 * k + 2 : ℕ∞) = ((2 * k + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
    rw [hcast1] at heq
    have hnot : ¬ G.Colorable (2 * k + 1) :=
      (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp heq).2
    by_cases hk0 : k = 0
    · subst hk0
      have hex_adj : ∃ u v : V, G.Adj u v := by
        by_contra hno
        push Not at hno
        exact hnot ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1))
          (fun {u v} hadj => absurd hadj (hno u v))⟩
      obtain ⟨u, v, huv⟩ := hex_adj
      let f : Fin 2 → V := fun i => if i.1 = 0 then u else v
      refine ⟨⟨⟨f, fun {i j} hij => ?_⟩, fun i j hij => ?_⟩⟩
      · fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact huv
        · exact huv.symm
      · fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact absurd hij huv.ne
        · exact absurd hij.symm huv.ne
    · have hk1 : 1 ≤ k := by omega
      have hexS : ∃ S : Finset V, ¬ (G.induce (S : Set V)).Colorable (2 * k + 1) := by
        by_contra hall
        push Not at hall
        exact hnot (e58_debruijn_erdos G (2 * k + 1) hall)
      obtain ⟨S, hncS⟩ := hexS
      obtain ⟨T, _, _, hTnc2, hTdeg, hTconn, hT2conn⟩ :=
        e58_exists_minimal_non_colorable (G.induce (S : Set V)) (2 * k + 1) (by omega) hncS
      let H := (G.induce (S : Set V)).induce (T : Set S)
      have hHodd : H.oddCycleLengths.ncard ≤ k := by
        have hsub : H.oddCycleLengths ⊆ G.oddCycleLengths :=
          e58_oddCycleLengths_mono ⟨fun x => x.1.1, fun h => h⟩
            (fun a b h => Subtype.ext (Subtype.ext h))
        exact (Set.ncard_le_ncard hsub hfin).trans hncard
      obtain ⟨hcard_eq, hfull⟩ := e58_finite_main H hk1 hTconn hT2conn hTnc2 hTdeg hHodd
      let e : Fin (2 * k + 2) ≃ T := (Fintype.equivFinOfCardEq hcard_eq).symm
      refine ⟨⟨⟨fun i => (e i).1.1, fun {i j} hij => hfull (e i) (e j) (e.injective.ne hij)⟩,
        fun i j hij => e.injective (Subtype.ext (Subtype.ext hij))⟩⟩
  · have hge := SimpleGraph.chromaticNumber_mono_of_hom f.toHom
    rw [show SimpleGraph.completeGraph (Fin (2 * k + 2)) = ⊤ from rfl,
      SimpleGraph.chromaticNumber_top, Fintype.card_fin] at hge
    exact le_antisymm hle (hcast ▸ hge)

end OpenProofs.Erdos58
