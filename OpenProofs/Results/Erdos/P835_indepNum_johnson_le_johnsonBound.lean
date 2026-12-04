import FormalConjectures.ErdosProblems.«835»

/-!
# `Erdos835.indepNum_johnson_le_johnsonBound`

Upstream: `Erdos835.indepNum_johnson_le_johnsonBound` (category research solved), `FormalConjectures/ErdosProblems/835.lean` line 102.
Proof idea: By induction on `n` (for all `k`), every independent set `I` in `J(n, k)` satisfies
`#I ≤ johnsonBound n 4 k`. For `n = 0` or `k = 0`, the vertex type has at most one element. For
`n = n' + 1` and `k = 1`, `J(n' + 1, 1)` is a complete graph so `#I ≤ 1`. For `n = n' + 1` and
`k = k' + 1 ≥ 2`, double-count pairs `(i, s)` with `i ∈ s.val` and `s ∈ I`: each `s ∈ I` has
`k' + 1` elements, while for each `i : Fin (n' + 1)`, pulling back `s.val.erase i` along
`Fin.succAbove i` maps `{s ∈ I | i ∈ s.val}` injectively to an independent set in `J(n', k')`,
which has size at most `johnsonBound n' 4 k'` by the induction hypothesis. Summing over `i` gives
`#I * (k' + 1) ≤ (n' + 1) * johnsonBound n' 4 k'`, whence dividing by `k' + 1` yields the bound.
-/

open Finset SimpleGraph
open scoped Nat
open Erdos835

namespace OpenProofs.Erdos835

variable {n k : ℕ}

private def p835_shrink {n : ℕ} (i : Fin (n + 1)) (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun x => i.succAbove x ∈ s

private lemma p835_image_shrink {n : ℕ} (i : Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    (p835_shrink i s).image i.succAbove = s.erase i := by
  ext y
  simp only [p835_shrink, mem_image, mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Fin.succAbove_ne i x, hx⟩
  · rintro ⟨hyi, hys⟩
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hyi
    exact ⟨x, hys, rfl⟩

private lemma p835_card_shrink {n : ℕ} (i : Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    (p835_shrink i s).card = (s.erase i).card := by
  rw [← p835_image_shrink i s, card_image_of_injective _ (Fin.succAbove_right_injective)]

private lemma p835_shrink_inter {n : ℕ} (i : Fin (n + 1)) (s t : Finset (Fin (n + 1))) :
    p835_shrink i (s ∩ t) = p835_shrink i s ∩ p835_shrink i t := by
  ext x
  simp [p835_shrink]

private lemma p835_card_indep_le_johnsonBound :
    ∀ (n k : ℕ) (I : Finset {s : Finset (Fin n) // #s = k}),
      J(n, k).IsIndepSet (I : Set _) → I.card ≤ johnsonBound n 4 k := by
  intro n
  induction n with
  | zero =>
    intro k I _
    change I.card ≤ 1
    exact Finset.card_le_one.mpr fun a _ b _ =>
      Subtype.ext (by rw [Finset.eq_empty_of_isEmpty a.1, Finset.eq_empty_of_isEmpty b.1])
  | succ n ih =>
    intro k I hI
    cases k with
    | zero =>
      change I.card ≤ 1
      exact Finset.card_le_one.mpr fun a _ b _ =>
        Subtype.ext (by rw [Finset.card_eq_zero.mp a.2, Finset.card_eq_zero.mp b.2])
    | succ k =>
      cases k with
      | zero =>
        change I.card ≤ if 2 * 1 < 4 then 1 else _
        rw [if_pos (by omega)]
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        by_contra hab
        have hnot : ¬ J(n + 1, 1).Adj a b := hI ha hb hab
        apply hnot
        rw [johnson_adj]
        have hinter : a.val ∩ b.val = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [mem_inter] at hx
          obtain ⟨xa, hxa⟩ := Finset.card_eq_one.mp a.2
          obtain ⟨xb, hxb⟩ := Finset.card_eq_one.mp b.2
          have hx1 : x = xa := by simpa [hxa] using hx.1
          have hx2 : x = xb := by simpa [hxb] using hx.2
          exact hab (Subtype.ext (by rw [hxa, hxb, ← hx1, hx2]))
        simp [hinter]
      | succ k =>
        have hjb : johnsonBound (n + 1) 4 (k + 2) =
            (n + 1) * johnsonBound n 4 (k + 1) / (k + 2) := by
          change (if 2 * (k + 2) < 4 then 1 else (n + 1) * johnsonBound n 4 (k + 1) / (k + 2)) = _
          rw [if_neg (by omega)]
        rw [hjb]
        refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
        have hdouble :
            I.card * (k + 2) = ∑ i : Fin (n + 1), (I.filter fun s => i ∈ s.val).card := by
          calc
            I.card * (k + 2) = ∑ s ∈ I, s.val.card := by
              rw [Finset.sum_congr rfl fun s _ => s.2, Finset.sum_const, smul_eq_mul]
            _ = ∑ s ∈ I, ∑ i : Fin (n + 1), if i ∈ s.val then 1 else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.card_filter]
              congr 1
              ext i
              simp
            _ = ∑ i : Fin (n + 1), ∑ s ∈ I, if i ∈ s.val then 1 else 0 :=
              Finset.sum_comm
            _ = ∑ i : Fin (n + 1), (I.filter fun s => i ∈ s.val).card := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.card_filter]
        rw [hdouble]
        have hslice : ∀ i : Fin (n + 1),
            (I.filter fun s => i ∈ s.val).card ≤ johnsonBound n 4 (k + 1) := by
          intro i
          let Ii := I.filter fun s => i ∈ s.val
          let f : {s : Finset (Fin (n + 1)) // #s = k + 2} →
              Finset (Fin n) := fun s => p835_shrink i s.val
          have hf_card : ∀ s ∈ Ii, (f s).card = k + 1 := by
            intro s hs
            have hi : i ∈ s.val := (mem_filter.mp hs).2
            rw [p835_card_shrink, card_erase_of_mem hi, s.2]
            omega
          let Jset : Finset {t : Finset (Fin n) // #t = k + 1} :=
            Ii.attach.image fun s => ⟨f s.1, hf_card s.1 s.2⟩
          have hinj : Set.InjOn (fun s : {x // x ∈ Ii} =>
              (⟨f s.1, hf_card s.1 s.2⟩ : {t : Finset (Fin n) // #t = k + 1}))
              (Ii.attach : Set _) := by
            intro a _ b _ hab
            have hfeq : p835_shrink i a.1.val = p835_shrink i b.1.val :=
              congrArg Subtype.val hab
            have herase : a.1.val.erase i = b.1.val.erase i := by
              rw [← p835_image_shrink i a.1.val, ← p835_image_shrink i b.1.val, hfeq]
            have ha : i ∈ a.1.val := (mem_filter.mp a.2).2
            have hb : i ∈ b.1.val := (mem_filter.mp b.2).2
            apply Subtype.ext
            apply Subtype.ext
            rw [← insert_erase ha, ← insert_erase hb, herase]
          have hcard_eq : Ii.card = Jset.card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
          have hJindep : J(n, k + 1).IsIndepSet (Jset : Set _) := by
            intro x hx y hy hxy hadj
            simp only [Jset, coe_image, Set.mem_image, mem_coe, mem_attach, true_and] at hx hy
            obtain ⟨⟨a, ha⟩, rfl⟩ := hx
            obtain ⟨⟨b, hb⟩, rfl⟩ := hy
            have hab_ne : a ≠ b := fun h => hxy (by subst h; rfl)
            have haI : a ∈ I := (mem_filter.mp ha).1
            have hbI : b ∈ I := (mem_filter.mp hb).1
            have hai : i ∈ a.val := (mem_filter.mp ha).2
            have hbi : i ∈ b.val := (mem_filter.mp hb).2
            have hia : i ∈ a.val ∩ b.val := mem_inter.mpr ⟨hai, hbi⟩
            rw [johnson_adj] at hadj
            have hadj_sh : (p835_shrink i a.val ∩ p835_shrink i b.val).card + 1 = k + 1 := hadj
            have h1 : (p835_shrink i a.val ∩ p835_shrink i b.val).card =
                (a.val ∩ b.val).card - 1 := by
              rw [← p835_shrink_inter, p835_card_shrink, card_erase_of_mem hia]
            have hpos : 1 ≤ (a.val ∩ b.val).card := Finset.card_pos.mpr ⟨i, hia⟩
            have hadj' : J(n + 1, k + 2).Adj a b := by
              rw [johnson_adj]
              omega
            exact hI haI hbI hab_ne hadj'
          rw [hcard_eq]
          exact ih (k + 1) Jset hJindep
        calc
          ∑ i : Fin (n + 1), (I.filter fun s => i ∈ s.val).card
              ≤ ∑ _i : Fin (n + 1), johnsonBound n 4 (k + 1) :=
                Finset.sum_le_sum fun i _ => hslice i
          _ = (n + 1) * johnsonBound n 4 (k + 1) := by
                simp

theorem indepNum_johnson_le_johnsonBound : α(J(n, k)) ≤ johnsonBound n 4 k := by
  obtain ⟨I, hI_indep, hI_card⟩ := (J(n, k)).exists_isNIndepSet_indepNum
  rw [← hI_card]
  exact p835_card_indep_le_johnsonBound n k I hI_indep

end OpenProofs.Erdos835
