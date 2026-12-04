import FormalConjectures.ErdosProblems.«834»

/-!
# `Erdos834.erdos_834.parts.ii`

Upstream: `Erdos834.erdos_834.parts.ii` (category research solved),
`FormalConjectures/ErdosProblems/834.lean` line 60 ([Li25]).
Proof idea: Explicit 22-edge 3-uniform hypergraph `H` on `Fin 9` from Li [Li25] (0-indexed;
vertex `0` has degree `10`, vertices `1..8` each have degree `7`):
- **3-uniformity & degrees `≥ 7`:** checked via strictly sorted triples (`t.1 < t.2.1 < t.2.2`),
  making `t ↦ {t.1, t.2.1, t.2.2}` injective, with kernel `decide` on the 22-element list.
- **3-colorability:** explicit coloring `0 ↦ 2`, `{1,2,3,4} ↦ 0`, `{5,6,7,8} ↦ 1`.
- **Non-2-colorability (hence chromatic number 3):** direct 15-line case split on `(c 1, c 2, c 7, c 8)`
  after normalizing `f v := decide (c v = c 0)` (so `f 0 = true`).
- **Edge-deletion 2-colorability:** 22 explicit color-1 subset witnesses verified by fast Boolean
  `List.all` kernel `decide` (no `Fintype (Finset (Fin 9))` enumeration).
- **Vertex-deletion 2-colorability:** immediate corollary of edge-deletion 2-colorability, since
  every vertex `v` lies in some edge `e ∈ H` (`deg(v) ≥ 7 ≥ 1`), so `{f ∈ H | v ∉ f} ⊆ H.erase e`.
-/

open Filter Asymptotics
open Erdos834

namespace OpenProofs.Erdos834

private abbrev Erdos834Triple := Fin 9 × Fin 9 × Fin 9

private def erdos834_witness : List (Erdos834Triple × List (Fin 9)) :=
  [ ((0, 1, 2), [0, 1, 2, 3, 4]),
    ((0, 1, 8), [0, 1, 5, 7, 8]),
    ((0, 2, 7), [0, 2, 5, 7, 8]),
    ((0, 3, 5), [0, 1, 3, 4, 5]),
    ((0, 3, 7), [0, 1, 3, 6, 7]),
    ((0, 3, 8), [0, 2, 3, 6, 8]),
    ((0, 4, 6), [0, 1, 3, 4, 6]),
    ((0, 4, 7), [0, 1, 4, 5, 7]),
    ((0, 4, 8), [0, 2, 4, 5, 8]),
    ((0, 5, 6), [0, 5, 6, 7, 8]),
    ((1, 2, 5), [0, 6, 7, 8]),
    ((1, 2, 6), [0, 5, 7, 8]),
    ((1, 3, 8), [0, 2, 4, 5]),
    ((1, 4, 8), [0, 2, 3, 6]),
    ((1, 5, 6), [0, 2, 3, 4]),
    ((2, 3, 7), [0, 1, 4, 5]),
    ((2, 4, 7), [0, 1, 3, 6]),
    ((2, 5, 6), [0, 1, 3, 4]),
    ((3, 5, 7), [0, 2, 6, 8]),
    ((3, 5, 8), [0, 1, 6, 7]),
    ((4, 6, 7), [0, 2, 5, 8]),
    ((4, 6, 8), [0, 1, 5, 7]) ]

private def erdos834_edges : List Erdos834Triple :=
  erdos834_witness.map Prod.fst

private def erdos834_toFinset (t : Erdos834Triple) : Finset (Fin 9) :=
  {t.1, t.2.1, t.2.2}

private def erdos834_H : Finset (Finset (Fin 9)) :=
  (erdos834_edges.map erdos834_toFinset).toFinset

private def erdos834_mem (S : List (Fin 9)) (x : Fin 9) : Bool :=
  S.any fun y => y == x

private lemma erdos834_sorted :
    erdos834_edges.all (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by
  decide

private lemma erdos834_nodup : erdos834_edges.Nodup := by
  decide

private lemma erdos834_deg_check :
    (List.finRange 9).all (fun v =>
      decide (7 ≤ (erdos834_edges.filter fun t => t.1 == v || t.2.1 == v || t.2.2 == v).length)) =
      true := by
  decide

private lemma erdos834_crit_check :
    erdos834_witness.all (fun p =>
      erdos834_edges.all fun t' =>
        t' == p.1 ||
          !(erdos834_mem p.2 t'.1 == erdos834_mem p.2 t'.2.1 &&
            erdos834_mem p.2 t'.2.1 == erdos834_mem p.2 t'.2.2)) = true := by
  decide

private lemma erdos834_col3_check :
    let c3 : Fin 9 → Fin 3 := fun v =>
      if v.val == 0 then 2 else if v.val ≤ 4 then 0 else 1
    erdos834_edges.all (fun t =>
      !(c3 t.1 == c3 t.2.1 && c3 t.2.1 == c3 t.2.2)) = true := by
  decide

private lemma erdos834_toFinset_inj {t₁ t₂ : Erdos834Triple}
    (h₁ : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2) (h₂ : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (heq : erdos834_toFinset t₁ = erdos834_toFinset t₂) : t₁ = t₂ := by
  have hm₁ : ∀ x, x ∈ erdos834_toFinset t₁ → x ∈ erdos834_toFinset t₂ := fun x hx => heq ▸ hx
  have hm₂ : ∀ x, x ∈ erdos834_toFinset t₂ → x ∈ erdos834_toFinset t₁ := fun x hx => heq.symm ▸ hx
  have hmin1 : t₂.1 ≤ t₁.1 := by
    have h := hm₁ t₁.1 (by simp [erdos834_toFinset])
    simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> [exact h.ge; exact (h ▸ h₂.1).le; exact (h ▸ h₂.1.trans h₂.2).le]
  have hmin2 : t₁.1 ≤ t₂.1 := by
    have h := hm₂ t₂.1 (by simp [erdos834_toFinset])
    simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> [exact h.ge; exact (h ▸ h₁.1).le; exact (h ▸ h₁.1.trans h₁.2).le]
  have hf : t₁.1 = t₂.1 := le_antisymm hmin2 hmin1
  have hmax1 : t₁.2.2 ≤ t₂.2.2 := by
    have h := hm₁ t₁.2.2 (by simp [erdos834_toFinset])
    simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> [exact (h ▸ h₂.1.trans h₂.2).le; exact (h ▸ h₂.2).le; exact h.le]
  have hmax2 : t₂.2.2 ≤ t₁.2.2 := by
    have h := hm₂ t₂.2.2 (by simp [erdos834_toFinset])
    simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> [exact (h ▸ h₁.1.trans h₁.2).le; exact (h ▸ h₁.2).le; exact h.le]
  have hl : t₁.2.2 = t₂.2.2 := le_antisymm hmax1 hmax2
  have hmid : t₁.2.1 = t₂.2.1 := by
    have h := hm₁ t₁.2.1 (by simp [erdos834_toFinset])
    simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact absurd (h.trans hf.symm) (ne_of_gt h₁.1)
    · exact h
    · exact absurd (h.trans hl.symm) (ne_of_lt h₁.2)
  exact Prod.ext hf (Prod.ext hmid hl)

private lemma erdos834_not_two_colorable : ¬ erdos834_H.HypergraphColorable 2 := by
  rintro ⟨c, hc⟩
  let f : Fin 9 → Bool := fun v => decide (c v = c 0)
  have hf0 : f 0 = true := by simp [f]
  have hno : ∀ (a b d : Fin 9), (a, b, d) ∈ erdos834_edges →
      ¬ (f a = f b ∧ f b = f d) := by
    intro a b d ht ⟨hab, hbd⟩
    have heH : erdos834_toFinset (a, b, d) ∈ erdos834_H :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ht)
    obtain ⟨x, hx, y, hy, hxy⟩ := hc _ heH
    have hceq : ∀ u v : Fin 9, f u = f v → c u = c v := by
      have haux : ∀ a b z : Fin 2, decide (a = z) = decide (b = z) → a = b := by decide
      exact fun u v huv => haux (c u) (c v) (c 0) huv
    have hfx : f x = f a := by
      simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> [rfl; exact hab.symm; exact (hab.trans hbd).symm]
    have hfy : f y = f a := by
      simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> [rfl; exact hab.symm; exact (hab.trans hbd).symm]
    exact hxy (hceq x y (hfx.trans hfy.symm))
  have forceT : ∀ (a b d : Fin 9), (a, b, d) ∈ erdos834_edges →
      f a = false → f b = false → f d = true := fun a b d ht ha hb => by
    cases hd : f d
    · exact absurd ⟨ha.trans hb.symm, hb.trans hd.symm⟩ (hno a b d ht)
    · rfl
  have forceF : ∀ (a b d : Fin 9), (a, b, d) ∈ erdos834_edges →
      f a = true → f b = true → f d = false := fun a b d ht ha hb => by
    cases hd : f d
    · rfl
    · exact absurd ⟨ha.trans hb.symm, hb.trans hd.symm⟩ (hno a b d ht)
  have forceM_F : ∀ (a b d : Fin 9), (a, b, d) ∈ erdos834_edges →
      f a = true → f d = true → f b = false := fun a b d ht ha hd => by
    cases hb : f b
    · rfl
    · exact absurd ⟨ha.trans hb.symm, hb.trans hd.symm⟩ (hno a b d ht)
  have forceM_T : ∀ (a b d : Fin 9), (a, b, d) ∈ erdos834_edges →
      f a = false → f d = false → f b = true := fun a b d ht ha hd => by
    cases hb : f b
    · exact absurd ⟨ha.trans hb.symm, hb.trans hd.symm⟩ (hno a b d ht)
    · rfl
  cases h1 : f 1 <;> cases h2 : f 2
  · have h5 := forceT 1 2 5 (by decide) h1 h2
    have h6 := forceT 1 2 6 (by decide) h1 h2
    exact hno 0 5 6 (by decide) ⟨hf0.trans h5.symm, h5.trans h6.symm⟩
  · have h7 := forceF 0 2 7 (by decide) hf0 h2
    cases h8 : f 8
    · have h3 := forceM_T 1 3 8 (by decide) h1 h8
      have h4 := forceM_T 1 4 8 (by decide) h1 h8
      have h5 := forceF 0 3 5 (by decide) hf0 h3
      have h6 := forceF 0 4 6 (by decide) hf0 h4
      exact hno 1 5 6 (by decide) ⟨h1.trans h5.symm, h5.trans h6.symm⟩
    · have h3 := forceM_F 0 3 8 (by decide) hf0 h8
      have h4 := forceM_F 0 4 8 (by decide) hf0 h8
      have h5 := forceM_T 3 5 7 (by decide) h3 h7
      have h6 := forceM_T 4 6 7 (by decide) h4 h7
      exact hno 0 5 6 (by decide) ⟨hf0.trans h5.symm, h5.trans h6.symm⟩
  · have h8 := forceF 0 1 8 (by decide) hf0 h1
    cases h7 : f 7
    · have h3 := forceM_T 2 3 7 (by decide) h2 h7
      have h4 := forceM_T 2 4 7 (by decide) h2 h7
      have h5 := forceF 0 3 5 (by decide) hf0 h3
      have h6 := forceF 0 4 6 (by decide) hf0 h4
      exact hno 2 5 6 (by decide) ⟨h2.trans h5.symm, h5.trans h6.symm⟩
    · have h3 := forceM_F 0 3 7 (by decide) hf0 h7
      have h4 := forceM_F 0 4 7 (by decide) hf0 h7
      have h5 := forceM_T 3 5 8 (by decide) h3 h8
      have h6 := forceM_T 4 6 8 (by decide) h4 h8
      exact hno 0 5 6 (by decide) ⟨hf0.trans h5.symm, h5.trans h6.symm⟩
  · exact hno 0 1 2 (by decide) ⟨hf0.trans h1.symm, h1.trans h2.symm⟩

theorem erdos_834.parts.ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  have hunif : erdos834_H.IsUniform 3 := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hs := of_decide_eq_true (List.all_eq_true.mp erdos834_sorted t ht)
    have h12 : t.1 ≠ t.2.1 := ne_of_lt hs.1
    have h13 : t.1 ≠ t.2.2 := ne_of_lt (hs.1.trans hs.2)
    have h23 : t.2.1 ≠ t.2.2 := ne_of_lt hs.2
    simp only [erdos834_toFinset, Finset.card_insert_of_notMem, Finset.mem_insert,
      Finset.mem_singleton, not_or, h12, h13, h23, not_false_eq_true, and_self,
      Finset.card_singleton]
  have hcol3 : erdos834_H.HypergraphColorable 3 := by
    let c3 : Fin 9 → Fin 3 := fun v =>
      if v.val == 0 then 2 else if v.val ≤ 4 then 0 else 1
    refine ⟨c3, fun e he => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hok := List.all_eq_true.mp erdos834_col3_check t ht
    by_cases h12 : c3 t.1 = c3 t.2.1
    · refine ⟨t.2.1, by simp [erdos834_toFinset], t.2.2, by simp [erdos834_toFinset], fun h23 => ?_⟩
      simp [c3] at hok h12 h23
      rw [h12, h23] at hok
      simp at hok
    · exact ⟨t.1, by simp [erdos834_toFinset], t.2.1, by simp [erdos834_toFinset], h12⟩
  have hchr : erdos834_H.HasHypergraphChromaticNumber 3 := by
    refine ⟨hcol3, fun j hj ⟨c, hc⟩ => erdos834_not_two_colorable ?_⟩
    have hj2 : j ≤ 2 := by omega
    refine ⟨fun v => Fin.castLE hj2 (c v), fun e he => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
    refine ⟨x, hx, y, hy, fun heq => ?_⟩
    have hval := congrArg (fun z : Fin 2 => z.val) heq
    exact hxy (Fin.ext hval)
  have hedge_crit : ∀ e ∈ erdos834_H, (erdos834_H.erase e).HypergraphColorable 2 := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨⟨t₀, S⟩, hp_mem, ht_eq⟩ := List.mem_map.mp ht
    dsimp only at ht_eq
    subst ht_eq
    let c : Fin 9 → Fin 2 := fun v => if erdos834_mem S v then 1 else 0
    refine ⟨c, fun e' he' => ?_⟩
    have hne_e : e' ≠ erdos834_toFinset t₀ := (Finset.mem_erase.mp he').1
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp he').2)
    have ht_ne : t' ≠ t₀ := fun h => hne_e (congrArg erdos834_toFinset h)
    have hok := List.all_eq_true.mp (List.all_eq_true.mp erdos834_crit_check (t₀, S) hp_mem) t' ht'
    have hbeq_f : (t' == t₀) = false := beq_false_of_ne ht_ne
    rw [hbeq_f, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff] at hok
    rcases hok with h12 | h23
    · refine ⟨t'.1, by simp [erdos834_toFinset], t'.2.1, by simp [erdos834_toFinset], ?_⟩
      dsimp only [c]
      cases hb1 : erdos834_mem S t'.1 <;> cases hb2 : erdos834_mem S t'.2.1 <;> simp_all
    · refine ⟨t'.2.1, by simp [erdos834_toFinset], t'.2.2, by simp [erdos834_toFinset], ?_⟩
      dsimp only [c]
      cases hb2 : erdos834_mem S t'.2.1 <;> cases hb3 : erdos834_mem S t'.2.2 <;> simp_all
  have hdeg : ∀ v : Fin 9, 7 ≤ erdos834_H.hypergraphDegree v := by
    intro v
    let sub := erdos834_edges.filter fun t => t.1 == v || t.2.1 == v || t.2.2 == v
    have hlen : 7 ≤ sub.length :=
      of_decide_eq_true (List.all_eq_true.mp erdos834_deg_check v (List.mem_finRange v))
    have hsub_nd : sub.Nodup := erdos834_nodup.filter _
    have hmap_nd : (sub.map erdos834_toFinset).Nodup := by
      refine hsub_nd.map_on fun t₁ ht₁ t₂ ht₂ heq => ?_
      have h1 := of_decide_eq_true (List.all_eq_true.mp erdos834_sorted t₁
        (List.mem_of_mem_filter ht₁))
      have h2 := of_decide_eq_true (List.all_eq_true.mp erdos834_sorted t₂
        (List.mem_of_mem_filter ht₂))
      exact erdos834_toFinset_inj h1 h2 heq
    have hsub_fin : (sub.map erdos834_toFinset).toFinset ⊆
        erdos834_H.filter fun e => v ∈ e := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have htE : t ∈ erdos834_edges := List.mem_of_mem_filter ht
      have htv := (List.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem htE), ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at htv
      simp only [erdos834_toFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases htv with (rfl | rfl) | rfl <;> simp
    have hcard_eq : (sub.map erdos834_toFinset).toFinset.card = sub.length := by
      rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
    exact hlen.trans (hcard_eq ▸ Finset.card_le_card hsub_fin)
  have hvtx_crit : ∀ v : Fin 9, (erdos834_H.filter fun e => v ∉ e).HypergraphColorable 2 := by
    intro v
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (erdos834_H.filter fun e => v ∈ e).card by
      have := hdeg v; exact lt_of_lt_of_le (by decide) this)
    have heH : e ∈ erdos834_H := (Finset.mem_filter.mp he).1
    have hve : v ∈ e := (Finset.mem_filter.mp he).2
    obtain ⟨c, hc⟩ := hedge_crit e heH
    refine ⟨c, fun f hf => hc f ?_⟩
    have hf1 := Finset.mem_filter.mp hf
    exact Finset.mem_erase.mpr ⟨fun hfe => hf1.2 (hfe ▸ hve), hf1.1⟩
  exact ⟨9, erdos834_H, hunif, hchr, hedge_crit, hvtx_crit, hdeg⟩

end OpenProofs.Erdos834
