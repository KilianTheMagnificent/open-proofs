import FormalConjectures.ErdosProblems.«743»

/-!
# `Erdos743.erdos_743.variants.stars_or_paths`

Upstream: `Erdos743.erdos_743.variants.stars_or_paths` (category research solved), `FormalConjectures/ErdosProblems/743.lean` line 115.
Proof idea: Split `{2, ..., n}` into two parity classes (`k ≡ n` and `k ≡ n - 1 (mod 2)`). By strong
induction on `d`, pack all same-parity trees of order `k ∈ {2, ..., d + 1}` with `k ≡ d + 1 (mod 2)`
into the triangular edge region `Z(a, d) = {(x, y) : a ≤ x, a ≤ y, x + y ≤ 2a + d}` (for
`a + d < n`): if `T_{d+1}` is a star, place its center at `a` and leaves at `a + 1, ..., a + d`,
consuming the boundary `min(x, y) = a`, and recurse on `Z(a + 1, d - 2)`; if `T_{d+1}` is a path,
embed it as the zigzag `a + d, a, a + d - 1, a + 1, ...`, consuming the two anti-diagonals
`x + y ∈ {2a + d - 1, 2a + d}`, and recurse on `Z(a, d - 2)`. Finally combine `Z(0, n - 1)`
(`x + y ≤ n - 1`) with the vertex-reversed image `x ↦ n - 1 - x` of `Z(0, n - 2)` (`x + y ≥ n`).
-/

open Filter SimpleGraph
open Erdos743

namespace OpenProofs.Erdos743

private lemma erdos743_pack_Z {n : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}
    (hT : ∀ k ∈ Set.Icc 2 n,
      (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k)) :
    ∀ d a : ℕ, a + d < n →
      ∃ f : (k : ℕ) → Fin k → Fin n,
        (∀ k, 2 ≤ k → k ≤ d + 1 → k % 2 = (d + 1) % 2 → Function.Injective (f k)) ∧
        (∀ k, 2 ≤ k → k ≤ d + 1 → k % 2 = (d + 1) % 2 →
          ∀ x y : Fin n, ((T k).map (f k)).Adj x y →
            a ≤ x.1 ∧ a ≤ y.1 ∧ x.1 + y.1 ≤ 2 * a + d) ∧
        (∀ k l, 2 ≤ k → k < l → l ≤ d + 1 →
          k % 2 = (d + 1) % 2 → l % 2 = (d + 1) % 2 →
          Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a had
    by_cases hd0 : d = 0
    · refine ⟨fun _ _ => ⟨0, by omega⟩,
        fun _ _ _ _ => by omega,
        fun _ _ _ _ _ _ _ => by omega,
        fun _ _ _ _ _ _ _ => by omega⟩
    let k₀ : ℕ := d + 1
    rcases hT k₀ ⟨by omega, by omega⟩ with ⟨c, hc⟩ | hpath
    · -- Star case: center goes to `a`, leaves to `a + 1, ..., a + d`.
      let sw : Equiv.Perm (Fin k₀) := Equiv.swap c ⟨0, by omega⟩
      let f₀ : Fin k₀ → Fin n := fun i =>
        ⟨a + (sw i).1, by have := (sw i).2; omega⟩
      have hf₀_inj : Function.Injective f₀ := by
        intro i j hij
        have hval := congrArg (fun z : Fin n => z.1) hij
        dsimp only [f₀] at hval
        exact sw.injective (Fin.ext (by omega))
      have hf₀_edge : ∀ x y : Fin n, ((T k₀).map f₀).Adj x y →
          (x.1 = a ∨ y.1 = a) ∧ a ≤ x.1 ∧ a ≤ y.1 ∧ x.1 + y.1 ≤ 2 * a + d := by
        intro x y hxy
        rw [SimpleGraph.map_adj'] at hxy
        rcases hxy with ⟨_, u, v, huv, hux, hvy⟩
        rw [hc, SimpleGraph.starGraph_adj] at huv
        have hx1 : x.1 = a + (sw u).1 := by rw [← hux]
        have hy1 : y.1 = a + (sw v).1 := by rw [← hvy]
        have hu_lt : (sw u).1 < d + 1 := (sw u).2
        have hv_lt : (sw v).1 < d + 1 := (sw v).2
        rcases huv.2 with rfl | rfl
        · have hsw : (sw u).1 = 0 := by
            dsimp only [sw]; rw [Equiv.swap_apply_left]
          exact ⟨Or.inl (by omega), by omega, by omega, by omega⟩
        · have hsw : (sw v).1 = 0 := by
            dsimp only [sw]; rw [Equiv.swap_apply_left]
          exact ⟨Or.inr (by omega), by omega, by omega, by omega⟩
      rcases lt_or_ge d 3 with hd3 | hd3
      · let f : (k : ℕ) → Fin k → Fin n := fun k =>
          if h : k = k₀ then fun x => f₀ (Fin.cast h x) else fun _ => ⟨0, by omega⟩
        have hf_eq : f k₀ = f₀ := by
          funext x; dsimp only [f]; rw [dif_pos rfl]; rfl
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk2 hkhi hkpar
          have hkk : k = k₀ := by omega
          subst hkk; rw [hf_eq]; exact hf₀_inj
        · intro k hk2 hkhi hkpar x y hxy
          have hkk : k = k₀ := by omega
          subst hkk; rw [hf_eq] at hxy
          exact (hf₀_edge x y hxy).2
        · intro k l hk2 hkl hlhi hkpar hlpar
          omega
      · obtain ⟨f_sub, hsub_inj, hsub_bnd, hsub_disj⟩ :=
          ih (d - 2) (by omega) (a + 1) (by omega)
        let f : (k : ℕ) → Fin k → Fin n := fun k =>
          if h : k = k₀ then fun x => f₀ (Fin.cast h x) else f_sub k
        have hf_eq : f k₀ = f₀ := by
          funext x; dsimp only [f]; rw [dif_pos rfl]; rfl
        have hf_ne : ∀ k, k ≠ k₀ → f k = f_sub k := by
          intro k hk; dsimp only [f]; rw [dif_neg hk]
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk2 hkhi hkpar
          by_cases hkk : k = k₀
          · subst hkk; rw [hf_eq]; exact hf₀_inj
          · rw [hf_ne k hkk]
            exact hsub_inj k hk2 (by omega) (by omega)
        · intro k hk2 hkhi hkpar x y hxy
          by_cases hkk : k = k₀
          · subst hkk; rw [hf_eq] at hxy
            exact (hf₀_edge x y hxy).2
          · rw [hf_ne k hkk] at hxy
            have hb := hsub_bnd k hk2 (by omega) (by omega) x y hxy
            omega
        · intro k l hk2 hkl hlhi hkpar hlpar
          have hk_ne : k ≠ k₀ := by omega
          rw [hf_ne k hk_ne]
          by_cases hll : l = k₀
          · subst hll; rw [hf_eq]
            refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
            induction s using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeSet] at hs1 hs2
              have hb1 := hsub_bnd k hk2 (by omega) (by omega) x y hs1
              have hb2 := hf₀_edge x y hs2
              omega
          · rw [hf_ne l hll]
            exact hsub_disj k l hk2 hkl (by omega) (by omega) (by omega)
    · -- Path case: zigzag `a + d, a, a + d - 1, a + 1, ...` on anti-diagonals `2a + d - 1, 2a + d`.
      let e : T k₀ ≃g pathGraph k₀ := Classical.choice hpath
      let zig : Fin k₀ → Fin n := fun t =>
        ⟨if t.1 % 2 = 0 then a + d - t.1 / 2 else a + t.1 / 2, by split_ifs <;> omega⟩
      have hzig_inj : Function.Injective zig := by
        intro s t hst
        have hval := congrArg (fun z : Fin n => z.1) hst
        dsimp only [zig] at hval
        have hs : s.1 < d + 1 := s.2
        have ht : t.1 < d + 1 := t.2
        split_ifs at hval <;> exact Fin.ext (by omega)
      let f₀ : Fin k₀ → Fin n := fun i => zig (e i)
      have hf₀_inj : Function.Injective f₀ := hzig_inj.comp e.injective
      have hf₀_edge : ∀ x y : Fin n, ((T k₀).map f₀).Adj x y →
          a ≤ x.1 ∧ a ≤ y.1 ∧ 2 * a + d - 1 ≤ x.1 + y.1 ∧ x.1 + y.1 ≤ 2 * a + d := by
        intro x y hxy
        rw [SimpleGraph.map_adj'] at hxy
        rcases hxy with ⟨_, u, v, huv, hux, hvy⟩
        have hpadj : (pathGraph k₀).Adj (e u) (e v) := e.map_rel_iff.mpr huv
        rw [SimpleGraph.pathGraph_adj] at hpadj
        have hx1 : x.1 = if (e u).1 % 2 = 0 then a + d - (e u).1 / 2 else a + (e u).1 / 2 := by
          rw [← hux]
        have hy1 : y.1 = if (e v).1 % 2 = 0 then a + d - (e v).1 / 2 else a + (e v).1 / 2 := by
          rw [← hvy]
        have hu_lt : (e u).1 < d + 1 := (e u).2
        have hv_lt : (e v).1 < d + 1 := (e v).2
        split_ifs at hx1 hy1 <;> omega
      rcases lt_or_ge d 3 with hd3 | hd3
      · let f : (k : ℕ) → Fin k → Fin n := fun k =>
          if h : k = k₀ then fun x => f₀ (Fin.cast h x) else fun _ => ⟨0, by omega⟩
        have hf_eq : f k₀ = f₀ := by
          funext x; dsimp only [f]; rw [dif_pos rfl]; rfl
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk2 hkhi hkpar
          have hkk : k = k₀ := by omega
          subst hkk; rw [hf_eq]; exact hf₀_inj
        · intro k hk2 hkhi hkpar x y hxy
          have hkk : k = k₀ := by omega
          subst hkk; rw [hf_eq] at hxy
          have hb := hf₀_edge x y hxy
          exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
        · intro k l hk2 hkl hlhi hkpar hlpar
          omega
      · obtain ⟨f_sub, hsub_inj, hsub_bnd, hsub_disj⟩ :=
          ih (d - 2) (by omega) a (by omega)
        let f : (k : ℕ) → Fin k → Fin n := fun k =>
          if h : k = k₀ then fun x => f₀ (Fin.cast h x) else f_sub k
        have hf_eq : f k₀ = f₀ := by
          funext x; dsimp only [f]; rw [dif_pos rfl]; rfl
        have hf_ne : ∀ k, k ≠ k₀ → f k = f_sub k := by
          intro k hk; dsimp only [f]; rw [dif_neg hk]
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk2 hkhi hkpar
          by_cases hkk : k = k₀
          · subst hkk; rw [hf_eq]; exact hf₀_inj
          · rw [hf_ne k hkk]
            exact hsub_inj k hk2 (by omega) (by omega)
        · intro k hk2 hkhi hkpar x y hxy
          by_cases hkk : k = k₀
          · subst hkk; rw [hf_eq] at hxy
            have hb := hf₀_edge x y hxy
            exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
          · rw [hf_ne k hkk] at hxy
            have hb := hsub_bnd k hk2 (by omega) (by omega) x y hxy
            omega
        · intro k l hk2 hkl hlhi hkpar hlpar
          have hk_ne : k ≠ k₀ := by omega
          rw [hf_ne k hk_ne]
          by_cases hll : l = k₀
          · subst hll; rw [hf_eq]
            refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
            induction s using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeSet] at hs1 hs2
              have hb1 := hsub_bnd k hk2 (by omega) (by omega) x y hs1
              have hb2 := hf₀_edge x y hs2
              omega
          · rw [hf_ne l hll]
            exact hsub_disj k l hk2 hkl (by omega) (by omega) (by omega)

theorem erdos_743.variants.stars_or_paths (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) :
    IsPacking n (Set.Icc 2 n) T := by
  by_cases hn2 : n < 2
  · refine ⟨fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega),
      fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega),
      fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega)⟩
  have hT' : ∀ k ∈ Set.Icc 2 n,
      (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k) :=
    fun k hk => (hT k hk).2
  obtain ⟨fE, hfE_inj, hfE_bnd, hfE_disj⟩ := erdos743_pack_Z hT' (n - 1) 0 (by omega)
  obtain ⟨fO, hfO_inj, hfO_bnd, hfO_disj⟩ := erdos743_pack_Z hT' (n - 2) 0 (by omega)
  let rev : Fin n → Fin n := fun x => ⟨n - 1 - x.1, by omega⟩
  have hrev_inv : ∀ x : Fin n, rev (rev x) = x := fun x => by
    apply Fin.ext; dsimp only [rev]; omega
  have hrev_inj : Function.Injective rev := fun x y h => by
    have := congrArg rev h
    rwa [hrev_inv, hrev_inv] at this
  have hpull : ∀ (k : ℕ) (x y : Fin n),
      ((T k).map (fun u => rev (fO k u))).Adj x y →
      ((T k).map (fO k)).Adj (rev x) (rev y) := by
    intro k x y hxy
    rw [SimpleGraph.map_adj'] at hxy ⊢
    rcases hxy with ⟨hne, u, v, huv, hux, hvy⟩
    refine ⟨fun h => hne (hrev_inj h), u, v, huv, ?_, ?_⟩
    · have := congrArg rev hux; rwa [hrev_inv] at this
    · have := congrArg rev hvy; rwa [hrev_inv] at this
  let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k =>
    if k.1 % 2 = n % 2 then fE k.1 else fun u => rev (fO k.1 u)
  refine ⟨f, ?_, ?_⟩
  · intro k
    obtain ⟨hk_lo, hk_hi⟩ := k.2
    dsimp only [f]
    split_ifs with hp
    · exact hfE_inj k.1 hk_lo (by omega) (by omega)
    · exact hrev_inj.comp (hfO_inj k.1 hk_lo (by omega) (by omega))
  · intro k l hkl
    obtain ⟨hk_lo, hk_hi⟩ := k.2
    obtain ⟨hl_lo, hl_hi⟩ := l.2
    dsimp only [f]
    by_cases hkp : k.1 % 2 = n % 2 <;> by_cases hlp : l.1 % 2 = n % 2
    · rw [if_pos hkp, if_pos hlp]
      exact hfE_disj k.1 l.1 hk_lo hkl (by omega) (by omega) (by omega)
    · rw [if_pos hkp, if_neg hlp]
      refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
      induction s using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hs1 hs2
        have h1 := hfE_bnd k.1 hk_lo (by omega) (by omega) x y hs1
        have h2 := hfO_bnd l.1 hl_lo (by omega) (by omega) (rev x) (rev y) (hpull l.1 x y hs2)
        dsimp only [rev] at h2
        omega
    · rw [if_neg hkp, if_pos hlp]
      refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
      induction s using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hs1 hs2
        have h1 := hfO_bnd k.1 hk_lo (by omega) (by omega) (rev x) (rev y) (hpull k.1 x y hs1)
        have h2 := hfE_bnd l.1 hl_lo (by omega) (by omega) x y hs2
        dsimp only [rev] at h1
        omega
    · rw [if_neg hkp, if_neg hlp]
      refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
      induction s using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hs1 hs2
        exact Set.disjoint_left.mp
          (hfO_disj k.1 l.1 hk_lo hkl (by omega) (by omega) (by omega))
          (show s(rev x, rev y) ∈ ((T k.1).map (fO k.1)).edgeSet by
            rw [SimpleGraph.mem_edgeSet]; exact hpull k.1 x y hs1)
          (show s(rev x, rev y) ∈ ((T l.1).map (fO l.1)).edgeSet by
            rw [SimpleGraph.mem_edgeSet]; exact hpull l.1 x y hs2)

end OpenProofs.Erdos743
