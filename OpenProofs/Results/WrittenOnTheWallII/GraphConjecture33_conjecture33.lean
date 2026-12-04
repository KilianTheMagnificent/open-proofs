import FormalConjectures.WrittenOnTheWallII.GraphConjecture33

/-!
# `WrittenOnTheWallII.GraphConjecture33.conjecture33`

Upstream: `WrittenOnTheWallII.GraphConjecture33.conjecture33` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture33.lean` line 49.
Proof idea: Construct a 20-vertex tree `T` on `Fin 20` defined by a parent map `par i < i` for `i > 0`:
root `0` has four children `1, 2, 3, 4` (`deg 0 = 4`, the unique maximum-degree vertex); `4` has
child `5`, and `5` is the root of a complete binary tree of height `3` (`6..7`, `8..11`, `12..19`).
- Every cycle would have a vertex `m` of maximum index with two distinct neighbors `< m`, impossible
  since `par m` is the unique neighbor `< m`; hence `T` is a tree.
- Every pair of vertices has distance at most `6` (either one lies in `{0..4}` at distance `≤ 1`
  from `0` while all vertices have distance `≤ 5` from `0`, or both lie in the height-3 subtree
  rooted at `5`). By uniqueness of paths in a tree, every induced path has length at most `7`, so
  `path T ≤ 7`.
- Since `M = {0}`, the 19 nonzero distances from `0` sum to `4*1 + 1*2 + 2*3 + 4*4 + 8*5 = 68`,
  giving `distAvg = 68 / 19` and `2 * distAvg = 136 / 19 > 7`, so `Int.ceil (2 * distAvg) ≥ 8 > 7`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture33

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture33

private def g33_par (v : Fin 20) : Fin 20 :=
  match v.val with
  | 0 => 0
  | 1 | 2 | 3 | 4 => 0
  | 5 => 4
  | 6 | 7 => 5
  | 8 | 9 => 6
  | 10 | 11 => 7
  | 12 | 13 => 8
  | 14 | 15 => 9
  | 16 | 17 => 10
  | _ => 11

private def g33_depth0 (v : Fin 20) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 | 2 | 3 | 4 => 1
  | 5 => 2
  | 6 | 7 => 3
  | 8 | 9 | 10 | 11 => 4
  | _ => 5

private def g33_adjBool (u v : Fin 20) : Bool :=
  decide ((u ≠ 0 ∧ g33_par u = v) ∨ (v ≠ 0 ∧ g33_par v = u))

private def g33_T : SimpleGraph (Fin 20) where
  Adj u v := g33_adjBool u v = true
  symm.symm x y h := by
    have hs : ∀ a b : Fin 20, g33_adjBool a b = true → g33_adjBool b a = true := by decide
    exact hs x y h
  loopless.irrefl x h := by
    have hl : ∀ a : Fin 20, g33_adjBool a a = false := by decide
    rw [hl x] at h
    exact Bool.false_ne_true h

private def g33_decRel : DecidableRel g33_T.Adj :=
  fun u v => inferInstanceAs (Decidable (g33_adjBool u v = true))

attribute [local instance] g33_decRel

private lemma g33_reach_zero (v : Fin 20) : g33_T.Reachable 0 v := by
  have hpar_lt : ∀ u : Fin 20, u ≠ 0 → (g33_par u).val < u.val := by decide
  have hpar_adj : ∀ u : Fin 20, u ≠ 0 → g33_T.Adj (g33_par u) u := by decide
  suffices ∀ n (u : Fin 20), u.val = n → g33_T.Reachable 0 u from this v.val v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_cases h0 : u = 0
    · subst h0; exact Reachable.refl 0
    · have hlt : (g33_par u).val < n := hu ▸ hpar_lt u h0
      exact (ih (g33_par u).val hlt (g33_par u) rfl).trans (hpar_adj u h0).reachable

private lemma g33_connected : g33_T.Connected :=
  { preconnected := fun u v => (g33_reach_zero u).symm.trans (g33_reach_zero v)
    nonempty := ⟨0⟩ }

private lemma g33_acyclic : g33_T.IsAcyclic := by
  have hlt_eq_par : ∀ m x : Fin 20,
      g33_T.Adj m x → x.val ≤ m.val → x = g33_par m := by decide
  intro v c hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hlen_eq_zero : c.getVert c.length = c.getVert 0 :=
    c.getVert_length.trans c.getVert_zero.symm
  have hne : (Finset.range c.length).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k, hk_mem, hk_max⟩ :=
    Finset.exists_max_image (Finset.range c.length) (fun i => (c.getVert i).val) hne
  have hk : k < c.length := Finset.mem_range.mp hk_mem
  have hle_k : ∀ i ≤ c.length, (c.getVert i).val ≤ (c.getVert k).val := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [hlen_eq_zero]
      exact hk_max 0 (Finset.mem_range.mpr (by omega))
    · exact hk_max i (Finset.mem_range.mpr hlt)
  let a : ℕ := k + 1
  let b : ℕ := if k = 0 then c.length - 1 else if k = 1 then c.length else k - 1
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have ha_le : a ≤ c.length := by dsimp only [a]; omega
  have hb_pos : 1 ≤ b := by dsimp only [b]; split_ifs <;> omega
  have hb_le : b ≤ c.length := by dsimp only [b]; split_ifs <;> omega
  have hab_ne : a ≠ b := by dsimp only [a, b]; split_ifs <;> omega
  have hadj_a : g33_T.Adj (c.getVert k) (c.getVert a) := by
    dsimp only [a]; exact c.adj_getVert_succ hk
  have hadj_b : g33_T.Adj (c.getVert k) (c.getVert b) := by
    dsimp only [b]
    split_ifs with h0 h1
    · subst h0
      have h := c.adj_getVert_succ (show c.length - 1 < c.length by omega)
      rw [show c.length - 1 + 1 = c.length by omega, hlen_eq_zero] at h
      exact h.symm
    · subst h1
      have h := c.adj_getVert_succ (show 0 < c.length by omega)
      rw [← hlen_eq_zero] at h
      exact h.symm
    · have h := c.adj_getVert_succ (show k - 1 < c.length by omega)
      rw [show k - 1 + 1 = k by omega] at h
      exact h.symm
  have heq : c.getVert a = c.getVert b :=
    (hlt_eq_par (c.getVert k) (c.getVert a) hadj_a (hle_k a ha_le)).trans
      (hlt_eq_par (c.getVert k) (c.getVert b) hadj_b (hle_k b hb_le)).symm
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support]; omega
  have hget : ∀ j (hj : j < c.support.tail.length),
      c.support.tail[j]'hj = c.getVert (j + 1) := by
    intro j hj
    rw [List.getElem_tail, c.support_getElem_eq_getVert]
  have ha_lt : a - 1 < c.support.tail.length := by omega
  have hb_lt : b - 1 < c.support.tail.length := by omega
  have htail_eq : c.support.tail[a - 1]'ha_lt = c.support.tail[b - 1]'hb_lt := by
    rw [hget (a - 1) ha_lt, hget (b - 1) hb_lt,
      show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
    exact heq
  have hidx_eq : a - 1 = b - 1 :=
    (hc.support_nodup.getElem_inj_iff).mp htail_eq
  omega

private lemma g33_isTree : g33_T.IsTree := ⟨g33_connected, g33_acyclic⟩

private lemma g33_dist_zero (v : Fin 20) : g33_T.dist 0 v = g33_depth0 v := by
  have hpar_lt : ∀ u : Fin 20, u ≠ 0 → (g33_par u).val < u.val := by decide
  have hpar_adj : ∀ u : Fin 20, u ≠ 0 → g33_T.Adj (g33_par u) u := by decide
  have hpar_dep : ∀ u : Fin 20, u ≠ 0 → g33_depth0 u = g33_depth0 (g33_par u) + 1 := by decide
  have hlip : ∀ x y : Fin 20, g33_T.Adj x y → g33_depth0 y ≤ g33_depth0 x + 1 := by decide
  apply le_antisymm
  · suffices ∀ n (u : Fin 20), u.val = n → g33_T.dist 0 u ≤ g33_depth0 u from this v.val v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu
      by_cases h0 : u = 0
      · subst h0; simp [g33_depth0]
      · have h1 := ih (g33_par u).val (hu ▸ hpar_lt u h0) (g33_par u) rfl
        have h2 : g33_T.dist (g33_par u) u = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (hpar_adj u h0)
        have htri := g33_connected.dist_triangle (u := 0) (v := g33_par u) (w := u)
        have hdep := hpar_dep u h0
        omega
  · obtain ⟨p, hp⟩ := g33_connected.exists_walk_length_eq_dist 0 v
    have hwalk : ∀ {a b : Fin 20} (q : g33_T.Walk a b),
        g33_depth0 b ≤ g33_depth0 a + q.length := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z hxy q ih =>
        have hstep := hlip x y hxy
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have h0 : g33_depth0 0 = 0 := rfl
    have hbound := hwalk p
    omega

private lemma g33_dist_five_le (v : Fin 20) (hv : 5 ≤ v.val) : g33_T.dist 5 v ≤ 3 := by
  have hpar_lt : ∀ u : Fin 20, 5 < u.val → (g33_par u).val < u.val := by decide
  have hpar_ge : ∀ u : Fin 20, 5 < u.val → 5 ≤ (g33_par u).val := by decide
  have hpar_adj : ∀ u : Fin 20, 5 < u.val → g33_T.Adj (g33_par u) u := by decide
  have hpar_dep : ∀ u : Fin 20, 5 < u.val →
      g33_depth0 u - 2 = (g33_depth0 (g33_par u) - 2) + 1 := by decide
  have hdep_le : ∀ u : Fin 20, g33_depth0 u - 2 ≤ 3 := by decide
  suffices ∀ n (u : Fin 20), u.val = n → 5 ≤ u.val → g33_T.dist 5 u ≤ g33_depth0 u - 2 by
    exact (this v.val v rfl hv).trans (hdep_le v)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu h5
    by_cases h5eq : u = 5
    · subst h5eq; simp [g33_depth0]
    · have h5lt : 5 < u.val := by
        have : u.val ≠ 5 := fun h => h5eq (Fin.ext h)
        omega
      have h1 := ih (g33_par u).val (hu ▸ hpar_lt u h5lt) (g33_par u) rfl (hpar_ge u h5lt)
      have h2 : g33_T.dist (g33_par u) u = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hpar_adj u h5lt)
      have htri := g33_connected.dist_triangle (u := 5) (v := g33_par u) (w := u)
      have hdep := hpar_dep u h5lt
      omega

private lemma g33_dist_le_six (u v : Fin 20) : g33_T.dist u v ≤ 6 := by
  have hdep_le5 : ∀ x : Fin 20, g33_depth0 x ≤ 5 := by decide
  have hdep_le1 : ∀ x : Fin 20, x.val ≤ 4 → g33_depth0 x ≤ 1 := by decide
  by_cases hu : u.val ≤ 4
  · have h1 : g33_T.dist u 0 ≤ 1 := by
      rw [SimpleGraph.dist_comm, g33_dist_zero]; exact hdep_le1 u hu
    have h2 : g33_T.dist 0 v ≤ 5 := by
      rw [g33_dist_zero]; exact hdep_le5 v
    have htri := g33_connected.dist_triangle (u := u) (v := 0) (w := v)
    omega
  · by_cases hv : v.val ≤ 4
    · have h1 : g33_T.dist u 0 ≤ 5 := by
        rw [SimpleGraph.dist_comm, g33_dist_zero]; exact hdep_le5 u
      have h2 : g33_T.dist 0 v ≤ 1 := by
        rw [g33_dist_zero]; exact hdep_le1 v hv
      have htri := g33_connected.dist_triangle (u := u) (v := 0) (w := v)
      omega
    · have h1 : g33_T.dist u 5 ≤ 3 := by
        rw [SimpleGraph.dist_comm]; exact g33_dist_five_le u (by omega)
      have h2 : g33_T.dist 5 v ≤ 3 := g33_dist_five_le v (by omega)
      have htri := g33_connected.dist_triangle (u := u) (v := 5) (w := v)
      omega

private lemma g33_path_le_seven : path g33_T ≤ 7 := by
  apply SimpleGraph.path_le_of_isInducedPath_length_le g33_T 7
  intro l hl
  by_cases hlen : l.length = 0
  · omega
  · have hpos : 0 < l.length := by omega
    have hbuild : ∀ k (hk : k < l.length),
        ∃ p : g33_T.Walk (l.get ⟨0, hpos⟩) (l.get ⟨k, hk⟩),
          p.IsPath ∧ p.length = k ∧
          ∀ w ∈ p.support, ∃ i : Fin l.length, i.val ≤ k ∧ w = l.get i := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_⟩
        intro w hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        exact ⟨⟨0, hpos⟩, le_rfl, hw⟩
      | succ k ih =>
        intro hk
        obtain ⟨p, hp, hplen, hpsupp⟩ := ih (by omega)
        have hadj : g33_T.Adj (l.get ⟨k, by omega⟩) (l.get ⟨k + 1, hk⟩) :=
          (hl.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr (Or.inl rfl)
        have hnotmem : l.get ⟨k + 1, hk⟩ ∉ p.support := by
          intro hmem
          obtain ⟨i, hi, heq⟩ := hpsupp _ hmem
          have hfin : (⟨k + 1, hk⟩ : Fin l.length) = i := hl.1.injective_get heq
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          omega
        refine ⟨p.concat hadj, hp.concat hnotmem hadj, ?_, ?_⟩
        · rw [SimpleGraph.Walk.length_concat, hplen]
        · intro w hw
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · obtain ⟨i, hi, rfl⟩ := hpsupp w hw
            exact ⟨i, by omega, rfl⟩
          · exact ⟨⟨k + 1, hk⟩, le_rfl, rfl⟩
    obtain ⟨p, hp, hplen, -⟩ := hbuild (l.length - 1) (by omega)
    obtain ⟨q, hq, hqlen⟩ := g33_connected.exists_path_of_dist
      (l.get ⟨0, hpos⟩) (l.get ⟨l.length - 1, by omega⟩)
    have hpq : p = q := congrArg Subtype.val
      ((g33_isTree.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
    have hdist_le : g33_T.dist (l.get ⟨0, hpos⟩) (l.get ⟨l.length - 1, by omega⟩) ≤ 6 :=
      g33_dist_le_six _ _
    rw [← hpq, hplen] at hqlen
    omega

private theorem g33_main :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected),
      let M : Set α := {v | G.degree v = G.maxDegree}
      let distAvg : ℝ :=
        open scoped Classical in
        let pairs := (M.toFinset ×ˢ Finset.univ).filter (fun p => G.dist p.1 p.2 ≠ 0)
        (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / pairs.card
      Int.ceil (2 * distAvg) ≤ (path G : ℤ) := by
  intro hforall
  have hineq := @hforall (Fin 20) inferInstance inferInstance inferInstance
    g33_T g33_decRel g33_connected
  dsimp only at hineq
  have hmax : g33_T.maxDegree = 4 := by decide
  have hdeg4 : ∀ v : Fin 20, g33_T.degree v = 4 ↔ v = 0 := by decide
  have hM_iff : ∀ v : Fin 20, g33_T.degree v = g33_T.maxDegree ↔ v = 0 := fun v => by
    rw [hmax]; exact hdeg4 v
  have hsum_depth : (∑ v : Fin 20, g33_depth0 v) = 68 := by decide
  have hpairs : ∀ (hinst : Fintype ↑({v : Fin 20 | g33_T.degree v = g33_T.maxDegree} : Set (Fin 20)))
      (hdec : DecidablePred (fun p : Fin 20 × Fin 20 => g33_T.dist p.1 p.2 ≠ 0)),
      (@Finset.filter _ (fun p => g33_T.dist p.1 p.2 ≠ 0) hdec
        (@Set.toFinset _ {v : Fin 20 | g33_T.degree v = g33_T.maxDegree} hinst ×ˢ
          (Finset.univ : Finset (Fin 20)))) =
      ({0} : Finset (Fin 20)) ×ˢ (Finset.univ.erase (0 : Fin 20)) := by
    intro hinst hdec
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_setOf_eq,
      Finset.mem_univ, and_true, Finset.mem_singleton, Finset.mem_erase, ne_eq,
      g33_connected.dist_eq_zero_iff, hM_iff]
    constructor
    · rintro ⟨rfl, hne⟩; exact ⟨rfl, fun h => hne h.symm⟩
    · rintro ⟨rfl, hne⟩; exact ⟨rfl, fun h => hne h.symm⟩
  have hcard : (({0} : Finset (Fin 20)) ×ˢ (Finset.univ.erase (0 : Fin 20))).card = 19 := by
    decide
  have hsum : (∑ p ∈ ({0} : Finset (Fin 20)) ×ˢ (Finset.univ.erase (0 : Fin 20)),
      (g33_T.dist p.1 p.2 : ℝ)) = 68 := by
    rw [Finset.sum_product, Finset.sum_singleton]
    have hadd0 : (∑ v ∈ Finset.univ.erase (0 : Fin 20), (g33_T.dist 0 v : ℝ)) =
        ∑ v : Fin 20, (g33_T.dist 0 v : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun v : Fin 20 => (g33_T.dist 0 v : ℝ))
        (Finset.mem_univ 0)]
      simp
    rw [hadd0]
    have hcast : (∑ v : Fin 20, (g33_T.dist 0 v : ℝ)) =
        ((∑ v : Fin 20, g33_depth0 v : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [g33_dist_zero v]
    rw [hcast, hsum_depth]
    norm_num
  rw [hpairs, hsum, hcard] at hineq
  have hpath : (path g33_T : ℤ) ≤ 7 := Int.ofNat_le.mpr g33_path_le_seven
  have hceil : Int.ceil (2 * ((68 : ℝ) / ((19 : ℕ) : ℝ))) ≤ (7 : ℤ) := le_trans hineq hpath
  have hreal : 2 * ((68 : ℝ) / ((19 : ℕ) : ℝ)) ≤ ((7 : ℤ) : ℝ) := Int.ceil_le.mp hceil
  norm_num at hreal

theorem conjecture33 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected),
      let M : Set α := {v | G.degree v = G.maxDegree}
      let distAvg : ℝ :=
        open scoped Classical in
        let pairs := (M.toFinset ×ˢ Finset.univ).filter (fun p => G.dist p.1 p.2 ≠ 0)
        (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / pairs.card
      Int.ceil (2 * distAvg) ≤ (path G : ℤ) := by
  exact g33_main

end OpenProofs.WrittenOnTheWallII.GraphConjecture33
