import FormalConjectures.WrittenOnTheWallII.GraphConjecture181
import OpenProofs.Results.WrittenOnTheWallII.GraphConjecture194_conjecture194

/-!
# `WrittenOnTheWallII.GraphConjecture181.conjecture181`

Upstream: `WrittenOnTheWallII.GraphConjecture181.conjecture181` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture181.lean` line 60.
Proof idea: Construct the triangular graph `T(7) = L(K_7)` on `Wow181V = {p : Fin 7 × Fin 7 // p.1.val < p.2.val}`
(`21` vertices), where distinct pairs are adjacent iff they share an endpoint in `Fin 7`.
- Every pair of distinct vertices has `edist ≤ 2` (disjoint pairs `{a, b}, {c, d}` share the common
  neighbor `{a, c}`), so `wow181_G` is connected and `graphSquare wow181_G = ⊤` (`K_21`), giving
  `squarePeripheryAverage wow181_G = 20`.
- `{(0, 1), (2, 3), (4, 5)}` is an independent set (matching) of size 3, so `indepNum ≥ 3`.
- Every independent set is a matching of `K_7` (`2 |s| ≤ 7 ⇒ |s| ≤ 3`). Any 2-colorable induced
  subgraph splits into two independent sets, so `b ≤ 3 + 3 = 6`.
- For any spanning tree `H` of `T(7)`, its internal vertices `I = {v | 2 ≤ deg_H v}` are nonempty
  (by handshaking, `21` is odd) and induce a connected subgraph (every internal vertex of a simple
  path has degree `≥ 2` by `wow194_eq_endpoints_of_isPath_of_deg_le_one`). Removing a non-cut vertex
  inductively shows any nonempty connected `I` covers at most `|I| + 1` vertices of `Fin 7`. If
  `|I| ≤ 4`, at least two vertices `x ≠ y ∈ Fin 7` remain uncovered; the first edge `{x, y} - e₁`
  on a path in `H` to `I` produces an internal leaf `e₁ ∉ I`, contradiction. Thus `|I| ≥ 5` and
  `Ls ≤ 21 - 5 = 16`.
Hence `Ls + b ≤ 16 + 6 = 22 < 23 ≤ indepNum + squarePeripheryAverage`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture181
open OpenProofs.WrittenOnTheWallII.GraphConjecture194
  (wow194_eq_endpoints_of_isPath_of_deg_le_one)

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture181

private abbrev Wow181V : Type := {p : Fin 7 × Fin 7 // p.1.val < p.2.val}

private instance : Nontrivial Wow181V :=
  ⟨⟨⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, by decide⟩⟩

private lemma wow181_card_V : Fintype.card Wow181V = 21 := by decide

private def wow181_mk (x y : Fin 7) (hne : x ≠ y) : Wow181V :=
  if h : x.val < y.val then ⟨(x, y), h⟩
  else ⟨(y, x), by
    have : x.val ≠ y.val := fun e => hne (Fin.ext e)
    dsimp only
    omega⟩

private def wow181_ends (e : Wow181V) : Finset (Fin 7) := {e.1.1, e.1.2}

private lemma wow181_ends_card (e : Wow181V) : (wow181_ends e).card = 2 :=
  Finset.card_pair fun h => by
    have h1 : e.1.1.val = e.1.2.val := congrArg Fin.val h
    have h2 : e.1.1.val < e.1.2.val := e.2
    omega

private lemma wow181_mem_ends_mk_left {x y : Fin 7} (hne : x ≠ y) :
    x ∈ wow181_ends (wow181_mk x y hne) := by
  unfold wow181_mk wow181_ends
  split_ifs <;> simp

private lemma wow181_mem_ends_mk_right {x y : Fin 7} (hne : x ≠ y) :
    y ∈ wow181_ends (wow181_mk x y hne) := by
  unfold wow181_mk wow181_ends
  split_ifs <;> simp

private lemma wow181_mem_ends_mk {x y z : Fin 7} (hne : x ≠ y)
    (hz : z ∈ wow181_ends (wow181_mk x y hne)) : z = x ∨ z = y := by
  unfold wow181_mk wow181_ends at hz
  by_cases h : x.val < y.val
  · simp only [dif_pos h, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz
  · simp only [dif_neg h, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim Or.inr Or.inl

private def wow181_adj (u v : Wow181V) : Prop :=
  u ≠ v ∧ (u.1.1 = v.1.1 ∨ u.1.1 = v.1.2 ∨ u.1.2 = v.1.1 ∨ u.1.2 = v.1.2)

private instance : DecidableRel wow181_adj := fun u v => by
  unfold wow181_adj
  infer_instance

private lemma wow181_adj_of_mem_ends {u v : Wow181V} {x : Fin 7}
    (hne : u ≠ v) (hu : x ∈ wow181_ends u) (hv : x ∈ wow181_ends v) :
    wow181_adj u v := by
  refine ⟨hne, ?_⟩
  simp only [wow181_ends, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma wow181_exists_common_end {u v : Wow181V} (h : wow181_adj u v) :
    ∃ x : Fin 7, x ∈ wow181_ends u ∧ x ∈ wow181_ends v := by
  rcases h.2 with h1 | h1 | h1 | h1
  · exact ⟨u.1.1, by simp [wow181_ends], by simp [wow181_ends, h1]⟩
  · exact ⟨u.1.1, by simp [wow181_ends], by simp [wow181_ends, h1]⟩
  · exact ⟨u.1.2, by simp [wow181_ends], by simp [wow181_ends, h1]⟩
  · exact ⟨u.1.2, by simp [wow181_ends], by simp [wow181_ends, h1]⟩

private def wow181_G : SimpleGraph Wow181V where
  Adj := wow181_adj
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance : DecidableRel wow181_G.Adj := inferInstanceAs (DecidableRel wow181_adj)

private lemma wow181_edist_le_two (u v : Wow181V) : wow181_G.edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.edist_self]
    decide
  · by_cases hadj : wow181_adj u v
    · exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons (show wow181_G.Adj u v from hadj) .nil)).trans
        (by norm_num)
    · have hne1 : u.1.1 ≠ v.1.1 := fun h => hadj ⟨huv, Or.inl h⟩
      let w : Wow181V := wow181_mk u.1.1 v.1.1 hne1
      have huw : u ≠ w := by
        intro h
        have hv1 : v.1.1 ∈ wow181_ends u := h ▸ wow181_mem_ends_mk_right hne1
        exact hadj (wow181_adj_of_mem_ends huv hv1 (by simp [wow181_ends]))
      have hwv : w ≠ v := by
        intro h
        have hu1 : u.1.1 ∈ wow181_ends v := h ▸ wow181_mem_ends_mk_left hne1
        exact hadj (wow181_adj_of_mem_ends huv (by simp [wow181_ends]) hu1)
      have ha1 : wow181_G.Adj u w :=
        wow181_adj_of_mem_ends huw (by simp [wow181_ends]) (wow181_mem_ends_mk_left hne1)
      have ha2 : wow181_G.Adj w v :=
        wow181_adj_of_mem_ends hwv (wow181_mem_ends_mk_right hne1) (by simp [wow181_ends])
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2 .nil))).trans
        (by norm_num)

private lemma wow181_G_connected : wow181_G.Connected :=
  SimpleGraph.Connected.mk fun u v =>
    SimpleGraph.reachable_of_edist_ne_top fun htop => by
      have h := wow181_edist_le_two u v
      rw [htop] at h
      exact absurd h (by decide)

private lemma wow181_graphSquare_eq_top : graphSquare wow181_G = ⊤ := by
  ext u v
  change (u ≠ v ∧ wow181_G.edist u v ≤ 2) ↔ u ≠ v
  exact ⟨fun h => h.1, fun h => ⟨h, wow181_edist_le_two u v⟩⟩

private lemma wow181_squarePeripheryAverage : squarePeripheryAverage wow181_G = 20 := by
  have hper : ∀ inst : DecidablePred (fun v : Wow181V =>
      v ∈ maxEccentricityVertices (graphSquare wow181_G)),
      @Finset.filter _ _ inst Finset.univ = Finset.univ := by
    intro inst
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    change (graphSquare wow181_G).eccent v = (graphSquare wow181_G).ediam
    rw [wow181_graphSquare_eq_top, SimpleGraph.eccent_top]
    symm
    apply le_antisymm
    · exact SimpleGraph.ediam_le_iff.mpr fun a b =>
        (SimpleGraph.edist_le_eccent (u := a) (v := b)).trans (SimpleGraph.eccent_top a).le
    · have h1 : (⊤ : SimpleGraph Wow181V).edist ⟨(0, 1), by decide⟩ ⟨(0, 2), by decide⟩ = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
      exact h1.symm.le.trans SimpleGraph.edist_le_ediam
  have hdeg : ∀ (v : Wow181V) (inst : Fintype ((graphSquare wow181_G).neighborSet v)),
      (@SimpleGraph.neighborFinset _ (graphSquare wow181_G) v inst).card = 20 := by
    intro v inst
    have heq : @SimpleGraph.neighborFinset _ (graphSquare wow181_G) v inst =
        Finset.univ.erase v := by
      ext w
      rw [@SimpleGraph.mem_neighborFinset _ (graphSquare wow181_G) v inst w,
        Finset.mem_erase, wow181_graphSquare_eq_top, SimpleGraph.top_adj]
      exact ⟨fun h => ⟨h.symm, Finset.mem_univ w⟩, fun h => h.1.symm⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, wow181_card_V]
  dsimp only [squarePeripheryAverage]
  rw [hper _]
  have hsum : ∀ inst : ∀ v : Wow181V, Fintype ((graphSquare wow181_G).neighborSet v),
      ∑ v ∈ (Finset.univ : Finset Wow181V),
        ((@SimpleGraph.neighborFinset _ (graphSquare wow181_G) v (inst v)).card : ℝ) =
      (21 : ℝ) * 20 := by
    intro inst
    have hcongr : ∑ v ∈ (Finset.univ : Finset Wow181V),
          ((@SimpleGraph.neighborFinset _ (graphSquare wow181_G) v (inst v)).card : ℝ) =
        ∑ _v ∈ (Finset.univ : Finset Wow181V), (20 : ℝ) :=
      Finset.sum_congr rfl fun v _ => by
        rw [hdeg v (inst v)]
        norm_num
    rw [hcongr, Finset.sum_const, Finset.card_univ, wow181_card_V, nsmul_eq_mul]
    norm_num
  rw [hsum _, Finset.card_univ, wow181_card_V]
  norm_num

private lemma wow181_indepNum_ge : 3 ≤ wow181_G.indepNum := by
  let s : Finset Wow181V :=
    {⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(4, 5), by decide⟩}
  have hs_card : s.card = 3 := by decide
  have hs_indep : wow181_G.IsIndepSet (s : Set Wow181V) := by
    have hall : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ wow181_adj a b := by decide
    intro a ha b hb hne
    exact hall a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne
  have hle := SimpleGraph.IsIndepSet.card_le_indepNum hs_indep
  rw [hs_card] at hle
  exact hle

private lemma wow181_indep_card_le (s : Finset Wow181V)
    (hs : wow181_G.IsIndepSet (s : Set Wow181V)) : s.card ≤ 3 := by
  have hdisj : (s : Set Wow181V).PairwiseDisjoint wow181_ends := by
    intro u hu v hv hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxu hxv
    exact hs hu hv hne (wow181_adj_of_mem_ends hne hxu hxv)
  have h2 : 2 * s.card ≤ 7 := by
    calc 2 * s.card
        = ∑ e ∈ s, (wow181_ends e).card := by
            rw [Finset.sum_congr rfl (fun e _ => wow181_ends_card e), Finset.sum_const,
              smul_eq_mul, mul_comm]
      _ = (s.biUnion wow181_ends).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card (Fin 7) := Finset.card_le_univ _
      _ = 7 := Fintype.card_fin 7
  omega

private lemma wow181_b_le : b wow181_G ≤ 6 := by
  change (wow181_G.largestInducedBipartiteSubgraphSize : ℝ) ≤ 6
  suffices h : wow181_G.largestInducedBipartiteSubgraphSize ≤ 6 by
    have h' : (wow181_G.largestInducedBipartiteSubgraphSize : ℝ) ≤ ((6 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_ofNat] at h'
    exact h'
  change sSup { n | ∃ s : Finset Wow181V, (wow181_G.induce s).IsBipartite ∧ s.card = n } ≤ 6
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    rw [induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  · rintro n ⟨S, hS, rfl⟩
    rw [induce_isBipartite_iff_exists_coloring] at hS
    obtain ⟨c, hc⟩ := hS
    let S₀ : Finset Wow181V := S.filter fun v => c v = 0
    let S₁ : Finset Wow181V := S.filter fun v => c v = 1
    have h0 : S₀.card ≤ 3 := wow181_indep_card_le S₀ fun u hu v hv _ hadj => by
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hu0⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvS, hv0⟩
      exact hc u huS v hvS hadj (hu0.trans hv0.symm)
    have h1 : S₁.card ≤ 3 := wow181_indep_card_le S₁ fun u hu v hv _ hadj => by
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hu1⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvS, hv1⟩
      exact hc u huS v hvS hadj (hu1.trans hv1.symm)
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hsub : S ⊆ S₀ ∪ S₁ := by
      intro v hv
      rcases hfin2 (c v) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩)
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le S₀ S₁)
    omega

private lemma wow181_first_step {β : Type*} {H : SimpleGraph β} {u v : β}
    (p : H.Walk u v) (hne : u ≠ v) :
    ∃ w, H.Adj u w ∧ w ∈ p.support ∧ w ≠ u := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ huw q =>
    exact ⟨w, huw, by simp [q.start_mem_support], huw.ne.symm⟩

private lemma wow181_card_biUnion_ends_le :
    ∀ (m : ℕ) (I : Finset Wow181V), I.card = m → I.Nonempty →
      (wow181_G.induce (I : Set Wow181V)).Connected →
      (I.biUnion wow181_ends).card ≤ I.card + 1 := by
  intro m
  induction m with
  | zero =>
    intro I hcard hne _
    have := Finset.card_pos.mpr hne
    omega
  | succ k ih =>
    intro I hcard hne hconn
    cases k with
    | zero =>
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.singleton_biUnion, wow181_ends_card, Finset.card_singleton]
    | succ k' =>
      have hnt : Nontrivial ↥(I : Set Wow181V) := by
        obtain ⟨a, ha⟩ := hne
        have hpos : 0 < (I.erase a).card := by
          rw [Finset.card_erase_of_mem ha]
          omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
        exact ⟨⟨⟨a, Finset.mem_coe.mpr ha⟩,
          ⟨b, Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)⟩,
          fun h => (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h).symm⟩⟩
      obtain ⟨⟨e, heI⟩, hconn_del⟩ :=
        hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
      have he_mem : e ∈ I := Finset.mem_coe.mp heI
      let I' : Finset Wow181V := I.erase e
      let iso : ((wow181_G.induce (I : Set Wow181V)).induce ({⟨e, heI⟩}ᶜ)) ≃g
          (wow181_G.induce (I' : Set Wow181V)) :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun h => x.2 (Subtype.ext h), Finset.mem_coe.mp x.1.2⟩)⟩
          invFun := fun y =>
            ⟨⟨y.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp y.2))⟩,
             fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).1 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have hconn' : (wow181_G.induce (I' : Set Wow181V)).Connected :=
        iso.connected_iff.mp hconn_del
      have hI'_card : I'.card = k' + 1 := by
        dsimp only [I']
        rw [Finset.card_erase_of_mem he_mem]
        omega
      have hI'_ne : I'.Nonempty := Finset.card_pos.mp (by omega)
      have hih : (I'.biUnion wow181_ends).card ≤ I'.card + 1 :=
        ih I' hI'_card hI'_ne hconn'
      obtain ⟨y, hyI'⟩ := hI'_ne
      have hy_ne : y ≠ e := (Finset.mem_erase.mp hyI').1
      have hyI : y ∈ I := (Finset.mem_erase.mp hyI').2
      obtain ⟨p⟩ := hconn.preconnected ⟨e, heI⟩ ⟨y, Finset.mem_coe.mpr hyI⟩
      obtain ⟨⟨e', he'I⟩, hee', _, he'_ne⟩ :=
        wow181_first_step p (fun h => hy_ne (congrArg Subtype.val h).symm)
      have he'I' : e' ∈ I' := Finset.mem_erase.mpr
        ⟨fun h => he'_ne (Subtype.ext h), Finset.mem_coe.mp he'I⟩
      obtain ⟨x, hxe, hxe'⟩ := wow181_exists_common_end hee'
      have hxU : x ∈ I'.biUnion wow181_ends := Finset.mem_biUnion.mpr ⟨e', he'I', hxe'⟩
      have hI_eq : I = insert e I' := (Finset.insert_erase he_mem).symm
      simp only [wow181_ends, Finset.mem_insert, Finset.mem_singleton] at hxe
      have hstep : (I.biUnion wow181_ends).card ≤ (I'.biUnion wow181_ends).card + 1 := by
        rcases hxe with rfl | rfl
        · have hsub : I.biUnion wow181_ends ⊆ insert e.1.2 (I'.biUnion wow181_ends) := by
            intro z hz
            rw [hI_eq, Finset.biUnion_insert, Finset.mem_union] at hz
            rcases hz with hze | hz'
            · simp only [wow181_ends, Finset.mem_insert, Finset.mem_singleton] at hze
              rcases hze with rfl | rfl
              · exact Finset.mem_insert_of_mem hxU
              · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hz'
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        · have hsub : I.biUnion wow181_ends ⊆ insert e.1.1 (I'.biUnion wow181_ends) := by
            intro z hz
            rw [hI_eq, Finset.biUnion_insert, Finset.mem_union] at hz
            rcases hz with hze | hz'
            · simp only [wow181_ends, Finset.mem_insert, Finset.mem_singleton] at hze
              rcases hze with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hxU
            · exact Finset.mem_insert_of_mem hz'
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega

private lemma wow181_reachable_induce {β : Type*} {H G : SimpleGraph β} (hHG : H ≤ G)
    (S : Set β) :
    ∀ {u v : β} (p : H.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S),
      (G.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  intro u v p
  induction p with
  | nil => intro hp; exact SimpleGraph.Reachable.refl _
  | @cons a b c hab q ih =>
    intro hp
    have hq : ∀ w ∈ q.support, w ∈ S := fun w hw => hp w (List.mem_cons_of_mem a hw)
    have hadj : (G.induce S).Adj ⟨a, hp a (SimpleGraph.Walk.start_mem_support _)⟩
        ⟨b, hq b q.start_mem_support⟩ := hHG hab
    exact hadj.reachable.trans (ih hq)

private lemma wow181_exists_isolated_from_small (I : Finset Wow181V)
    (hcov : (I.biUnion wow181_ends).card ≤ 5) :
    ∃ e₀ : Wow181V, e₀ ∉ I ∧ ∀ e ∈ I, ¬ wow181_adj e₀ e := by
  let R : Finset (Fin 7) := Finset.univ \ I.biUnion wow181_ends
  have hR_card : 2 ≤ R.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I.biUnion wow181_ends))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [R]
    omega
  obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨y, hy_e⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hxR]; omega : 0 < (R.erase x).card)
  have hxy : x ≠ y := (Finset.mem_erase.mp hy_e).1.symm
  have hyR : y ∈ R := (Finset.mem_erase.mp hy_e).2
  have hx_not : x ∉ I.biUnion wow181_ends := (Finset.mem_sdiff.mp hxR).2
  have hy_not : y ∉ I.biUnion wow181_ends := (Finset.mem_sdiff.mp hyR).2
  refine ⟨wow181_mk x y hxy, ?_, ?_⟩
  · intro h
    exact hx_not (Finset.mem_biUnion.mpr ⟨wow181_mk x y hxy, h, wow181_mem_ends_mk_left hxy⟩)
  · intro e he hadj
    obtain ⟨z, hze₀, hze⟩ := wow181_exists_common_end hadj
    rcases wow181_mem_ends_mk hxy hze₀ with rfl | rfl
    · exact hx_not (Finset.mem_biUnion.mpr ⟨e, he, hze⟩)
    · exact hy_not (Finset.mem_biUnion.mpr ⟨e, he, hze⟩)

private lemma wow181_tree_leaves_le (H : SimpleGraph Wow181V) [DecidableRel H.Adj]
    (hHG : H ≤ wow181_G) (hH : H.IsTree) :
    (Finset.univ.filter fun v : Wow181V => H.degree v = 1).card ≤ 16 := by
  have hdeg_pos : ∀ v : Wow181V, 1 ≤ H.degree v := by
    intro v
    have hmin := hH.minDegree_eq_one_of_nontrivial
    have hle := H.minDegree_le_degree v
    omega
  let L : Finset Wow181V := Finset.univ.filter fun v => H.degree v = 1
  let I : Finset Wow181V := Finset.univ.filter fun v => 2 ≤ H.degree v
  have hLI_disj : Disjoint L I := by
    rw [Finset.disjoint_left]
    intro v hvL hvI
    have h1 := (Finset.mem_filter.mp hvL).2
    have h2 := (Finset.mem_filter.mp hvI).2
    omega
  have hLI_union : L ∪ I = Finset.univ := by
    ext v
    simp only [L, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hdeg_pos v
    omega
  have hLI_card : L.card + I.card = 21 := by
    rw [← Finset.card_union_of_disjoint hLI_disj, hLI_union, Finset.card_univ, wow181_card_V]
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall1 : ∀ v : Wow181V, H.degree v = 1 := by
      intro v
      have hvI : v ∉ I := by rw [hemp]; exact Finset.notMem_empty v
      have hge := hdeg_pos v
      by_contra hne1
      exact hvI (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    have hhs := H.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl (fun v _ => hall1 v), Finset.sum_const, Finset.card_univ,
      wow181_card_V, smul_eq_mul] at hhs
    omega
  have huniq_of_deg1 : ∀ v : Wow181V, H.degree v = 1 →
      ∀ y z : Wow181V, H.Adj v y → H.Adj v z → y = z := by
    intro v hv y z hvy hvz
    obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    exact (hw y hvy).trans (hw z hvz).symm
  have hI_conn : (wow181_G.induce (I : Set Wow181V)).Connected := by
    have : Nonempty ↥(I : Set Wow181V) := by
      obtain ⟨u, hu⟩ := hI_ne
      exact ⟨⟨u, Finset.mem_coe.mpr hu⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
    obtain ⟨p, hp⟩ := hH.connected.exists_isPath u v
    have hp_mem : ∀ w ∈ p.support, w ∈ (I : Set Wow181V) := by
      intro w hw
      by_cases hwu : w = u
      · exact hwu ▸ hu
      · by_cases hwv : w = v
        · exact hwv ▸ hv
        · rw [Finset.mem_coe]
          by_contra hwI
          have hdeg1 : H.degree w = 1 := by
            have hge := hdeg_pos w
            by_contra hne1
            exact hwI (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
          exact (wow194_eq_endpoints_of_isPath_of_deg_le_one (huniq_of_deg1 w hdeg1) p hp hw).elim
            hwu hwv
    exact wow181_reachable_induce hHG (I : Set Wow181V) p hp_mem
  have hcov : (I.biUnion wow181_ends).card ≤ I.card + 1 :=
    wow181_card_biUnion_ends_le I.card I rfl hI_ne hI_conn
  have hI_ge5 : 5 ≤ I.card := by
    by_contra hlt
    obtain ⟨e₀, he₀_notI, he₀_noadj⟩ :=
      wow181_exists_isolated_from_small I (by omega)
    obtain ⟨e₂, he₂I⟩ := hI_ne
    have hne02 : e₀ ≠ e₂ := fun h => he₀_notI (h ▸ he₂I)
    obtain ⟨p, hp⟩ := hH.connected.exists_isPath e₀ e₂
    obtain ⟨e₁, he01, he1_supp, he1_ne0⟩ := wow181_first_step p hne02
    have he₁_notI : e₁ ∉ I := fun h => he₀_noadj e₁ h (hHG he01)
    have he₁_ne2 : e₁ ≠ e₂ := fun h => he₁_notI (h ▸ he₂I)
    have he₁_deg1 : H.degree e₁ = 1 := by
      have hge := hdeg_pos e₁
      by_contra hne1
      exact he₁_notI (Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, by omega⟩)
    exact (wow194_eq_endpoints_of_isPath_of_deg_le_one (huniq_of_deg1 e₁ he₁_deg1) p hp he1_supp).elim
      he1_ne0 he₁_ne2
  change L.card ≤ 16
  omega

private lemma wow181_Ls_le : Ls wow181_G ≤ 16 := by
  obtain ⟨T₀, hT₀G, hT₀⟩ := wow181_G_connected.exists_isTree_le
  let Tsub : Subgraph wow181_G :=
    { verts := Set.univ
      Adj := T₀.Adj
      adj_sub := fun h => hT₀G h
      edge_vert := fun _ => Set.mem_univ _
      symm := T₀.symm }
  have hspan₀ : Tsub.IsSpanning := fun _ => Set.mem_univ _
  have hspcoe₀ : Tsub.spanningCoe = T₀ := by ext x y; rfl
  have hTsub_tree : IsTree Tsub.coe :=
    (Tsub.spanningCoeEquivCoeOfSpanning hspan₀).isTree_iff.mp (by rwa [hspcoe₀])
  dsimp only [Ls]
  refine csSup_le ⟨_, ⟨Tsub, ⟨hspan₀, hTsub_tree⟩, rfl⟩⟩ ?_
  rintro _ ⟨T, ⟨hspan, hT⟩, rfl⟩
  dsimp only
  have hcard : ∀ (instV : Fintype T.verts)
      (instN : ∀ v : Wow181V, Fintype (T.neighborSet v))
      (instP : DecidablePred fun v : Wow181V => @Subgraph.degree _ _ T v (instN v) = 1),
      (@Finset.filter _ _ instP (@Set.toFinset _ T.verts instV)).card ≤ 16 := by
    intro instV instN instP
    let : DecidableRel T.spanningCoe.Adj := Classical.decRel T.spanningCoe.Adj
    have hH_tree : T.spanningCoe.IsTree :=
      (T.spanningCoeEquivCoeOfSpanning hspan).isTree_iff.mpr hT
    have heq : @Finset.filter _ _ instP (@Set.toFinset _ T.verts instV) =
        Finset.univ.filter fun v : Wow181V => T.spanningCoe.degree v = 1 := by
      ext v
      simp only [Finset.mem_filter, @Set.mem_toFinset _ T.verts instV v, Finset.mem_univ, true_and]
      have hmem : v ∈ T.verts := hspan v
      simp only [hmem, true_and]
      rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact iff_of_eq (congrArg (· = 1)
        (congrArg (@Fintype.card ↑(T.spanningCoe.neighborSet v)) (Subsingleton.elim _ _)))
    rw [heq]
    exact wow181_tree_leaves_le T.spanningCoe T.spanningCoe_le hH_tree
  have h16 : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [← h16]
  exact Nat.cast_le.mpr (hcard _ _ _)

theorem conjecture181 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        Ls G + b G ≥ G.indepNum + squarePeripheryAverage G := by
  intro hall
  have hbound := hall Wow181V wow181_G wow181_G_connected
  clear hall
  rw [wow181_squarePeripheryAverage] at hbound
  have hLs : Ls wow181_G ≤ 16 := wow181_Ls_le
  have hb : b wow181_G ≤ 6 := wow181_b_le
  have hind : (3 : ℝ) ≤ (wow181_G.indepNum : ℝ) := by
    have h : ((3 : ℕ) : ℝ) ≤ (wow181_G.indepNum : ℝ) := Nat.cast_le.mpr wow181_indepNum_ge
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hbound, hLs, hb, hind]

end OpenProofs.WrittenOnTheWallII.GraphConjecture181
