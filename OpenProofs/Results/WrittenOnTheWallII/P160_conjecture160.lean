import FormalConjectures.WrittenOnTheWallII.«160»
import OpenProofs.Results.WrittenOnTheWallII.GraphConjecture194_conjecture194

/-!
# `WrittenOnTheWallII.GraphConjecture160.conjecture160`

Upstream: `WrittenOnTheWallII.GraphConjecture160.conjecture160` (category research solved), `FormalConjectures/WrittenOnTheWallII/160.lean` line 84.
Proof idea:
- First prove the connected-seed leaf bound `wow160_seed_leaves_le_Ls`: given a nonempty `S : Finset α`
  whose induced subgraph is connected and its open external boundary `B = N(S) \ S`, attach each
  `w ∈ B` to one neighbor in `S` on top of a spanning tree `T_S` of `G[S]`. Every `w ∉ S` has degree
  at most `1` in this seed `F`, so no cycle can visit `w ∉ S` (by `wow194_eq_endpoints_of_isPath_of_deg_le_one`),
  hence `F` is acyclic and extends to a spanning tree `T` of `G`. Rooting `T` at `r₀ ∈ S`, the sets
  `C w = {y | w ∈ path_T(r₀, y)}` for `w ∈ B` are pairwise disjoint and each element of maximum
  distance from `r₀` in `C w` is a leaf of `T`, giving `B.card ≤ Ls G`. In particular `G.degree v ≤ Ls G`
  for every `v`, immediately closing `cC4 = 0`, `maxT = 0`, and `T(u) = maxT`.
- When `G` is `C_4`-free, any two distinct vertices share at most one common neighbor and every vertex
  in `G[N(v)]` has degree at most `1`. Splitting `N(v)` into isolated (`N₀`) and matched (`N₁`)
  vertices shows `N₁.card = 2 * T(v)` (via the triangles containing `v`) and `l(v) ≤ N₀.card + T(v)`,
  giving `l(v) + T(v) ≤ d(v)` and `2 * T(v) ≤ d(v)`; moreover if `T(v) = 1` and `d(v) = 2` then every
  neighbor of `v` belongs to `v`'s triangle and hence has `T ≥ 1`.
- Fix `u` with `l(u) = maxL` and (when `1 ≤ maxT` and `T(u) < maxT`) choose `v` with `T(v) = maxT`
  minimizing `d = G.dist u v ≥ 1`. Along a geodesic `S = {x_0, ..., x_d}` from `u` to `v`, the sets
  `A₁ = N(u) \ {x_1}` and `A₂ = N(v) \ {x_{d-1}}` lie inside `B = N(S) \ S` and satisfy
  `(A₁ ∩ A₂).card ≤ 1` (and `= 0` for `d ≥ 2`). If `d = 1` and `A₁ ∩ A₂` is nonempty then
  `1 ≤ T(u) < maxT` forces `maxT ≥ 2`; if `A₁ ∩ A₂ = ∅` and `maxT = 1` then `d(v) ≥ 3` because
  `d(v) = 2` would give `T(x_{d-1}) = 1 = maxT` at distance `d - 1 < d`. In all cases
  `maxL + maxT ≤ (A₁ ∪ A₂).card ≤ B.card ≤ Ls G`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture160
open OpenProofs.WrittenOnTheWallII.GraphConjecture194
  (wow194_eq_endpoints_of_isPath_of_deg_le_one)

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture160

private lemma wow160_mem_nbr {α : Type*} {G : SimpleGraph α} {v w : α}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  rw [SimpleGraph.mem_neighborFinset]

private lemma wow160_last_edge {α : Type*} {F : SimpleGraph α} :
    ∀ {a b : α} (q : F.Walk a b), 1 ≤ q.length →
      ∃ d : α, F.Adj b d ∧ s(b, d) ∈ q.edges := by
  intro a b q
  induction q with
  | nil => intro h; change 1 ≤ 0 at h; omega
  | @cons x y z hxy r ih =>
    intro _
    cases r with
    | nil =>
      refine ⟨x, hxy.symm, ?_⟩
      rw [Sym2.eq_swap]
      exact List.Mem.head _
    | @cons _ u _ hyu s =>
      have ⟨d, hd_adj, hd_mem⟩ := ih (by change 1 ≤ s.length + 1; omega)
      exact ⟨d, hd_adj, List.mem_cons_of_mem _ hd_mem⟩

private lemma wow160_not_mem_cycle_of_deg_le_one {α : Type*} {F : SimpleGraph α}
    {w : α} (huniq : ∀ x y : α, F.Adj w x → F.Adj w y → x = y)
    {v : α} (c : F.Walk v v) (hc : c.IsCycle) : w ∉ c.support := by
  intro hw
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ b _ hvb q =>
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' hc.support_nodup
    have hvb_not : s(v, b) ∉ q.edges := (List.nodup_cons.mp hc.edges_nodup).1
    by_cases hwv : w = v
    · rw [hwv] at huniq
      have hlen : 3 ≤ (SimpleGraph.Walk.cons hvb q).length := hc.three_le_length
      have hq_len : 1 ≤ q.length := by
        have : (SimpleGraph.Walk.cons hvb q).length = q.length + 1 := rfl
        omega
      obtain ⟨d, hvd, hmem_q⟩ := wow160_last_edge q hq_len
      have hdb : d = b := huniq d b hvd hvb
      rw [hdb] at hmem_q
      exact hvb_not hmem_q
    · have hwq : w ∈ q.support := (List.mem_cons.mp hw).resolve_left hwv
      rcases wow194_eq_endpoints_of_isPath_of_deg_le_one huniq q hq_path hwq with hwb | hwv'
      · cases q with
        | nil => exact hwv hwb
        | @cons _ d _ hbd r =>
          rw [hwb] at huniq
          have hdv : d = v := huniq d v hbd hvb.symm
          have hmem : s(b, d) ∈ (SimpleGraph.Walk.cons hbd r).edges := List.Mem.head _
          have hsym : s(b, d) = s(v, b) := by rw [hdv, Sym2.eq_swap]
          exact hvb_not (hsym ▸ hmem)
      · exact hwv hwv'

private lemma wow160_mem_path_order {α : Type*} {T : SimpleGraph α} [DecidableEq α] :
    ∀ {a b : α} (q : T.Walk a b), q.IsPath →
      ∀ {w₁ w₂ : α}, w₁ ∈ q.support → w₂ ∈ q.support →
        (∃ r : T.Walk a w₁, r.IsPath ∧ w₂ ∈ r.support ∧ r.support ⊆ q.support) ∨
        (∃ r : T.Walk a w₂, r.IsPath ∧ w₁ ∈ r.support ∧ r.support ⊆ q.support) := by
  intro a b q
  induction q with
  | @nil x =>
    intro _ w₁ w₂ hw₁ hw₂
    have h1 : w₁ = x := List.mem_singleton.mp hw₁
    have h2 : w₂ = x := List.mem_singleton.mp hw₂
    subst h1 h2
    exact Or.inl ⟨.nil, SimpleGraph.Walk.IsPath.mk' (List.nodup_singleton _),
      List.Mem.head _, fun _ h => h⟩
  | @cons x y z hxy r ih =>
    intro hq w₁ w₂ hw₁ hw₂
    by_cases hx1 : w₁ = x
    · subst hx1
      refine Or.inr ⟨(SimpleGraph.Walk.cons hxy r).takeUntil w₂ hw₂,
        hq.takeUntil hw₂, SimpleGraph.Walk.start_mem_support _,
        SimpleGraph.Walk.support_takeUntil_subset_support _ hw₂⟩
    · by_cases hx2 : w₂ = x
      · subst hx2
        refine Or.inl ⟨(SimpleGraph.Walk.cons hxy r).takeUntil w₁ hw₁,
          hq.takeUntil hw₁, SimpleGraph.Walk.start_mem_support _,
          SimpleGraph.Walk.support_takeUntil_subset_support _ hw₁⟩
      · have hq' := (SimpleGraph.Walk.cons_isPath_iff hxy r).mp hq
        have hw₁' : w₁ ∈ r.support := (List.mem_cons.mp hw₁).resolve_left hx1
        have hw₂' : w₂ ∈ r.support := (List.mem_cons.mp hw₂).resolve_left hx2
        rcases ih hq'.1 hw₁' hw₂' with ⟨p, hp, hmem, hsub⟩ | ⟨p, hp, hmem, hsub⟩
        · exact Or.inl ⟨.cons hxy p,
            (SimpleGraph.Walk.cons_isPath_iff hxy p).mpr ⟨hp, fun h => hq'.2 (hsub h)⟩,
            List.mem_cons_of_mem x hmem, List.cons_subset_cons x hsub⟩
        · exact Or.inr ⟨.cons hxy p,
            (SimpleGraph.Walk.cons_isPath_iff hxy p).mpr ⟨hp, fun h => hq'.2 (hsub h)⟩,
            List.mem_cons_of_mem x hmem, List.cons_subset_cons x hsub⟩

private lemma wow160_seed_leaves_le_Ls {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (S : Finset α) (hSne : S.Nonempty) (hSconn : (G.induce (S : Set α)).Connected) :
    ((Finset.univ.filter fun w : α => w ∉ S ∧ ∃ x ∈ S, G.Adj x w).card : ℝ) ≤ Ls G := by
  classical
  let B : Finset α := Finset.univ.filter fun w : α => w ∉ S ∧ ∃ x ∈ S, G.Adj x w
  obtain ⟨r₀, hr₀⟩ := hSne
  obtain ⟨T_S, hTS_le, hTS_tree⟩ := hSconn.exists_isTree_le
  have hexPar : ∀ w : α, ∃ x : α, w ∈ B → x ∈ S ∧ G.Adj x w := by
    intro w
    by_cases hw : w ∈ B
    · obtain ⟨x, hx, hxw⟩ := (Finset.mem_filter.mp hw).2.2
      exact ⟨x, fun _ => ⟨hx, hxw⟩⟩
    · exact ⟨r₀, fun h => absurd h hw⟩
  choose par hpar using hexPar
  let F : SimpleGraph α :=
    { Adj := fun a b =>
        (∃ ha : a ∈ S, ∃ hb : b ∈ S,
          T_S.Adj ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩) ∨
        (a ∈ B ∧ b = par a) ∨
        (b ∈ B ∧ a = par b)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨ha, hb, hab⟩ | h | h
        · exact Or.inl ⟨hb, ha, hab.symm⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨_, _, haa⟩ | ⟨haB, haeq⟩ | ⟨haB, haeq⟩
        · exact haa.ne rfl
        · have ha_not : a ∉ S := (Finset.mem_filter.mp haB).2.1
          exact ha_not (haeq ▸ (hpar a haB).1)
        · have ha_not : a ∉ S := (Finset.mem_filter.mp haB).2.1
          exact ha_not (haeq ▸ (hpar a haB).1)⟩ }
  have hFG : F ≤ G := by
    intro a b hab
    rcases hab with ⟨_, _, h⟩ | ⟨haB, rfl⟩ | ⟨hbB, rfl⟩
    · exact hTS_le h
    · exact (hpar a haB).2.symm
    · exact (hpar b hbB).2
  have hF_uniq_out : ∀ w : α, w ∉ S → ∀ x y : α, F.Adj w x → F.Adj w y → x = y := by
    intro w hw x y hwx hwy
    have hx : x = par w := by
      rcases hwx with ⟨hwS, _, _⟩ | ⟨_, h⟩ | ⟨hxB, heq⟩
      · exact absurd hwS hw
      · exact h
      · exact absurd (heq ▸ (hpar x hxB).1) hw
    have hy : y = par w := by
      rcases hwy with ⟨hwS, _, _⟩ | ⟨_, h⟩ | ⟨hyB, heq⟩
      · exact absurd hwS hw
      · exact h
      · exact absurd (heq ▸ (hpar y hyB).1) hw
    exact hx.trans hy.symm
  have hlift_TS : ∀ {a b : α} (p : F.Walk a b) (hp : ∀ w ∈ p.support, w ∈ S),
      ∃ pS : T_S.Walk ⟨a, Finset.mem_coe.mpr (hp a p.start_mem_support)⟩
                      ⟨b, Finset.mem_coe.mpr (hp b p.end_mem_support)⟩,
        pS.support.map Subtype.val = p.support ∧
        pS.edges.map (Sym2.map Subtype.val) = p.edges ∧
        pS.length = p.length := by
    intro a b p
    induction p with
    | @nil u => intro _; exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons u v w huv r ih =>
      intro hp
      have hr : ∀ z ∈ r.support, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem u hz)
      obtain ⟨rS, hsupp, hedges, hlen⟩ := ih hr
      have huS : u ∈ S := hp u (SimpleGraph.Walk.start_mem_support _)
      have hvS : v ∈ S := hr v r.start_mem_support
      have huv_TS : T_S.Adj ⟨u, Finset.mem_coe.mpr huS⟩ ⟨v, Finset.mem_coe.mpr hvS⟩ := by
        rcases huv with ⟨_, _, h⟩ | ⟨huB, _⟩ | ⟨hvB, _⟩
        · exact h
        · exact absurd huS (Finset.mem_filter.mp huB).2.1
        · exact absurd hvS (Finset.mem_filter.mp hvB).2.1
      refine ⟨.cons huv_TS rS, congrArg (u :: ·) hsupp, ?_, congrArg Nat.succ hlen⟩
      change Sym2.map Subtype.val s(⟨u, _⟩, ⟨v, _⟩) :: rS.edges.map (Sym2.map Subtype.val) =
        s(u, v) :: r.edges
      rw [Sym2.map_mk, hedges]
  have hF_acyc : F.IsAcyclic := by
    intro v c hc
    have hcS : ∀ w ∈ c.support, w ∈ S := fun w hw => by
      by_contra hnot
      exact wow160_not_mem_cycle_of_deg_le_one (hF_uniq_out w hnot) c hc hw
    obtain ⟨cS, hsupp, hedges, hlen⟩ := hlift_TS c hcS
    have hcS_cycle : cS.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · exact List.Nodup.of_map (Sym2.map Subtype.val) (hedges.symm ▸ hc.edges_nodup)
      · intro hnil
        have h0 : c.length = 0 := by rw [← hlen, hnil]; rfl
        have h3 : 3 ≤ c.length := hc.three_le_length
        omega
      · have htail : cS.support.tail.map Subtype.val = c.support.tail := by
          cases hcs : cS.support with
          | nil => rw [hcs] at hsupp; rw [← hsupp]; rfl
          | cons hd tl => rw [← hsupp, hcs]; rfl
        exact List.Nodup.of_map Subtype.val (htail.symm ▸ hc.support_nodup)
    exact hTS_tree.isAcyclic cS hcS_cycle
  obtain ⟨T, hFT, hTG, hT_tree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hF_acyc
  have hlift_T : ∀ {a b : ↥(S : Set α)} (qS : T_S.Walk a b),
      ∃ q : T.Walk a.1 b.1, q.support = qS.support.map Subtype.val := by
    intro a b qS
    induction qS with
    | @nil x => exact ⟨.nil, rfl⟩
    | @cons x y z hxy r ih =>
      obtain ⟨qr, hqr⟩ := ih
      have hadj : T.Adj x.1 y.1 := hFT (Or.inl ⟨Finset.mem_coe.mp x.2, Finset.mem_coe.mp y.2, hxy⟩)
      exact ⟨.cons hadj qr, congrArg (x.1 :: ·) hqr⟩
  have hpath_B : ∀ w ∈ B, ∃ p : T.Walk r₀ w, p.IsPath ∧ ∀ z ∈ p.support, z ∈ S ∨ z = w := by
    intro w hw
    have hw_not : w ∉ S := (Finset.mem_filter.mp hw).2.1
    have hpar_S : par w ∈ S := (hpar w hw).1
    obtain ⟨qS, hqS⟩ := hTS_tree.connected.exists_isPath
      ⟨r₀, Finset.mem_coe.mpr hr₀⟩ ⟨par w, Finset.mem_coe.mpr hpar_S⟩
    obtain ⟨q, hq_supp⟩ := hlift_T qS
    have hq_path : q.IsPath :=
      SimpleGraph.Walk.IsPath.mk' (hq_supp ▸ hqS.support_nodup.map Subtype.val_injective)
    have hq_in_S : ∀ z ∈ q.support, z ∈ S := by
      intro z hz
      rw [hq_supp] at hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      exact Finset.mem_coe.mp u.2
    have hw_not_q : w ∉ q.support := fun h => hw_not (hq_in_S w h)
    have hadj_w : T.Adj (par w) w := hFT (Or.inr (Or.inr ⟨hw, rfl⟩))
    refine ⟨q.concat hadj_w, hq_path.concat hw_not_q hadj_w, fun z hz => ?_⟩
    simp [SimpleGraph.Walk.support_concat] at hz
    rcases hz with hzq | rfl
    · exact Or.inl (hq_in_S z hzq)
    · exact Or.inr rfl
  let C : α → Finset α := fun w =>
    Finset.univ.filter fun y => ∀ p : T.Walk r₀ y, p.IsPath → w ∈ p.support
  have hmem_C : ∀ w ∈ B, w ∈ C w := fun w _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun p _ => p.end_mem_support⟩
  have hdisj_C : ∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ → Disjoint (C w₁) (C w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨q, hq⟩ := hT_tree.connected.exists_isPath r₀ y
    have h1 : w₁ ∈ q.support := (Finset.mem_filter.mp hy₁).2 q hq
    have h2 : w₂ ∈ q.support := (Finset.mem_filter.mp hy₂).2 q hq
    obtain ⟨pw₁, hpw₁_p, hpw₁_s⟩ := hpath_B w₁ hw₁
    obtain ⟨pw₂, hpw₂_p, hpw₂_s⟩ := hpath_B w₂ hw₂
    rcases wow160_mem_path_order q hq h1 h2 with ⟨r, hr, h2r, _⟩ | ⟨r, hr, h1r, _⟩
    · have heq : r = pw₁ :=
        Subtype.mk.inj ((hT_tree.isAcyclic.subsingleton_path r₀ w₁).elim ⟨r, hr⟩ ⟨pw₁, hpw₁_p⟩)
      rw [heq] at h2r
      rcases hpw₁_s w₂ h2r with hS | hEq
      · exact (Finset.mem_filter.mp hw₂).2.1 hS
      · exact hne hEq.symm
    · have heq : r = pw₂ :=
        Subtype.mk.inj ((hT_tree.isAcyclic.subsingleton_path r₀ w₂).elim ⟨r, hr⟩ ⟨pw₂, hpw₂_p⟩)
      rw [heq] at h1r
      rcases hpw₂_s w₁ h1r with hS | hEq
      · exact (Finset.mem_filter.mp hw₁).2.1 hS
      · exact hne hEq
  have hexLeaf : ∀ w : α, ∃ ℓ : α, w ∈ B → ℓ ∈ C w ∧ T.degree ℓ = 1 := by
    intro w
    by_cases hw : w ∈ B
    · obtain ⟨ℓ, hℓC, hmax⟩ := Finset.exists_max_image (C w) (fun y => T.dist r₀ y)
        ⟨w, hmem_C w hw⟩
      refine ⟨ℓ, fun _ => ⟨hℓC, ?_⟩⟩
      obtain ⟨q, hq, hq_len⟩ := hT_tree.connected.exists_path_of_dist r₀ ℓ
      have hwq : w ∈ q.support := (Finset.mem_filter.mp hℓC).2 q hq
      have hℓ_ne : ℓ ≠ r₀ := by
        intro h0
        subst h0
        have heq : q = .nil := Subtype.mk.inj
          ((hT_tree.isAcyclic.subsingleton_path _ _).elim ⟨q, hq⟩
            ⟨.nil, SimpleGraph.Walk.IsPath.mk' (List.nodup_singleton _)⟩)
        rw [heq] at hwq
        exact (Finset.mem_filter.mp hw).2.1 ((List.mem_singleton.mp hwq) ▸ hr₀)
      have hall_supp : ∀ a : α, T.Adj ℓ a → a ∈ q.support := by
        intro a ha
        by_contra hna
        let q' : T.Walk r₀ a := q.concat ha
        have hq' : q'.IsPath := hq.concat hna ha
        have hwq' : w ∈ q'.support := q.support_subset_support_concat ha hwq
        have haC : a ∈ C w := Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun p hp => by
          have heq : p = q' :=
            Subtype.mk.inj ((hT_tree.isAcyclic.subsingleton_path r₀ a).elim ⟨p, hp⟩ ⟨q', hq'⟩)
          exact heq ▸ hwq'⟩
        have hda : T.dist r₀ a = T.dist r₀ ℓ + 1 := by
          obtain ⟨pa, hpa, hpa_len⟩ := hT_tree.connected.exists_path_of_dist r₀ a
          have heq : pa = q' :=
            Subtype.mk.inj ((hT_tree.isAcyclic.subsingleton_path r₀ a).elim ⟨pa, hpa⟩ ⟨q', hq'⟩)
          rw [← hpa_len, heq, SimpleGraph.Walk.length_concat, hq_len]
        have hle := hmax a haC
        omega
      have hq_pos : 1 ≤ q.length := by
        rw [hq_len]
        exact hT_tree.connected.pos_dist_of_ne hℓ_ne.symm
      obtain ⟨prev, hprev_adj, _⟩ := wow160_last_edge q hq_pos
      have hprev_eq : prev = q.penultimate :=
        hT_tree.isAcyclic.eq_penultimate_of_adj_end hq hprev_adj (hall_supp prev hprev_adj)
      have hnbr : T.neighborFinset ℓ = {q.penultimate} := by
        ext a
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun ha => hT_tree.isAcyclic.eq_penultimate_of_adj_end hq ha (hall_supp a ha),
          fun ha => ?_⟩
        rw [ha, ← hprev_eq]
        exact hprev_adj
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]
    · exact ⟨r₀, fun h => absurd h hw⟩
  choose leaf hleaf using hexLeaf
  have hB_le_leaves : B.card ≤ (Finset.univ.filter fun u : α => T.degree u = 1).card :=
    Finset.card_le_card_of_injOn leaf
      (fun w hw => Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hleaf w (Finset.mem_coe.mp hw)).2⟩))
      (fun w₁ hw₁ w₂ hw₂ heq => by
        by_contra hne
        have h1 := (hleaf w₁ (Finset.mem_coe.mp hw₁)).1
        have h2 := (hleaf w₂ (Finset.mem_coe.mp hw₂)).1
        exact Finset.disjoint_left.mp
          (hdisj_C w₁ (Finset.mem_coe.mp hw₁) w₂ (Finset.mem_coe.mp hw₂) hne) h1 (heq ▸ h2))
  let Tsub : Subgraph G :=
    { verts := Set.univ
      Adj := T.Adj
      adj_sub := fun hadj => hTG hadj
      edge_vert := fun _ => Set.mem_univ _
      symm := T.symm }
  have hspan : Tsub.IsSpanning := fun _ => Set.mem_univ _
  have hspcoe : Tsub.spanningCoe = T := by ext x y; rfl
  have hTsub_tree : IsTree Tsub.coe :=
    (Tsub.spanningCoeEquivCoeOfSpanning hspan).isTree_iff.mp (by rwa [hspcoe])
  change (B.card : ℝ) ≤ Ls G
  dsimp only [Ls]
  refine (Nat.cast_le.mpr hB_le_leaves).trans ?_
  have hcard_eq : ∀ (instV : Fintype Tsub.verts)
      (instN : ∀ v : α, Fintype (Tsub.neighborSet v))
      (instP : DecidablePred fun v : α => @Subgraph.degree _ _ Tsub v (instN v) = 1),
      ((@Finset.filter _ _ instP (@Set.toFinset _ Tsub.verts instV)).card : ℝ) =
      ((Finset.univ.filter fun u : α => T.degree u = 1).card : ℝ) := by
    intro instV instN instP
    congr 1
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, @Set.mem_toFinset _ Tsub.verts instV u,
      true_and]
    have hmem : u ∈ Tsub.verts := Set.mem_univ u
    simp only [hmem, true_and]
    rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact iff_of_eq (congrArg (· = 1)
      (congrArg (@Fintype.card ↑(T.neighborSet u)) (Subsingleton.elim _ _)))
  apply le_csSup
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨H, _, rfl⟩
    dsimp only
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · refine ⟨Tsub, ⟨hspan, hTsub_tree⟩, ?_⟩
    dsimp only
    exact hcard_eq _ _ _

private lemma wow160_degree_le_Ls {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) (v : α) :
    (G.degree v : ℝ) ≤ Ls G := by
  have hconn : (G.induce (({v} : Finset α) : Set α)).Connected := by
    have : Nonempty ↥(({v} : Finset α) : Set α) := ⟨⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v)⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_
    have hav : a = v := Finset.mem_singleton.mp (Finset.mem_coe.mp ha)
    have hbv : b = v := Finset.mem_singleton.mp (Finset.mem_coe.mp hb)
    have heq : (⟨a, ha⟩ : ↥(({v} : Finset α) : Set α)) = ⟨b, hb⟩ := Subtype.ext (hav.trans hbv.symm)
    rw [heq]
  have hB : G.neighborFinset v =
      Finset.univ.filter fun w : α => w ∉ ({v} : Finset α) ∧ ∃ x ∈ ({v} : Finset α), G.Adj x w := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    refine ⟨fun h => ⟨Finset.mem_univ w, fun hmem => h.ne (Finset.mem_singleton.mp hmem).symm,
      v, Finset.mem_singleton_self v, h⟩, ?_⟩
    rintro ⟨_, _, x, hx, hxw⟩
    rw [Finset.mem_singleton.mp hx] at hxw
    exact hxw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hB]
  exact wow160_seed_leaves_le_Ls G hG {v} (Finset.singleton_nonempty v) hconn

private lemma wow160_indepNeighbors_le_degree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    indepNeighborsCard G v ≤ G.degree v := by
  obtain ⟨Isub, hIsub⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  have h1 : indepNeighborsCard G v = Isub.card := hIsub.card_eq.symm
  rw [h1, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Finset.card_le_univ Isub

private lemma wow160_no_four_cycle {α : Type*} {G : SimpleGraph α}
    (hnoC4 : ¬ ∃ v : α, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 4)
    {a b c d : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_cd : c ≠ d := hcd.ne
  have hne_da : d ≠ a := hda.ne
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  refine hnoC4 ⟨a, w, ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩, rfl⟩
  · change ([s(a, b), s(b, c), s(c, d), s(d, a)] : List (Sym2 α)).Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_ab h1
        · exact hac h1
      · rcases List.mem_cons.mp h with h | h
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hac h1
          · exact hne_da h1.symm
        · rcases Sym2.eq_iff.mp (List.mem_singleton.mp h) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne_da h1.symm
          · exact hbd h2
    · intro h
      rcases List.mem_cons.mp h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_bc h1
        · exact hbd h1
      · rcases Sym2.eq_iff.mp (List.mem_singleton.mp h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hbd h1
        · exact hne_ab h1.symm
    · intro h
      rcases Sym2.eq_iff.mp (List.mem_singleton.mp h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_cd h1
      · exact hac h1.symm
  · change ([b, c, d, a] : List α).Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact hne_bc h
      · rcases List.mem_cons.mp h with h | h
        · exact hbd h
        · exact hne_ab (List.mem_singleton.mp h).symm
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact hne_cd h
      · exact hac (List.mem_singleton.mp h).symm
    · intro h
      exact hne_da (List.mem_singleton.mp h)

private lemma wow160_common_nbr_eq {α : Type*} {G : SimpleGraph α}
    (hnoC4 : ¬ ∃ v : α, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 4)
    {u v w₁ w₂ : α} (huv : u ≠ v)
    (hu1 : G.Adj u w₁) (hv1 : G.Adj v w₁) (hu2 : G.Adj u w₂) (hv2 : G.Adj v w₂) :
    w₁ = w₂ := by
  by_contra hne
  exact wow160_no_four_cycle hnoC4 hu1 hv1.symm hv2 hu2.symm huv hne

private lemma wow160_tri_mem {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {a b c : α}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ({a, b, c} : Finset α) ∈ (G.cliqueFinset 3).filter (fun s => a ∈ s) := by
  refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self a _⟩
  rw [SimpleGraph.mem_cliqueFinset_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hca.symm
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hca
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab.ne, hca.ne.symm⟩

private lemma wow160_c4free_nbr_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hnoC4 : ¬ ∃ a : α, ∃ c : G.Walk a a, c.IsCycle ∧ c.length = 4) (v : α) :
    indepNeighborsCard G v + numTrianglesAtVertex G v ≤ G.degree v ∧
    2 * numTrianglesAtVertex G v ≤ G.degree v := by
  classical
  let N : Finset α := G.neighborFinset v
  let Tris : Finset (Finset α) := (G.cliqueFinset 3).filter (fun s => v ∈ s)
  let N1 : Finset α := N.filter fun x => ∃ y ∈ N, G.Adj x y
  let N0 : Finset α := N.filter fun x => ∀ y ∈ N, ¬ G.Adj x y
  have hN_disj : Disjoint N0 N1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx1).2
    exact (Finset.mem_filter.mp hx0).2 y hy hxy
  have hN_union : N0 ∪ N1 = N := by
    ext x
    simp only [N0, N1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      by_cases hex : ∃ y ∈ N, G.Adj x y
      · exact Or.inr ⟨hx, hex⟩
      · push Not at hex; exact Or.inl ⟨hx, hex⟩
  have hdeg_split : N0.card + N1.card = G.degree v := by
    rw [← Finset.card_union_of_disjoint hN_disj, hN_union, SimpleGraph.card_neighborFinset_eq_degree]
  have hexPair : ∀ x : α, ∃ y : α, x ∈ N1 → y ∈ N ∧ G.Adj x y := by
    intro x
    by_cases hx : x ∈ N1
    · obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨y, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨v, fun h => absurd h hx⟩
  choose pair hpair using hexPair
  let φ : α → Finset α := fun x => {v, x, pair x}
  have hφ_mem : ∀ x ∈ N1, φ x ∈ Tris := by
    intro x hx
    have hvx : G.Adj v x := wow160_mem_nbr.mp (Finset.mem_filter.mp hx).1
    have hvy : G.Adj v (pair x) := wow160_mem_nbr.mp (hpair x hx).1
    have hxy : G.Adj x (pair x) := (hpair x hx).2
    exact wow160_tri_mem G hvx hxy hvy.symm
  have hφ_of_erase : ∀ t ∈ Tris, ∀ x ∈ t.erase v, x ∈ N1 ∧ φ x = t := by
    intro t ht x hxt
    have htv : v ∈ t := (Finset.mem_filter.mp ht).2
    have hcl : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
    have hxv : x ≠ v := (Finset.mem_erase.mp hxt).1
    have hxt_mem : x ∈ t := (Finset.mem_erase.mp hxt).2
    have hcard1 : ((t.erase v).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxt, Finset.card_erase_of_mem htv, hcl.card_eq]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1
    have hy_in : y ∈ (t.erase v).erase x := by rw [hy_eq]; exact Finset.mem_singleton_self y
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_in).1
    have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_in).2).1
    have hyt : y ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_in).2).2
    have hvx : G.Adj v x := hcl.isClique (Finset.mem_coe.mpr htv) (Finset.mem_coe.mpr hxt_mem) hxv.symm
    have hvy : G.Adj v y := hcl.isClique (Finset.mem_coe.mpr htv) (Finset.mem_coe.mpr hyt) hyv.symm
    have hxy : G.Adj x y := hcl.isClique (Finset.mem_coe.mpr hxt_mem) (Finset.mem_coe.mpr hyt) hyx.symm
    have hxN1 : x ∈ N1 := Finset.mem_filter.mpr
      ⟨wow160_mem_nbr.mpr hvx, y, wow160_mem_nbr.mpr hvy, hxy⟩
    have hpy : pair x = y := wow160_common_nbr_eq hnoC4 hvx.ne
      (wow160_mem_nbr.mp (hpair x hxN1).1) (hpair x hxN1).2 hvy hxy
    refine ⟨hxN1, ?_⟩
    ext z
    simp only [φ, hpy, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl) <;> assumption
    · intro hz
      by_cases hzv : z = v
      · exact Or.inl hzv
      · by_cases hzx : z = x
        · exact Or.inr (Or.inl hzx)
        · have : z ∈ (t.erase v).erase x :=
            Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hzv, hz⟩⟩
          rw [hy_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inr this)
  have hN1_eq : N1 = Tris.biUnion (fun t => t.erase v) := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      have hvx : G.Adj v x := wow160_mem_nbr.mp (Finset.mem_filter.mp hx).1
      exact ⟨φ x, hφ_mem x hx, Finset.mem_erase.mpr
        ⟨hvx.ne.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self x _)⟩⟩
    · rintro ⟨t, ht, hxt⟩
      exact (hφ_of_erase t ht x hxt).1
  have hdisj_T : (Tris : Set (Finset α)).PairwiseDisjoint (fun t => t.erase v) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have e1 := (hφ_of_erase t₁ (Finset.mem_coe.mp ht₁) x hx1).2
    have e2 := (hφ_of_erase t₂ (Finset.mem_coe.mp ht₂) x hx2).2
    exact hne (e1.symm.trans e2)
  have hN1_card : N1.card = 2 * Tris.card := by
    have h2 : ∀ t ∈ Tris, (t.erase v).card = 2 := by
      intro t ht
      have htv : v ∈ t := (Finset.mem_filter.mp ht).2
      have hcl : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
      rw [Finset.card_erase_of_mem htv, hcl.card_eq]
    rw [hN1_eq, Finset.card_biUnion hdisj_T, Finset.sum_congr rfl h2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  obtain ⟨Isub, hIsub⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  let I : Finset α := Isub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_card : I.card = indepNeighborsCard G v := by
    rw [Finset.card_map, hIsub.card_eq]; rfl
  have hI_sub : I ⊆ N := by
    intro x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_map.mp hx
    exact wow160_mem_nbr.mpr x'.2
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b := by
    intro a ha b hb hne hadj
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact hIsub.isIndepSet (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
      (fun h => hne (congrArg (fun q : ↥(G.neighborSet v) => q.1) h)) hadj
  let I0 : Finset α := I.filter fun x => x ∈ N0
  let I1 : Finset α := I.filter fun x => x ∈ N1
  have hI_split : I ⊆ I0 ∪ I1 := by
    intro x hx
    have hxN : x ∈ N0 ∪ N1 := hN_union.symm ▸ hI_sub hx
    rcases Finset.mem_union.mp hxN with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
  have hI0_le : I0.card ≤ N0.card := Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
  have hI1_le : I1.card ≤ Tris.card :=
    Finset.card_le_card_of_injOn φ
      (fun x hx => Finset.mem_coe.mpr (hφ_mem x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2))
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1I : x₁ ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).1
        have h1N : x₁ ∈ N1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
        have h2I : x₂ ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).1
        have h2N : x₂ ∈ N1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
        have h2mem : x₂ ∈ φ x₁ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self x₂ _)
        simp only [φ, Finset.mem_insert, Finset.mem_singleton] at h2mem
        rcases h2mem with rfl | rfl | rfl
        · exact absurd rfl (wow160_mem_nbr.mp (Finset.mem_filter.mp h2N).1).ne
        · rfl
        · exact absurd (hpair x₁ h1N).2 (hI_indep x₁ h1I (pair x₁) h2I (hpair x₁ h1N).2.ne))
  have hI_le : I.card ≤ N0.card + Tris.card :=
    (Finset.card_le_card hI_split).trans ((Finset.card_union_le I0 I1).trans (add_le_add hI0_le hI1_le))
  change indepNeighborsCard G v + Tris.card ≤ G.degree v ∧ 2 * Tris.card ≤ G.degree v
  omega

private lemma wow160_tri_transfer_deg_two {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {v x : α}
    (hT : numTrianglesAtVertex G v = 1) (hd : G.degree v = 2) (hvx : G.Adj v x) :
    1 ≤ numTrianglesAtVertex G x := by
  unfold numTrianglesAtVertex at hT ⊢
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega :
    0 < ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card)
  have htv : v ∈ t := (Finset.mem_filter.mp ht).2
  have hcl : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
  have hsub : t.erase v ⊆ G.neighborFinset v := by
    intro y hy
    rcases Finset.mem_erase.mp hy with ⟨hyv, hyt⟩
    exact wow160_mem_nbr.mpr
      (hcl.isClique (Finset.mem_coe.mpr htv) (Finset.mem_coe.mpr hyt) hyv.symm)
  have heq : t.erase v = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem htv, hcl.card_eq]
      omega)
  have hxn : x ∈ G.neighborFinset v := wow160_mem_nbr.mpr hvx
  rw [← heq] at hxn
  have hxt : x ∈ t := (Finset.mem_erase.mp hxn).2
  exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hxt⟩⟩

private lemma wow160_walk_seq {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v),
      ∃ x : ℕ → α, x 0 = u ∧ x p.length = v ∧
        ∀ i < p.length, G.Adj (x i) (x (i + 1)) := by
  intro u v p
  induction p with
  | @nil a => exact ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @cons a b c hab q ih =>
    obtain ⟨y, hy0, hyl, hyadj⟩ := ih
    refine ⟨fun i => match i with | 0 => a | j + 1 => y j, rfl, hyl, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [hy0] using hab
    | succ j => exact hyadj j (Nat.lt_of_succ_lt_succ hi)

private lemma wow160_seq_dist_le {α : Type*} {G : SimpleGraph α}
    (x : ℕ → α) (len : ℕ) (hadj : ∀ i < len, G.Adj (x i) (x (i + 1))) :
    ∀ (d i : ℕ), i + d ≤ len → G.dist (x i) (x (i + d)) ≤ d := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hik
    have hstep : G.Adj (x (i + k)) (x (i + k + 1)) := hadj (i + k) (by omega)
    have htri : G.dist (x i) (x (i + k + 1)) ≤
        G.dist (x i) (x (i + k)) + G.dist (x (i + k)) (x (i + k + 1)) :=
      hstep.reachable.dist_triangle_right (x i)
    have h1 : G.dist (x (i + k)) (x (i + k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hstep
    have hk : G.dist (x i) (x (i + k)) ≤ k := ih i (by omega)
    rw [show i + (k + 1) = i + k + 1 by omega]
    omega

private lemma wow160_exists_geodesic {α : Type*} {G : SimpleGraph α}
    (hG : G.Connected) (u v : α) :
    ∃ x : ℕ → α, x 0 = u ∧ x (G.dist u v) = v ∧
      (∀ i < G.dist u v, G.Adj (x i) (x (i + 1))) ∧
      (∀ i ≤ G.dist u v, G.dist u (x i) = i) ∧
      (∀ i ≤ G.dist u v, G.dist (x i) v = G.dist u v - i) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨x, hx0, hxl, hxadj⟩ := wow160_walk_seq p
  rw [hp] at hxl hxadj
  have hle : ∀ i j, i ≤ j → j ≤ G.dist u v → G.dist (x i) (x j) ≤ j - i := by
    intro i j hij hj
    have h := wow160_seq_dist_le x (G.dist u v) hxadj (j - i) i (by omega)
    rwa [show i + (j - i) = j by omega] at h
  have hdist_u : ∀ i ≤ G.dist u v, G.dist u (x i) = i := by
    intro i hi
    have h1 : G.dist u (x i) ≤ i := by
      have := hle 0 i (Nat.zero_le _) hi
      rwa [hx0, Nat.sub_zero] at this
    have h2 : G.dist (x i) v ≤ G.dist u v - i := by
      have := hle i (G.dist u v) hi le_rfl
      rwa [hxl] at this
    have htri : G.dist u v ≤ G.dist u (x i) + G.dist (x i) v := hG.dist_triangle
    omega
  refine ⟨x, hx0, hxl, hxadj, hdist_u, fun i hi => ?_⟩
  have h1 : G.dist u (x i) = i := hdist_u i hi
  have h2 : G.dist (x i) v ≤ G.dist u v - i := by
    have := hle i (G.dist u v) hi le_rfl
    rwa [hxl] at this
  have htri : G.dist u v ≤ G.dist u (x i) + G.dist (x i) v := hG.dist_triangle
  omega

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open scoped Classical in
theorem conjecture160 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxL := (Finset.univ.image (indepNeighborsCard G)).max' (by simp)
    let maxT := maxTrianglesAtVertex G
    let cC4 : ℕ := if ∃ v : α, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 4 then 0 else 1
    (maxL : ℝ) + (maxT : ℝ) * (cC4 : ℝ) ≤ Ls G := by
  have hneL : (Finset.univ.image (indepNeighborsCard G)).Nonempty :=
    Finset.image_nonempty.mpr Finset.univ_nonempty
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.max'_mem _ hneL)
  show ((Finset.univ.image (indepNeighborsCard G)).max' hneL : ℝ) +
      (maxTrianglesAtVertex G : ℝ) *
        ((if ∃ v : α, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 4 then (0 : ℕ) else 1 : ℕ) : ℝ) ≤
      Ls G
  rw [← hu]
  by_cases hC4 : ∃ v : α, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 4
  · rw [if_pos hC4, Nat.cast_zero, mul_zero, add_zero]
    exact (Nat.cast_le.mpr (wow160_indepNeighbors_le_degree G u)).trans (wow160_degree_le_Ls G h u)
  · rw [if_neg hC4, Nat.cast_one, mul_one, ← Nat.cast_add]
    let maxT : ℕ := maxTrianglesAtVertex G
    have hT_le_max : ∀ w : α, numTrianglesAtVertex G w ≤ maxT := fun w =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    by_cases hT0 : maxT = 0
    · change ((indepNeighborsCard G u + maxT : ℕ) : ℝ) ≤ Ls G
      rw [hT0, add_zero]
      exact (Nat.cast_le.mpr (wow160_indepNeighbors_le_degree G u)).trans (wow160_degree_le_Ls G h u)
    · have hbu := wow160_c4free_nbr_bounds G hC4 u
      by_cases huT : numTrianglesAtVertex G u = maxT
      · have hle : indepNeighborsCard G u + maxT ≤ G.degree u := by omega
        exact (Nat.cast_le.mpr hle).trans (wow160_degree_le_Ls G h u)
      · have huT_lt : numTrianglesAtVertex G u < maxT :=
          lt_of_le_of_ne (hT_le_max u) huT
        let M : Finset α := Finset.univ.filter fun w => numTrianglesAtVertex G w = maxT
        have hMne : M.Nonempty := by
          obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp
            (Finset.max'_mem (Finset.univ.image (numTrianglesAtVertex G))
              (Finset.image_nonempty.mpr Finset.univ_nonempty))
          exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
        obtain ⟨v, hvM, hv_min⟩ := Finset.exists_min_image M (fun w => G.dist u w) hMne
        have hvT : numTrianglesAtVertex G v = maxT := (Finset.mem_filter.mp hvM).2
        have huv_ne : u ≠ v := fun heq => huT (heq ▸ hvT)
        let d : ℕ := G.dist u v
        have hd_pos : 1 ≤ d := h.pos_dist_of_ne huv_ne
        obtain ⟨x, hx0, hxd, hxadj, hxd_u, hxd_v⟩ := wow160_exists_geodesic h u v
        let S : Finset α := (Finset.Icc 0 d).image x
        have hmemS : ∀ i ≤ d, x i ∈ S := fun i hi =>
          Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩, rfl⟩
        have hSne : S.Nonempty := ⟨x 0, hmemS 0 (Nat.zero_le d)⟩
        have hSconn : (G.induce (S : Set α)).Connected := by
          have : Nonempty ↥(S : Set α) := ⟨⟨x 0, Finset.mem_coe.mpr (hmemS 0 (Nat.zero_le d))⟩⟩
          have hreach : ∀ i (hi : i ≤ d),
              (G.induce (S : Set α)).Reachable
                ⟨x 0, Finset.mem_coe.mpr (hmemS 0 (Nat.zero_le d))⟩
                ⟨x i, Finset.mem_coe.mpr (hmemS i hi)⟩ := by
            intro i
            induction i with
            | zero => intro _; exact SimpleGraph.Reachable.refl _
            | succ k ih =>
              intro hk
              have hadj : (G.induce (S : Set α)).Adj
                  ⟨x k, Finset.mem_coe.mpr (hmemS k (by omega))⟩
                  ⟨x (k + 1), Finset.mem_coe.mpr (hmemS (k + 1) hk)⟩ := hxadj k (by omega)
              exact (ih (by omega)).trans hadj.reachable
          refine SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          exact (hreach i (Finset.mem_Icc.mp hi).2).symm.trans
            (hreach j (Finset.mem_Icc.mp hj).2)
        let B : Finset α := Finset.univ.filter fun w : α => w ∉ S ∧ ∃ y ∈ S, G.Adj y w
        let A₁ : Finset α := (G.neighborFinset u).erase (x 1)
        let A₂ : Finset α := (G.neighborFinset v).erase (x (d - 1))
        have hx1_adj : G.Adj u (x 1) := by
          have := hxadj 0 (by omega); rwa [hx0] at this
        have hxdm1_adj : G.Adj v (x (d - 1)) := by
          have := hxadj (d - 1) (by omega)
          rw [show d - 1 + 1 = d by omega, hxd] at this
          exact this.symm
        have hA1_card : A₁.card = G.degree u - 1 := by
          rw [Finset.card_erase_of_mem (wow160_mem_nbr.mpr hx1_adj),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hA2_card : A₂.card = G.degree v - 1 := by
          rw [Finset.card_erase_of_mem (wow160_mem_nbr.mpr hxdm1_adj),
            SimpleGraph.card_neighborFinset_eq_degree]
        have hdu_pos : 1 ≤ G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x 1, wow160_mem_nbr.mpr hx1_adj⟩
        have hA1_sub : A₁ ⊆ B := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwne, hwn⟩
          have huw : G.Adj u w := wow160_mem_nbr.mp hwn
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, u, hx0 ▸ hmemS 0 (Nat.zero_le d), huw⟩
          intro hwS
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwS
          have hdi : i = 1 := by
            have := hxd_u i (Finset.mem_Icc.mp hi).2
            have := SimpleGraph.dist_eq_one_iff_adj.mpr huw
            omega
          exact hwne (hdi ▸ rfl)
        have hA2_sub : A₂ ⊆ B := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwne, hwn⟩
          have hvw : G.Adj v w := wow160_mem_nbr.mp hwn
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, v, hxd ▸ hmemS d le_rfl, hvw⟩
          intro hwS
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwS
          have hdi : i = d - 1 := by
            have h1 := hxd_v i (Finset.mem_Icc.mp hi).2
            have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hvw.symm
            have hle := (Finset.mem_Icc.mp hi).2
            omega
          exact hwne (hdi ▸ rfl)
        have hinter_le : (A₁ ∩ A₂).card ≤ 1 := Finset.card_le_one_iff.mpr fun {w₁ w₂} h1 h2 => by
          rcases Finset.mem_inter.mp h1 with ⟨h11, h12⟩
          rcases Finset.mem_inter.mp h2 with ⟨h21, h22⟩
          exact wow160_common_nbr_eq hC4 huv_ne
            (wow160_mem_nbr.mp (Finset.mem_of_mem_erase h11))
            (wow160_mem_nbr.mp (Finset.mem_of_mem_erase h12))
            (wow160_mem_nbr.mp (Finset.mem_of_mem_erase h21))
            (wow160_mem_nbr.mp (Finset.mem_of_mem_erase h22))
        have hbv := wow160_c4free_nbr_bounds G hC4 v
        have hinc : (A₁ ∪ A₂).card + (A₁ ∩ A₂).card = A₁.card + A₂.card :=
          Finset.card_union_add_card_inter A₁ A₂
        have hsum_le : indepNeighborsCard G u + maxT ≤ (A₁ ∪ A₂).card := by
          by_cases hne_int : (A₁ ∩ A₂).Nonempty
          · obtain ⟨w, hw⟩ := hne_int
            rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
            have huw : G.Adj u w := wow160_mem_nbr.mp (Finset.mem_of_mem_erase hw1)
            have hvw : G.Adj v w := wow160_mem_nbr.mp (Finset.mem_of_mem_erase hw2)
            have hd_le2 : d ≤ 2 := by
              have htri : G.dist u v ≤ G.dist u w + G.dist w v := h.dist_triangle
              have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw
              have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hvw.symm
              omega
            have hd1 : d = 1 := by
              by_contra hne1
              have hd2 : d = 2 := by omega
              have hvx1 : G.Adj v (x 1) := by
                have := hxadj 1 (by omega)
                rw [show 1 + 1 = d by omega, hxd] at this
                exact this.symm
              have hweq : w = x 1 := wow160_common_nbr_eq hC4 huv_ne huw hvw hx1_adj hvx1
              exact (Finset.mem_erase.mp hw1).1 hweq
            have huv : G.Adj u v := SimpleGraph.dist_eq_one_iff_adj.mp hd1
            have huT_pos : 1 ≤ numTrianglesAtVertex G u :=
              Finset.card_pos.mpr ⟨{u, v, w}, wow160_tri_mem G huv hvw huw.symm⟩
            omega
          · have h0 : (A₁ ∩ A₂).card = 0 := Finset.card_eq_zero.mpr
              (Finset.not_nonempty_iff_eq_empty.mp hne_int)
            by_cases hm2 : 2 ≤ maxT
            · omega
            · have hm1 : maxT = 1 := by omega
              by_cases hdv3 : 3 ≤ G.degree v
              · omega
              · exfalso
                have hdv2 : G.degree v = 2 := by omega
                have hTx_ge : 1 ≤ numTrianglesAtVertex G (x (d - 1)) :=
                  wow160_tri_transfer_deg_two G (hvT.trans hm1) hdv2 hxdm1_adj
                have hTx_eq : numTrianglesAtVertex G (x (d - 1)) = maxT :=
                  le_antisymm (hT_le_max _) (by omega)
                have hle_min : d ≤ G.dist u (x (d - 1)) :=
                  hv_min (x (d - 1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTx_eq⟩)
                have hdx : G.dist u (x (d - 1)) = d - 1 := hxd_u (d - 1) (by omega)
                omega
        have htot : indepNeighborsCard G u + maxT ≤ B.card :=
          hsum_le.trans (Finset.card_le_card (Finset.union_subset hA1_sub hA2_sub))
        exact (Nat.cast_le.mpr htot).trans (wow160_seed_leaves_le_Ls G h S hSne hSconn)

end OpenProofs.WrittenOnTheWallII.GraphConjecture160
