import FormalConjectures.ErdosProblems.«743»

/-!
# `Erdos743.erdos_743.variants.all_but_two_stars`

Upstream: `Erdos743.erdos_743.variants.all_but_two_stars` (category research solved), `FormalConjectures/ErdosProblems/743.lean` line 129.
Proof idea: Strong induction on `n` that any sequence of trees `T 2, ..., T n` with at most two
non-stars packs into `K_n`. First, any non-star tree `T` on `Fin k` has `k ≥ 4` and two leaves
`x₁, x₂` with distinct neighbors `u₁ ≠ u₂` (pick any leaf `x₁` with neighbor `u₁`, then take `x₂`
maximizing `T.dist u₁ x₂`, which must satisfy `T.dist u₁ x₂ ≥ 2` lest `T = starGraph u₁`). Moreover,
removing any set of leaves from a tree yields a tree, since a simple path between two retained
vertices cannot pass through a degree-1 vertex. In the induction on `n ≥ 2`:
1. If `T n` is a star, center it at vertex `n - 1` and recurse on `n - 1`.
2. Otherwise `n ≥ 4`. If `T (n - 1)` is a star, delete a leaf `x` (neighbor `u`) from `T n` to get
   a tree `A'` on `Fin (n - 1)`, replace `T (n - 1)` by `A'`, recurse on `n - 1`, extend `A'` to
   `T n` via `x ↦ n - 1`, and center the star `T (n - 1)` at `n - 1` onto `Fin (n - 1) \ {f' u'}`.
3. If neither `T n` nor `T (n - 1)` is a star, then `n ≥ 5` and `T 2, ..., T (n - 2)` are all
   stars. Delete two leaves `x₁, x₂` (neighbors `u₁ ≠ u₂`) from `T n` and two leaves `y₁, y₂`
   (neighbors `v₁ ≠ v₂`) from `T (n - 1)`, replace `T (n - 2), T (n - 3)` by the resulting trees
   `A', B'`, and recurse on `n - 2`. Since `fA u₁' ≠ fA u₂'` and `fB v₁' ≠ fB v₂'`, one of the two
   bijections `{y₁, y₂} → {n - 2, n - 1}` avoids collisions with `(x₁ ↦ n - 2, x₂ ↦ n - 1)`. The
   remaining `n - 4` edges from `n - 2` to `Fin (n - 2)` and `n - 3` edges from `n - 1` to
   `Fin (n - 1)` house the stars `T (n - 3)` and `T (n - 2)`.
-/

open Filter SimpleGraph
open Erdos743

namespace OpenProofs.Erdos743

private lemma erdos743_s2_walk_first_step {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) :
    ∃ (w : V) (_ : G.Adj u w) (q : G.Walk w v), p.length = q.length + 1 := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj q => exact ⟨w, hadj, q, rfl⟩

private lemma erdos743_s2_adj_of_length_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at hp
  | @cons _ w _ hadj q =>
    cases q with
    | nil => exact hadj
    | cons _ _ => simp at hp

private lemma erdos743_s2_exists_walk_of_mem_support {V : Type*} {G : SimpleGraph V}
    {a b c : V} (p : G.Walk a b) (hc : c ∈ p.support) :
    ∃ r : G.Walk a c, r.length ≤ p.length := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
    subst hc
    exact ⟨.nil, le_refl 0⟩
  | @cons _ _ _ hadj q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hc
    rcases hc with rfl | hq
    · exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨r, hr⟩ := ih hq
      exact ⟨.cons hadj r, Nat.succ_le_succ hr⟩

private lemma erdos743_s2_cons_eq_snd {V : Type*} {G : SimpleGraph V}
    {a b₁ b₂ c : V} {h₁ : G.Adj a b₁} {h₂ : G.Adj a b₂}
    {q₁ : G.Walk b₁ c} {q₂ : G.Walk b₂ c}
    (heq : SimpleGraph.Walk.cons h₁ q₁ = SimpleGraph.Walk.cons h₂ q₂) : b₁ = b₂ := by
  have h := congrArg (fun w : G.Walk a c => w.support[1]?) heq
  cases q₁ <;> cases q₂
  · rfl
  · simp at h; exact h
  · simp at h; exact h
  · simp at h; exact h

private lemma erdos743_s2_max_dist_leaf {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    (r x : Fin k) (hxr : x ≠ r) (hmax : ∀ w : Fin k, T.dist r w ≤ T.dist r x) :
    ∃ u : Fin k, T.Adj x u ∧ T.dist r u + 1 = T.dist r x ∧
      ∀ w : Fin k, T.Adj x w → w = u := by
  obtain ⟨p, _, hp_len⟩ := (hT.connected r x).exists_path_of_dist
  obtain ⟨u, hxu, q, hq_len⟩ := erdos743_s2_walk_first_step p.reverse hxr
  rw [SimpleGraph.Walk.length_reverse, hp_len] at hq_len
  have hdu_le : T.dist r u ≤ q.length := by
    have := SimpleGraph.dist_le q.reverse
    rwa [SimpleGraph.Walk.length_reverse] at this
  have hdu_eq : T.dist r u + 1 = T.dist r x := by
    rcases hT.dist_eq_dist_add_one_of_adj r hxu with h | h <;> omega
  have mk_path : ∀ w : Fin k, (hxw : T.Adj x w) →
      ∃ pw : T.Walk w r, (SimpleGraph.Walk.cons hxw pw).IsPath := by
    intro w hxw
    have hdw_le := hmax w
    have hdw_eq : T.dist r w + 1 = T.dist r x := by
      rcases hT.dist_eq_dist_add_one_of_adj r hxw with h | h <;> omega
    obtain ⟨pw, hpw_path, hpw_len⟩ := (hT.connected r w).exists_path_of_dist
    refine ⟨pw.reverse, (SimpleGraph.Walk.cons_isPath_iff hxw pw.reverse).mpr
      ⟨hpw_path.reverse, ?_⟩⟩
    intro hmem
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
    obtain ⟨s, hs_len⟩ := erdos743_s2_exists_walk_of_mem_support pw hmem
    have := SimpleGraph.dist_le s
    omega
  refine ⟨u, hxu, hdu_eq, fun w hxw => ?_⟩
  obtain ⟨pu, hpu⟩ := mk_path u hxu
  obtain ⟨pw, hpw⟩ := mk_path w hxw
  exact erdos743_s2_cons_eq_snd ((hT.existsUnique_path x r).unique hpw hpu)

private lemma erdos743_s2_exists_leaf {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph (Fin k)}
    (hT : T.IsTree) :
    ∃ x u : Fin k, T.Adj x u ∧ ∀ w : Fin k, T.Adj x w → w = u := by
  let r : Fin k := ⟨0, by omega⟩
  obtain ⟨x, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k)) (fun w => T.dist r w)
      ⟨r, Finset.mem_univ r⟩
  have hxr : x ≠ r := by
    intro heq
    let y : Fin k := ⟨1, by omega⟩
    have hry : r ≠ y := fun h => by
      have := congrArg (fun z : Fin k => z.1) h
      dsimp only [r, y] at this; omega
    have hpos : 0 < T.dist r y := (hT.connected r y).pos_dist_of_ne hry
    have hle := hmax y (Finset.mem_univ y)
    rw [heq, SimpleGraph.dist_self] at hle
    omega
  obtain ⟨u, hxu, _, huniq⟩ := erdos743_s2_max_dist_leaf hT r x hxr (fun w => hmax w (Finset.mem_univ w))
  exact ⟨x, u, hxu, huniq⟩

private lemma erdos743_s2_two_leaves_of_not_star {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph (Fin k)}
    (hT : T.IsTree) (hns : ¬ ∃ c : Fin k, T = starGraph c) :
    4 ≤ k ∧ ∃ x₁ x₂ u₁ u₂ : Fin k,
      T.Adj x₁ u₁ ∧ (∀ w, T.Adj x₁ w → w = u₁) ∧
      T.Adj x₂ u₂ ∧ (∀ w, T.Adj x₂ w → w = u₂) ∧
      x₁ ≠ x₂ ∧ x₁ ≠ u₁ ∧ x₁ ≠ u₂ ∧ x₂ ≠ u₁ ∧ x₂ ≠ u₂ ∧ u₁ ≠ u₂ := by
  obtain ⟨x₁, u₁, hx₁u₁, huniq₁⟩ := erdos743_s2_exists_leaf hk hT
  obtain ⟨x₂, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k)) (fun w => T.dist u₁ w)
      ⟨u₁, Finset.mem_univ u₁⟩
  have hdist_ge : 2 ≤ T.dist u₁ x₂ := by
    by_contra hlt
    apply hns
    refine ⟨u₁, ?_⟩
    ext a b
    rw [SimpleGraph.starGraph_adj]
    constructor
    · intro hadj
      refine ⟨hadj.ne, ?_⟩
      by_contra hne
      push Not at hne
      have ha1 : T.dist u₁ a = 1 := by
        have h1 := (hT.connected u₁ a).pos_dist_of_ne hne.1.symm
        have h2 := hmax a (Finset.mem_univ a)
        omega
      have hb1 : T.dist u₁ b = 1 := by
        have h1 := (hT.connected u₁ b).pos_dist_of_ne hne.2.symm
        have h2 := hmax b (Finset.mem_univ b)
        omega
      exact hT.dist_ne_of_adj u₁ hadj (ha1.trans hb1.symm)
    · rintro ⟨hab, ha_eq | hb_eq⟩
      · rw [ha_eq] at hab ⊢
        have hb1 : T.dist u₁ b = 1 := by
          have h1 := (hT.connected u₁ b).pos_dist_of_ne hab
          have h2 := hmax b (Finset.mem_univ b)
          omega
        obtain ⟨p, hp⟩ := (hT.connected u₁ b).exists_walk_length_eq_dist
        exact erdos743_s2_adj_of_length_one p (hp.trans hb1)
      · rw [hb_eq] at hab ⊢
        have ha1 : T.dist u₁ a = 1 := by
          have h1 := (hT.connected u₁ a).pos_dist_of_ne hab.symm
          have h2 := hmax a (Finset.mem_univ a)
          omega
        obtain ⟨p, hp⟩ := (hT.connected u₁ a).exists_walk_length_eq_dist
        exact (erdos743_s2_adj_of_length_one p (hp.trans ha1)).symm
  have hx₂u₁ : x₂ ≠ u₁ := by
    intro h; rw [h, SimpleGraph.dist_self] at hdist_ge; omega
  obtain ⟨u₂, hx₂u₂, hdu₂, huniq₂⟩ :=
    erdos743_s2_max_dist_leaf hT u₁ x₂ hx₂u₁ (fun w => hmax w (Finset.mem_univ w))
  have hu₁₂ : u₁ ≠ u₂ := by
    intro h; rw [← h, SimpleGraph.dist_self] at hdu₂; omega
  have hx₁₂ : x₁ ≠ x₂ := fun h => hu₁₂ ((huniq₁ u₂ (h ▸ hx₂u₂)).symm)
  have hx₁u₁_ne : x₁ ≠ u₁ := hx₁u₁.ne
  have hx₂u₂_ne : x₂ ≠ u₂ := hx₂u₂.ne
  have hx₁u₂ : x₁ ≠ u₂ := fun h => hx₂u₁ (huniq₁ x₂ (h ▸ hx₂u₂.symm))
  have h4 : 4 ≤ k := by
    let Q : Finset (Fin k) := {x₁, x₂, u₁, u₂}
    have hQc : Q.card = 4 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem (by simp [hx₁₂, hx₁u₁_ne, hx₁u₂]),
        Finset.card_insert_of_notMem (by simp [hx₂u₁, hx₂u₂_ne]),
        Finset.card_insert_of_notMem (by simp [hu₁₂]),
        Finset.card_singleton]
    calc 4 = Q.card := hQc.symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ Q
      _ = k := Finset.card_fin k
  exact ⟨h4, x₁, x₂, u₁, u₂, hx₁u₁, huniq₁, hx₂u₂, huniq₂,
    hx₁₂, hx₁u₁_ne, hx₁u₂, hx₂u₁, hx₂u₂_ne, hu₁₂⟩

private lemma erdos743_s2_leaf_notMem_path {V : Type*} {G : SimpleGraph V}
    {x u : V} (huniq : ∀ w, G.Adj x w → w = u) :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ≠ x → b ≠ x → x ∉ p.support := by
  intro a b p
  induction p with
  | nil =>
    intro _ hax _ hmem
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact hax hmem.symm
  | @cons a y b hadj q ih =>
    intro hp hax hbx hmem
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hq
    · exact hax rfl
    · by_cases hyx : y = x
      · subst hyx
        cases q with
        | nil => exact hbx rfl
        | @cons _ z _ hadj₂ r =>
          have hau : a = u := huniq a hadj.symm
          have hzu : z = u := huniq z hadj₂
          have hnodup := ((SimpleGraph.Walk.cons_isPath_iff hadj _).mp hp).2
          apply hnodup
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (by rw [hau, ← hzu]; exact r.start_mem_support)
      · exact ih ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).1 hyx hbx hq

private lemma erdos743_s2_walk_eq_of_support {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p q : G.Walk a b), p.support = q.support → p = q := by
  intro a b p
  induction p with
  | nil =>
    intro q hq
    cases q with
    | nil => rfl
    | cons _ r =>
      have hlen := congrArg List.length hq
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hlen
      simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons] at hlen
      omega
  | @cons _ y _ h₁ r₁ ih =>
    intro q hq
    cases q with
    | nil =>
      have hlen := congrArg List.length hq
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hlen
      simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons] at hlen
      omega
    | @cons _ y₂ _ h₂ r₂ =>
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hq
      have hy : y = y₂ := by
        have hh := congrArg List.head? hq.2
        cases r₁ <;> cases r₂
        · rfl
        · simp at hh; exact hh
        · simp at hh; exact hh
        · simp at hh; exact hh
      subst hy
      have hr : r₁ = r₂ := ih r₂ hq.2
      subst hr
      rfl

private lemma erdos743_s2_list_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ l₁ l₂ : List α, l₁.map f = l₂.map f → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp at h
    | cons b t₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf h.1, ih t₂ h.2]

private lemma erdos743_s2_restrict_leaves_isTree {k m : ℕ} (hm : 1 ≤ m)
    {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    {S : Finset (Fin k)} (hScard : S.card = m)
    (hleaves : ∀ w : Fin k, w ∉ S → ∃ u : Fin k, ∀ z, T.Adj w z → z = u) :
    ∃ (e : Fin m ≃ {w : Fin k // w ∈ S}) (T' : SimpleGraph (Fin m)),
      (∀ a b, T'.Adj a b ↔ T.Adj (e a).1 (e b).1) ∧ T'.IsTree := by
  let e : Fin m ≃ {w : Fin k // w ∈ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let g : Fin m → Fin k := fun i => (e i).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp e.injective
  let T' : SimpleGraph (Fin m) :=
    { Adj := fun a b => T.Adj (g a) (g b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hlift : ∀ {u v : Fin k} (p : T.Walk u v), (∀ w ∈ p.support, w ∈ S) →
      ∀ (a b : Fin m), g a = u → g b = v →
        ∃ q : T'.Walk a b, q.support.map g = p.support := by
    intro u v p
    induction p with
    | nil =>
      intro _ a b ha hb
      have hab : a = b := hg_inj (ha.trans hb.symm)
      subst hab
      exact ⟨.nil, by simp [ha]⟩
    | @cons u w v hadj r ih =>
      intro hmem a b ha hb
      have hwS : w ∈ S := hmem w (by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr r.start_mem_support)
      have hrS : ∀ z ∈ r.support, z ∈ S := fun z hz => hmem z (by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr hz)
      let c : Fin m := e.symm ⟨w, hwS⟩
      have hc : g c = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwS⟩)
      obtain ⟨q, hq⟩ := ih hrS c b hc hb
      have hadj' : T'.Adj a c := by show T.Adj (g a) (g c); rw [ha, hc]; exact hadj
      exact ⟨.cons hadj' q, by simp [SimpleGraph.Walk.support_cons, ha, hq]⟩
  have hpush : ∀ {a b : Fin m} (q : T'.Walk a b),
      ∃ p : T.Walk (g a) (g b), p.support = q.support.map g := by
    intro a b q
    induction q with
    | nil => exact ⟨.nil, by simp⟩
    | @cons _ _ _ hadj r ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨.cons hadj p, by simp [SimpleGraph.Walk.support_cons, hp]⟩
  refine ⟨e, T', fun _ _ => Iff.rfl, SimpleGraph.isTree_iff_existsUnique_path.mpr ⟨⟨⟨0, by omega⟩⟩, ?_⟩⟩
  intro a b
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path (g a) (g b)
  have hpS : ∀ w ∈ p.support, w ∈ S := by
    intro w hw
    by_contra hwS
    obtain ⟨u, huniq⟩ := hleaves w hwS
    have haw : g a ≠ w := fun h => hwS (h ▸ (e a).2)
    have hbw : g b ≠ w := fun h => hwS (h ▸ (e b).2)
    exact erdos743_s2_leaf_notMem_path huniq p hp haw hbw hw
  obtain ⟨q, hq⟩ := hlift p hpS a b rfl rfl
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hnd : (q.support.map g).Nodup := by rw [hq]; exact p.isPath_def.mp hp
    exact hnd.of_map
  refine ⟨q, hq_path, fun q' hq' => ?_⟩
  obtain ⟨p₁, hp₁⟩ := hpush q'
  obtain ⟨p₂, hp₂⟩ := hpush q
  have hp₁_path : p₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hp₁]
    exact (q'.isPath_def.mp hq').map hg_inj
  have hp₂_path : p₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hp₂]
    exact (q.isPath_def.mp hq_path).map hg_inj
  have hpeq := (hT.existsUnique_path (g a) (g b)).unique hp₁_path hp₂_path
  have hseq : q'.support.map g = q.support.map g := by rw [← hp₁, ← hp₂, hpeq]
  exact erdos743_s2_walk_eq_of_support q' q (erdos743_s2_list_map_inj hg_inj _ _ hseq)

private lemma erdos743_s2_embed_star {m r : ℕ} (c : Fin r)
    (center : Fin m) (leaves : Finset (Fin m))
    (hnot : center ∉ leaves) (hcard : leaves.card = r - 1) :
    ∃ f : Fin r → Fin m, Function.Injective f ∧
      ∀ x y : Fin m, ((starGraph c).map f).Adj x y →
        (x = center ∧ y ∈ leaves) ∨ (y = center ∧ x ∈ leaves) := by
  have hrc : (Finset.univ.erase c).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]
  let e : {i : Fin r // i ∈ Finset.univ.erase c} ≃ {z : Fin m // z ∈ leaves} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hrc, hcard])
  let f : Fin r → Fin m := fun i =>
    if h : i = c then center
    else (e ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩).1
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    dsimp only [f] at hij
    by_cases hi : i = c <;> by_cases hj : j = c
    · exact hi.trans hj.symm
    · rw [dif_pos hi, dif_neg hj] at hij
      exact (hnot (hij ▸ (e _).2)).elim
    · rw [dif_neg hi, dif_pos hj] at hij
      exact (hnot (hij.symm ▸ (e _).2)).elim
    · rw [dif_neg hi, dif_neg hj] at hij
      exact congrArg Subtype.val (e.injective (Subtype.ext hij))
  · intro x y hxy
    rw [SimpleGraph.map_adj'] at hxy
    rcases hxy with ⟨_, u, v, huv, hux, hvy⟩
    rw [SimpleGraph.starGraph_adj] at huv
    rcases huv.2 with rfl | rfl
    · left
      refine ⟨by rw [← hux]; dsimp only [f]; rw [dif_pos rfl], ?_⟩
      rw [← hvy]; dsimp only [f]; rw [dif_neg huv.1.symm]; exact (e _).2
    · right
      refine ⟨by rw [← hvy]; dsimp only [f]; rw [dif_pos rfl], ?_⟩
      rw [← hux]; dsimp only [f]; rw [dif_neg huv.1]; exact (e _).2

private lemma erdos743_s2_extend_one {k m n : ℕ} (hmn : m < n)
    {T : SimpleGraph (Fin k)} {T' : SimpleGraph (Fin (k - 1))}
    {x u : Fin k} (huniq : ∀ w, T.Adj x w → w = u)
    (e : Fin (k - 1) ≃ {w : Fin k // w ∈ Finset.univ.erase x})
    (hadj_eq : ∀ a b, T'.Adj a b ↔ T.Adj (e a).1 (e b).1)
    {u' : Fin (k - 1)} (hu' : (e u').1 = u)
    {f' : Fin (k - 1) → Fin m} (hf'_inj : Function.Injective f') :
    ∃ f : Fin k → Fin n, Function.Injective f ∧
      ∀ p q : Fin n, (T.map f).Adj p q →
        (∃ hp : p.1 < m, ∃ hq : q.1 < m, (T'.map f').Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
        (p.1 = m ∧ q.1 = (f' u').1) ∨ (q.1 = m ∧ p.1 = (f' u').1) := by
  let f : Fin k → Fin n := fun w =>
    if hw : w = x then ⟨m, hmn⟩
    else ⟨(f' (e.symm ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩)).1, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro w₁ w₂ h
    dsimp only [f] at h
    by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
    · exact h1.trans h2.symm
    · rw [dif_pos h1, dif_neg h2] at h
      have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv; omega
    · rw [dif_neg h1, dif_pos h2] at h
      have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv; omega
    · rw [dif_neg h1, dif_neg h2] at h
      have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv
      have hfeq := hf'_inj (Fin.ext hv)
      exact congrArg Subtype.val (e.symm.injective hfeq)
  · intro p q hpq
    rw [SimpleGraph.map_adj'] at hpq
    rcases hpq with ⟨hne, w₁, w₂, hw, hw₁p, hw₂q⟩
    by_cases h1 : w₁ = x
    · have hw₂u : w₂ = u := huniq w₂ (h1 ▸ hw)
      have hux : u ≠ x := fun h => hw.ne (h1.trans (h.symm.trans hw₂u.symm))
      have hp : p.1 = m := by rw [← hw₁p, h1]; dsimp only [f]; rw [dif_pos rfl]
      have hq : q.1 = (f' u').1 := by
        rw [← hw₂q, hw₂u]; dsimp only [f]; rw [dif_neg hux]
        have : e.symm ⟨u, Finset.mem_erase.mpr ⟨hux, Finset.mem_univ u⟩⟩ = u' :=
          e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext hu'.symm)
        dsimp only; rw [this]
      exact Or.inr (Or.inl ⟨hp, hq⟩)
    · by_cases h2 : w₂ = x
      · have hw₁u : w₁ = u := huniq w₁ (h2 ▸ hw.symm)
        have hux : u ≠ x := fun h => hw.ne (hw₁u.trans (h.trans h2.symm))
        have hq : q.1 = m := by rw [← hw₂q, h2]; dsimp only [f]; rw [dif_pos rfl]
        have hp : p.1 = (f' u').1 := by
          rw [← hw₁p, hw₁u]; dsimp only [f]; rw [dif_neg hux]
          have : e.symm ⟨u, Finset.mem_erase.mpr ⟨hux, Finset.mem_univ u⟩⟩ = u' :=
            e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext hu'.symm)
          dsimp only; rw [this]
        exact Or.inr (Or.inr ⟨hq, hp⟩)
      · left
        let a : Fin (k - 1) := e.symm ⟨w₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ w₁⟩⟩
        let b : Fin (k - 1) := e.symm ⟨w₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ w₂⟩⟩
        have hpa : p.1 = (f' a).1 := by rw [← hw₁p]; dsimp only [f]; rw [dif_neg h1]
        have hqb : q.1 = (f' b).1 := by rw [← hw₂q]; dsimp only [f]; rw [dif_neg h2]
        refine ⟨by omega, by omega, ?_⟩
        rw [SimpleGraph.map_adj']
        refine ⟨?_, a, b, ?_, Fin.ext hpa.symm, Fin.ext hqb.symm⟩
        · intro heq; exact hne (Fin.ext (congrArg (fun z : Fin m => z.1) heq))
        · refine (hadj_eq a b).mpr ?_
          have ha : (e a).1 = w₁ := congrArg Subtype.val (e.apply_symm_apply _)
          have hb : (e b).1 = w₂ := congrArg Subtype.val (e.apply_symm_apply _)
          rwa [ha, hb]

private lemma erdos743_s2_extend_two {k k' m n : ℕ}
    {T : SimpleGraph (Fin k)} {T' : SimpleGraph (Fin k')}
    {x₁ x₂ u₁ u₂ : Fin k}
    (huniq₁ : ∀ w, T.Adj x₁ w → w = u₁) (huniq₂ : ∀ w, T.Adj x₂ w → w = u₂)
    (hx₁₂ : x₁ ≠ x₂)
    (e : Fin k' ≃ {w : Fin k // w ∈ (Finset.univ.erase x₁).erase x₂})
    (hadj_eq : ∀ a b, T'.Adj a b ↔ T.Adj (e a).1 (e b).1)
    {u₁' u₂' : Fin k'} (hu₁' : (e u₁').1 = u₁) (hu₂' : (e u₂').1 = u₂)
    {f' : Fin k' → Fin m} (hf'_inj : Function.Injective f')
    (top₁ top₂ : Fin n) (htop_ne : top₁ ≠ top₂) (ht1 : m ≤ top₁.1) (ht2 : m ≤ top₂.1)
    (_hmn : m ≤ n) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧
      ∀ p q : Fin n, (T.map f).Adj p q →
        (∃ hp : p.1 < m, ∃ hq : q.1 < m, (T'.map f').Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
        (p.1 = top₁.1 ∧ q.1 = (f' u₁').1) ∨ (q.1 = top₁.1 ∧ p.1 = (f' u₁').1) ∨
        (p.1 = top₂.1 ∧ q.1 = (f' u₂').1) ∨ (q.1 = top₂.1 ∧ p.1 = (f' u₂').1) := by
  let f : Fin k → Fin n := fun w =>
    if h1 : w = x₁ then top₁
    else if h2 : w = x₂ then top₂
    else ⟨(f' (e.symm ⟨w, Finset.mem_erase.mpr
      ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ w⟩⟩⟩)).1, by omega⟩
  have hfx₁ : f x₁ = top₁ := by dsimp only [f]; rw [dif_pos rfl]
  have hfx₂ : f x₂ = top₂ := by dsimp only [f]; rw [dif_neg hx₁₂.symm, dif_pos rfl]
  have hf_mem : ∀ (a : Fin k'), (f (e a).1).1 = (f' a).1 := by
    intro a
    have hne2 : (e a).1 ≠ x₂ := (Finset.mem_erase.mp (e a).2).1
    have hne1 : (e a).1 ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (e a).2).2).1
    dsimp only [f]
    rw [dif_neg hne1, dif_neg hne2]
    have : e.symm ⟨(e a).1, Finset.mem_erase.mpr
        ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩⟩ = a :=
      e.injective (by rw [e.apply_symm_apply])
    dsimp only; rw [this]
  refine ⟨f, ?_, ?_⟩
  · intro w₁ w₂ h
    dsimp only [f] at h
    by_cases h1 : w₁ = x₁ <;> by_cases h2 : w₂ = x₁
    · exact h1.trans h2.symm
    · rw [dif_pos h1, dif_neg h2] at h
      by_cases h2' : w₂ = x₂
      · rw [dif_pos h2'] at h; exact (htop_ne h).elim
      · rw [dif_neg h2'] at h
        have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv; omega
    · rw [dif_neg h1, dif_pos h2] at h
      by_cases h1' : w₁ = x₂
      · rw [dif_pos h1'] at h; exact (htop_ne h.symm).elim
      · rw [dif_neg h1'] at h
        have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv; omega
    · rw [dif_neg h1, dif_neg h2] at h
      by_cases h1' : w₁ = x₂ <;> by_cases h2' : w₂ = x₂
      · exact h1'.trans h2'.symm
      · rw [dif_pos h1', dif_neg h2'] at h
        have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv; omega
      · rw [dif_neg h1', dif_pos h2'] at h
        have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv; omega
      · rw [dif_neg h1', dif_neg h2'] at h
        have hv := congrArg (fun z : Fin n => z.1) h; dsimp only at hv
        exact congrArg Subtype.val (e.symm.injective (hf'_inj (Fin.ext hv)))
  · intro p q hpq
    rw [SimpleGraph.map_adj'] at hpq
    rcases hpq with ⟨hne, w₁, w₂, hw, hw₁p, hw₂q⟩
    by_cases h1 : w₁ = x₁
    · have hw₂u : w₂ = u₁ := huniq₁ w₂ (h1 ▸ hw)
      have hp : p.1 = top₁.1 := by rw [← hw₁p, h1, hfx₁]
      have hq : q.1 = (f' u₁').1 := by rw [← hw₂q, hw₂u, ← hu₁', hf_mem]
      exact Or.inr (Or.inl ⟨hp, hq⟩)
    · by_cases h2 : w₂ = x₁
      · have hw₁u : w₁ = u₁ := huniq₁ w₁ (h2 ▸ hw.symm)
        have hq : q.1 = top₁.1 := by rw [← hw₂q, h2, hfx₁]
        have hp : p.1 = (f' u₁').1 := by rw [← hw₁p, hw₁u, ← hu₁', hf_mem]
        exact Or.inr (Or.inr (Or.inl ⟨hq, hp⟩))
      · by_cases h1' : w₁ = x₂
        · have hw₂u : w₂ = u₂ := huniq₂ w₂ (h1' ▸ hw)
          have hp : p.1 = top₂.1 := by rw [← hw₁p, h1', hfx₂]
          have hq : q.1 = (f' u₂').1 := by rw [← hw₂q, hw₂u, ← hu₂', hf_mem]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq⟩)))
        · by_cases h2' : w₂ = x₂
          · have hw₁u : w₁ = u₂ := huniq₂ w₁ (h2' ▸ hw.symm)
            have hq : q.1 = top₂.1 := by rw [← hw₂q, h2', hfx₂]
            have hp : p.1 = (f' u₂').1 := by rw [← hw₁p, hw₁u, ← hu₂', hf_mem]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, hp⟩)))
          · left
            let a : Fin k' := e.symm ⟨w₁, Finset.mem_erase.mpr
              ⟨h1', Finset.mem_erase.mpr ⟨h1, Finset.mem_univ w₁⟩⟩⟩
            let b : Fin k' := e.symm ⟨w₂, Finset.mem_erase.mpr
              ⟨h2', Finset.mem_erase.mpr ⟨h2, Finset.mem_univ w₂⟩⟩⟩
            have ha : (e a).1 = w₁ := congrArg Subtype.val (e.apply_symm_apply _)
            have hb : (e b).1 = w₂ := congrArg Subtype.val (e.apply_symm_apply _)
            have hpa : p.1 = (f' a).1 := by rw [← hw₁p, ← ha, hf_mem]
            have hqb : q.1 = (f' b).1 := by rw [← hw₂q, ← hb, hf_mem]
            refine ⟨by omega, by omega, ?_⟩
            rw [SimpleGraph.map_adj']
            refine ⟨?_, a, b, (hadj_eq a b).mpr (by rwa [ha, hb]),
              Fin.ext hpa.symm, Fin.ext hqb.symm⟩
            intro heq; exact hne (Fin.ext (congrArg (fun z : Fin m => z.1) heq))

private lemma erdos743_s2_lift_adj {k m n : ℕ} (hmn : m ≤ n)
    {T : SimpleGraph (Fin k)} {f : Fin k → Fin m} {p q : Fin n}
    (h : (T.map (fun i => (⟨(f i).1, by omega⟩ : Fin n))).Adj p q) :
    ∃ hp : p.1 < m, ∃ hq : q.1 < m, (T.map f).Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
  rw [SimpleGraph.map_adj'] at h
  rcases h with ⟨hne, u, v, huv, hup, hvq⟩
  have hp : p.1 = (f u).1 := by rw [← hup]
  have hq : q.1 = (f v).1 := by rw [← hvq]
  refine ⟨by omega, by omega, ?_⟩
  rw [SimpleGraph.map_adj']
  refine ⟨?_, u, v, huv, Fin.ext hp.symm, Fin.ext hq.symm⟩
  intro heq; exact hne (Fin.ext (congrArg (fun z : Fin m => z.1) heq))

private lemma erdos743_s2_case3_disj_two {n : ℕ} (hn : 5 ≤ n)
    {G₁ G₂ : SimpleGraph (Fin n)} {H₁ H₂ : SimpleGraph (Fin (n - 2))}
    {a1 a2 b1 b2 : Fin (n - 2)} (hne1 : a1 ≠ b1) (hne2 : a2 ≠ b2)
    (hH : Disjoint H₁.edgeSet H₂.edgeSet)
    (h1 : ∀ p q : Fin n, G₁.Adj p q →
      (∃ hp : p.1 < n - 2, ∃ hq : q.1 < n - 2, H₁.Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
      (p.1 = n - 2 ∧ q.1 = b1.1) ∨ (q.1 = n - 2 ∧ p.1 = b1.1) ∨
      (p.1 = n - 1 ∧ q.1 = b2.1) ∨ (q.1 = n - 1 ∧ p.1 = b2.1))
    (h2 : ∀ p q : Fin n, G₂.Adj p q →
      (∃ hp : p.1 < n - 2, ∃ hq : q.1 < n - 2, H₂.Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
      (p.1 = n - 2 ∧ q.1 = a1.1) ∨ (q.1 = n - 2 ∧ p.1 = a1.1) ∨
      (p.1 = n - 1 ∧ q.1 = a2.1) ∨ (q.1 = n - 1 ∧ p.1 = a2.1)) :
    Disjoint G₁.edgeSet G₂.edgeSet := by
  refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
  induction s using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeSet] at hs1 hs2
    have ha1 := a1.2; have ha2 := a2.2; have hb1 := b1.2; have hb2 := b2.2
    rcases h1 p q hs1 with ⟨hp, hq, hB⟩ | ⟨hp, hq⟩ | ⟨hq, hp⟩ | ⟨hp, hq⟩ | ⟨hq, hp⟩
    · rcases h2 p q hs2 with ⟨_, _, hA⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Set.disjoint_left.mp hH
          (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ H₁.edgeSet by rw [SimpleGraph.mem_edgeSet]; exact hB)
          (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ H₂.edgeSet by rw [SimpleGraph.mem_edgeSet]; exact hA)
      all_goals omega
    · rcases h2 p q hs2 with ⟨h, _, _⟩ | ⟨_, hqa⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · exact hne1 (Fin.ext (hqa.symm.trans hq))
      all_goals omega
    · rcases h2 p q hs2 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, hpa⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · omega
      · exact hne1 (Fin.ext (hpa.symm.trans hp))
      all_goals omega
    · rcases h2 p q hs2 with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hqa⟩ | ⟨h, _⟩
      · omega
      · omega
      · omega
      · exact hne2 (Fin.ext (hqa.symm.trans hq))
      · omega
    · rcases h2 p q hs2 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hpa⟩
      · omega
      · omega
      · omega
      · omega
      · exact hne2 (Fin.ext (hpa.symm.trans hp))

private lemma erdos743_s2_case3_disj_star {n : ℕ}
    {Gs Gt : SimpleGraph (Fin n)} {H : SimpleGraph (Fin (n - 2))}
    {top : Fin n} {L : Finset (Fin n)} {a1 a2 : Fin (n - 2)}
    (hs : ∀ p q : Fin n, Gs.Adj p q → (p = top ∧ q ∈ L) ∨ (q = top ∧ p ∈ L))
    (htop : n - 2 ≤ top.1)
    (hL : ∀ z ∈ L, z.1 < top.1 ∧ (top.1 = n - 2 → z.1 ≠ a1.1) ∧ (top.1 = n - 1 → z.1 ≠ a2.1))
    (ht : ∀ p q : Fin n, Gt.Adj p q →
      (∃ hp : p.1 < n - 2, ∃ hq : q.1 < n - 2, H.Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
      (p.1 = n - 2 ∧ q.1 = a1.1) ∨ (q.1 = n - 2 ∧ p.1 = a1.1) ∨
      (p.1 = n - 1 ∧ q.1 = a2.1) ∨ (q.1 = n - 1 ∧ p.1 = a2.1)) :
    Disjoint Gs.edgeSet Gt.edgeSet := by
  refine Set.disjoint_left.mpr fun s h1 h2 => ?_
  induction s using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeSet] at h1 h2
    have hstep : ∀ x y : Fin n, x = top → y ∈ L → Gt.Adj x y → False := by
      intro x y hx hy hadj
      have ⟨hylt, hya1, hya2⟩ := hL y hy
      rw [hx] at hadj
      rcases ht top y hadj with ⟨h, _, _⟩ | ⟨h, hyq⟩ | ⟨h, _⟩ | ⟨h, hyq⟩ | ⟨h, _⟩
      · omega
      · exact hya1 h hyq
      · omega
      · exact hya2 h hyq
      · omega
    rcases hs p q h1 with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact hstep p q hp hq h2
    · exact hstep q p hq hp h2.symm

private lemma erdos743_s2_case3_combine {n : ℕ} (hn5 : 5 ≤ n)
    {T : (k : ℕ) → SimpleGraph (Fin k)}
    {A' : SimpleGraph (Fin (n - 2))} {B' : SimpleGraph (Fin (n - 3))}
    {f'' : (k : ℕ) → Fin k → Fin (n - 2)}
    (hf''_inj : ∀ k, 2 ≤ k → k ≤ n - 2 → Function.Injective (f'' k))
    (hf''_disj_AB : Disjoint (B'.map (f'' (n - 3))).edgeSet (A'.map (f'' (n - 2))).edgeSet)
    (hf''_disj_kA : ∀ k, 2 ≤ k → k ≤ n - 4 →
      Disjoint ((T k).map (f'' k)).edgeSet (A'.map (f'' (n - 2))).edgeSet)
    (hf''_disj_kB : ∀ k, 2 ≤ k → k ≤ n - 4 →
      Disjoint ((T k).map (f'' k)).edgeSet (B'.map (f'' (n - 3))).edgeSet)
    (hf''_disj_kl : ∀ k l, 2 ≤ k → k < l → l ≤ n - 4 →
      Disjoint ((T k).map (f'' k)).edgeSet ((T l).map (f'' l)).edgeSet)
    {fn : Fin n → Fin n} (hfn_inj : Function.Injective fn)
    {fn1 : Fin (n - 1) → Fin n} (hfn1_inj : Function.Injective fn1)
    {a1 a2 b1 b2 : Fin (n - 2)} (hne1 : a1 ≠ b1) (hne2 : a2 ≠ b2)
    (hfn_edge : ∀ p q : Fin n, ((T n).map fn).Adj p q →
      (∃ hp : p.1 < n - 2, ∃ hq : q.1 < n - 2,
        (A'.map (f'' (n - 2))).Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
      (p.1 = n - 2 ∧ q.1 = a1.1) ∨ (q.1 = n - 2 ∧ p.1 = a1.1) ∨
      (p.1 = n - 1 ∧ q.1 = a2.1) ∨ (q.1 = n - 1 ∧ p.1 = a2.1))
    (hfn1_edge : ∀ p q : Fin n, ((T (n - 1)).map fn1).Adj p q →
      (∃ hp : p.1 < n - 2, ∃ hq : q.1 < n - 2,
        (B'.map (f'' (n - 3))).Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩) ∨
      (p.1 = n - 2 ∧ q.1 = b1.1) ∨ (q.1 = n - 2 ∧ p.1 = b1.1) ∨
      (p.1 = n - 1 ∧ q.1 = b2.1) ∨ (q.1 = n - 1 ∧ p.1 = b2.1))
    {c2 : Fin (n - 2)} (hc2 : T (n - 2) = starGraph c2)
    {c3 : Fin (n - 3)} (hc3 : T (n - 3) = starGraph c3) :
    ∃ f : (k : ℕ) → Fin k → Fin n,
      (∀ k, 2 ≤ k → k ≤ n → Function.Injective (f k)) ∧
      ∀ k l, 2 ≤ k → k < l → l ≤ n →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
  let t1 : Fin n := ⟨n - 2, by omega⟩
  let t2 : Fin n := ⟨n - 1, by omega⟩
  have ht12 : t1 ≠ t2 := fun h => by
    have hv := congrArg (fun z : Fin n => z.1) h; change n - 2 = n - 1 at hv; omega
  let L3 : Finset (Fin n) :=
    (((Finset.univ.erase t2).erase t1).erase ⟨a1.1, by omega⟩).erase ⟨b1.1, by omega⟩
  have hL3_card : L3.card = (n - 3) - 1 := by
    dsimp only [L3]
    have hne_ab1 : (⟨b1.1, by omega⟩ : Fin n) ≠ ⟨a1.1, by omega⟩ := fun h =>
      hne1 (Fin.ext (congrArg (fun z : Fin n => z.1) h).symm)
    have hb1_t1 : (⟨b1.1, by omega⟩ : Fin n) ≠ t1 := fun h => by
      have hv := congrArg (fun z : Fin n => z.1) h; change b1.1 = n - 2 at hv; omega
    have hb1_t2 : (⟨b1.1, by omega⟩ : Fin n) ≠ t2 := fun h => by
      have hv := congrArg (fun z : Fin n => z.1) h; change b1.1 = n - 1 at hv; omega
    have ha1_t1 : (⟨a1.1, by omega⟩ : Fin n) ≠ t1 := fun h => by
      have hv := congrArg (fun z : Fin n => z.1) h; change a1.1 = n - 2 at hv; omega
    have ha1_t2 : (⟨a1.1, by omega⟩ : Fin n) ≠ t2 := fun h => by
      have hv := congrArg (fun z : Fin n => z.1) h; change a1.1 = n - 1 at hv; omega
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab1,
          Finset.mem_erase.mpr ⟨hb1_t1, Finset.mem_erase.mpr ⟨hb1_t2, Finset.mem_univ _⟩⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1_t1,
          Finset.mem_erase.mpr ⟨ha1_t2, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht12, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have ht1_not_L3 : t1 ∉ L3 := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
  have hL3_prop : ∀ z ∈ L3, z.1 < n - 2 ∧ z.1 ≠ a1.1 ∧ z.1 ≠ b1.1 := by
    intro z hz
    have h1 : z ≠ ⟨b1.1, by omega⟩ := (Finset.mem_erase.mp hz).1
    have h2 : z ≠ ⟨a1.1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have h3 : z ≠ t1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).1
    have h4 : z ≠ t2 :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2).1
    exact ⟨by
      have : z.1 ≠ n - 2 := fun hv => h3 (Fin.ext hv)
      have : z.1 ≠ n - 1 := fun hv => h4 (Fin.ext hv)
      omega, fun hv => h2 (Fin.ext hv), fun hv => h1 (Fin.ext hv)⟩
  obtain ⟨fn3, hfn3_inj, hfn3_edge⟩ := erdos743_s2_embed_star c3 t1 L3 ht1_not_L3 hL3_card
  let L2 : Finset (Fin n) :=
    ((Finset.univ.erase t2).erase ⟨a2.1, by omega⟩).erase ⟨b2.1, by omega⟩
  have hL2_card : L2.card = (n - 2) - 1 := by
    dsimp only [L2]
    have hne_ab2 : (⟨b2.1, by omega⟩ : Fin n) ≠ ⟨a2.1, by omega⟩ := fun h =>
      hne2 (Fin.ext (congrArg (fun z : Fin n => z.1) h).symm)
    have hb2_t2 : (⟨b2.1, by omega⟩ : Fin n) ≠ t2 := fun h => by
      have hv := congrArg (fun z : Fin n => z.1) h; change b2.1 = n - 1 at hv; omega
    have ha2_t2 : (⟨a2.1, by omega⟩ : Fin n) ≠ t2 := fun h => by
      have hv := congrArg (fun z : Fin n => z.1) h; change a2.1 = n - 1 at hv; omega
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab2,
          Finset.mem_erase.mpr ⟨hb2_t2, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha2_t2, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have ht2_not_L2 : t2 ∉ L2 := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
  have hL2_prop : ∀ z ∈ L2, z.1 < n - 1 ∧ z.1 ≠ a2.1 ∧ z.1 ≠ b2.1 := by
    intro z hz
    have h1 : z ≠ ⟨b2.1, by omega⟩ := (Finset.mem_erase.mp hz).1
    have h2 : z ≠ ⟨a2.1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have h3 : z ≠ t2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).1
    exact ⟨by have : z.1 ≠ n - 1 := fun hv => h3 (Fin.ext hv); omega,
      fun hv => h2 (Fin.ext hv), fun hv => h1 (Fin.ext hv)⟩
  obtain ⟨fn2, hfn2_inj, hfn2_edge⟩ := erdos743_s2_embed_star c2 t2 L2 ht2_not_L2 hL2_card
  have hdisj_32 : Disjoint ((T (n - 3)).map fn3).edgeSet ((T (n - 2)).map fn2).edgeSet := by
    rw [hc3, hc2]
    refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
    induction s using Sym2.ind with
    | _ p q =>
      rw [SimpleGraph.mem_edgeSet] at hs1 hs2
      rcases hfn3_edge p q hs1 with ⟨rfl, hql⟩ | ⟨rfl, hpl⟩
      · have h1 := (hL3_prop q hql).1
        rcases hfn2_edge t1 q hs2 with ⟨he, _⟩ | ⟨he, _⟩
        · have hv := congrArg (fun z : Fin n => z.1) he; change n - 2 = n - 1 at hv; omega
        · have hv := congrArg (fun z : Fin n => z.1) he; change q.1 = n - 1 at hv; omega
      · have h1 := (hL3_prop p hpl).1
        rcases hfn2_edge p t1 hs2 with ⟨he, _⟩ | ⟨he, _⟩
        · have hv := congrArg (fun z : Fin n => z.1) he; change p.1 = n - 1 at hv; omega
        · have hv := congrArg (fun z : Fin n => z.1) he; change n - 2 = n - 1 at hv; omega
  let f : (k : ℕ) → Fin k → Fin n := fun k =>
    if h0 : k = n then fun i => fn (Fin.cast h0 i)
    else if h1 : k = n - 1 then fun i => fn1 (Fin.cast h1 i)
    else if h2 : k = n - 2 then fun i => fn2 (Fin.cast h2 i)
    else if h3 : k = n - 3 then fun i => fn3 (Fin.cast h3 i)
    else fun i => ⟨(f'' k i).1, by omega⟩
  have hf_n : f n = fn := by funext i; dsimp only [f]; rw [dif_pos rfl]; rfl
  have hf_n1 : f (n - 1) = fn1 := by
    funext i; dsimp only [f]; rw [dif_neg (by omega), dif_pos rfl]; rfl
  have hf_n2 : f (n - 2) = fn2 := by
    funext i; dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl
  have hf_n3 : f (n - 3) = fn3 := by
    funext i; dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl
  have hf_lo : ∀ k, k ≤ n - 4 → f k = fun i => ⟨(f'' k i).1, by omega⟩ := fun k hk => by
    dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  refine ⟨f, ?_, ?_⟩
  · intro k hk2 hkn
    by_cases h0 : k = n
    · subst k; rw [hf_n]; exact hfn_inj
    · by_cases h1 : k = n - 1
      · subst k; rw [hf_n1]; exact hfn1_inj
      · by_cases h2 : k = n - 2
        · subst k; rw [hf_n2]; exact hfn2_inj
        · by_cases h3 : k = n - 3
          · subst k; rw [hf_n3]; exact hfn3_inj
          · rw [hf_lo k (by omega)]
            intro i j hij
            exact hf''_inj k hk2 (by omega) (Fin.ext (congrArg (fun z : Fin n => z.1) hij))
  · intro k l hk2 hkl hln
    by_cases hl0 : l = n
    · subst l; rw [hf_n]
      by_cases hk1 : k = n - 1
      · subst k; rw [hf_n1]
        exact erdos743_s2_case3_disj_two hn5 hne1 hne2 hf''_disj_AB hfn1_edge hfn_edge
      · by_cases hk2' : k = n - 2
        · subst k; rw [hf_n2, hc2]
          exact erdos743_s2_case3_disj_star hfn2_edge (by show n - 2 ≤ n - 1; omega)
            (fun z hz => by
              have ⟨h1, h2, _⟩ := hL2_prop z hz
              exact ⟨h1, fun he => by change n - 1 = n - 2 at he; omega, fun _ => h2⟩)
            hfn_edge
        · by_cases hk3 : k = n - 3
          · subst k; rw [hf_n3, hc3]
            exact erdos743_s2_case3_disj_star hfn3_edge (by show n - 2 ≤ n - 2; omega)
              (fun z hz => by
                have ⟨h1, h2, _⟩ := hL3_prop z hz
                exact ⟨h1, fun _ => h2, fun he => by change n - 2 = n - 1 at he; omega⟩)
              hfn_edge
          · rw [hf_lo k (by omega)]
            refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
            induction s using Sym2.ind with
            | _ p q =>
              rw [SimpleGraph.mem_edgeSet] at hs1 hs2
              obtain ⟨hp, hq, h1⟩ := erdos743_s2_lift_adj (by omega) hs1
              rcases hfn_edge p q hs2 with ⟨_, _, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact Set.disjoint_left.mp (hf''_disj_kA k hk2 (by omega))
                  (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T k).map (f'' k)).edgeSet by
                    rw [SimpleGraph.mem_edgeSet]; exact h1)
                  (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ (A'.map (f'' (n - 2))).edgeSet by
                    rw [SimpleGraph.mem_edgeSet]; exact h2)
              all_goals omega
    · by_cases hl1 : l = n - 1
      · subst l; rw [hf_n1]
        by_cases hk2' : k = n - 2
        · subst k; rw [hf_n2, hc2]
          exact erdos743_s2_case3_disj_star hfn2_edge (by show n - 2 ≤ n - 1; omega)
            (fun z hz => by
              have ⟨h1, _, h3⟩ := hL2_prop z hz
              exact ⟨h1, fun he => by change n - 1 = n - 2 at he; omega, fun _ => h3⟩)
            hfn1_edge
        · by_cases hk3 : k = n - 3
          · subst k; rw [hf_n3, hc3]
            exact erdos743_s2_case3_disj_star hfn3_edge (by show n - 2 ≤ n - 2; omega)
              (fun z hz => by
                have ⟨h1, _, h3⟩ := hL3_prop z hz
                exact ⟨h1, fun _ => h3, fun he => by change n - 2 = n - 1 at he; omega⟩)
              hfn1_edge
          · rw [hf_lo k (by omega)]
            refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
            induction s using Sym2.ind with
            | _ p q =>
              rw [SimpleGraph.mem_edgeSet] at hs1 hs2
              obtain ⟨hp, hq, h1⟩ := erdos743_s2_lift_adj (by omega) hs1
              rcases hfn1_edge p q hs2 with ⟨_, _, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact Set.disjoint_left.mp (hf''_disj_kB k hk2 (by omega))
                  (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T k).map (f'' k)).edgeSet by
                    rw [SimpleGraph.mem_edgeSet]; exact h1)
                  (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ (B'.map (f'' (n - 3))).edgeSet by
                    rw [SimpleGraph.mem_edgeSet]; exact h2)
              all_goals omega
      · by_cases hl2 : l = n - 2
        · subst l; rw [hf_n2]
          by_cases hk3 : k = n - 3
          · subst k; rw [hf_n3]; exact hdisj_32
          · rw [hf_lo k (by omega), hc2]
            refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
            induction s using Sym2.ind with
            | _ p q =>
              rw [SimpleGraph.mem_edgeSet] at hs1 hs2
              obtain ⟨hp, hq, _⟩ := erdos743_s2_lift_adj (by omega) hs1
              rcases hfn2_edge p q hs2 with ⟨he, _⟩ | ⟨he, _⟩
              · have hv := congrArg (fun z : Fin n => z.1) he; change p.1 = n - 1 at hv; omega
              · have hv := congrArg (fun z : Fin n => z.1) he; change q.1 = n - 1 at hv; omega
        · by_cases hl3 : l = n - 3
          · subst l; rw [hf_n3, hf_lo k (by omega), hc3]
            refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
            induction s using Sym2.ind with
            | _ p q =>
              rw [SimpleGraph.mem_edgeSet] at hs1 hs2
              obtain ⟨hp, hq, _⟩ := erdos743_s2_lift_adj (by omega) hs1
              rcases hfn3_edge p q hs2 with ⟨he, _⟩ | ⟨he, _⟩
              · have hv := congrArg (fun z : Fin n => z.1) he; change p.1 = n - 2 at hv; omega
              · have hv := congrArg (fun z : Fin n => z.1) he; change q.1 = n - 2 at hv; omega
          · rw [hf_lo k (by omega), hf_lo l (by omega)]
            refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
            induction s using Sym2.ind with
            | _ p q =>
              rw [SimpleGraph.mem_edgeSet] at hs1 hs2
              obtain ⟨hp, hq, h1⟩ := erdos743_s2_lift_adj (by omega) hs1
              obtain ⟨_, _, h2⟩ := erdos743_s2_lift_adj (by omega) hs2
              exact Set.disjoint_left.mp (hf''_disj_kl k l hk2 hkl (by omega))
                (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T k).map (f'' k)).edgeSet by
                  rw [SimpleGraph.mem_edgeSet]; exact h1)
                (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T l).map (f'' l)).edgeSet by
                  rw [SimpleGraph.mem_edgeSet]; exact h2)

private lemma erdos743_s2_peel_two_not_star {k k' : ℕ} (hk : 2 ≤ k) (hkk' : k' = k - 2)
    {T : SimpleGraph (Fin k)} (hT : T.IsTree) (hns : ¬ ∃ c : Fin k, T = starGraph c) :
    4 ≤ k ∧ ∃ (x₁ x₂ u₁ u₂ : Fin k)
      (e : Fin k' ≃ {w : Fin k // w ∈ (Finset.univ.erase x₁).erase x₂})
      (T' : SimpleGraph (Fin k')) (u₁' u₂' : Fin k'),
      (∀ w, T.Adj x₁ w → w = u₁) ∧ (∀ w, T.Adj x₂ w → w = u₂) ∧ x₁ ≠ x₂ ∧
      (∀ a b, T'.Adj a b ↔ T.Adj (e a).1 (e b).1) ∧
      (e u₁').1 = u₁ ∧ (e u₂').1 = u₂ ∧ u₁' ≠ u₂' ∧ T'.IsTree := by
  obtain ⟨h4, x₁, x₂, u₁, u₂, _, huniq1, _, huniq2,
    hx₁₂, hx₁u₁_ne, hx₁u₂, hx₂u₁, hx₂u₂_ne, hu₁₂⟩ :=
    erdos743_s2_two_leaves_of_not_star hk hT hns
  let S : Finset (Fin k) := (Finset.univ.erase x₁).erase x₂
  have hS_card : S.card = k' := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₁₂.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  obtain ⟨e, T', hT'_adj, hT'_tree⟩ :=
    erdos743_s2_restrict_leaves_isTree (by omega) hT hS_card
      (fun w hw => by
        by_cases h1 : w = x₁
        · subst w; exact ⟨u₁, huniq1⟩
        · by_cases h2 : w = x₂
          · subst w; exact ⟨u₂, huniq2⟩
          · exact (hw (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩)).elim)
  let u₁' : Fin k' := e.symm ⟨u₁, Finset.mem_erase.mpr
    ⟨hx₂u₁.symm, Finset.mem_erase.mpr ⟨hx₁u₁_ne.symm, Finset.mem_univ _⟩⟩⟩
  let u₂' : Fin k' := e.symm ⟨u₂, Finset.mem_erase.mpr
    ⟨hx₂u₂_ne.symm, Finset.mem_erase.mpr ⟨hx₁u₂.symm, Finset.mem_univ _⟩⟩⟩
  have hu₁' : (e u₁').1 = u₁ := congrArg Subtype.val (e.apply_symm_apply _)
  have hu₂' : (e u₂').1 = u₂ := congrArg Subtype.val (e.apply_symm_apply _)
  have hu'ne : u₁' ≠ u₂' := fun h => hu₁₂ (by rw [← hu₁', ← hu₂', h])
  exact ⟨h4, x₁, x₂, u₁, u₂, e, T', u₁', u₂', huniq1, huniq2, hx₁₂, hT'_adj, hu₁', hu₂', hu'ne, hT'_tree⟩

private lemma erdos743_s2_pair_disj {α : Type*} [DecidableEq α] {a₁ a₂ b₁ b₂ : α}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (a₁ ≠ b₁ ∧ a₂ ≠ b₂) ∨ (a₁ ≠ b₂ ∧ a₂ ≠ b₁) := by
  by_cases h1 : a₁ = b₁
  · right; exact ⟨fun h => hb (h1.symm.trans h), fun h => ha (h1.trans h.symm)⟩
  · by_cases h2 : a₂ = b₂
    · right; exact ⟨fun h => ha (h.trans h2.symm), fun h => hb (h.symm.trans h2)⟩
    · left; exact ⟨h1, h2⟩

private lemma erdos743_s2_case3 {n a b : ℕ} (h4n : 4 ≤ n)
    {T : (k : ℕ) → SimpleGraph (Fin k)}
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hab : ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c)
    (hTn_star : ¬ ∃ c : Fin n, T n = starGraph c)
    (hTn1_star : ¬ ∃ c : Fin (n - 1), T (n - 1) = starGraph c)
    (hih : ∀ (T'' : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ k ∈ Set.Icc 2 (n - 2), (T'' k).IsTree) →
      (∃ a' b' : ℕ, ∀ k ∈ Set.Icc 2 (n - 2), k ≠ a' → k ≠ b' →
        ∃ c : Fin k, T'' k = starGraph c) →
      ∃ f'' : (k : ℕ) → Fin k → Fin (n - 2),
        (∀ k, 2 ≤ k → k ≤ n - 2 → Function.Injective (f'' k)) ∧
        ∀ k l, 2 ≤ k → k < l → l ≤ n - 2 →
          Disjoint ((T'' k).map (f'' k)).edgeSet ((T'' l).map (f'' l)).edgeSet) :
    ∃ f : (k : ℕ) → Fin k → Fin n,
      (∀ k, 2 ≤ k → k ≤ n → Function.Injective (f k)) ∧
      ∀ k l, 2 ≤ k → k < l → l ≤ n →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
  obtain ⟨_, x₁, x₂, u₁, u₂, eA, A', u₁', u₂', huniqA1, huniqA2, hx₁₂,
    hA'_adj, hu₁', hu₂', hu'ne, hA'_tree⟩ :=
    erdos743_s2_peel_two_not_star (by omega) rfl (hT n ⟨by omega, le_rfl⟩) hTn_star
  obtain ⟨h4n1, y₁, y₂, v₁, v₂, eB, B', v₁', v₂', huniqB1, huniqB2, hy₁₂,
    hB'_adj, hv₁', hv₂', hv'ne, hB'_tree⟩ :=
    erdos743_s2_peel_two_not_star (k' := n - 3) (by omega) (by omega)
      (hT (n - 1) ⟨by omega, by omega⟩) hTn1_star
  have hn5 : 5 ≤ n := by omega
  have hn2_lt : n - 2 < n := by omega
  have hn1_lt : n - 1 < n := by omega
  have hn2_le_n1 : n - 2 ≤ n - 1 := by omega
  have hn2_le_n : n - 2 ≤ n := by omega
  have hn2_ne_n1 : n - 2 ≠ n - 1 := by omega
  have hn3_ge2 : 2 ≤ n - 3 := by omega
  have hn2_ge2 : 2 ≤ n - 2 := by omega
  have hn3_lt_n2 : n - 3 < n - 2 := by omega
  have hn3_le_n2 : n - 3 ≤ n - 2 := by omega
  have hn3_ne_n2 : n - 3 ≠ n - 2 := by omega
  have hk4 : ∀ k, k ≤ n - 4 →
      k < n - 3 ∧ k < n - 2 ∧ k ≤ n - 2 ∧ k ≠ n - 3 ∧ k ≠ n - 2 := fun k hk => by omega
  have hall_stars : ∀ k, 2 ≤ k → k ≤ n - 2 → ∃ c : Fin k, T k = starGraph c := by
    have hnab : n = a ∨ n = b := by
      by_contra h; push Not at h
      exact hTn_star (hab n ⟨by omega, le_rfl⟩ h.1 h.2)
    have hn1ab : n - 1 = a ∨ n - 1 = b := by
      by_contra h; push Not at h
      exact hTn1_star (hab (n - 1) ⟨by omega, by omega⟩ h.1 h.2)
    intro k hk2 hkle
    exact hab k ⟨hk2, by omega⟩ (by omega) (by omega)
  let T'' : (k : ℕ) → SimpleGraph (Fin k) := fun k =>
    if h1 : k = n - 2 then A'.comap (Fin.cast h1)
    else if h2 : k = n - 3 then B'.comap (Fin.cast h2)
    else T k
  have hT''_A : T'' (n - 2) = A' := by ext i j; dsimp only [T'']; rw [dif_pos rfl]; rfl
  have hT''_B : T'' (n - 3) = B' := by
    ext i j; dsimp only [T'']; rw [dif_neg hn3_ne_n2, dif_pos rfl]; rfl
  have hT''_lo : ∀ k, k ≠ n - 2 → k ≠ n - 3 → T'' k = T k := fun k h1 h2 => by
    dsimp only [T'']; rw [dif_neg h1, dif_neg h2]
  obtain ⟨f'', hf''_inj, hf''_disj⟩ := hih T''
    (fun k hk => by
      by_cases hk1 : k = n - 2
      · subst k; rw [hT''_A]; exact hA'_tree
      · by_cases hk2 : k = n - 3
        · subst k; rw [hT''_B]; exact hB'_tree
        · rw [hT''_lo k hk1 hk2]; exact hT k ⟨hk.1, hk.2.trans hn2_le_n⟩)
    ⟨n - 3, n - 2, fun k hk hne3 hne2 => by
      rw [hT''_lo k hne2 hne3]; exact hall_stars k hk.1 hk.2⟩
  have hfA_inj : Function.Injective (f'' (n - 2)) := hf''_inj (n - 2) hn2_ge2 le_rfl
  have hfB_inj : Function.Injective (f'' (n - 3)) := hf''_inj (n - 3) hn3_ge2 hn3_le_n2
  have hpair := erdos743_s2_pair_disj
    (fun h => hu'ne (hfA_inj h)) (fun h => hv'ne (hfB_inj h))
  let t1 : Fin n := ⟨n - 2, hn2_lt⟩
  let t2 : Fin n := ⟨n - 1, hn1_lt⟩
  have ht12 : t1 ≠ t2 := fun h => hn2_ne_n1 (congrArg (fun z : Fin n => z.1) h)
  obtain ⟨fn, hfn_inj, hfn_edge⟩ := erdos743_s2_extend_two
    huniqA1 huniqA2 hx₁₂ eA hA'_adj hu₁' hu₂' hfA_inj
    t1 t2 ht12 le_rfl hn2_le_n1 hn2_le_n
  obtain ⟨c2, hc2⟩ := hall_stars (n - 2) hn2_ge2 le_rfl
  obtain ⟨c3, hc3⟩ := hall_stars (n - 3) hn3_ge2 hn3_le_n2
  have hAB : Disjoint (B'.map (f'' (n - 3))).edgeSet (A'.map (f'' (n - 2))).edgeSet := by
    have h := hf''_disj (n - 3) (n - 2) hn3_ge2 hn3_lt_n2 le_rfl
    rwa [hT''_B, hT''_A] at h
  have hkA : ∀ k, 2 ≤ k → k ≤ n - 4 →
      Disjoint ((T k).map (f'' k)).edgeSet (A'.map (f'' (n - 2))).edgeSet :=
    fun k h1 h2 => by
      have h := hf''_disj k (n - 2) h1 (hk4 k h2).2.1 le_rfl
      rwa [hT''_lo k (hk4 k h2).2.2.2.2 (hk4 k h2).2.2.2.1, hT''_A] at h
  have hkB : ∀ k, 2 ≤ k → k ≤ n - 4 →
      Disjoint ((T k).map (f'' k)).edgeSet (B'.map (f'' (n - 3))).edgeSet :=
    fun k h1 h2 => by
      have h := hf''_disj k (n - 3) h1 (hk4 k h2).1 hn3_le_n2
      rwa [hT''_lo k (hk4 k h2).2.2.2.2 (hk4 k h2).2.2.2.1, hT''_B] at h
  have hkl : ∀ k l, 2 ≤ k → k < l → l ≤ n - 4 →
      Disjoint ((T k).map (f'' k)).edgeSet ((T l).map (f'' l)).edgeSet :=
    fun k l h1 h2 h3 => by
      have h := hf''_disj k l h1 h2 (hk4 l h3).2.2.1
      have hk_le : k ≤ n - 4 := le_trans (Nat.le_of_lt h2) h3
      rwa [hT''_lo k (hk4 k hk_le).2.2.2.2 (hk4 k hk_le).2.2.2.1,
        hT''_lo l (hk4 l h3).2.2.2.2 (hk4 l h3).2.2.2.1] at h
  rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · obtain ⟨fn1, hfn1_inj, hfn1_edge⟩ := erdos743_s2_extend_two
      huniqB1 huniqB2 hy₁₂ eB hB'_adj hv₁' hv₂' hfB_inj
      t1 t2 ht12 le_rfl hn2_le_n1 hn2_le_n
    exact erdos743_s2_case3_combine hn5 hf''_inj hAB hkA hkB hkl hfn_inj hfn1_inj
      hp1 hp2 hfn_edge hfn1_edge hc2 hc3
  · obtain ⟨fn1, hfn1_inj, hfn1_edge⟩ := erdos743_s2_extend_two
      huniqB1 huniqB2 hy₁₂ eB hB'_adj hv₁' hv₂' hfB_inj
      t2 t1 ht12.symm hn2_le_n1 le_rfl hn2_le_n
    refine erdos743_s2_case3_combine hn5 hf''_inj hAB hkA hkB hkl hfn_inj hfn1_inj
      hp1 hp2 hfn_edge (fun p q h => ?_) hc2 hc3
    rcases hfn1_edge p q h with h0 | h1 | h2 | h3 | h4
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h4))

private lemma erdos743_s2_main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (T : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
      (∃ a b : ℕ, ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c) →
      ∃ f : (k : ℕ) → Fin k → Fin n,
        (∀ k, 2 ≤ k → k ≤ n → Function.Injective (f k)) ∧
        ∀ k l, 2 ≤ k → k < l → l ≤ n →
          Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 T hT hstar
    by_cases hn2 : n < 2
    · exact ⟨fun _ _ => ⟨0, by omega⟩, fun _ _ _ => by omega, fun _ _ _ _ _ => by omega⟩
    obtain ⟨a, b, hab⟩ := hstar
    by_cases hTn_star : ∃ c : Fin n, T n = starGraph c
    · -- Case 1: `T n` is a star; center it at `n - 1` and recurse on `n - 1`.
      obtain ⟨c, hc⟩ := hTn_star
      obtain ⟨f', hf'_inj, hf'_disj⟩ := ih (n - 1) (by omega) (by omega) T
        (fun k ⟨h1, h2⟩ => hT k ⟨h1, by omega⟩)
        ⟨a, b, fun k ⟨h1, h2⟩ => hab k ⟨h1, by omega⟩⟩
      let top : Fin n := ⟨n - 1, by omega⟩
      let leaves : Finset (Fin n) := Finset.univ.erase top
      obtain ⟨fn, hfn_inj, hfn_edge⟩ := erdos743_s2_embed_star c top leaves
        (Finset.notMem_erase top _)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      let f : (k : ℕ) → Fin k → Fin n := fun k =>
        if h : k = n then fun i => fn (Fin.cast h i)
        else fun i => ⟨(f' k i).1, by omega⟩
      have hf_eq : f n = fn := by funext i; dsimp only [f]; rw [dif_pos rfl]; rfl
      have hf_ne : ∀ k, k ≠ n → f k = fun i => ⟨(f' k i).1, by omega⟩ := fun k hk => by
        dsimp only [f]; rw [dif_neg hk]
      refine ⟨f, ?_, ?_⟩
      · intro k hk2 hkn
        by_cases hkn' : k = n
        · subst hkn'; rw [hf_eq]; exact hfn_inj
        · rw [hf_ne k hkn']
          intro i j hij
          exact hf'_inj k hk2 (by omega) (Fin.ext (congrArg (fun z : Fin n => z.1) hij))
      · intro k l hk2 hkl hln
        have hk_ne : k ≠ n := by omega
        rw [hf_ne k hk_ne]
        by_cases hln' : l = n
        · subst l; rw [hf_eq, hc]
          refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
          induction s using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet] at hs1 hs2
            obtain ⟨hp, hq, _⟩ := erdos743_s2_lift_adj (by omega) hs1
            rcases hfn_edge p q hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · change n - 1 < n - 1 at hp; omega
            · change n - 1 < n - 1 at hq; omega
        · rw [hf_ne l hln']
          refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
          induction s using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet] at hs1 hs2
            obtain ⟨hp, hq, h1⟩ := erdos743_s2_lift_adj (by omega) hs1
            obtain ⟨_, _, h2⟩ := erdos743_s2_lift_adj (by omega) hs2
            exact Set.disjoint_left.mp (hf'_disj k l hk2 hkl (by omega))
              (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T k).map (f' k)).edgeSet by
                rw [SimpleGraph.mem_edgeSet]; exact h1)
              (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T l).map (f' l)).edgeSet by
                rw [SimpleGraph.mem_edgeSet]; exact h2)
    · -- `T n` is not a star, so `n ≥ 4`.
      have h4n := (erdos743_s2_two_leaves_of_not_star (by omega) (hT n ⟨by omega, le_rfl⟩) hTn_star).1
      by_cases hTn1_star : ∃ c : Fin (n - 1), T (n - 1) = starGraph c
      · -- Case 2: `T (n - 1)` is a star; peel one leaf from `T n` and recurse on `n - 1`.
        obtain ⟨c, hc⟩ := hTn1_star
        obtain ⟨x, u, hxu, huniq⟩ := erdos743_s2_exists_leaf (by omega) (hT n ⟨by omega, le_rfl⟩)
        have hScard : (Finset.univ.erase x).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
        obtain ⟨eA, A', hA'_adj, hA'_tree⟩ :=
          erdos743_s2_restrict_leaves_isTree (by omega) (hT n ⟨by omega, le_rfl⟩) hScard
            (fun w hw => by
              have hwx : w = x := by
                by_contra hne
                exact hw (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩)
              subst hwx; exact ⟨u, huniq⟩)
        let u' : Fin (n - 1) := eA.symm ⟨u, Finset.mem_erase.mpr ⟨hxu.ne.symm, Finset.mem_univ u⟩⟩
        have hu' : (eA u').1 = u := congrArg Subtype.val (eA.apply_symm_apply _)
        let T' : (k : ℕ) → SimpleGraph (Fin k) := fun k =>
          if h : k = n - 1 then A'.comap (Fin.cast h) else T k
        have hT'_eq : T' (n - 1) = A' := by
          ext i j; dsimp only [T']; rw [dif_pos rfl]; rfl
        have hT'_ne : ∀ k, k ≠ n - 1 → T' k = T k := fun k hk => by
          dsimp only [T']; rw [dif_neg hk]
        have hother : ∃ d : ℕ, ∀ k ∈ Set.Icc 2 (n - 1), k ≠ d → k ≠ n - 1 →
            ∃ c' : Fin k, T' k = starGraph c' := by
          have hnab : n = a ∨ n = b := by
            by_contra h; push Not at h
            exact hTn_star (hab n ⟨by omega, le_rfl⟩ h.1 h.2)
          rcases hnab with rfl | rfl
          · exact ⟨b, fun k ⟨h1, h2⟩ hkb hkn1 => by
              rw [hT'_ne k hkn1]; exact hab k ⟨h1, by omega⟩ (by omega) hkb⟩
          · exact ⟨a, fun k ⟨h1, h2⟩ hka hkn1 => by
              rw [hT'_ne k hkn1]; exact hab k ⟨h1, by omega⟩ hka (by omega)⟩
        obtain ⟨d, hd⟩ := hother
        obtain ⟨f', hf'_inj, hf'_disj⟩ := ih (n - 1) (by omega) (by omega) T'
          (fun k ⟨h1, h2⟩ => by
            by_cases hkn1 : k = n - 1
            · subst hkn1; rw [hT'_eq]; exact hA'_tree
            · rw [hT'_ne k hkn1]; exact hT k ⟨h1, by omega⟩)
          ⟨d, n - 1, hd⟩
        obtain ⟨fn, hfn_inj, hfn_edge⟩ := erdos743_s2_extend_one (show n - 1 < n by omega)
          huniq eA hA'_adj hu' (hf'_inj (n - 1) (by omega) le_rfl)
        let top : Fin n := ⟨n - 1, by omega⟩
        let forb : Fin n := ⟨(f' (n - 1) u').1, by omega⟩
        have hforb_ne : forb ≠ top := fun h => by
          have hv := congrArg (fun z : Fin n => z.1) h; dsimp only [forb, top] at hv; omega
        let leaves : Finset (Fin n) := (Finset.univ.erase top).erase forb
        have hleaves_card : leaves.card = (n - 1) - 1 := by
          dsimp only [leaves]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hforb_ne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        obtain ⟨fn1, hfn1_inj, hfn1_edge⟩ := erdos743_s2_embed_star c top leaves
          (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl) hleaves_card
        let f : (k : ℕ) → Fin k → Fin n := fun k =>
          if h1 : k = n then fun i => fn (Fin.cast h1 i)
          else if h2 : k = n - 1 then fun i => fn1 (Fin.cast h2 i)
          else fun i => ⟨(f' k i).1, by omega⟩
        have hf_n : f n = fn := by funext i; dsimp only [f]; rw [dif_pos rfl]; rfl
        have hf_n1 : f (n - 1) = fn1 := by
          funext i; dsimp only [f]; rw [dif_neg (by omega), dif_pos rfl]; rfl
        have hf_lo : ∀ k, k ≠ n → k ≠ n - 1 → f k = fun i => ⟨(f' k i).1, by omega⟩ :=
          fun k h1 h2 => by dsimp only [f]; rw [dif_neg h1, dif_neg h2]
        refine ⟨f, ?_, ?_⟩
        · intro k hk2 hkn
          by_cases h1 : k = n
          · subst h1; rw [hf_n]; exact hfn_inj
          · by_cases h2 : k = n - 1
            · subst h2; rw [hf_n1]; exact hfn1_inj
            · rw [hf_lo k h1 h2]
              intro i j hij
              exact hf'_inj k hk2 (by omega) (Fin.ext (congrArg (fun z : Fin n => z.1) hij))
        · intro k l hk2 hkl hln
          by_cases hln' : l = n
          · subst l; rw [hf_n]
            by_cases hkn1 : k = n - 1
            · subst hkn1; rw [hf_n1, hc]
              refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
              induction s using Sym2.ind with
              | _ p q =>
                rw [SimpleGraph.mem_edgeSet] at hs1 hs2
                rcases hfn1_edge p q hs1 with ⟨rfl, hql⟩ | ⟨rfl, hpl⟩
                · have hq_ne : q ≠ forb := (Finset.mem_erase.mp hql).1
                  rcases hfn_edge top q hs2 with ⟨hp, _, _⟩ | ⟨_, hq⟩ | ⟨hq, _⟩
                  · dsimp only [top] at hp; omega
                  · exact hq_ne (Fin.ext hq)
                  · have := (Finset.mem_erase.mp (Finset.mem_erase.mp hql).2).1
                    exact this (Fin.ext hq)
                · have hp_ne : p ≠ forb := (Finset.mem_erase.mp hpl).1
                  rcases hfn_edge p top hs2 with ⟨_, hq, _⟩ | ⟨hp, _⟩ | ⟨_, hp⟩
                  · dsimp only [top] at hq; omega
                  · have := (Finset.mem_erase.mp (Finset.mem_erase.mp hpl).2).1
                    exact this (Fin.ext hp)
                  · exact hp_ne (Fin.ext hp)
            · rw [hf_lo k (by omega) hkn1]
              refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
              induction s using Sym2.ind with
              | _ p q =>
                rw [SimpleGraph.mem_edgeSet] at hs1 hs2
                obtain ⟨hp, hq, h1⟩ := erdos743_s2_lift_adj (by omega) hs1
                rcases hfn_edge p q hs2 with ⟨_, _, h2⟩ | ⟨hpm, _⟩ | ⟨hqm, _⟩
                · have hd := hf'_disj k (n - 1) hk2 (by omega) le_rfl
                  rw [hT'_ne k hkn1, hT'_eq] at hd
                  exact Set.disjoint_left.mp hd
                    (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T k).map (f' k)).edgeSet by
                      rw [SimpleGraph.mem_edgeSet]; exact h1)
                    (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ (A'.map (f' (n - 1))).edgeSet by
                      rw [SimpleGraph.mem_edgeSet]; exact h2)
                · omega
                · omega
          · by_cases hln1 : l = n - 1
            · subst hln1; rw [hf_n1, hc, hf_lo k (by omega) (by omega)]
              refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
              induction s using Sym2.ind with
              | _ p q =>
                rw [SimpleGraph.mem_edgeSet] at hs1 hs2
                obtain ⟨hp, hq, _⟩ := erdos743_s2_lift_adj (by omega) hs1
                rcases hfn1_edge p q hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · change n - 1 < n - 1 at hp; omega
                · change n - 1 < n - 1 at hq; omega
            · rw [hf_lo k (by omega) (by omega), hf_lo l hln' hln1]
              refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
              induction s using Sym2.ind with
              | _ p q =>
                rw [SimpleGraph.mem_edgeSet] at hs1 hs2
                obtain ⟨hp, hq, h1⟩ := erdos743_s2_lift_adj (by omega) hs1
                obtain ⟨_, _, h2⟩ := erdos743_s2_lift_adj (by omega) hs2
                have hd := hf'_disj k l hk2 hkl (by omega)
                rw [hT'_ne k (by omega), hT'_ne l hln1] at hd
                exact Set.disjoint_left.mp hd
                  (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T k).map (f' k)).edgeSet by
                    rw [SimpleGraph.mem_edgeSet]; exact h1)
                  (show s(⟨p.1, hp⟩, ⟨q.1, hq⟩) ∈ ((T l).map (f' l)).edgeSet by
                    rw [SimpleGraph.mem_edgeSet]; exact h2)
      · exact erdos743_s2_case3 h4n hT hab hTn_star hTn1_star (ih (n - 2) (by omega) (by omega))
theorem erdos_743.variants.all_but_two_stars (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hstar : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c) :
    IsPacking n (Set.Icc 2 n) T := by
  by_cases hn0 : n = 0
  · refine ⟨fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega),
      fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega),
      fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega)⟩
  obtain ⟨f, hf_inj, hf_disj⟩ := erdos743_s2_main n (by omega) T hT hstar
  exact ⟨fun k => f k.1, fun k => hf_inj k.1 k.2.1 k.2.2,
    fun k l hkl => hf_disj k.1 l.1 k.2.1 hkl l.2.2⟩

end OpenProofs.Erdos743
