import FormalConjectures.WrittenOnTheWallII.GraphConjecture314

/-!
# `WrittenOnTheWallII.GraphConjecture314.conjecture314`

Upstream: `WrittenOnTheWallII.GraphConjecture314.conjecture314` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture314.lean` line 81.
Proof idea: Let `G` be a finite nontrivial connected `K_3`-free graph with
`largestInducedPathSize G ≤ 4`.
- First construct the 5-vertex path graph `wow314_P5` on `Fin 5` (proved to be a tree with
  all degrees `≤ 2`) and transport it across an isomorphism to rule out any induced `P_5` in `G`.
- Deduce that `G` is induced-`2K_2`-free: for any two non-adjacent edges, choose endpoints `(x, y)`
  at minimum distance `m ≥ 2` and a geodesic `u_0, ..., u_m` from `x` to `y`; triangle-freeness
  and minimality of `m` make `(x', x, u_1, y, y')` (when `m = 2`) or `(x', x, u_1, u_2, u_3)`
  (when `m ≥ 3`) an induced `P_5`.
- For any minimal total dominating set `S`, each `x ∈ S` has a private open neighbor `p x`
  adjacent to `x` and no other element of `S`. From `2K_2`-freeness: distinct nonadjacent
  `x, y ∈ S` have `G.Adj (p x) (p y)`, and every edge in `S` dominates all of `S`.
  1. `2 ≤ S.card`: some vertex exists (`Nontrivial α`), has a neighbor `w ∈ S`, which has a
     distinct neighbor `u ∈ S`.
  2. `S.card ≤ 3`: given four distinct vertices `a, b, c, d ∈ S` with `a ~ b`, both `c` and `d`
     have a unique neighbor in `{a, b}`. If they share that neighbor we get an independent triple
     in `S` whose private neighbors form a triangle; otherwise `{a, b, c, d}` induces a `C_4`,
     and `2K_2`-freeness yields adjacent private neighbors for opposite pairs and nonadjacent
     private neighbors for adjacent pairs, producing a final `2K_2` among the private neighbors.
  3. Sizes `2` and `3` cannot coexist: a size-2 total dominating set `{u, v}` forces every vertex
     to be adjacent to `u` or `v`, while a size-3 minimal total dominating set contains a `P_3`
     `x - m - y` whose endpoints satisfy `p x ~ p y`, forcing a triangle with `u` or `v`.
Hence every minimal total dominating set has the same cardinality.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture314

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture314

private def wow314_P5 : SimpleGraph (Fin 5) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private instance : DecidableRel wow314_P5.Adj := fun i j => by
  change Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  infer_instance

private lemma wow314_P5_deg_le : ∀ i : Fin 5, wow314_P5.degree i ≤ 2 := by
  decide

private lemma wow314_P5_walk_ge {k : ℕ} :
    ∀ {a b : Fin 5} (q : wow314_P5.Walk a b),
      (∀ x y : Fin 5, s(x, y) ∈ q.edges → ¬ (x.val = k ∧ y.val = k + 1)) →
      k + 1 ≤ a.val → k + 1 ≤ b.val := by
  intro a b q
  induction q with
  | nil => intro _ ha; exact ha
  | @cons x y z hxy r ih =>
    intro hno hx
    have hmem : s(y, x) ∈ (SimpleGraph.Walk.cons hxy r).edges := by
      rw [Sym2.eq_swap]
      exact List.Mem.head _
    have hy : k + 1 ≤ y.val := by
      rcases hxy with h | h
      · omega
      · by_contra hlt
        exact hno y x hmem ⟨by omega, by omega⟩
    exact ih (fun u v huv => hno u v (List.mem_cons_of_mem _ huv)) hy

private lemma wow314_P5_walk_le {k : ℕ} :
    ∀ {a b : Fin 5} (q : wow314_P5.Walk a b),
      (∀ x y : Fin 5, s(x, y) ∈ q.edges → ¬ (x.val = k ∧ y.val = k + 1)) →
      a.val ≤ k → b.val ≤ k := by
  intro a b q
  induction q with
  | nil => intro _ ha; exact ha
  | @cons x y z hxy r ih =>
    intro hno hx
    have hmem : s(x, y) ∈ (SimpleGraph.Walk.cons hxy r).edges := List.Mem.head _
    have hy : y.val ≤ k := by
      rcases hxy with h | h
      · by_contra hlt
        exact hno x y hmem ⟨by omega, by omega⟩
      · omega
    exact ih (fun u v huv => hno u v (List.mem_cons_of_mem _ huv)) hy

private lemma wow314_P5_isTree : wow314_P5.IsTree := by
  refine ⟨SimpleGraph.Connected.mk fun i j => ?_, ?_⟩
  · have h0 : ∀ x : Fin 5, wow314_P5.Reachable 0 x := by
      have e01 : wow314_P5.Reachable 0 1 :=
        SimpleGraph.Adj.reachable (show wow314_P5.Adj 0 1 from Or.inl rfl)
      have e12 : wow314_P5.Reachable 1 2 :=
        SimpleGraph.Adj.reachable (show wow314_P5.Adj 1 2 from Or.inl rfl)
      have e23 : wow314_P5.Reachable 2 3 :=
        SimpleGraph.Adj.reachable (show wow314_P5.Adj 2 3 from Or.inl rfl)
      have e34 : wow314_P5.Reachable 3 4 :=
        SimpleGraph.Adj.reachable (show wow314_P5.Adj 3 4 from Or.inl rfl)
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact e01
      · exact e01.trans e12
      · exact (e01.trans e12).trans e23
      · exact ((e01.trans e12).trans e23).trans e34
    exact (h0 i).symm.trans (h0 j)
  · intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hvb r =>
      have hnotmem : s(v, b) ∉ r.edges := (List.nodup_cons.mp hc.edges_nodup).1
      rcases hvb with h | h
      · have hge := wow314_P5_walk_ge (k := v.val) r (fun x y hxy ⟨hx, hy⟩ => by
          have hxv : x = v := Fin.ext hx
          have hyb : y = b := Fin.ext (hy.trans h)
          subst hxv hyb
          exact hnotmem hxy) (by omega)
        omega
      · have hle := wow314_P5_walk_le (k := b.val) r (fun x y hxy ⟨hx, hy⟩ => by
          have hxb : x = b := Fin.ext hx
          have hyv : y = v := Fin.ext (hy.trans h)
          subst hxb hyv
          rw [Sym2.eq_swap] at hxy
          exact hnotmem hxy) (by omega)
        omega

private lemma wow314_no_induced_P5 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4)
    {v₀ v₁ v₂ v₃ v₄ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃) (hne24 : v₂ ≠ v₄) (hne04 : v₀ ≠ v₄)
    (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄) (hn14 : ¬ G.Adj v₁ v₄) : False := by
  have hn02 : ¬ G.Adj v₀ v₂ := fun h => hTriFree v₀ v₁ v₂ h01 h12 h.symm
  have hn13 : ¬ G.Adj v₁ v₃ := fun h => hTriFree v₁ v₂ v₃ h12 h23 h.symm
  have hn24 : ¬ G.Adj v₂ v₄ := fun h => hTriFree v₂ v₃ v₄ h23 h34 h.symm
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  have hne03 : v₀ ≠ v₃ := fun h => hn13 (h ▸ h01.symm)
  have hne14 : v₁ ≠ v₄ := fun h => hn24 (h ▸ h12.symm)
  let s : Finset α := {v₀, v₁, v₂, v₃, v₄}
  have hs_card : s.card = 5 := by
    dsimp only [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair hne34]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne23, hne24⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13, hne14⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne01, hne02, hne03, hne04⟩
  let g : Fin 5 → α := fun i =>
    match i.val with
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
    | _ => v₄
  have hg_mem : ∀ i : Fin 5, g i ∈ (s : Set α) := by
    intro i; fin_cases i
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self v₀ _)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self v₁ _))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self v₂ _)))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v₃ _))))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₄)))))
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij (by assumption)
      | exact absurd hij.symm (by assumption)
  let f : Fin 5 → ↥(s : Set α) := fun i => ⟨g i, hg_mem i⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ h => hg_inj (congrArg (fun x : ↥(s : Set α) => x.1) h),
     fun ⟨w, hw⟩ => by
       simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
       rcases hw with rfl | rfl | rfl | rfl | rfl
       · exact ⟨0, rfl⟩
       · exact ⟨1, rfl⟩
       · exact ⟨2, rfl⟩
       · exact ⟨3, rfl⟩
       · exact ⟨4, rfl⟩⟩
  let iso : wow314_P5 ≃g G.induce (s : Set α) :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := by
        intro i j
        change G.Adj (g i) (g j) ↔ wow314_P5.Adj i j
        fin_cases i <;> fin_cases j <;>
          first
          | exact ⟨fun h => absurd rfl h.ne, fun h => absurd h (by decide)⟩
          | exact ⟨fun _ => by decide, fun _ => by assumption⟩
          | exact ⟨fun _ => by decide, fun _ => SimpleGraph.Adj.symm (by assumption)⟩
          | exact ⟨fun h => absurd h (by assumption), fun h => absurd h (by decide)⟩
          | exact ⟨fun h => absurd h.symm (by assumption), fun h => absurd h (by decide)⟩ }
  have htree : (G.induce (s : Set α)).IsTree := iso.isTree_iff.mp wow314_P5_isTree
  have hdeg : ∀ w : ↥(s : Set α), (G.induce (s : Set α)).degree w ≤ 2 := by
    intro w
    let i : Fin 5 := iso.symm w
    have hwi : iso i = w := iso.apply_symm_apply w
    have heqv : ↥((G.induce (s : Set α)).neighborSet w) ≃ ↥(wow314_P5.neighborSet i) :=
      { toFun := fun u => ⟨iso.symm u.1, by
          change wow314_P5.Adj i (iso.symm u.1)
          rw [← iso.map_rel_iff, hwi, iso.apply_symm_apply]
          exact u.2⟩
        invFun := fun j => ⟨iso j.1, by
          change (G.induce (s : Set α)).Adj w (iso j.1)
          rw [← hwi, iso.map_rel_iff]
          exact j.2⟩
        left_inv := fun u => Subtype.ext (iso.apply_symm_apply u.1)
        right_inv := fun j => Subtype.ext (iso.symm_apply_apply j.1) }
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr heqv,
      SimpleGraph.card_neighborSet_eq_degree]
    exact wow314_P5_deg_le i
  have hle5 : 5 ≤ largestInducedPathSize G := by
    change 5 ≤ sSup { n | ∃ t : Finset α,
      t.card = n ∧ (G.induce (t : Set α)).IsTree ∧
      ∀ v : (t : Set α), (G.induce (t : Set α)).degree v ≤ 2 }
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, ht, _, _⟩ => ht ▸ Finset.card_le_univ t⟩
    · exact ⟨s, hs_card, htree, hdeg⟩
  omega

private lemma wow314_walk_seq {α : Type*} {G : SimpleGraph α} :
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

private lemma wow314_seq_dist_le {α : Type*} {G : SimpleGraph α}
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

private lemma wow314_exists_geodesic {α : Type*} {G : SimpleGraph α}
    (hG : G.Connected) (u v : α) :
    ∃ x : ℕ → α, x 0 = u ∧ x (G.dist u v) = v ∧
      (∀ i < G.dist u v, G.Adj (x i) (x (i + 1))) ∧
      (∀ i ≤ G.dist u v, G.dist u (x i) = i) ∧
      (∀ i ≤ G.dist u v, G.dist (x i) v = G.dist u v - i) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨x, hx0, hxl, hxadj⟩ := wow314_walk_seq p
  rw [hp] at hxl hxadj
  have hle : ∀ i j, i ≤ j → j ≤ G.dist u v → G.dist (x i) (x j) ≤ j - i := by
    intro i j hij hj
    have h := wow314_seq_dist_le x (G.dist u v) hxadj (j - i) i (by omega)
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

private lemma wow314_no_2K2_min {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4)
    {x x' y y' : α}
    (hxx' : G.Adj x x') (hyy' : G.Adj y y')
    (hxy : ¬ G.Adj x y) (hxy' : ¬ G.Adj x y') (hx'y : ¬ G.Adj x' y) (hx'y' : ¬ G.Adj x' y')
    (hm1 : G.dist x y ≤ G.dist x y') (hm2 : G.dist x y ≤ G.dist x' y) : False := by
  have hne_xy : x ≠ y := fun h => hxy' (h ▸ hyy')
  have hne_x'y' : x' ≠ y' := fun h => hx'y (h ▸ hyy'.symm)
  let m : ℕ := G.dist x y
  have hm_ge : 2 ≤ m := hG.one_lt_dist_of_ne_of_not_adj hne_xy hxy
  obtain ⟨u, hu0, hum, huadj, hudx, hudy⟩ := wow314_exists_geodesic hG x y
  have hx'_ne : ∀ i, 1 ≤ i → i ≤ m → x' ≠ u i := by
    intro i h1 h2 heq
    have := hudy i h2
    rw [← heq] at this
    omega
  have hx'_nadj : ∀ i, 2 ≤ i → i ≤ m → ¬ G.Adj x' (u i) := by
    intro i h2 hi hadj
    have htri : G.dist x' y ≤ G.dist x' (u i) + G.dist (u i) y := hG.dist_triangle
    have h1 : G.dist x' (u i) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hdi : G.dist (u i) y = m - i := hudy i hi
    omega
  have hx_u1 : G.Adj x (u 1) := by
    have := huadj 0 (by omega)
    rwa [hu0] at this
  by_cases hm2eq : m = 2
  · have hu1_y : G.Adj (u 1) y := by
      have := huadj 1 (by omega)
      have h2 : u 2 = y := hm2eq ▸ hum
      rwa [show 1 + 1 = 2 by omega, h2] at this
    have hu1_ne_y' : u 1 ≠ y' := by
      intro heq
      have h1 : G.dist x (u 1) = 1 := hudx 1 (by omega)
      rw [heq] at h1
      omega
    exact wow314_no_induced_P5 G hTriFree hPath
      hxx'.symm hx_u1 hu1_y hyy'
      (hx'_ne 1 (by omega) (by omega)) hne_xy hu1_ne_y' hne_x'y'
      hx'y hx'y' hxy'
  · have hm3 : 3 ≤ m := by omega
    have hu12 : G.Adj (u 1) (u 2) := huadj 1 (by omega)
    have hu23 : G.Adj (u 2) (u 3) := huadj 2 (by omega)
    have hne_xu2 : x ≠ u 2 := fun h => by
      have := hudx 2 (by omega); rw [← h, SimpleGraph.dist_self] at this; omega
    have hne_u13 : u 1 ≠ u 3 := fun h => by
      have h1 := hudx 1 (by omega); have h3 := hudx 3 (by omega); rw [h] at h1; omega
    have hn_xu3 : ¬ G.Adj x (u 3) := fun h => by
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
      have h3 := hudx 3 (by omega)
      omega
    exact wow314_no_induced_P5 G hTriFree hPath
      hxx'.symm hx_u1 hu12 hu23
      (hx'_ne 1 (by omega) (by omega)) hne_xu2 hne_u13 (hx'_ne 3 (by omega) (by omega))
      (hx'_nadj 2 (by omega) (by omega)) (hx'_nadj 3 (by omega) (by omega)) hn_xu3

private lemma wow314_no_2K2 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4)
    {u₁ v₁ u₂ v₂ : α}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂)
    (h11 : ¬ G.Adj u₁ u₂) (h12 : ¬ G.Adj u₁ v₂)
    (h21 : ¬ G.Adj v₁ u₂) (h22 : ¬ G.Adj v₁ v₂) : False := by
  let P : Finset (α × α) := {(u₁, u₂), (u₁, v₂), (v₁, u₂), (v₁, v₂)}
  have hPne : P.Nonempty := ⟨(u₁, u₂), Finset.mem_insert_self _ _⟩
  obtain ⟨⟨x, y⟩, hxyP, hmin⟩ := Finset.exists_min_image P (fun p => G.dist p.1 p.2) hPne
  have hm11 : G.dist x y ≤ G.dist u₁ u₂ := hmin (u₁, u₂) (by simp [P])
  have hm12 : G.dist x y ≤ G.dist u₁ v₂ := hmin (u₁, v₂) (by simp [P])
  have hm21 : G.dist x y ≤ G.dist v₁ u₂ := hmin (v₁, u₂) (by simp [P])
  have hm22 : G.dist x y ≤ G.dist v₁ v₂ := hmin (v₁, v₂) (by simp [P])
  simp only [P, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxyP
  rcases hxyP with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy] at hm12 hm21
    exact wow314_no_2K2_min G hG hTriFree hPath h1 h2 h11 h12 h21 h22 hm12 hm21
  · rw [hx, hy] at hm11 hm22
    exact wow314_no_2K2_min G hG hTriFree hPath h1 h2.symm h12 h11 h22 h21 hm11 hm22
  · rw [hx, hy] at hm22 hm11
    exact wow314_no_2K2_min G hG hTriFree hPath h1.symm h2 h21 h22 h11 h12 hm22 hm11
  · rw [hx, hy] at hm21 hm12
    exact wow314_no_2K2_min G hG hTriFree hPath h1.symm h2.symm h22 h21 h12 h11 hm21 hm12

private lemma wow314_priv {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {S : Finset α}
    (hS : IsMinimalTotalDominatingSet G S) {x : α} (hx : x ∈ S) :
    ∃ p : α, G.Adj p x ∧ ∀ y ∈ S, G.Adj p y → y = x := by
  have hnot := hS.2 (S.erase x) (Finset.erase_ssubset hx)
  dsimp only [IsTotalDominatingSet] at hnot
  push Not at hnot
  obtain ⟨p, hp⟩ := hnot
  obtain ⟨w, hwS, hpw⟩ := hS.1 p
  have hwx : w = x := by
    by_contra hne
    exact hp w (Finset.mem_erase.mpr ⟨hne, hwS⟩) hpw
  subst hwx
  refine ⟨p, hpw, fun y hyS hpy => ?_⟩
  by_contra hne
  exact hp y (Finset.mem_erase.mpr ⟨hne, hyS⟩) hpy

private lemma wow314_priv_adj {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4)
    {S : Finset α} {x y px py : α}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hpx : G.Adj px x) (hpx_p : ∀ z ∈ S, G.Adj px z → z = x)
    (hpy : G.Adj py y) (hpy_p : ∀ z ∈ S, G.Adj py z → z = y)
    (hnadj : ¬ G.Adj x y) : G.Adj px py := by
  by_contra hnp
  exact wow314_no_2K2 G hG hTriFree hPath hpx.symm hpy.symm hnadj
    (fun h => hne (hpy_p x hx h.symm))
    (fun h => hne.symm (hpx_p y hy h)) hnp

private lemma wow314_card_ge_two {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {S : Finset α}
    (hS : IsMinimalTotalDominatingSet G S) : 2 ≤ S.card := by
  obtain ⟨v, _⟩ := exists_pair_ne α
  obtain ⟨w, hw, _⟩ := hS.1 v
  obtain ⟨u, hu, hwu⟩ := hS.1 w
  have hsub : ({w, u} : Finset α) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hw
    · rw [Finset.mem_singleton.mp hz']; exact hu
  exact (Finset.card_pair hwu.ne) ▸ Finset.card_le_card hsub

private lemma wow314_no_C4_in_minTDS {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4)
    {S : Finset α} (hS : IsMinimalTotalDominatingSet G S)
    {x y z w : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hxy_a : G.Adj x y) (hyw_a : G.Adj y w) (hwz_a : G.Adj w z) (hzx_a : G.Adj z x) : False := by
  have hxw_n : ¬ G.Adj x w := fun h => hTriFree x y w hxy_a hyw_a h.symm
  have hyz_n : ¬ G.Adj y z := fun h => hTriFree y x z hxy_a.symm hzx_a.symm h.symm
  obtain ⟨px, hpx_a, hpx_p⟩ := wow314_priv G hS hx
  obtain ⟨py, hpy_a, hpy_p⟩ := wow314_priv G hS hy
  obtain ⟨pz, hpz_a, hpz_p⟩ := wow314_priv G hS hz
  obtain ⟨pw, hpw_a, hpw_p⟩ := wow314_priv G hS hw
  have hpxw : G.Adj px pw :=
    wow314_priv_adj G hG hTriFree hPath hx hw hxw hpx_a hpx_p hpw_a hpw_p hxw_n
  have hpyz : G.Adj py pz :=
    wow314_priv_adj G hG hTriFree hPath hy hz hyz hpy_a hpy_p hpz_a hpz_p hyz_n
  have hnp_xy : ¬ G.Adj px py := fun h =>
    wow314_no_2K2 G hG hTriFree hPath h hwz_a.symm
      (fun e => hxz (hpx_p z hz e).symm) (fun e => hxw (hpx_p w hw e).symm)
      (fun e => hyz (hpy_p z hz e).symm) (fun e => hyw (hpy_p w hw e).symm)
  have hnp_xz : ¬ G.Adj px pz := fun h =>
    wow314_no_2K2 G hG hTriFree hPath h hyw_a
      (fun e => hxy (hpx_p y hy e).symm) (fun e => hxw (hpx_p w hw e).symm)
      (fun e => hyz.symm (hpz_p y hy e).symm) (fun e => hzw (hpz_p w hw e).symm)
  have hnp_wy : ¬ G.Adj pw py := fun h =>
    wow314_no_2K2 G hG hTriFree hPath h hzx_a
      (fun e => hzw.symm (hpw_p z hz e).symm) (fun e => hxw.symm (hpw_p x hx e).symm)
      (fun e => hyz (hpy_p z hz e).symm) (fun e => hxy.symm (hpy_p x hx e).symm)
  have hnp_wz : ¬ G.Adj pw pz := fun h =>
    wow314_no_2K2 G hG hTriFree hPath h hxy_a
      (fun e => hxw.symm (hpw_p x hx e).symm) (fun e => hyw.symm (hpw_p y hy e).symm)
      (fun e => hxz.symm (hpz_p x hx e).symm) (fun e => hyz.symm (hpz_p y hy e).symm)
  exact wow314_no_2K2 G hG hTriFree hPath hpxw hpyz hnp_xy hnp_xz hnp_wy hnp_wz

private lemma wow314_card_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4)
    {S : Finset α} (hS : IsMinimalTotalDominatingSet G S) : S.card ≤ 3 := by
  by_contra hlt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb, hab⟩ := hS.1 a
  have hab_ne : a ≠ b := hab.ne
  let S' : Finset α := (S.erase a).erase b
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hb⟩
  have hS'_card : S'.card = S.card - 2 := by
    dsimp only [S']
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
  obtain ⟨d, hd''⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hc']; omega : 0 < (S'.erase c).card)
  have hcb_ne : c ≠ b := (Finset.mem_erase.mp hc').1
  have hca_ne : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
  have hc : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
  have hdc_ne : d ≠ c := (Finset.mem_erase.mp hd'').1
  have hd' : d ∈ S' := (Finset.mem_erase.mp hd'').2
  have hdb_ne : d ≠ b := (Finset.mem_erase.mp hd').1
  have hda_ne : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd').2).1
  have hd : d ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hd').2).2
  have hedge_dom : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      ∀ z ∈ S, z ≠ x → z ≠ y → G.Adj z x ∨ G.Adj z y := by
    intro x hx y hy hxy z hz hzx hzy
    obtain ⟨pz, hpz_a, hpz_p⟩ := wow314_priv G hS hz
    by_contra hno
    push Not at hno
    exact wow314_no_2K2 G hG hTriFree hPath hxy hpz_a.symm
      (fun h => hno.1 h.symm) (fun h => hzx.symm (hpz_p x hx h.symm))
      (fun h => hno.2 h.symm) (fun h => hzy.symm (hpz_p y hy h.symm))
  have hind3 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → x ≠ z → y ≠ z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False := by
    intro x hx y hy z hz hxy hxz hyz h1 h2 h3
    obtain ⟨px, hpx_a, hpx_p⟩ := wow314_priv G hS hx
    obtain ⟨py, hpy_a, hpy_p⟩ := wow314_priv G hS hy
    obtain ⟨pz, hpz_a, hpz_p⟩ := wow314_priv G hS hz
    exact hTriFree px py pz
      (wow314_priv_adj G hG hTriFree hPath hx hy hxy hpx_a hpx_p hpy_a hpy_p h1)
      (wow314_priv_adj G hG hTriFree hPath hy hz hyz hpy_a hpy_p hpz_a hpz_p h3)
      (wow314_priv_adj G hG hTriFree hPath hz hx hxz.symm hpz_a hpz_p hpx_a hpx_p
        (fun h => h2 h.symm))
  rcases hedge_dom a ha b hb hab c hc hca_ne hcb_ne with hca | hcb <;>
    rcases hedge_dom a ha b hb hab d hd hda_ne hdb_ne with hda | hdb
  · exact hind3 b hb c hc d hd hcb_ne.symm hdb_ne.symm hdc_ne.symm
      (fun h => hTriFree a b c hab h hca)
      (fun h => hTriFree a b d hab h hda)
      (fun h => hTriFree a c d hca.symm h hda)
  · have hda_n : ¬ G.Adj d a := fun h => hTriFree a b d hab hdb.symm h
    have hdc : G.Adj d c :=
      (hedge_dom a ha c hc hca.symm d hd hda_ne hdc_ne).resolve_left hda_n
    exact wow314_no_C4_in_minTDS G hG hTriFree hPath hS ha hb hc hd
      hab_ne hca_ne.symm hda_ne.symm hcb_ne.symm hdb_ne.symm hdc_ne.symm
      hab hdb.symm hdc hca
  · have hca_n : ¬ G.Adj c a := fun h => hTriFree a b c hab hcb.symm h
    have hcd : G.Adj c d :=
      (hedge_dom a ha d hd hda.symm c hc hca_ne hdc_ne.symm).resolve_left hca_n
    exact wow314_no_C4_in_minTDS G hG hTriFree hPath hS ha hb hd hc
      hab_ne hda_ne.symm hca_ne.symm hdb_ne.symm hcb_ne.symm hdc_ne
      hab hcb.symm hcd hda
  · exact hind3 a ha c hc d hd hca_ne.symm hda_ne.symm hdc_ne.symm
      (fun h => hTriFree b a c hab.symm h hcb)
      (fun h => hTriFree b a d hab.symm h hdb)
      (fun h => hTriFree b c d hcb.symm h hdb)

private lemma wow314_not_two_and_three {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4)
    {T S : Finset α}
    (hT : IsMinimalTotalDominatingSet G T) (hT2 : T.card = 2)
    (hS : IsMinimalTotalDominatingSet G S) (hS3 : S.card = 3) : False := by
  obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hT2
  have hT_dom : ∀ w : α, G.Adj w u ∨ G.Adj w v := by
    intro w
    obtain ⟨t, ht, hwt⟩ := hT.1 w
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact Or.inl hwt
    · rw [Finset.mem_singleton.mp ht'] at hwt; exact Or.inr hwt
  have hp3 : ∀ m x y : α, x ∈ S → y ∈ S → x ≠ y →
      G.Adj m x → G.Adj m y → False := by
    intro m x y hx hy hxy hmx hmy
    have hxy_n : ¬ G.Adj x y := fun h => hTriFree m x y hmx h hmy.symm
    obtain ⟨px, hpx_a, hpx_p⟩ := wow314_priv G hS hx
    obtain ⟨py, hpy_a, hpy_p⟩ := wow314_priv G hS hy
    have hpxy : G.Adj px py :=
      wow314_priv_adj G hG hTriFree hPath hx hy hxy hpx_a hpx_p hpy_a hpy_p hxy_n
    rcases hT_dom m with hmu | hmv
    · have hxv : G.Adj x v := (hT_dom x).resolve_left fun h => hTriFree m x u hmx h hmu.symm
      have hyv : G.Adj y v := (hT_dom y).resolve_left fun h => hTriFree m y u hmy h hmu.symm
      have hpxu : G.Adj px u :=
        (hT_dom px).resolve_right fun h => hTriFree x px v hpx_a.symm h hxv.symm
      have hpyu : G.Adj py u :=
        (hT_dom py).resolve_right fun h => hTriFree y py v hpy_a.symm h hyv.symm
      exact hTriFree u px py hpxu.symm hpxy hpyu
    · have hxu : G.Adj x u := (hT_dom x).resolve_right fun h => hTriFree m x v hmx h hmv.symm
      have hyu : G.Adj y u := (hT_dom y).resolve_right fun h => hTriFree m y v hmy h hmv.symm
      have hpxv : G.Adj px v :=
        (hT_dom px).resolve_left fun h => hTriFree x px u hpx_a.symm h hxu.symm
      have hpyv : G.Adj py v :=
        (hT_dom py).resolve_left fun h => hTriFree y py u hpy_a.symm h hyu.symm
      exact hTriFree v px py hpxv.symm hpxy hpyv
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hSeq⟩ := Finset.card_eq_three.mp hS3
  have ha : a ∈ S := by rw [hSeq]; simp
  have hb : b ∈ S := by rw [hSeq]; simp
  have hc : c ∈ S := by rw [hSeq]; simp
  have ha_nbr : G.Adj a b ∨ G.Adj a c := by
    obtain ⟨w, hw, haw⟩ := hS.1 a
    rw [hSeq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl haw.ne
    · exact Or.inl haw
    · exact Or.inr haw
  have hb_nbr : G.Adj b a ∨ G.Adj b c := by
    obtain ⟨w, hw, hbw⟩ := hS.1 b
    rw [hSeq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hbw
    · exact absurd rfl hbw.ne
    · exact Or.inr hbw
  have hc_nbr : G.Adj c a ∨ G.Adj c b := by
    obtain ⟨w, hw, hcw⟩ := hS.1 c
    rw [hSeq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hcw
    · exact Or.inr hcw
    · exact absurd rfl hcw.ne
  rcases ha_nbr with hab | hac
  · rcases hc_nbr with hca | hcb
    · exact hp3 a b c hb hc hbc_ne hab hca.symm
    · exact hp3 b a c ha hc hac_ne hab.symm hcb.symm
  · rcases hb_nbr with hba | hbc
    · exact hp3 a b c hb hc hbc_ne hba.symm hac
    · exact hp3 c a b ha hb hab_ne hac.symm hbc.symm

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture314 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hTriFree : ∀ a b c : α, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hPath : largestInducedPathSize G ≤ 4) :
    IsWellTotallyDominated G := by
  intro S T hS hT
  have hS2 : 2 ≤ S.card := wow314_card_ge_two G hS
  have hS3 : S.card ≤ 3 := wow314_card_le_three G hG hTriFree hPath hS
  have hT2 : 2 ≤ T.card := wow314_card_ge_two G hT
  have hT3 : T.card ≤ 3 := wow314_card_le_three G hG hTriFree hPath hT
  by_cases hSc : S.card = 2
  · by_cases hTc : T.card = 2
    · omega
    · exact absurd (wow314_not_two_and_three G hG hTriFree hPath hS hSc hT (by omega)) id
  · by_cases hTc : T.card = 2
    · exact absurd (wow314_not_two_and_three G hG hTriFree hPath hT hTc hS (by omega)) id
    · omega

end OpenProofs.WrittenOnTheWallII.GraphConjecture314
