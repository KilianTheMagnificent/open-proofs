import FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles

/-!
# `Arxiv.«2606.03696».bondy_conjecture.variants.one`

Upstream: `Arxiv.«2606.03696».bondy_conjecture.variants.one` (category research solved), `FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean` line 74.
Proof idea: Dirac's theorem (`k = 1`). Suppose for contradiction that a longest cycle `C` of length
`c ≥ 3` in a connected graph `G` with `n ≤ 2 * δ(G)` misses some vertex `u ∈ offWalk C`. By
connectivity there is an edge from a vertex outside `C` to `C`, which extends `C` minus one edge to
a path on `c + 1` vertices. Take a longest path `q : Fin k → V` in `G`; then `k ≥ c + 1 ≥ 4`, and
every neighbor of `q 0` and `q (k - 1)` lies on `q`. Since `|N(q 0)| + |N(q (k - 1))| ≥ 2 * δ ≥ n ≥ k > k - 1`,
pigeonhole produces an index `i < k - 1` with `q 0 ~ q (i + 1)` and `q (k - 1) ~ q i`. The
crossover cycle `q 0, ..., q i, q (k - 1), ..., q (i + 1), q 0` has length `k ≥ c + 1 > c`,
contradicting `C.length = G.circumference`.
-/

open SimpleGraph
open Arxiv.«2606.03696»

namespace OpenProofs.Arxiv.«2606.03696»

lemma blc_mem_nbr {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {v w : α} :
    w ∈ G.neighborFinset v ↔ G.Adj v w := by
  rw [SimpleGraph.mem_neighborFinset]

lemma blc_connected_of_isKConnected {α : Type*} [Fintype α] {G : SimpleGraph α}
    {k : ℕ} (hG : IsKConnected G k) (hk : 1 ≤ k) : G.Connected := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by have := hG.1; omega)
  have h0 : (G.induce (((∅ : Finset α) : Set α)ᶜ)).Connected := hG.2 ∅ (by simpa)
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hu : u ∈ (((∅ : Finset α) : Set α)ᶜ) := by simp
  have hv : v ∈ (((∅ : Finset α) : Set α)ᶜ) := by simp
  obtain ⟨p⟩ := h0 ⟨u, hu⟩ ⟨v, hv⟩
  have hlift : ∀ {x y : ↑(((∅ : Finset α) : Set α)ᶜ)},
      (G.induce (((∅ : Finset α) : Set α)ᶜ)).Walk x y → G.Reachable x.1 y.1 := by
    intro x y w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (show G.Adj _ _ from hadj).reachable.trans ih
  exact hlift p

lemma blc_cycle_length_le_card {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {a : α} {w : G.Walk a a} (hw : w.IsCycle) :
    w.length ≤ Fintype.card α := by
  have hlen : w.support.tail.length = w.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  rw [← hlen, ← List.toFinset_card_of_nodup hw.support_nodup]
  exact Finset.card_le_univ _

lemma blc_cycle_length_le_circumference {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {a : α} {w : G.Walk a a} (hw : w.IsCycle) :
    w.length ≤ G.circumference := by
  change w.length ≤ sSup G.cycleLengths
  refine le_csSup ⟨Fintype.card α, ?_⟩ ⟨a, w, hw, rfl⟩
  rintro m ⟨_, c, hc, rfl⟩
  exact blc_cycle_length_le_card hc

lemma blc_walk_of_fun {α : Type*} {G : SimpleGraph α} :
    ∀ (m : ℕ) (f : Fin (m + 1) → α),
      (∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) →
      ∃ w : G.Walk (f 0) (f ⟨m, Nat.lt_succ_self m⟩),
        w.length = m ∧
        w.support = (List.finRange (m + 1)).map f ∧
        ∀ e ∈ w.edges, ∃ i : Fin m, e = s(f i.castSucc, f i.succ) := by
  intro m
  induction m with
  | zero =>
    intro f _
    exact ⟨SimpleGraph.Walk.nil, rfl, rfl, fun e he => by simp at he⟩
  | succ m ih =>
    intro f hadj
    let f' : Fin (m + 1) → α := fun i => f i.succ
    have hadj' : ∀ i : Fin m, G.Adj (f' i.castSucc) (f' i.succ) := fun i => hadj i.succ
    obtain ⟨q, hq_len, hq_sup, hq_edges⟩ := ih f' hadj'
    have h0 : G.Adj (f 0) (f' 0) := hadj 0
    refine ⟨SimpleGraph.Walk.cons h0 q, by simp [hq_len], ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, hq_sup]
      conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
      rfl
    · intro e he
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | hqe
      · exact ⟨0, rfl⟩
      · obtain ⟨i, rfl⟩ := hq_edges e hqe
        exact ⟨i.succ, rfl⟩

lemma blc_cycle_of_fun {α : Type*} {G : SimpleGraph α}
    {m : ℕ} (hm : 3 ≤ m) (f : Fin m → α) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm' : 2 ≤ m' := by omega
  have hf_adj : ∀ i : Fin m', G.Adj (f i.castSucc) (f i.succ) := by
    intro i
    have h := hadj i.castSucc
    have hmod : (i.val + 1) % (m' + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hfin : (⟨(i.val + 1) % (m' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m' + 1)) = i.succ :=
      Fin.ext hmod
    exact hfin ▸ h
  obtain ⟨q, hq_len, hq_sup, hq_edges⟩ := blc_walk_of_fun m' f hf_adj
  have hlast : G.Adj (f ⟨m', Nat.lt_succ_self m'⟩) (f 0) := by
    have h := hadj ⟨m', Nat.lt_succ_self m'⟩
    have hfin : (⟨(m' + 1) % (m' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m' + 1)) = 0 :=
      Fin.ext (Nat.mod_self _)
    exact hfin ▸ h
  have hq_nodup : q.support.Nodup := by
    rw [hq_sup]
    exact (List.nodup_finRange (m' + 1)).map hinj
  have hnot_mem : s(f ⟨m', Nat.lt_succ_self m'⟩, f 0) ∉ q.edges := by
    intro hmem
    obtain ⟨i, hi⟩ := hq_edges _ hmem
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (hinj h2)
      change 0 = i.val + 1 at this
      omega
    · have e1 := congrArg Fin.val (hinj h1)
      have e2 := congrArg Fin.val (hinj h2)
      change m' = i.val + 1 at e1
      change 0 = i.val at e2
      omega
  let w : G.Walk (f ⟨m', Nat.lt_succ_self m'⟩) (f ⟨m', Nat.lt_succ_self m'⟩) :=
    SimpleGraph.Walk.cons hlast q
  have hw_edges : w.edges.Nodup := by
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    exact ⟨hnot_mem, SimpleGraph.Walk.edges_nodup_of_support_nodup hq_nodup⟩
  have hw_ne : w ≠ SimpleGraph.Walk.nil := show SimpleGraph.Walk.cons hlast q ≠ .nil from
    fun h => by cases h
  have hw_cyc : w.IsCycle := ⟨⟨⟨hw_edges⟩, hw_ne⟩, hq_nodup⟩
  exact ⟨f ⟨m', Nat.lt_succ_self m'⟩, w, hw_cyc, by simp [w, hq_len]⟩

lemma blc_walk_support_adj {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (q : G.Walk u v) (i : ℕ) (hi : i + 1 < q.support.length),
      G.Adj (q.support[i]'(by omega)) (q.support[i + 1]'hi) := by
  intro u v q
  induction q with
  | nil => intro i hi; simp at hi
  | cons hab r ih =>
    intro i hi
    cases i with
    | zero => cases r <;> exact hab
    | succ k => exact ih k (by simpa using hi)

lemma blc_walk_support_head {α : Type*} {G : SimpleGraph α} {u v : α} (q : G.Walk u v) :
    q.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
  cases q <;> rfl

lemma blc_walk_support_last {α : Type*} {G : SimpleGraph α} {u v : α} (q : G.Walk u v) :
    q.support[q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  induction q with
  | nil => rfl
  | cons _ r ih => simp [ih]

lemma blc_fun_of_cycle {α : Type*} {G : SimpleGraph α} {a : α}
    {C : G.Walk a a} (hC : C.IsCycle) :
    ∃ f : Fin C.length → α,
      Function.Injective f ∧
      (∀ i : Fin C.length,
        G.Adj (f i) (f ⟨(i.val + 1) % C.length,
          Nat.mod_lt _ (by have := hC.three_le_length; omega)⟩)) ∧
      (∀ v : α, v ∈ C.support ↔ ∃ i : Fin C.length, f i = v) := by
  cases C with
  | nil => exact (hC.ne_nil rfl).elim
  | @cons _ b _ hab q =>
    change ∃ f : Fin (q.length + 1) → α,
      Function.Injective f ∧
      (∀ i : Fin (q.length + 1),
        G.Adj (f i) (f ⟨(i.val + 1) % (q.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ∧
      (∀ v : α, v ∈ (SimpleGraph.Walk.cons hab q).support ↔ ∃ i : Fin (q.length + 1), f i = v)
    have hq_nodup : q.support.Nodup := hC.support_nodup
    let f : Fin (q.length + 1) → α :=
      fun i => q.support[i.val]'(by rw [SimpleGraph.Walk.length_support]; exact i.isLt)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hq_nodup).mp hij)
    · intro i
      by_cases hi : i.val + 1 < q.length + 1
      · have hmod : (i.val + 1) % (q.length + 1) = i.val + 1 := Nat.mod_eq_of_lt hi
        have hstep := blc_walk_support_adj q i.val
          (by rw [SimpleGraph.Walk.length_support]; exact hi)
        have hfin : (⟨(i.val + 1) % (q.length + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (q.length + 1)) = ⟨i.val + 1, hi⟩ := Fin.ext hmod
        rw [hfin]
        exact hstep
      · have hi_eq : i.val = q.length := by omega
        have hmod : (i.val + 1) % (q.length + 1) = 0 := by
          rw [hi_eq]; exact Nat.mod_self _
        have hfi : f i = a := by
          have : i = ⟨q.length, Nat.lt_succ_self _⟩ := Fin.ext hi_eq
          rw [this]
          exact blc_walk_support_last q
        have hf0 : f ⟨(i.val + 1) % (q.length + 1), Nat.mod_lt _ (by omega)⟩ = b := by
          have : (⟨(i.val + 1) % (q.length + 1), Nat.mod_lt _ (by omega)⟩ :
              Fin (q.length + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod
          rw [this]
          exact blc_walk_support_head q
        rw [hfi, hf0]
        exact hab
    · intro v
      constructor
      · intro hv
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hqv
        · exact ⟨⟨q.length, Nat.lt_succ_self _⟩, blc_walk_support_last q⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqv
          exact ⟨⟨i, by rw [SimpleGraph.Walk.length_support] at hi; exact hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact List.mem_cons_of_mem a (List.getElem_mem _)

def BlcHasPath {α : Type*} (H : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ f : Fin k → α, Function.Injective f ∧
    ∀ (i : ℕ) (hi : i + 1 < k), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)

lemma blc_exists_longest_path {α : Type*} [Fintype α] (H : SimpleGraph α)
    {k₀ : ℕ} (hk₀ : BlcHasPath H k₀) :
    ∃ k : ℕ, k₀ ≤ k ∧ k ≤ Fintype.card α ∧ BlcHasPath H k ∧ ¬ BlcHasPath H (k + 1) := by
  classical
  have hle_card : ∀ m, BlcHasPath H m → m ≤ Fintype.card α := by
    rintro m ⟨f, hf, _⟩
    simpa using Fintype.card_le_of_injective f hf
  let S : Finset ℕ := (Finset.range (Fintype.card α + 1)).filter (BlcHasPath H)
  have hne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hle_card k₀ hk₀; omega), hk₀⟩⟩
  let k := S.max' hne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  refine ⟨k, Finset.le_max' S k₀ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hle_card k₀ hk₀; omega), hk₀⟩),
    hle_card k hk_mem.2, hk_mem.2, fun hk1 => ?_⟩
  have hmem1 : k + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hle_card (k + 1) hk1; omega), hk1⟩
  have := Finset.le_max' S (k + 1) hmem1
  omega

lemma blc_longest_path_head_nbrs {α : Type*} {H : SimpleGraph α} {k : ℕ}
    (hk : 1 ≤ k) (hmax : ¬ BlcHasPath H (k + 1))
    {f : Fin k → α} (hinj : Function.Injective f)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    {w : α} (hw : H.Adj (f ⟨0, hk⟩) w) :
    ∃ i : Fin k, f i = w := by
  by_contra hnm
  apply hmax
  let g : Fin (k + 1) → α := fun i =>
    if hi : i.val = 0 then w else f ⟨i.val - 1, by omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · exfalso; apply hnm
      simp only [g, dif_pos ha, dif_neg hb] at hab
      exact ⟨⟨b.val - 1, by omega⟩, hab.symm⟩
    · exfalso; apply hnm
      simp only [g, dif_neg ha, dif_pos hb] at hab
      exact ⟨⟨a.val - 1, by omega⟩, hab⟩
    · simp only [g, dif_neg ha, dif_neg hb] at hab
      have := Fin.mk.inj (hinj hab)
      exact Fin.ext (by omega)
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simpa [g] using hw.symm
    · simp only [g, dif_neg hi0, dif_neg (show i + 1 ≠ 0 by omega)]
      have heq : (⟨i + 1 - 1, by omega⟩ : Fin k) = ⟨(i - 1) + 1, by omega⟩ :=
        Fin.ext (show i + 1 - 1 = i - 1 + 1 by omega)
      rw [heq]
      exact hadj (i - 1) (by omega)

lemma blc_longest_path_last_nbrs {α : Type*} {H : SimpleGraph α} {k : ℕ}
    (hk : 1 ≤ k) (hmax : ¬ BlcHasPath H (k + 1))
    {f : Fin k → α} (hinj : Function.Injective f)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    {w : α} (hw : H.Adj (f ⟨k - 1, by omega⟩) w) :
    ∃ i : Fin k, f i = w := by
  by_contra hnm
  apply hmax
  let g : Fin (k + 1) → α := fun i =>
    if hi : i.val < k then f ⟨i.val, hi⟩ else w
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [g, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (hinj hab))
    · exfalso; apply hnm
      refine ⟨⟨a.val, ha⟩, ?_⟩
      simpa [g, ha, hb] using hab
    · exfalso; apply hnm
      refine ⟨⟨b.val, hb⟩, ?_⟩
      simpa [g, ha, hb] using hab.symm
    · exact Fin.ext (by omega)
  · intro i hi
    by_cases hik : i + 1 < k
    · simp only [g, dif_pos (show i < k by omega), dif_pos hik]
      exact hadj i hik
    · have hieq : i = k - 1 := by omega
      simp only [g, dif_pos (show i < k by omega), dif_neg hik]
      have hfin : (⟨i, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hieq
      rw [hfin]
      exact hw

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bondy_conjecture.variants.one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 1) (hd : ((Fintype.card V : ℝ)) / 2 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 1 := by
  have _ := hP
  exfalso
  set n := Fintype.card V
  set c := C.length
  have hc3 : 3 ≤ c := hC.three_le_length
  have hd_nat : n ≤ 2 * G.minDegree := by
    have hr : (n : ℝ) ≤ 2 * (G.minDegree : ℝ) := by linarith only [hd]
    exact_mod_cast hr
  have hconn : G.Connected := blc_connected_of_isKConnected hG (by omega)
  obtain ⟨x, hx_inj, hx_adj, hx_mem⟩ := blc_fun_of_cycle hC
  -- Find an edge between offWalk C and C.support
  have hbridge : ∃ z : V, z ∉ C.support ∧ ∃ i : Fin c, G.Adj z (x i) := by
    obtain ⟨w⟩ := hconn u.1 a
    have hstep : ∀ {p q : V} (r : G.Walk p q), p ∉ C.support → q ∈ C.support →
        ∃ z : V, z ∉ C.support ∧ ∃ y ∈ C.support, G.Adj z y := by
      intro p q r
      induction r with
      | nil => intro hp hq; exact (hp hq).elim
      | @cons p' r' _ hpr rrest ih =>
        intro hp' hq
        by_cases hr' : r' ∈ C.support
        · exact ⟨p', hp', r', hr', hpr⟩
        · exact ih hr' hq
    obtain ⟨z, hz, y, hy, hzy⟩ := hstep w u.2 C.start_mem_support
    obtain ⟨i, rfl⟩ := (hx_mem y).mp hy
    exact ⟨z, hz, i, hzy⟩
  obtain ⟨z, hz_off, i₀, hzi⟩ := hbridge
  -- Extend C by z to get a path on c + 1 vertices
  have hpath_c1 : BlcHasPath G (c + 1) := by
    let p : Fin (c + 1) → V := fun t =>
      if ht : t.val = 0 then z
      else x ⟨(i₀.val + (t.val - 1)) % c, Nat.mod_lt _ (by omega)⟩
    refine ⟨p, ?_, ?_⟩
    · intro s t hst
      by_cases hs : s.val = 0 <;> by_cases ht : t.val = 0
      · exact Fin.ext (hs.trans ht.symm)
      · exfalso; apply hz_off
        simp only [p, dif_pos hs, dif_neg ht] at hst
        rw [hx_mem]; exact ⟨_, hst.symm⟩
      · exfalso; apply hz_off
        simp only [p, dif_neg hs, dif_pos ht] at hst
        rw [hx_mem]; exact ⟨_, hst⟩
      · simp only [p, dif_neg hs, dif_neg ht] at hst
        have hmod := congrArg Fin.val (hx_inj hst)
        have h1 : (i₀.val + (s.val - 1)) % c = (i₀.val + (t.val - 1)) % c := hmod
        have hs' : s.val - 1 < c := by omega
        have ht' : t.val - 1 < c := by omega
        by_cases hle : i₀.val + (s.val - 1) < c <;> by_cases hle2 : i₀.val + (t.val - 1) < c
        · rw [Nat.mod_eq_of_lt hle, Nat.mod_eq_of_lt hle2] at h1; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt hle,
            show i₀.val + (t.val - 1) = (i₀.val + (t.val - 1) - c) + c by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
          exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt hle2,
            show i₀.val + (s.val - 1) = (i₀.val + (s.val - 1) - c) + c by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
          exact Fin.ext (by omega)
        · rw [show i₀.val + (s.val - 1) = (i₀.val + (s.val - 1) - c) + c by omega,
            show i₀.val + (t.val - 1) = (i₀.val + (t.val - 1) - c) + c by omega,
            Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          exact Fin.ext (by omega)
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp only [p, dif_pos rfl, dif_neg (show (1 : ℕ) ≠ 0 by omega)]
        have hfin : (⟨(i₀.val + (0 + 1 - 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i₀ :=
          Fin.ext (show (i₀.val + (0 + 1 - 1)) % c = i₀.val by
            rw [show 0 + 1 - 1 = 0 by rfl, add_zero]; exact Nat.mod_eq_of_lt i₀.isLt)
        rw [hfin]; exact hzi
      · simp only [p, dif_neg ht0, dif_neg (show t + 1 ≠ 0 by omega)]
        have h := hx_adj ⟨(i₀.val + (t - 1)) % c, Nat.mod_lt _ (by omega)⟩
        have hmod : ((i₀.val + (t - 1)) % c + 1) % c = (i₀.val + (t + 1 - 1)) % c := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        have hfin : (⟨((i₀.val + (t - 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨(i₀.val + (t + 1 - 1)) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        exact hfin ▸ h
  -- Take a longest path q on k ≥ c + 1 vertices
  obtain ⟨k, hkc, hkn, ⟨q, hq_inj, hq_adj⟩, hmax⟩ := blc_exists_longest_path G hpath_c1
  let L := k - 1
  have hL : 3 ≤ L := by omega
  let A : Finset (Fin L) :=
    Finset.univ.filter (fun i => G.Adj (q ⟨0, by omega⟩) (q ⟨i.val + 1, by omega⟩))
  let B : Finset (Fin L) :=
    Finset.univ.filter (fun i => G.Adj (q ⟨L, by omega⟩) (q ⟨i.val, by omega⟩))
  have hA_card : G.minDegree ≤ A.card := by
    have hsub : G.neighborFinset (q ⟨0, by omega⟩) ⊆
        A.image (fun i : Fin L => q ⟨i.val + 1, by omega⟩) := by
      intro w hw
      have hadj := blc_mem_nbr.mp hw
      obtain ⟨j, rfl⟩ := blc_longest_path_head_nbrs (by omega) hmax hq_inj hq_adj hadj
      have hj0 : j.val ≠ 0 := fun h =>
        G.loopless.irrefl _ ((show j = (⟨0, by omega⟩ : Fin k) from Fin.ext h) ▸ hadj)
      refine Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
      · rw [@Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j :=
          Fin.ext (show j.val - 1 + 1 = j.val by omega)
        rwa [hfin]
      · exact congrArg q (Fin.ext (show j.val - 1 + 1 = j.val by omega))
    have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact le_trans (G.minDegree_le_degree _) hle
  have hB_card : G.minDegree ≤ B.card := by
    have hsub : G.neighborFinset (q ⟨L, by omega⟩) ⊆
        B.image (fun i : Fin L => q ⟨i.val, by omega⟩) := by
      intro w hw
      have hadj := blc_mem_nbr.mp hw
      obtain ⟨j, rfl⟩ := blc_longest_path_last_nbrs (by omega) hmax hq_inj hq_adj hadj
      have hjL : j.val ≠ L := fun h =>
        G.loopless.irrefl _ ((show j = (⟨L, by omega⟩ : Fin k) from Fin.ext h) ▸ hadj)
      refine Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, ?_, rfl⟩
      rw [@Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hadj⟩
    have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact le_trans (G.minDegree_le_degree _) hle
  have hne_inter : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hu := Finset.card_union_add_card_inter A B
    rw [hemp, Finset.card_empty, add_zero] at hu
    have hle : (A ∪ B).card ≤ L := by
      simpa using Finset.card_le_univ (A ∪ B)
    omega
  obtain ⟨i, hi_mem⟩ := hne_inter
  rw [Finset.mem_inter, @Finset.mem_filter, @Finset.mem_filter] at hi_mem
  have h0i : G.Adj (q ⟨0, by omega⟩) (q ⟨i.val + 1, by omega⟩) := hi_mem.1.2
  have hLi : G.Adj (q ⟨L, by omega⟩) (q ⟨i.val, by omega⟩) := hi_mem.2.2
  -- Crossover cycle of length k ≥ c + 1
  let f : Fin k → V := fun t =>
    if ht : t.val ≤ i.val then q ⟨t.val, by omega⟩
    else q ⟨L + i.val + 1 - t.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro s t hst
    by_cases hs : s.val ≤ i.val <;> by_cases ht : t.val ≤ i.val
    · simp only [f, dif_pos hs, dif_pos ht] at hst
      exact Fin.ext (Fin.mk.inj (hq_inj hst))
    · simp only [f, dif_pos hs, dif_neg ht] at hst
      have := Fin.mk.inj (hq_inj hst); omega
    · simp only [f, dif_neg hs, dif_pos ht] at hst
      have := Fin.mk.inj (hq_inj hst); omega
    · simp only [f, dif_neg hs, dif_neg ht] at hst
      have := Fin.mk.inj (hq_inj hst); exact Fin.ext (by omega)
  have hf_adj : ∀ t : Fin k,
      G.Adj (f t) (f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases hlt : t.val < i.val
    · have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, dif_pos (show t.val ≤ i.val by omega), hmod,
        dif_pos (show t.val + 1 ≤ i.val by omega)]
      exact hq_adj t.val (by omega)
    · by_cases heq : t.val = i.val
      · have hmod : (t.val + 1) % k = i.val + 1 := by
          rw [heq]; exact Nat.mod_eq_of_lt (by omega)
        simp only [f, dif_pos (show t.val ≤ i.val by omega), hmod,
          dif_neg (show ¬ i.val + 1 ≤ i.val by omega)]
        have h1 : (⟨t.val, by omega⟩ : Fin k) = ⟨i.val, by omega⟩ := Fin.ext heq
        have h2 : (⟨L + i.val + 1 - (i.val + 1), by omega⟩ : Fin k) = ⟨L, by omega⟩ :=
          Fin.ext (show L + i.val + 1 - (i.val + 1) = L by omega)
        rw [h1, h2]
        exact hLi.symm
      · by_cases htL : t.val < L
        · have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [f, dif_neg (show ¬ t.val ≤ i.val by omega), hmod,
            dif_neg (show ¬ t.val + 1 ≤ i.val by omega)]
          have h1 : (⟨L + i.val + 1 - t.val, by omega⟩ : Fin k) =
              ⟨(L + i.val - t.val) + 1, by omega⟩ :=
            Fin.ext (show L + i.val + 1 - t.val = (L + i.val - t.val) + 1 by omega)
          have h2 : (⟨L + i.val + 1 - (t.val + 1), by omega⟩ : Fin k) =
              ⟨L + i.val - t.val, by omega⟩ :=
            Fin.ext (show L + i.val + 1 - (t.val + 1) = L + i.val - t.val by omega)
          rw [h1, h2]
          exact (hq_adj (L + i.val - t.val) (by omega)).symm
        · have ht_eq : t.val = L := by omega
          have hmod : (t.val + 1) % k = 0 := by
            rw [show t.val + 1 = k by omega]; exact Nat.mod_self k
          simp only [f, dif_neg (show ¬ t.val ≤ i.val by omega), hmod,
            dif_pos (Nat.zero_le i.val)]
          have h1 : (⟨L + i.val + 1 - t.val, by omega⟩ : Fin k) = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (show L + i.val + 1 - t.val = i.val + 1 by omega)
          rw [h1]
          exact h0i.symm
  obtain ⟨b, W, hW, hW_len⟩ := blc_cycle_of_fun (by omega) f hf_inj hf_adj
  have hle := blc_cycle_length_le_circumference hW
  omega

end OpenProofs.Arxiv.«2606.03696»
