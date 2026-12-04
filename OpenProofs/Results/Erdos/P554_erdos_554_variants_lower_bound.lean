import FormalConjectures.ErdosProblems.«554»

/-!
# `Erdos554.erdos_554.variants.lower_bound`

Upstream: `Erdos554.erdos_554.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/554.lean` line 105.
Proof idea: Bondy–Erdős [BoEr73] / Erdős–Graham [ErGr75] doubling lower bound
`n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1))` for all `n, k ≥ 1`.
First, we prove finite multicolour clique Ramsey existence by strong induction on the sum of
target clique sizes, ensuring the `sInf` set in `multicolourGraphRamsey` is nonempty (since
`cycleGraph (2 * n + 1) ≤ ⊤`). Second, by induction on `k ≥ 1`, we construct a `k`-colouring of
`K_{n * 2^k}` with no monochromatic `C_{2n+1}`: for `k = 1`, `K_{2n}` has too few vertices; for
the step `k → k + 1`, we double `Fin M` to `Fin M × Bool`, inheriting the `k`-colouring inside
each copy and assigning the new colour `Fin.last` to all cross-edges. Any monochromatic `C_{2n+1}`
in `Fin.last` yields a 2-colouring of the odd cycle (impossible), while any monochromatic
`C_{2n+1}` in an inherited colour is connected and hence lies within one copy (contradicting IH).
-/

open Filter SimpleGraph Finset
open scoped Topology
open Erdos554

namespace OpenProofs.Erdos554

private lemma erdos554_pullback_free {U V W K : Type*} {G : SimpleGraph U}
    {C : TopEdgeLabeling V K} (e : W ↪ V) {i : K}
    (hfree : ¬ G.IsContained (C.labelGraph i)) :
    ¬ G.IsContained ((C.pullback e).labelGraph i) := by
  rintro ⟨f⟩
  apply hfree
  refine ⟨SimpleGraph.Copy.mk ⟨fun u => e (f u), ?_⟩ (e.injective.comp f.injective)⟩
  intro u v huv
  obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_rel huv)
  exact (TopEdgeLabeling.labelGraph_adj (e (f u)) (e (f v))).mpr ⟨e.injective.ne hne, hget⟩

private lemma erdos554_ramsey_aux :
    ∀ (s k : ℕ) (r : Fin (k + 1) → ℕ), ∑ i, r i ≤ s →
      ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
        N ≤ Fintype.card V →
        ∀ C : TopEdgeLabeling V (Fin (k + 1)),
          ∃ i : Fin (k + 1), (completeGraph (Fin (r i))).IsContained (C.labelGraph i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro k r hs
    by_cases hsmall : ∃ i : Fin (k + 1), r i ≤ 1
    · obtain ⟨i, hi⟩ := hsmall
      refine ⟨1, fun V _ _ hV C => ?_⟩
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v₀ : V := Classical.arbitrary V
      refine ⟨i, ⟨SimpleGraph.Copy.mk ⟨fun _ => v₀, ?_⟩ ?_⟩⟩
      · intro a b hab
        have ha := a.isLt
        have hb := b.isLt
        exact absurd (Fin.ext (by omega)) hab
      · intro a b _
        have ha := a.isLt
        have hb := b.isLt
        exact Fin.ext (by omega)
    · push Not at hsmall
      let r' : Fin (k + 1) → Fin (k + 1) → ℕ := fun j => Function.update r j (r j - 1)
      have hsum_lt : ∀ j : Fin (k + 1), ∑ i, r' j i < s := by
        intro j
        have h1 : ∑ i, r' j i = r' j j + ∑ i ∈ Finset.univ.erase j, r' j i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have h2 : ∑ i, r i = r j + ∑ i ∈ Finset.univ.erase j, r i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have h3 : ∑ i ∈ Finset.univ.erase j, r' j i = ∑ i ∈ Finset.univ.erase j, r i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        have h4 : r' j j = r j - 1 := Function.update_self j _ _
        have h5 : 1 < r j := hsmall j
        omega
      have hex : ∀ j : Fin (k + 1), ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
          M ≤ Fintype.card V → ∀ C : TopEdgeLabeling V (Fin (k + 1)),
            ∃ i : Fin (k + 1), (completeGraph (Fin (r' j i))).IsContained (C.labelGraph i) :=
        fun j => ih (∑ i, r' j i) (hsum_lt j) k (r' j) le_rfl
      let M : Fin (k + 1) → ℕ := fun j => Classical.choose (hex j)
      have hM : ∀ j : Fin (k + 1), ∀ (V : Type) [Fintype V] [DecidableEq V],
          M j ≤ Fintype.card V → ∀ C : TopEdgeLabeling V (Fin (k + 1)),
            ∃ i : Fin (k + 1), (completeGraph (Fin (r' j i))).IsContained (C.labelGraph i) :=
        fun j => Classical.choose_spec (hex j)
      refine ⟨2 + ∑ j : Fin (k + 1), M j, fun V _ _ hV C => ?_⟩
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v₀ : V := Classical.arbitrary V
      let g : V → Fin (k + 1) := fun v => if h : v₀ = v then 0 else C.get v₀ v h
      have hfib : (Finset.univ.erase v₀).card =
          ∑ j : Fin (k + 1), ((Finset.univ.erase v₀).filter (fun v => g v = j)).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      have hex_j : ∃ j : Fin (k + 1),
          M j ≤ ((Finset.univ.erase v₀).filter (fun v => g v = j)).card := by
        by_contra hno
        push Not at hno
        have hsum_le : ∑ j : Fin (k + 1),
            ((Finset.univ.erase v₀).filter (fun v => g v = j)).card ≤
            ∑ j : Fin (k + 1), M j :=
          Finset.sum_le_sum fun j _ => (hno j).le
        rw [← hfib, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hsum_le
        omega
      obtain ⟨j, hj_card⟩ := hex_j
      let Wfin : Finset V := (Finset.univ.erase v₀).filter (fun v => g v = j)
      have hW_ne : ∀ w : {v : V // v ∈ Wfin}, w.1 ≠ v₀ := fun w =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp w.2).1).1
      have hW_col : ∀ (w : {v : V // v ∈ Wfin}) (h : v₀ ≠ w.1), C.get v₀ w.1 h = j := by
        intro w h
        have hg : g w.1 = j := (Finset.mem_filter.mp w.2).2
        dsimp only [g] at hg
        rwa [dif_neg h] at hg
      let CW : TopEdgeLabeling {v : V // v ∈ Wfin} (Fin (k + 1)) :=
        C.pullback (Function.Embedding.subtype _)
      obtain ⟨i, ⟨f⟩⟩ := hM j {v : V // v ∈ Wfin} (by rw [Fintype.card_coe]; exact hj_card) CW
      by_cases hij : i = j
      · subst hij
        have hri : r' i i = r i - 1 := Function.update_self i _ _
        have h2 : 1 < r i := hsmall i
        let toFun : Fin (r i) → V := fun a =>
          if ha : a.val < r i - 1 then (f ⟨a.val, by omega⟩).1 else v₀
        have hinj : Function.Injective toFun := by
          intro a b hab
          dsimp only [toFun] at hab
          by_cases ha : a.val < r i - 1 <;> by_cases hb : b.val < r i - 1
          · rw [dif_pos ha, dif_pos hb] at hab
            have hfeq := f.injective (Subtype.ext hab)
            exact Fin.ext (congrArg (fun x : Fin (r' i i) => x.val) hfeq)
          · rw [dif_pos ha, dif_neg hb] at hab
            exact absurd hab (hW_ne _)
          · rw [dif_neg ha, dif_pos hb] at hab
            exact absurd hab.symm (hW_ne _)
          · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
        refine ⟨i, ⟨SimpleGraph.Copy.mk ⟨toFun, ?_⟩ hinj⟩⟩
        intro a b hab
        dsimp only [toFun]
        by_cases ha : a.val < r i - 1 <;> by_cases hb : b.val < r i - 1
        · rw [dif_pos ha, dif_pos hb]
          have hab' : (⟨a.val, by omega⟩ : Fin (r' i i)) ≠ ⟨b.val, by omega⟩ :=
            fun heq => hab (Fin.ext (congrArg (fun x : Fin (r' i i) => x.val) heq))
          obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp (f.toHom.map_rel hab')
          exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨Subtype.coe_ne_coe.mpr hne, hget⟩
        · rw [dif_pos ha, dif_neg hb]
          refine (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hW_ne _, ?_⟩
          rw [EdgeLabeling.get_comm]
          exact hW_col _ (hW_ne _).symm
        · rw [dif_neg ha, dif_pos hb]
          exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨(hW_ne _).symm, hW_col _ (hW_ne _).symm⟩
        · exact absurd (Fin.ext (by have := a.isLt; have := b.isLt; omega)) hab
      · have hri : r' j i = r i := Function.update_of_ne hij _ _
        let toFun : Fin (r i) → V := fun a => (f ⟨a.val, by omega⟩).1
        have hinj : Function.Injective toFun := fun a b hab =>
          Fin.ext (congrArg (fun x : Fin (r' j i) => x.val) (f.injective (Subtype.ext hab)))
        refine ⟨i, ⟨SimpleGraph.Copy.mk ⟨toFun, ?_⟩ hinj⟩⟩
        intro a b hab
        have hab' : (⟨a.val, by omega⟩ : Fin (r' j i)) ≠ ⟨b.val, by omega⟩ :=
          fun heq => hab (Fin.ext (congrArg (fun x : Fin (r' j i) => x.val) heq))
        obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp (f.toHom.map_rel hab')
        exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨Subtype.coe_ne_coe.mpr hne, hget⟩

private lemma erdos554_cycle_adj_step (p m : ℕ) (hm : m + 1 < 2 * p + 3) :
    (cycleGraph (2 * p + 3)).Adj ⟨m + 1, hm⟩ ⟨m, by omega⟩ := by
  simp [cycleGraph_adj, Fin.ext_iff, Fin.sub_val_of_le]

private lemma erdos554_cycle_no_bipartite (p : ℕ) (c : Fin (2 * p + 3) → Bool)
    (hc : ∀ u v, (cycleGraph (2 * p + 3)).Adj u v → c u ≠ c v) : False := by
  have hind : ∀ (m : ℕ) (hm : m < 2 * p + 3),
      c ⟨m, hm⟩ = if m % 2 = 0 then c 0 else !(c 0) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hne : c ⟨m + 1, hm⟩ ≠ c ⟨m, by omega⟩ :=
        hc _ _ (erdos554_cycle_adj_step p m hm)
      have hprev := ih (by omega)
      rw [hprev] at hne
      by_cases he : m % 2 = 0
      · rw [if_pos he] at hne
        rw [if_neg (by omega)]
        cases h1 : c ⟨m + 1, hm⟩ <;> cases h0 : c 0 <;> simp_all
      · rw [if_neg he] at hne
        rw [if_pos (by omega)]
        cases h1 : c ⟨m + 1, hm⟩ <;> cases h0 : c 0 <;> simp_all
  have hlast : c (Fin.last (2 * p + 2)) = c 0 := by
    have h := hind (2 * p + 2) (by omega)
    rw [if_pos (by omega)] at h
    exact h
  have hadj : (cycleGraph (2 * p + 3)).Adj 0 (Fin.last (2 * p + 2)) := by
    simp [cycleGraph_adj]
  exact hc _ _ hadj hlast.symm

private lemma erdos554_cycle_const_of_adj_eq (p : ℕ) (c : Fin (2 * p + 3) → Bool)
    (hc : ∀ u v, (cycleGraph (2 * p + 3)).Adj u v → c u = c v) (a : Fin (2 * p + 3)) :
    c a = c 0 := by
  have hind : ∀ (m : ℕ) (hm : m < 2 * p + 3), c ⟨m, hm⟩ = c 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (hc _ _ (erdos554_cycle_adj_step p m hm)).trans (ih (by omega))
  exact hind a.val a.isLt

private def erdos554_double {M k : ℕ} (C : TopEdgeLabeling (Fin M) (Fin k)) :
    TopEdgeLabeling (Fin M × Bool) (Fin (k + 1)) :=
  EdgeLabeling.mk
    (fun u v h =>
      if hb : u.2 = v.2 then
        (C.get u.1 v.1 (fun heq => h (Prod.ext heq hb))).castSucc
      else
        Fin.last k)
    (fun u v h => by
      by_cases hb : u.2 = v.2
      · rw [dif_pos hb.symm, dif_pos hb]
        congr 1
        exact EdgeLabeling.get_comm u.1 v.1 _
      · rw [dif_neg (Ne.symm hb), dif_neg hb])

private lemma erdos554_double_free (p : ℕ) {M k : ℕ} (C : TopEdgeLabeling (Fin M) (Fin k))
    (hC : ∀ i : Fin k, ¬ (cycleGraph (2 * p + 3)).IsContained (C.labelGraph i)) :
    ∀ i : Fin (k + 1), ¬ (cycleGraph (2 * p + 3)).IsContained ((erdos554_double C).labelGraph i) := by
  intro i ⟨f⟩
  by_cases hi : i = Fin.last k
  · subst hi
    refine erdos554_cycle_no_bipartite p (fun u => (f u).2) ?_
    intro u v huv hb
    obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_rel huv)
    change (if h : (f u).2 = (f v).2 then
      (C.get (f u).1 (f v).1 (fun heq => hne (Prod.ext heq h))).castSucc else Fin.last k) =
      Fin.last k at hget
    rw [dif_pos hb] at hget
    exact Fin.castSucc_ne_last _ hget
  · have hlt : i.val < k := by
      have := i.isLt
      have : i.val ≠ k := fun he => hi (Fin.ext he)
      omega
    obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.castSucc := ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
    have hadj_eq : ∀ u v, (cycleGraph (2 * p + 3)).Adj u v → (f u).2 = (f v).2 := by
      intro u v huv
      by_contra hne_b
      obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_rel huv)
      change (if h : (f u).2 = (f v).2 then
        (C.get (f u).1 (f v).1 (fun heq => hne (Prod.ext heq h))).castSucc else Fin.last k) =
        j.castSucc at hget
      rw [dif_neg hne_b] at hget
      exact Fin.castSucc_ne_last j hget.symm
    have hconst : ∀ a, (f a).2 = (f 0).2 :=
      erdos554_cycle_const_of_adj_eq p (fun u => (f u).2) hadj_eq
    apply hC j
    refine ⟨SimpleGraph.Copy.mk ⟨fun a => (f a).1, ?_⟩ ?_⟩
    · intro u v huv
      obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_rel huv)
      have hb : (f u).2 = (f v).2 := hadj_eq u v huv
      change (if h : (f u).2 = (f v).2 then
        (C.get (f u).1 (f v).1 (fun heq => hne (Prod.ext heq h))).castSucc else Fin.last k) =
        j.castSucc at hget
      rw [dif_pos hb] at hget
      exact (TopEdgeLabeling.labelGraph_adj (f u).1 (f v).1).mpr
        ⟨fun heq => hne (Prod.ext heq hb),
          Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) hget)⟩
    · intro a b hab
      exact f.injective (Prod.ext hab ((hconst a).trans (hconst b).symm))

private lemma erdos554_exists_free_coloring (p k' : ℕ) :
    ∃ C : TopEdgeLabeling (Fin ((p + 1) * 2 ^ (k' + 1))) (Fin (k' + 1)),
      ∀ i : Fin (k' + 1), ¬ (cycleGraph (2 * p + 3)).IsContained (C.labelGraph i) := by
  induction k' with
  | zero =>
    refine ⟨fun _ => 0, fun i ⟨f⟩ => ?_⟩
    have hc := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hc
    omega
  | succ k' ih =>
    obtain ⟨C, hC⟩ := ih
    have hcard : Fintype.card (Fin ((p + 1) * 2 ^ (k' + 2))) =
        Fintype.card (Fin ((p + 1) * 2 ^ (k' + 1)) × Bool) := by
      simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, pow_succ]
      ring
    let e : Fin ((p + 1) * 2 ^ (k' + 2)) ≃ Fin ((p + 1) * 2 ^ (k' + 1)) × Bool :=
      Fintype.equivOfCardEq hcard
    refine ⟨(erdos554_double C).pullback e.toEmbedding, fun i => ?_⟩
    exact erdos554_pullback_free e.toEmbedding (erdos554_double_free p C hC i)

theorem erdos_554.variants.lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
  intro n hn k hk
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one]
  unfold multicolourGraphRamsey
  have hne : {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin (k' + 1)),
      ∃ i, (cycleGraph (2 * (p + 1) + 1)).IsContained (C.labelGraph i)}.Nonempty := by
    obtain ⟨N, hN⟩ := erdos554_ramsey_aux
      (∑ _i : Fin (k' + 1), (2 * p + 3)) k' (fun _ => 2 * p + 3) le_rfl
    refine ⟨N, fun C => ?_⟩
    obtain ⟨i, ⟨f⟩⟩ := hN (Fin N) (by simp) C
    refine ⟨i, ⟨SimpleGraph.Copy.mk
      ⟨f.toHom, fun huv => f.toHom.map_rel ((cycleGraph (2 * p + 3)).ne_of_adj huv)⟩
      f.injective⟩⟩
  refine le_csInf hne ?_
  intro m hm
  by_contra hlt
  have hle : m ≤ (p + 1) * 2 ^ (k' + 1) := by omega
  obtain ⟨C, hC⟩ := erdos554_exists_free_coloring p k'
  obtain ⟨i, hi⟩ := hm (C.pullback (Fin.castLEEmb hle))
  exact erdos554_pullback_free (Fin.castLEEmb hle) (hC i) hi

end OpenProofs.Erdos554
