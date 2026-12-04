import FormalConjectures.ErdosProblems.«1111»

/-!
# `Erdos1111.erdos_1111.variants.three_three`

Upstream: `Erdos1111.erdos_1111.variants.three_three` (category research solved), `FormalConjectures/ErdosProblems/1111.lean` line 98.
Proof idea: El-Zahar–Erdős (1985) bound `d(3, 3) ≤ 8` via a shortest odd closed walk `w`.
Since `χ(G) ≥ 8 > 2`, `G` cannot have all closed walks of even length (otherwise picking a walk
from a chosen representative of each connected component and coloring by length parity gives a
2-coloring). Let `w` be a shortest odd closed walk of length `L = 2k + 1`; since `G` is loopless
and triangle-free, `L ≥ 5` (`k ≥ 2`). Take `A = {x | x ∈ w.support}`, `S = A ∪ N(A)`, and
`B = Sᶜ`, so `A` and `B` are anticomplete and `χ(G[A]) ≥ 3` (since `w` is an odd closed walk in
`A`). Every `x ∈ S` is adjacent to some `v_i = w.support[i]` (`i < L`). For `L = 5`, coloring
`x` by `i : Fin 5` properly 5-colors `G[S]` since each open neighborhood is independent in a
triangle-free graph. For `L ≥ 7` (`k ≥ 3`), coloring `x` by `(i % 2, i ≤ k)` uses only 4 colors:
an edge between `x ∈ N(v_i)` and `y ∈ N(v_j)` with `i ≤ j`, `i % 2 = j % 2`, and `d = j - i ≤ k`
creates an odd closed walk `v_i →_w v_j → y → x → v_i` of length `d + 3 < 2k + 1 = L`,
contradicting minimality of `L`. Since `χ(G[S]) ≤ 5` and `χ(G) ≥ 8`, `G[B]` cannot be 2-colored
(else combining colors would 7-color `G`), so `χ(G[B]) ≥ 3`.
-/

open Erdos1111

namespace OpenProofs.Erdos1111

private lemma erdos1111_colorable_two_of_even_closed {V : Type*} (G : SimpleGraph V)
    (heven : ∀ (u : V) (w : G.Walk u u), Even w.length) : G.Colorable 2 := by
  let comp : V → Set V := fun x => {y | G.Reachable x y}
  have hcomp_ne : ∀ S : Set V, (∃ x, comp x = S) → S.Nonempty := by
    rintro S ⟨x, rfl⟩
    exact ⟨x, SimpleGraph.Reachable.refl x⟩
  let rep : (S : Set V) → (∃ x, comp x = S) → V := fun S hS => Classical.choose (hcomp_ne S hS)
  have hrep_congr : ∀ (S₁ S₂ : Set V) (h₁ : ∃ a, comp a = S₁) (h₂ : ∃ b, comp b = S₂),
      S₁ = S₂ → rep S₁ h₁ = rep S₂ h₂ := by
    rintro S _ h₁ h₂ rfl; rfl
  have hrep_reach : ∀ x : V, G.Reachable (rep (comp x) ⟨x, rfl⟩) x := fun x =>
    (Classical.choose_spec (hcomp_ne (comp x) ⟨x, rfl⟩)).symm
  let walkTo : (x : V) → G.Walk (rep (comp x) ⟨x, rfl⟩) x := fun x => (hrep_reach x).some
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => ⟨(walkTo x).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y hadj heq_col
  have hcomp_eq : comp x = comp y := by
    ext z
    exact ⟨fun hxz => hadj.reachable.symm.trans hxz, fun hyz => hadj.reachable.trans hyz⟩
  have hrep_eq : rep (comp x) ⟨x, rfl⟩ = rep (comp y) ⟨y, rfl⟩ :=
    hrep_congr (comp x) (comp y) ⟨x, rfl⟩ ⟨y, rfl⟩ hcomp_eq
  let w : G.Walk (rep (comp x) ⟨x, rfl⟩) (rep (comp x) ⟨x, rfl⟩) :=
    (walkTo x).append (.cons hadj ((walkTo y).reverse.copy rfl hrep_eq.symm))
  have hlen : w.length = (walkTo x).length + 1 + (walkTo y).length := by
    dsimp only [w]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse]
    omega
  obtain ⟨m, hm⟩ := heven _ w
  rw [hlen] at hm
  have hmod : (walkTo x).length % 2 = (walkTo y).length % 2 := congrArg Fin.val heq_col
  omega

private lemma erdos1111_fin2_walk {V : Type*} {G : SimpleGraph V} {A : Set V}
    (c : A → Fin 2) (hc : ∀ (u v : A), G.Adj u.1 v.1 → c u ≠ c v)
    {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ A) :
    (c ⟨a, hp a p.start_mem_support⟩ = c ⟨b, hp b p.end_mem_support⟩) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hu : u ∈ A := hp u (by simp)
    have hq : ∀ x ∈ q.support, x ∈ A := fun x hx => hp x (by simp [hx])
    have hne : c ⟨u, hu⟩ ≠ c ⟨v, hq v q.start_mem_support⟩ := hc _ _ hadj
    have hih := ih hq
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hfin2 : ∀ x y z : Fin 2, x ≠ y → (x = z ↔ y ≠ z) := by decide
    rw [hfin2 _ _ _ hne, ne_eq, hih]

private lemma erdos1111_walk_segment {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    ∀ {i j : ℕ} (hi : i < p.support.length) (hj : j < p.support.length), i ≤ j →
      ∃ q : G.Walk p.support[i] p.support[j], q.length = j - i := by
  induction p with
  | nil =>
    intro i j hi hj _
    simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_nil] at hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    exact ⟨.nil, rfl⟩
  | @cons a b c hadj r ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact ⟨.nil, rfl⟩
      | succ j' =>
        simp only [SimpleGraph.Walk.support_cons]
        have hj' : j' < r.support.length := by
          simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hj; omega
        obtain ⟨q, hq⟩ := ih (by simp) hj' (Nat.zero_le j')
        exact ⟨.cons hadj (q.copy (SimpleGraph.Walk.support_getElem_zero r) rfl), by
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hq]; omega⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [SimpleGraph.Walk.support_cons]
        have hi' : i' < r.support.length := by
          simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi; omega
        have hj' : j' < r.support.length := by
          simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hj; omega
        obtain ⟨q, hq⟩ := ih hi' hj' (by omega)
        exact ⟨q, by omega⟩

private lemma erdos1111_adj_of_walk_length_one {V : Type*} {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (hq : q.length = 1) : G.Adj a b := by
  cases q with
  | nil => simp at hq
  | cons h s =>
    cases s with
    | nil => exact h
    | cons _ _ => simp at hq

private lemma erdos1111_no_triangle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ a := G.ne_of_adj hca
  refine hfree {a, b, c} ⟨?_, ?_⟩
  · rintro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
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
  · rw [Finset.card_insert_of_notMem (by simp [h1, h3.symm]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]

theorem erdos_1111.variants.three_three :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      8 ≤ G.chromaticNumber → G.CliqueFree 3 →
        ∃ A B : Set V, Anticomplete G A B ∧
          3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  intro V _ G hchi hfree
  classical
  let OddLens : Set ℕ := {l : ℕ | Odd l ∧ ∃ (u : V) (w : G.Walk u u), w.length = l}
  have hOdd_ne : OddLens.Nonempty := by
    by_contra hemp
    have heven : ∀ (u : V) (w : G.Walk u u), Even w.length := fun u w => by
      by_contra hnot
      exact hemp ⟨w.length, Nat.not_even_iff_odd.mp hnot, u, w, rfl⟩
    have hcol2 : G.Colorable 2 := erdos1111_colorable_two_of_even_closed G heven
    have hle := (SimpleGraph.le_chromaticNumber_iff_colorable.mp
      (show ((8 : ℕ) : ℕ∞) ≤ G.chromaticNumber from hchi)) 2 hcol2
    omega
  set L : ℕ := sInf OddLens
  obtain ⟨hL_odd, v₀, w, hw_len⟩ : Odd L ∧ ∃ (u : V) (w : G.Walk u u), w.length = L :=
    Nat.sInf_mem hOdd_ne
  have hL_min : ∀ {l : ℕ} (u : V) (p : G.Walk u u), Odd l → p.length = l → L ≤ l :=
    fun u p ho hl => Nat.sInf_le ⟨ho, u, p, hl⟩
  have hL_ne1 : L ≠ 1 := by
    intro h1
    rw [h1] at hw_len
    cases w with
    | nil => simp at hw_len
    | cons h r =>
      cases r with
      | nil => exact G.loopless.irrefl _ h
      | cons _ _ => simp at hw_len
  have hL_ne3 : L ≠ 3 := by
    intro h3
    rw [h3] at hw_len
    cases w with
    | nil => simp at hw_len
    | cons h1 r1 =>
      cases r1 with
      | nil => simp at hw_len
      | cons h2 r2 =>
        cases r2 with
        | nil => simp at hw_len
        | cons h3 r3 =>
          cases r3 with
          | nil => exact erdos1111_no_triangle hfree h1 h2 h3
          | cons _ _ => simp at hw_len
  obtain ⟨k, hk_eq⟩ := hL_odd
  have hk2 : 2 ≤ k := by omega
  have hw_supp_len : w.support.length = L + 1 := by rw [w.length_support, hw_len]
  let vert : Fin L → V := fun i => w.support[i.1]'(by omega)
  have hstep_adj : ∀ {r : ℕ} (hr : r < L),
      G.Adj (w.support[r]'(by omega)) (w.support[r + 1]'(by omega)) := by
    intro r hr
    obtain ⟨q, hq⟩ := erdos1111_walk_segment w (i := r) (j := r + 1) (by omega) (by omega) (by omega)
    exact erdos1111_adj_of_walk_length_one q (by omega)
  have hend_eq_start : w.support[L]'(by omega) = vert ⟨0, by omega⟩ := by
    have h1 : w.support[w.length]'(by rw [w.length_support]; omega) = v₀ :=
      SimpleGraph.Walk.support_getElem_length w
    have h0 : w.support[0]'(by rw [w.length_support]; omega) = v₀ :=
      SimpleGraph.Walk.support_getElem_zero w
    have hL' : w.support[L]'(by omega) = w.support[w.length]'(by rw [w.length_support]; omega) := by
      congr 1; exact hw_len.symm
    exact hL'.trans (h1.trans h0.symm)
  let A : Set V := {x | x ∈ w.support}
  let S : Set V := A ∪ {x | ∃ a ∈ A, G.Adj x a}
  let B : Set V := Sᶜ
  have hS_nbr : ∀ x ∈ S, ∃ i : Fin L, G.Adj x (vert i) := by
    rintro x (hxA | ⟨a, haA, hxa⟩)
    · obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem hxA
      by_cases hrl : r < L
      · have hadj := hstep_adj hrl
        rw [hrx] at hadj
        by_cases hr1 : r + 1 < L
        · exact ⟨⟨r + 1, hr1⟩, hadj⟩
        · have heq : r + 1 = L := by omega
          refine ⟨⟨0, by omega⟩, ?_⟩
          rw [← hend_eq_start]
          have hL_r1 : w.support[L]'(by omega) = w.support[r + 1]'(by omega) := by
            congr 1; exact heq.symm
          rwa [hL_r1]
      · have heq : r = L := by omega
        have hx0 : x = vert ⟨0, by omega⟩ := by
          rw [← hrx, ← hend_eq_start]; congr 1
        refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hx0]
        exact hstep_adj (by omega : 0 < L)
    · obtain ⟨r, hr, hra⟩ := List.getElem_of_mem haA
      by_cases hrl : r < L
      · exact ⟨⟨r, hrl⟩, by dsimp only [vert]; rwa [hra]⟩
      · have heq : r = L := by omega
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [← hend_eq_start]
        have haL : w.support[L]'(by omega) = a := by
          rw [← hra]; congr 1; exact heq.symm
        rwa [haL]
  have hS_col5 : (G.induce S).Colorable 5 := by
    let idx : S → Fin L := fun x => Classical.choose (hS_nbr x.1 x.2)
    have hidx : ∀ x : S, G.Adj x.1 (vert (idx x)) := fun x => Classical.choose_spec (hS_nbr x.1 x.2)
    by_cases hk_eq2 : k = 2
    · refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨(idx x).1, by omega⟩) ?_⟩
      intro x y hadj heq
      have hij : idx x = idx y := Fin.ext (congrArg (fun z : Fin 5 => z.1) heq)
      have hx := hidx x
      have hy := hidx y
      rw [← hij] at hy
      exact erdos1111_no_triangle hfree hadj hy hx.symm
    · have hk3 : 3 ≤ k := by omega
      have hno_edge : ∀ (x y : S), G.Adj x.1 y.1 →
          (idx x).1 ≤ (idx y).1 → (idx x).1 % 2 = (idx y).1 % 2 →
          ((idx x).1 ≤ k ↔ (idx y).1 ≤ k) → False := by
        intro x y hadj hle hmod hside
        let i := idx x
        let j := idx y
        let d : ℕ := j.1 - i.1
        have hd_even : d % 2 = 0 := by omega
        have hd_le : d ≤ k := by
          by_cases hi : i.1 ≤ k
          · have hj := hside.mp hi; omega
          · have hj : ¬ j.1 ≤ k := fun h => hi (hside.mpr h)
            have hjL : j.1 < L := j.2
            omega
        obtain ⟨q, hq⟩ := erdos1111_walk_segment w (i := i.1) (j := j.1)
          (by omega) (by omega) hle
        let closed : G.Walk (vert i) (vert i) :=
          q.append (.cons (hidx y).symm (.cons hadj.symm (.cons (hidx x) .nil)))
        have hcl_len : closed.length = d + 3 := by
          dsimp only [closed]
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil, hq]
        have hcl_odd : Odd (d + 3) := ⟨d / 2 + 1, by omega⟩
        have hmin := hL_min (vert i) closed hcl_odd hcl_len
        omega
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => ⟨(idx x).1 % 2 + 2 * (if (idx x).1 ≤ k then 0 else 1), by
          split_ifs <;> omega⟩) ?_⟩
      intro x y hadj heq
      have hval := congrArg (fun z : Fin 5 => z.1) heq
      dsimp only at hval
      have hmod : (idx x).1 % 2 = (idx y).1 % 2 := by split_ifs at hval <;> omega
      have hside : (idx x).1 ≤ k ↔ (idx y).1 ≤ k := by split_ifs at hval <;> simp_all <;> omega
      rcases le_total (idx x).1 (idx y).1 with hxy | hyx
      · exact hno_edge x y hadj hxy hmod hside
      · exact hno_edge y x hadj.symm hyx hmod.symm hside.symm
  have hAnti : Anticomplete G A B := by
    refine ⟨?_, fun a ha b hb hab => hb (Or.inr ⟨a, ha, hab.symm⟩)⟩
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hxB (Or.inl hxA)
  have hA_chr : 3 ≤ (G.induce A).chromaticNumber := by
    change ((3 : ℕ) : ℕ∞) ≤ (G.induce A).chromaticNumber
    rw [SimpleGraph.le_chromaticNumber_iff_colorable]
    intro m ⟨C⟩
    by_contra hlt
    let c2 : A → Fin 2 := fun x => Fin.castLE (by omega) (C x)
    have hc2 : ∀ u v : A, G.Adj u.1 v.1 → c2 u ≠ c2 v := fun u v hadj heq =>
      C.valid hadj (Fin.castLE_injective (by omega) heq)
    have hev : Even w.length :=
      (erdos1111_fin2_walk c2 hc2 w (fun _ hx => hx)).mp rfl
    rw [hw_len] at hev
    exact (Nat.not_even_iff_odd.mpr ⟨k, hk_eq⟩) hev
  have hB_chr : 3 ≤ (G.induce B).chromaticNumber := by
    change ((3 : ℕ) : ℕ∞) ≤ (G.induce B).chromaticNumber
    rw [SimpleGraph.le_chromaticNumber_iff_colorable]
    intro m ⟨C₂⟩
    by_contra hlt
    obtain ⟨C₁⟩ := hS_col5
    let C : G.Coloring (Fin 7) := SimpleGraph.Coloring.mk
      (fun x => if hx : x ∈ S then ⟨(C₁ ⟨x, hx⟩).1, by omega⟩
        else ⟨5 + (C₂ ⟨x, hx⟩).1, by omega⟩)
      fun {x y} hadj heq => by
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · rw [dif_pos hx, dif_pos hy] at heq
          exact C₁.valid (show (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
            (Fin.ext (congrArg (fun z : Fin 7 => z.1) heq))
        · rw [dif_pos hx, dif_neg hy] at heq
          have hval := congrArg (fun z : Fin 7 => z.1) heq
          dsimp only at hval; omega
        · rw [dif_neg hx, dif_pos hy] at heq
          have hval := congrArg (fun z : Fin 7 => z.1) heq
          dsimp only at hval; omega
        · rw [dif_neg hx, dif_neg hy] at heq
          have hval := congrArg (fun z : Fin 7 => z.1) heq
          dsimp only at hval
          exact C₂.valid (show (G.induce B).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj) (Fin.ext (by omega))
    have hcontra := (SimpleGraph.le_chromaticNumber_iff_colorable.mp
      (show ((8 : ℕ) : ℕ∞) ≤ G.chromaticNumber from hchi)) 7 ⟨C⟩
    omega
  exact ⟨A, B, hAnti, hA_chr, hB_chr⟩

end OpenProofs.Erdos1111
