import FormalConjectures.ErdosProblems.«1010»
import OpenProofs.Lib.Erdos1010Algebra

/-!
# `Erdos1010.erdos_1010`

Upstream: `Erdos1010.erdos_1010` (category research solved), `FormalConjectures/ErdosProblems/1010.lean` line 54.
Proof idea: Choose a maximum cut `(A, B)` of `G` with `a = |A| ≤ |B| = b`, writing `k = e(A) + e(B) = t + Δ + r` where `Δ = ⌊n^2/4⌋ - ab` and `r = ab - e(A, B)`. When `r = 0` or `k ≤ a`, counting crossing triangles directly beats `t ⌊n/2⌋` via `a(t + Δ) ≥ t ⌊n/2⌋`. When `k > a` and `k ≥ 2t`, summing the global max-cut bound over all vertex neighborhoods `(N(u), N(u)ᶜ)` gives `6T ≥ nk + ∑ d(v)^2 - ne`, which implies `T ≥ t ⌊n/2⌋` by Cauchy–Schwarz. In the remaining range `a < k < 2t` with `r ≥ 1`, we decompose the missing-edge penalty sums on `A` and `B` into level-set layers, apply a uniform two-line bound to every layer, couple the top layers across the cut, and finish via a denominator-free Lagrangian decoupling in `OpenProofs.Lib.Erdos1010Algebra`.
-/

open SimpleGraph
open Erdos1010
open OpenProofs.Lib.Erdos1010Algebra
open scoped Classical

namespace OpenProofs.Erdos1010

private noncomputable def dIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (G.Adj v)).card

private noncomputable def eIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card

private noncomputable def eCross {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => (∃ u ∈ A, u ∈ e) ∧ (∃ v ∈ B, v ∈ e)).card

private lemma dIn_le_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    dIn G S v ≤ S.card :=
  Finset.card_filter_le S (G.Adj v)

private lemma dIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    dIn G Finset.univ v = G.degree v := by
  unfold dIn
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma eCross_symm {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    eCross G B A = eCross G A B := by
  unfold eCross
  congr 1
  ext e
  simp [and_comm]

private lemma eCross_disj_eq_sum_dIn {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    eCross G A B = ∑ x ∈ A, dIn G B x := by
  unfold eCross dIn
  have hprod : ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card =
      ∑ x ∈ A, (B.filter (G.Adj x)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [← hprod]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨G.mem_edgeFinset.mpr hp.2, ⟨p.1, hp.1.1, by simp⟩, ⟨p.2, hp.1.2, by simp⟩⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      exact Finset.disjoint_left.mp hdisj hp1.1.1 (h1 ▸ hp2.1.2)
  · intro e he
    simp only [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he.1
      rcases he.2.1 with ⟨a, haA, hae⟩
      rcases he.2.2 with ⟨b, hbB, hbe⟩
      simp only [Sym2.mem_iff] at hae hbe
      rcases hae with rfl | rfl <;> rcases hbe with rfl | rfl
      · exact absurd hbB (Finset.disjoint_left.mp hdisj haA)
      · exact ⟨(a, b), by simp [haA, hbB, hadj], rfl⟩
      · exact ⟨(a, b), by simp [haA, hbB, hadj.symm], Sym2.eq_swap⟩
      · exact absurd hbB (Finset.disjoint_left.mp hdisj haA)

private lemma eIn_add_eCross_compl {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    eIn G A + eIn G Aᶜ + eCross G A Aᶜ = G.edgeFinset.card := by
  unfold eIn eCross
  set EA := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A
  set EB := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ Aᶜ
  set EC := G.edgeFinset.filter fun e => (∃ u ∈ A, u ∈ e) ∧ (∃ v ∈ Aᶜ, v ∈ e)
  have hdAB : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e hA hB
    simp only [EA, EB, Finset.mem_filter] at hA hB
    induction e using Sym2.ind with
    | _ u v =>
      have huA := hA.2 u (by simp)
      have huB := hB.2 u (by simp)
      exact (Finset.mem_compl.mp huB) huA
  have hdAC : Disjoint EA EC := by
    rw [Finset.disjoint_left]
    intro e hA hC
    simp only [EA, EC, Finset.mem_filter] at hA hC
    rcases hC.2.2 with ⟨v, hvB, hve⟩
    exact (Finset.mem_compl.mp hvB) (hA.2 v hve)
  have hdBC : Disjoint EB EC := by
    rw [Finset.disjoint_left]
    intro e hB hC
    simp only [EB, EC, Finset.mem_filter] at hB hC
    rcases hC.2.1 with ⟨u, huA, hue⟩
    exact (Finset.mem_compl.mp (hB.2 u hue)) huA
  have hunion : (EA ∪ EB) ∪ EC = G.edgeFinset := by
    ext e
    simp only [Finset.mem_union, EA, EB, EC, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · left; left; refine ⟨he, fun w hw => ?_⟩
          simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
        · right; refine ⟨he, ⟨u, hu, by simp⟩, ⟨v, Finset.mem_compl.mpr hv, by simp⟩⟩
        · right; refine ⟨he, ⟨v, hv, by simp⟩, ⟨u, Finset.mem_compl.mpr hu, by simp⟩⟩
        · left; right; refine ⟨he, fun w hw => ?_⟩
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> exact Finset.mem_compl.mpr (by assumption)
  rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩),
    Finset.card_union_of_disjoint hdAB]

private lemma sum_dIn_mul_eq_sum_edges {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (g : Fin n → ℕ) :
    ∑ x ∈ S, dIn G S x * g x =
      ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
        Sym2.lift ⟨fun x y => g x + g y, fun _ _ => add_comm _ _⟩ e := by
  set P := (S ×ˢ S).filter fun p => G.Adj p.1 p.2
  set E := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S
  have hLHS : ∑ p ∈ P, g p.1 = ∑ x ∈ S, dIn G S x * g x := by
    simp only [P, dIn, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [← hLHS]
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E := by
    intro p hp
    simp only [P, E, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨G.mem_edgeFinset.mpr hp.2, fun v hv => ?_⟩
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hp.1.1
    · exact hp.1.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [E, Finset.mem_filter] at he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he.1
    have hne : u ≠ v := G.ne_of_adj hadj
    have huS : u ∈ S := he.2 u (by simp)
    have hvS : v ∈ S := he.2 v (by simp)
    have hfib : P.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨huS, hvS⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hvS, huS⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    rfl

private lemma sum_dIn_eq_two_mul_eIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∑ x ∈ S, dIn G S x = 2 * eIn G S := by
  have h := sum_dIn_mul_eq_sum_edges G S (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold eIn
  have h2 : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
      Sym2.lift ⟨fun _ _ => (1 : ℕ) + 1, fun _ _ => add_comm _ _⟩ e = 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ x y => rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma eCross_erase_compl {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) {x : Fin n} (hx : x ∈ S) :
    eCross G (S.erase x) (S.erase x)ᶜ + dIn G Sᶜ x = eCross G S Sᶜ + dIn G S x := by
  rw [eCross_disj_eq_sum_dIn G disjoint_compl_right,
    eCross_disj_eq_sum_dIn G disjoint_compl_right]
  have hcompl : (S.erase x)ᶜ = insert x Sᶜ := by
    ext y
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
    by_cases hy : y = x
    · subst hy; simp [hx]
    · simp [hy]
  have hx_not : x ∉ Sᶜ := by simp [hx]
  have hsum_split : ∑ u ∈ S, dIn G Sᶜ u = dIn G Sᶜ x + ∑ u ∈ S.erase x, dIn G Sᶜ u :=
    (Finset.add_sum_erase S (fun u => dIn G Sᶜ u) hx).symm
  have hstep : ∀ u ∈ S.erase x,
      dIn G (S.erase x)ᶜ u = dIn G Sᶜ u + if G.Adj x u then 1 else 0 := by
    intro u _
    unfold dIn
    rw [hcompl, Finset.filter_insert]
    by_cases h : G.Adj u x
    · rw [if_pos h, if_pos h.symm,
        Finset.card_insert_of_notMem (fun hm => hx_not (Finset.mem_filter.mp hm).1)]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), add_zero]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hsum_split]
  have hind : ∑ u ∈ S.erase x, (if G.Adj x u then 1 else 0) = dIn G S x := by
    unfold dIn
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, huS⟩, hadj⟩; exact ⟨huS, hadj⟩
    · rintro ⟨huS, hadj⟩; exact ⟨⟨(G.ne_of_adj hadj).symm, huS⟩, hadj⟩
  rw [hind]
  omega

private lemma sum_dIn_subset_le {n : ℕ} (G : SimpleGraph (Fin n))
    {S T : Finset (Fin n)} (hTS : T ⊆ S) :
    ∑ x ∈ T, dIn G S x ≤ eIn G S + T.card * (T.card - 1) / 2 := by
  have hsplit : ∀ x ∈ T, dIn G S x = dIn G T x + dIn G (S \ T) x := by
    intro x _
    unfold dIn
    have hdisj : Disjoint (T.filter (G.Adj x)) ((S \ T).filter (G.Adj x)) :=
      Finset.disjoint_filter_filter disjoint_sdiff_self_right
    have hunion : T.filter (G.Adj x) ∪ (S \ T).filter (G.Adj x) = S.filter (G.Adj x) := by
      rw [← Finset.filter_union, Finset.union_sdiff_of_subset hTS]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_dIn_eq_two_mul_eIn,
    ← eCross_disj_eq_sum_dIn G disjoint_sdiff_self_right]
  have heIn_le : eIn G T + eCross G T (S \ T) ≤ eIn G S := by
    unfold eIn eCross
    have hdisj : Disjoint (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ T)
        (G.edgeFinset.filter fun e => (∃ u ∈ T, u ∈ e) ∧ (∃ v ∈ S \ T, v ∈ e)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rcases h2.2.2 with ⟨v, hv, hve⟩
      exact (Finset.mem_sdiff.mp hv).2 (h1.2 v hve)
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card fun e he => ?_
    simp only [Finset.mem_union, Finset.mem_filter] at he ⊢
    rcases he with ⟨heG, hall⟩ | ⟨heG, ⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩
    · exact ⟨heG, fun w hw => hTS (hall w hw)⟩
    · refine ⟨heG, fun w hw => ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hue hve hw
        have huS : u ∈ S := hTS hu
        have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
        have hne : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact absurd rfl hne
        · rcases hw with rfl | rfl <;> assumption
        · rcases hw with rfl | rfl <;> assumption
        · exact absurd rfl hne
  have h2eT : 2 * eIn G T ≤ T.card * (T.card - 1) := by
    rw [← sum_dIn_eq_two_mul_eIn]
    calc ∑ x ∈ T, dIn G T x
        ≤ ∑ _x ∈ T, (T.card - 1) := by
          refine Finset.sum_le_sum fun x hx => ?_
          unfold dIn
          have hsub : T.filter (G.Adj x) ⊆ T.erase x := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_erase] at hy ⊢
            exact ⟨(G.ne_of_adj hy.2).symm, hy.1⟩
          calc (T.filter (G.Adj x)).card ≤ (T.erase x).card := Finset.card_le_card hsub
            _ = T.card - 1 := Finset.card_erase_of_mem hx
      _ = T.card * (T.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  omega

private lemma sum_eIn_neighborFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v : Fin n, eIn G (G.neighborFinset v) = 3 * (G.cliqueFinset 3).card := by
  set X := Finset.univ.sigma fun v : Fin n =>
    G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ G.neighborFinset v
  have hX : X.card = ∑ v : Fin n, eIn G (G.neighborFinset v) := by
    simp only [X, eIn, Finset.card_sigma]
  rw [← hX]
  have hmaps : ∀ p ∈ X, insert p.1 p.2.toFinset ∈ G.cliqueFinset 3 := by
    intro p hp
    simp only [X, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    rcases p with ⟨v, e⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeFinset.mp hp.1
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (hp.2 x (by simp))
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (hp.2 y (by simp))
      have hne1 : v ≠ x := G.ne_of_adj hvx
      have hne2 : v ≠ y := G.ne_of_adj hvy
      have hne3 : x ≠ y := G.ne_of_adj hxy
      rw [G.mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Sym2.mem_toFinset,
          Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hvx
        · exact hvy
        · exact hvx.symm
        · exact absurd rfl hab
        · exact hxy
        · exact hvy.symm
        · exact hxy.symm
        · exact absurd rfl hab
      · have hto : s(x, y).toFinset = {x, y} := by
          ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]
        rw [hto, Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_pair hne3]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ t ∈ G.cliqueFinset 3,
      (X.filter fun p => insert p.1 p.2.toFinset = t).card = 3 := by
    intro t ht
    rw [G.mem_cliqueFinset_iff] at ht
    rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hAB : G.Adj a b := ht.1 (by simp) (by simp) hab
    have hAC : G.Adj a c := ht.1 (by simp) (by simp) hac
    have hBC : G.Adj b c := ht.1 (by simp) (by simp) hbc
    have heq_set : X.filter (fun p => insert p.1 p.2.toFinset = ({a, b, c} : Finset (Fin n))) =
        {⟨a, s(b, c)⟩, ⟨b, s(a, c)⟩, ⟨c, s(a, b)⟩} := by
      ext ⟨v, e⟩
      simp only [X, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq]
      constructor
      · rintro ⟨⟨heG, hall⟩, hins⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := G.mem_edgeFinset.mp heG
          have hvx : v ≠ x := G.ne_of_adj ((G.mem_neighborFinset v x).mp (hall x (by simp)))
          have hvy : v ≠ y := G.ne_of_adj ((G.mem_neighborFinset v y).mp (hall y (by simp)))
          have hne : x ≠ y := G.ne_of_adj hxy
          have hmem : ∀ w, w ∈ ({v, x, y} : Finset (Fin n)) ↔ w ∈ ({a, b, c} : Finset (Fin n)) := by
            intro w
            rw [← hins]
            simp [Sym2.mem_toFinset, Sym2.mem_iff]
          have hv_mem : v ∈ ({a, b, c} : Finset (Fin n)) := (hmem v).mp (by simp)
          have hx_mem : x ∈ ({a, b, c} : Finset (Fin n)) := (hmem x).mp (by simp)
          have hy_mem : y ∈ ({a, b, c} : Finset (Fin n)) := (hmem y).mp (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem hx_mem hy_mem
          rcases hv_mem with rfl | rfl | rfl
          · left; refine ⟨rfl, ?_⟩
            rcases hx_mem with rfl | rfl | rfl
            · exact absurd rfl hvx
            · rcases hy_mem with rfl | rfl | rfl
              · exact absurd rfl hvy
              · exact absurd rfl hne
              · rfl
            · rcases hy_mem with rfl | rfl | rfl
              · exact absurd rfl hvy
              · exact Sym2.eq_swap
              · exact absurd rfl hne
          · right; left; refine ⟨rfl, ?_⟩
            rcases hx_mem with rfl | rfl | rfl
            · rcases hy_mem with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact absurd rfl hvy
              · rfl
            · exact absurd rfl hvx
            · rcases hy_mem with rfl | rfl | rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hvy
              · exact absurd rfl hne
          · right; right; refine ⟨rfl, ?_⟩
            rcases hx_mem with rfl | rfl | rfl
            · rcases hy_mem with rfl | rfl | rfl
              · exact absurd rfl hne
              · rfl
              · exact absurd rfl hvy
            · rcases hy_mem with rfl | rfl | rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hne
              · exact absurd rfl hvy
            · exact absurd rfl hvx
      · rintro (⟨hv, he⟩ | ⟨hv, he⟩ | ⟨hv, he⟩)
        · rw [hv, he]
          refine ⟨⟨G.mem_edgeFinset.mpr hBC, fun w hw => ?_⟩, ?_⟩
          · simp only [Sym2.mem_iff] at hw
            rcases hw with hw | hw
            · rw [hw]; exact (G.mem_neighborFinset a b).mpr hAB
            · rw [hw]; exact (G.mem_neighborFinset a c).mpr hAC
          · ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]
        · rw [hv, he]
          refine ⟨⟨G.mem_edgeFinset.mpr hAC, fun w hw => ?_⟩, ?_⟩
          · simp only [Sym2.mem_iff] at hw
            rcases hw with hw | hw
            · rw [hw]; exact (G.mem_neighborFinset b a).mpr hAB.symm
            · rw [hw]; exact (G.mem_neighborFinset b c).mpr hBC
          · ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]; tauto
        · rw [hv, he]
          refine ⟨⟨G.mem_edgeFinset.mpr hAB, fun w hw => ?_⟩, ?_⟩
          · simp only [Sym2.mem_iff] at hw
            rcases hw with hw | hw
            · rw [hw]; exact (G.mem_neighborFinset c a).mpr hAC.symm
            · rw [hw]; exact (G.mem_neighborFinset c b).mpr hBC.symm
          · ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]; tauto
    rw [heq_set, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_eIn_compl_neighborFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ u : Fin n, eIn G (G.neighborFinset u)ᶜ + ∑ v : Fin n, G.degree v ^ 2 =
      n * G.edgeFinset.card + 3 * (G.cliqueFinset 3).card := by
  have hdeg_sq : ∑ v : Fin n, G.degree v ^ 2 =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y => G.degree x + G.degree y, fun _ _ => add_comm _ _⟩ e := by
    have h := sum_dIn_mul_eq_sum_edges G Finset.univ (fun v => G.degree v)
    have hfilt : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset (Fin n))) =
        G.edgeFinset := by
      ext e; simp
    rw [hfilt] at h
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [dIn_univ, sq]
  have hswap1 : ∑ u : Fin n, eIn G (G.neighborFinset u)ᶜ =
      ∑ e ∈ G.edgeFinset, (Finset.univ.filter fun u => ∀ w ∈ e, w ∈ (G.neighborFinset u)ᶜ).card := by
    simp only [eIn, Finset.card_filter]
    exact Finset.sum_comm
  have hswap2 : ∑ u : Fin n, eIn G (G.neighborFinset u) =
      ∑ e ∈ G.edgeFinset, (Finset.univ.filter fun u => ∀ w ∈ e, w ∈ G.neighborFinset u).card := by
    simp only [eIn, Finset.card_filter]
    exact Finset.sum_comm
  rw [hdeg_sq, hswap1, ← sum_eIn_neighborFinset, hswap2, ← Finset.sum_add_distrib]
  have hconst : n * G.edgeFinset.card = ∑ _e ∈ G.edgeFinset, n := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    have h1 : (Finset.univ.filter fun u => ∀ w ∈ s(x, y), w ∈ (G.neighborFinset u)ᶜ) =
        (G.neighborFinset x ∪ G.neighborFinset y)ᶜ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_union, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h hxy
        rcases hxy with hux | huy
        · exact h x (by simp) hux.symm
        · exact h y (by simp) huy.symm
      · intro h w hw hwu
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact h (Or.inl hwu.symm)
        · exact h (Or.inr hwu.symm)
    have h2 : (Finset.univ.filter fun u => ∀ w ∈ s(x, y), w ∈ G.neighborFinset u) =
        G.neighborFinset x ∩ G.neighborFinset y := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro h; exact ⟨(h x (by simp)).symm, (h y (by simp)).symm⟩
      · rintro ⟨hx, hy⟩ w hw
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hx.symm
        · exact hy.symm
    rw [h1, h2]
    change ((G.neighborFinset x ∪ G.neighborFinset y)ᶜ).card + (G.degree x + G.degree y) =
      n + (G.neighborFinset x ∩ G.neighborFinset y).card
    have hc := Finset.card_compl (G.neighborFinset x ∪ G.neighborFinset y)
    rw [Fintype.card_fin] at hc
    have hui := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hui
    have hle : (G.neighborFinset x ∪ G.neighborFinset y).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
    omega

private lemma half_crossing_triangles {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Sᶜ.card * eIn G S ≤
      ((G.cliqueFinset 3).filter fun t => (t ∩ S).card = 2).card +
        ∑ x ∈ S, dIn G S x * (Sᶜ.card - dIn G Sᶜ x) := by
  set E := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S
  set P := E.sigma fun e => Sᶜ.filter fun z => ∀ w ∈ e, G.Adj w z
  have hP_card : P.card = ∑ e ∈ E, (Sᶜ.filter fun z => ∀ w ∈ e, G.Adj w z).card := by
    simp only [P, Finset.card_sigma]
  have hP_eq : P.card = ((G.cliqueFinset 3).filter fun t => (t ∩ S).card = 2).card := by
    refine Finset.card_bij (fun p _ => insert p.2 p.1.toFinset) ?_ ?_ ?_
    · intro ⟨e, z⟩ hp
      simp only [P, E, Finset.mem_sigma, Finset.mem_filter] at hp
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := G.mem_edgeFinset.mp hp.1.1
        have hxS : x ∈ S := hp.1.2 x (by simp)
        have hyS : y ∈ S := hp.1.2 y (by simp)
        have hzSc : z ∈ Sᶜ := hp.2.1
        have hxz : G.Adj x z := hp.2.2 x (by simp)
        have hyz : G.Adj y z := hp.2.2 y (by simp)
        have hne_xy : x ≠ y := G.ne_of_adj hxy
        have hne_zx : z ≠ x := (G.ne_of_adj hxz).symm
        have hne_zy : z ≠ y := (G.ne_of_adj hyz).symm
        have hto : s(x, y).toFinset = {x, y} := by
          ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]
        rw [Finset.mem_filter, G.mem_cliqueFinset_iff, hto]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
            Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact hxz.symm
          · exact hyz.symm
          · exact hxz
          · exact absurd rfl hab
          · exact hxy
          · exact hyz
          · exact hxy.symm
          · exact absurd rfl hab
        · rw [Finset.card_insert_of_notMem (by simp [hne_zx, hne_zy]), Finset.card_pair hne_xy]
        · have hinter : ({z, x, y} : Finset (Fin n)) ∩ S = {x, y} := by
            ext w
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hwS⟩
              · exact absurd hwS (Finset.mem_compl.mp hzSc)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hxS⟩
              · exact ⟨Or.inr (Or.inr rfl), hyS⟩
          rw [hinter, Finset.card_pair hne_xy]
    · intro ⟨e1, z1⟩ hp1 ⟨e2, z2⟩ hp2 heq
      simp only [P, E, Finset.mem_sigma, Finset.mem_filter] at hp1 hp2
      have hsub1 : ∀ w ∈ e1.toFinset, w ∈ S := fun w hw => hp1.1.2 w (Sym2.mem_toFinset.mp hw)
      have hsub2 : ∀ w ∈ e2.toFinset, w ∈ S := fun w hw => hp2.1.2 w (Sym2.mem_toFinset.mp hw)
      have hz1 : z1 ∉ S := Finset.mem_compl.mp hp1.2.1
      have hz2 : z2 ∉ S := Finset.mem_compl.mp hp2.2.1
      have hz_eq : z1 = z2 := by
        have h1 : z1 ∈ insert z2 e2.toFinset := heq ▸ Finset.mem_insert_self z1 e1.toFinset
        rcases Finset.mem_insert.mp h1 with h | h
        · exact h
        · exact absurd (hsub2 z1 h) hz1
      subst hz_eq
      have hto_eq : e1.toFinset = e2.toFinset := by
        ext w
        have hm := Finset.ext_iff.mp heq w
        simp only [Finset.mem_insert] at hm
        constructor
        · intro hw
          rcases hm.mp (Or.inr hw) with rfl | h
          · exact absurd (hsub1 w hw) hz1
          · exact h
        · intro hw
          rcases hm.mpr (Or.inr hw) with rfl | h
          · exact absurd (hsub2 w hw) hz1
          · exact h
      have he_eq : e1 = e2 := by
        induction e1 using Sym2.ind with
        | _ x1 y1 =>
          induction e2 using Sym2.ind with
          | _ x2 y2 =>
            have hx1 : x1 ∈ s(x2, y2).toFinset := hto_eq ▸ Sym2.mem_toFinset.mpr (by simp)
            have hy1 : y1 ∈ s(x2, y2).toFinset := hto_eq ▸ Sym2.mem_toFinset.mpr (by simp)
            have hne1 : x1 ≠ y1 := G.ne_of_adj (G.mem_edgeFinset.mp hp1.1.1)
            simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx1 hy1
            rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
            · exact absurd rfl hne1
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne1
      cases he_eq; rfl
    · intro t ht
      simp only [Finset.mem_filter, G.mem_cliqueFinset_iff] at ht
      rcases Finset.card_eq_two.mp ht.2 with ⟨x, y, hxy_ne, hinter⟩
      have hx_in : x ∈ t ∧ x ∈ S := Finset.mem_inter.mp (hinter ▸ by simp)
      have hy_in : y ∈ t ∧ y ∈ S := Finset.mem_inter.mp (hinter ▸ by simp)
      have hcard_sdiff : (t \ S).card = 1 := by
        have htc : t.card = 3 := ht.1.2
        have := Finset.card_sdiff_add_card_inter t S
        omega
      rcases Finset.card_eq_one.mp hcard_sdiff with ⟨z, hz_eq⟩
      have hz_in : z ∈ t ∧ z ∉ S := Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)
      have hxy : G.Adj x y := ht.1.1 hx_in.1 hy_in.1 hxy_ne
      have hxz : G.Adj x z := ht.1.1 hx_in.1 hz_in.1 (fun h => hz_in.2 (h ▸ hx_in.2))
      have hyz : G.Adj y z := ht.1.1 hy_in.1 hz_in.1 (fun h => hz_in.2 (h ▸ hy_in.2))
      refine ⟨⟨s(x, y), z⟩, ?_, ?_⟩
      · simp only [P, E, Finset.mem_sigma, Finset.mem_filter]
        refine ⟨⟨G.mem_edgeFinset.mpr hxy, fun w hw => ?_⟩, Finset.mem_compl.mpr hz_in.2, fun w hw => ?_⟩
        · simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact hx_in.2
          · exact hy_in.2
        · simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact hxz
          · exact hyz
      · ext w
        simp only [Finset.mem_insert, Sym2.mem_toFinset, Sym2.mem_iff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact hz_in.1
          · exact hx_in.1
          · exact hy_in.1
        · intro hwt
          by_cases hwS : w ∈ S
          · have : w ∈ ({x, y} : Finset (Fin n)) := hinter ▸ Finset.mem_inter.mpr ⟨hwt, hwS⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · have : w ∈ ({z} : Finset (Fin n)) := hz_eq ▸ Finset.mem_sdiff.mpr ⟨hwt, hwS⟩
            exact Or.inl (Finset.mem_singleton.mp this)
  rw [← hP_eq, hP_card, sum_dIn_mul_eq_sum_edges]
  have hconst : Sᶜ.card * eIn G S = ∑ _e ∈ E, Sᶜ.card := by
    unfold eIn; rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    change Sᶜ.card ≤ (Sᶜ.filter fun z => ∀ w ∈ s(x, y), G.Adj w z).card +
      ((Sᶜ.card - dIn G Sᶜ x) + (Sᶜ.card - dIn G Sᶜ y))
    have hfilt : (Sᶜ.filter fun z => ∀ w ∈ s(x, y), G.Adj w z) =
        Sᶜ.filter (G.Adj x) ∩ Sᶜ.filter (G.Adj y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_inter, Sym2.mem_iff]
      constructor
      · rintro ⟨hz, h⟩; exact ⟨⟨hz, h x (Or.inl rfl)⟩, ⟨hz, h y (Or.inr rfl)⟩⟩
      · rintro ⟨⟨hz, hx⟩, ⟨_, hy⟩⟩
        refine ⟨hz, fun w hw => ?_⟩
        rcases hw with rfl | rfl <;> assumption
    rw [hfilt]
    have hui := Finset.card_union_add_card_inter (Sᶜ.filter (G.Adj x)) (Sᶜ.filter (G.Adj y))
    have hunion_le : (Sᶜ.filter (G.Adj x) ∪ Sᶜ.filter (G.Adj y)).card ≤ Sᶜ.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hx_le : dIn G Sᶜ x ≤ Sᶜ.card := dIn_le_card G Sᶜ x
    have hy_le : dIn G Sᶜ y ≤ Sᶜ.card := dIn_le_card G Sᶜ y
    unfold dIn at hx_le hy_le ⊢
    omega

private lemma crossing_triangles_bound {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Aᶜ.card * eIn G A + A.card * eIn G Aᶜ ≤
      (G.cliqueFinset 3).card +
        ∑ x ∈ A, dIn G A x * (Aᶜ.card - dIn G Aᶜ x) +
        ∑ y ∈ Aᶜ, dIn G Aᶜ y * (A.card - dIn G A y) := by
  have hA := half_crossing_triangles G A
  have hB := half_crossing_triangles G Aᶜ
  rw [compl_compl] at hB
  set TA := (G.cliqueFinset 3).filter fun t => (t ∩ A).card = 2
  set TB := (G.cliqueFinset 3).filter fun t => (t ∩ Aᶜ).card = 2
  have hdisj : Disjoint TA TB := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [TA, TB, Finset.mem_filter, G.mem_cliqueFinset_iff] at htA htB
    have hpart : (t ∩ A).card + (t ∩ Aᶜ).card = t.card := by
      have hd : Disjoint (t ∩ A) (t ∩ Aᶜ) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
      rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ]
    have htc : t.card = 3 := htA.1.2
    omega
  have hsum_le : TA.card + TB.card ≤ (G.cliqueFinset 3).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  omega

/-- Pure `Finset` layer-cake decomposition of `∑ x ∈ S, d x * u x`. -/
private lemma layer_cake_extract {n : ℕ} (S : Finset (Fin n)) (d u : Fin n → ℕ) (m b r : ℕ)
    (hr1 : 1 ≤ r) (hsum_u : ∑ x ∈ S, u x = r)
    (hloc : ∀ x ∈ S, d x + u x ≤ b)
    (hsum_d : ∑ x ∈ S, d x = 2 * m)
    (hsub : ∀ T ⊆ S, ∑ x ∈ T, d x ≤ m + T.card * (T.card - 1) / 2) :
    let U := S.sup u
    let c1 := (S.filter fun x => 1 ≤ u x).card
    ∃ h t_tail W : ℕ,
      1 ≤ c1 ∧ 1 + h + t_tail = U ∧ c1 + W + t_tail = r ∧
      2 * h ≤ W ∧ W ≤ h * c1 ∧
      2 * ((∑ x ∈ S, d x * u x : ℕ) : ℤ) ≤
        ((if c1 = 1 then 2 else 4 : ℕ) : ℤ) * m + W * (m + 1) + 2 * t_tail * m ∧
      2 * ((∑ x ∈ S, d x * u x : ℕ) : ℤ) ≤
        2 * m + (c1 : ℤ) * ((c1 : ℤ) - 1) + W * (m + 1) +
          (t_tail : ℤ) * (2 * b - t_tail - 2 * h - 3) := by
  intro U c1
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum_u; omega
  obtain ⟨x_max, hx_max_S, hx_max_eq⟩ := Finset.exists_mem_eq_sup S hSne u
  have hU1 : 1 ≤ U := by
    by_contra hU0
    have hUzero : U = 0 := by omega
    have hall0 : ∀ x ∈ S, u x = 0 := fun x hx => Nat.le_zero.mp (hUzero ▸ Finset.le_sup (f := u) hx)
    rw [Finset.sum_eq_zero hall0] at hsum_u; omega
  set L : ℕ → Finset (Fin n) := fun j => S.filter fun x => j ≤ u x
  set c : ℕ → ℕ := fun j => (L j).card
  have hc_mono : ∀ {i j : ℕ}, i ≤ j → c j ≤ c i := fun hij =>
    Finset.card_le_card fun x hx => by
      simp only [L, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, le_trans hij hx.2⟩
  have hc_pos : ∀ j ∈ Finset.Icc 1 U, 1 ≤ c j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmem : x_max ∈ L j := by
      simp only [L, Finset.mem_filter]
      exact ⟨hx_max_S, hx_max_eq ▸ hj.2⟩
    exact Finset.card_pos.mpr ⟨x_max, hmem⟩
  have hc1_pos : 1 ≤ c1 := hc_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hU1⟩)
  -- Layer-cake identities
  have hlayer_u : ∑ j ∈ Finset.Icc 1 U, c j = r := by
    rw [← hsum_u]
    simp only [c, L, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hux : u x ≤ U := Finset.le_sup (f := u) hx
    rw [← Finset.card_filter]
    have heq : (Finset.Icc 1 U).filter (fun j => j ≤ u x) = Finset.Icc 1 (u x) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [heq, Nat.card_Icc]; omega
  have hlayer_du : ∑ j ∈ Finset.Icc 1 U, ∑ x ∈ L j, d x = ∑ x ∈ S, d x * u x := by
    simp only [L, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hux : u x ≤ U := Finset.le_sup (f := u) hx
    rw [← Finset.sum_filter]
    have heq : (Finset.Icc 1 U).filter (fun j => j ≤ u x) = Finset.Icc 1 (u x) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [heq, Finset.sum_const, smul_eq_mul, Nat.card_Icc, mul_comm]
    have : u x + 1 - 1 = u x := by omega
    rw [this]
  set H := (Finset.Icc 2 U).filter fun j => 2 ≤ c j
  set Tt := (Finset.Icc 2 U).filter fun j => ¬(2 ≤ c j)
  set h := H.card
  set t_tail := Tt.card
  set W := ∑ j ∈ H, c j
  have hHT_disj : Disjoint H Tt := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hHT_union : H ∪ Tt = Finset.Icc 2 U := by
    ext j; simp only [H, Tt, Finset.mem_union, Finset.mem_filter]; tauto
  have hht_eq : 1 + h + t_tail = U := by
    have := Finset.card_union_of_disjoint hHT_disj
    rw [hHT_union, Nat.card_Icc] at this
    omega
  have hIcc_split : Finset.Icc 1 U = insert 1 (Finset.Icc 2 U) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not_mem : 1 ∉ Finset.Icc 2 U := by simp
  have hTt_one : ∀ j ∈ Tt, c j = 1 := by
    intro j hj
    simp only [Tt, Finset.mem_filter, Finset.mem_Icc] at hj
    have hpos := hc_pos j (Finset.mem_Icc.mpr ⟨by omega, hj.1.2⟩)
    omega
  have hsum_c : c1 + W + t_tail = r := by
    rw [← hlayer_u, hIcc_split, Finset.sum_insert h1_not_mem, ← hHT_union,
      Finset.sum_union hHT_disj]
    have hTt_sum : ∑ j ∈ Tt, c j = t_tail := by
      rw [Finset.sum_congr rfl hTt_one, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hTt_sum]
    change c1 + W + t_tail = c1 + (W + t_tail)
    omega
  have hW_lo : 2 * h ≤ W := by
    have : ∑ _j ∈ H, 2 ≤ ∑ j ∈ H, c j :=
      Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
    simpa [h, W, mul_comm] using this
  have hW_hi : W ≤ h * c1 := by
    have : ∑ j ∈ H, c j ≤ ∑ _j ∈ H, c1 :=
      Finset.sum_le_sum fun j hj => hc_mono (by have := (Finset.mem_filter.mp hj).1; rw [Finset.mem_Icc] at this; omega)
    simpa [h, W] using this
  -- Identify H = Icc 2 (1 + h) and Tt = Icc (2 + h) U
  have hH_eq : H = Finset.Icc 2 (1 + h) := by
    ext j
    simp only [Finset.mem_Icc]
    constructor
    · intro hj
      have hjI : 2 ≤ j ∧ j ≤ U := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hcj : 2 ≤ c j := (Finset.mem_filter.mp hj).2
      have hsubI : Finset.Icc 2 j ⊆ H := fun i hi => by
        rw [Finset.mem_Icc] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, le_trans hi.2 hjI.2⟩,
          le_trans hcj (hc_mono hi.2)⟩
      have hcard := Finset.card_le_card hsubI
      rw [Nat.card_Icc] at hcard
      exact ⟨hjI.1, by omega⟩
    · rintro ⟨hj2, hjh⟩
      by_contra hj_not
      have hjU : j ≤ U := by omega
      have hcj_lt : c j < 2 := by
        by_contra hc2
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hjU⟩, by omega⟩)
      have hsubI : H ⊆ Finset.Ico 2 j := fun i hi => by
        have hiI := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
        have hci := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Ico]
        refine ⟨hiI.1, ?_⟩
        by_contra hge
        have : c i ≤ c j := hc_mono (by omega)
        omega
      have hcard := Finset.card_le_card hsubI
      rw [Nat.card_Ico] at hcard
      omega
  have hTt_eq : Tt = Finset.Icc (2 + h) U := by
    ext j
    simp only [Tt, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj2, hjU⟩, hnot⟩
      have hj_notH : j ∉ H := fun hjH => hnot (Finset.mem_filter.mp hjH).2
      rw [hH_eq, Finset.mem_Icc] at hj_notH
      exact ⟨by omega, hjU⟩
    · rintro ⟨hjlo, hjU⟩
      refine ⟨⟨by omega, hjU⟩, fun hc2 => ?_⟩
      have hjH : j ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjU⟩, hc2⟩
      rw [hH_eq, Finset.mem_Icc] at hjH
      omega
  -- Per-layer bounds
  have hL_le_2m : ∀ j, ∑ x ∈ L j, d x ≤ 2 * m := fun j =>
    calc ∑ x ∈ L j, d x ≤ ∑ x ∈ S, d x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * m := hsum_d
  have hL_le_sub : ∀ j, ∑ x ∈ L j, d x ≤ m + c j * (c j - 1) / 2 := fun j =>
    hsub (L j) (Finset.filter_subset _ _)
  have hH_bound : 2 * ∑ j ∈ H, ∑ x ∈ L j, d x ≤ W * (m + 1) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ H, 2 * ∑ x ∈ L j, d x
        ≤ ∑ j ∈ H, c j * (m + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hcj : 2 ≤ c j := (Finset.mem_filter.mp hj).2
          have hmin : ∑ x ∈ L j, d x ≤ min (m + c j * (c j - 1) / 2) (2 * m) :=
            le_min (hL_le_sub j) (hL_le_2m j)
          exact le_trans (Nat.mul_le_mul_left 2 hmin) (erdos1010_layer_miracle (c j) m hcj)
      _ = W * (m + 1) := by rw [← Finset.sum_mul]
  have hL1_edge : 2 * ∑ x ∈ L 1, d x ≤ (if c1 = 1 then 2 else 4) * m := by
    by_cases h1 : c1 = 1
    · rw [if_pos h1]
      have := hL_le_sub 1
      change ∑ x ∈ L 1, d x ≤ m + c1 * (c1 - 1) / 2 at this
      rw [h1] at this; omega
    · rw [if_neg h1]
      have := hL_le_2m 1; omega
  have hL1_bal : 2 * ((∑ x ∈ L 1, d x : ℕ) : ℤ) ≤ 2 * m + (c1 : ℤ) * ((c1 : ℤ) - 1) := by
    have hsub1 := hL_le_sub 1
    change ∑ x ∈ L 1, d x ≤ m + c1 * (c1 - 1) / 2 at hsub1
    have h2 : 2 * ∑ x ∈ L 1, d x ≤ 2 * m + c1 * (c1 - 1) := by omega
    have hcast : (2 * ((∑ x ∈ L 1, d x : ℕ) : ℤ)) ≤ ((2 * m + c1 * (c1 - 1) : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc1_pos, Nat.cast_ofNat,
      Nat.cast_one] at hcast
    exact hcast
  have hTt_edge : 2 * ∑ j ∈ Tt, ∑ x ∈ L j, d x ≤ 2 * t_tail * m := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Tt, 2 * ∑ x ∈ L j, d x
        ≤ ∑ _j ∈ Tt, 2 * m := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hc1j := hTt_one j hj
          have := hL_le_sub j
          rw [hc1j] at this; omega
      _ = 2 * t_tail * m := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hTt_bal : 2 * ((∑ j ∈ Tt, ∑ x ∈ L j, d x : ℕ) : ℤ) ≤
      (t_tail : ℤ) * (2 * b - t_tail - 2 * h - 3) := by
    have hle_j : ∀ j ∈ Tt, ((∑ x ∈ L j, d x : ℕ) : ℤ) ≤ (b : ℤ) - j := by
      intro j hj
      have hc1j : (L j).card = 1 := hTt_one j hj
      rcases Finset.card_eq_one.mp hc1j with ⟨x, hxL⟩
      have hx_mem : x ∈ L j := hxL ▸ Finset.mem_singleton_self x
      simp only [L, Finset.mem_filter] at hx_mem
      have hloc_x := hloc x hx_mem.1
      rw [hxL, Finset.sum_singleton]
      omega
    have hsum_le : ((∑ j ∈ Tt, ∑ x ∈ L j, d x : ℕ) : ℤ) ≤ ∑ j ∈ Tt, ((b : ℤ) - j) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum hle_j
    have hgauss : 2 * ∑ j ∈ Finset.Icc (2 + h) U, ((b : ℤ) - j) =
        (t_tail : ℤ) * (2 * b - t_tail - 2 * h - 3) := by
      have hU_eq : U = 1 + h + t_tail := hht_eq.symm
      rw [hU_eq]
      clear hsum_le hle_j hTt_edge hL1_bal hL1_edge hH_bound hL_le_sub hL_le_2m hTt_eq hH_eq
        hW_hi hW_lo hsum_c hTt_one hht_eq hHT_union hHT_disj hlayer_du hlayer_u hc_pos hc_mono
        hx_max_eq hx_max_S hU1 hSne hU_eq
      induction t_tail with
      | zero =>
        have hempty : Finset.Icc (2 + h) (1 + h + 0) = ∅ := by
          ext j; simp
        rw [hempty]; simp
      | succ k ih =>
        have hstep : Finset.Icc (2 + h) (1 + h + (k + 1)) =
            insert (2 + h + k) (Finset.Icc (2 + h) (1 + h + k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (2 + h + k) ∉ Finset.Icc (2 + h) (1 + h + k) := by
          simp only [Finset.mem_Icc]; omega
        rw [hstep, Finset.sum_insert hnot, mul_add, ih]
        push_cast; ring
    rw [hTt_eq] at hsum_le ⊢
    linarith
  -- Combine layer 1, H, and Tt
  have hsplit_du : ∑ x ∈ S, d x * u x =
      (∑ x ∈ L 1, d x) + (∑ j ∈ H, ∑ x ∈ L j, d x) + (∑ j ∈ Tt, ∑ x ∈ L j, d x) := by
    rw [← hlayer_du, hIcc_split, Finset.sum_insert h1_not_mem, ← hHT_union,
      Finset.sum_union hHT_disj]
    ring
  refine ⟨h, t_tail, W, hc1_pos, hht_eq, hsum_c, hW_lo, hW_hi, ?_, ?_⟩
  · have hnat : 2 * ∑ x ∈ S, d x * u x ≤
        (if c1 = 1 then 2 else 4) * m + W * (m + 1) + 2 * t_tail * m := by
      rw [hsplit_du]; omega
    exact_mod_cast hnat
  · have hH_Z : 2 * ((∑ j ∈ H, ∑ x ∈ L j, d x : ℕ) : ℤ) ≤ (W : ℤ) * (m + 1) := by
      exact_mod_cast hH_bound
    rw [hsplit_du, Nat.cast_add, Nat.cast_add]
    linarith only [hL1_bal, hH_Z, hTt_bal]

theorem erdos_1010 : ∀ n t : ℕ, t < n / 2 → ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + t → t * (n / 2) ≤ (G.cliqueFinset 3).card := by
  intro n t ht G hedge
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht1 : 1 ≤ t := by omega
  have hq2 : 2 ≤ n / 2 := by omega
  have hn4 : 4 ≤ n := by omega
  -- Pick a maximum cut (A, Aᶜ) with a = A.card ≤ Aᶜ.card = b
  obtain ⟨A0, _, hA0_max⟩ := Finset.exists_max_image Finset.univ
    (fun S : Finset (Fin n) => eCross G S Sᶜ) Finset.univ_nonempty
  obtain ⟨A, hab, hA_max⟩ :
      ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card ∧ ∀ S : Finset (Fin n), eCross G S Sᶜ ≤ eCross G A Aᶜ := by
    by_cases hle : A0.card ≤ A0ᶜ.card
    · exact ⟨A0, hle, fun S => hA0_max S (Finset.mem_univ S)⟩
    · refine ⟨A0ᶜ, by rw [compl_compl]; omega, fun S => ?_⟩
      rw [compl_compl, eCross_symm G A0 A0ᶜ]
      exact hA0_max S (Finset.mem_univ S)
  set a := A.card with ha_def
  set b := Aᶜ.card with hb_def
  have hab_sum : a + b = n := by
    have := Finset.card_compl A
    rw [Fintype.card_fin] at this
    have : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
    omega
  set mA := eIn G A with hmA_def
  set mB := eIn G Aᶜ with hmB_def
  set mc := eCross G A Aᶜ with hmc_def
  set k := mA + mB with hk_def
  have hmc_sum : k + mc = G.edgeFinset.card := by
    have := eIn_add_eCross_compl G A; omega
  have hmc_le_ab : mc ≤ a * b := by
    rw [hmc_def, eCross_disj_eq_sum_dIn G disjoint_compl_right]
    calc ∑ x ∈ A, dIn G Aᶜ x ≤ ∑ _x ∈ A, b := Finset.sum_le_sum fun x _ => dIn_le_card G Aᶜ x
      _ = a * b := by rw [Finset.sum_const, smul_eq_mul]
  have hab_le_q : a * b ≤ n ^ 2 / 4 := by
    have h4 : 4 * (a * b) ≤ n ^ 2 := by
      have : (a : ℤ) + b = n := by exact_mod_cast hab_sum
      have hsq : (0 : ℤ) ≤ (b - a) ^ 2 := sq_nonneg _
      have : (4 : ℤ) * (a * b) ≤ n ^ 2 := by nlinarith only [this, hsq]
      exact_mod_cast this
    omega
  -- Show 1 ≤ a (since G has at least one edge, max-cut has mc ≥ 1)
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha_zero : a = 0 := by omega
    have hmc0 : mc = 0 := by
      have : a * b = 0 := by rw [ha_zero, zero_mul]
      omega
    have he_pos : 0 < G.edgeFinset.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp he_pos
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have h1 : 1 ≤ eCross G {u} ({u} : Finset (Fin n))ᶜ := by
        rw [eCross_disj_eq_sum_dIn G disjoint_compl_right, Finset.sum_singleton]
        unfold dIn
        refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨?_, hadj⟩⟩
        simp [(G.ne_of_adj hadj).symm]
      have := hA_max {u}
      omega
  set Δ := n ^ 2 / 4 - a * b with hΔ_def
  set r := a * b - mc with hr_def
  have hk_eq : k = t + Δ + r := by omega
  -- Local max-cut inequalities
  have hlocA : ∀ x ∈ A, dIn G A x ≤ dIn G Aᶜ x := by
    intro x hx
    have hflip := eCross_erase_compl G A hx
    have hmax := hA_max (A.erase x)
    omega
  have hlocB : ∀ y ∈ Aᶜ, dIn G Aᶜ y ≤ dIn G A y := by
    intro y hy
    have hflip := eCross_erase_compl G Aᶜ hy
    have hmax := hA_max (Aᶜ.erase y)
    rw [compl_compl, eCross_symm G A Aᶜ] at hflip
    omega
  -- Missing edge sums equal r
  have hsum_u : ∑ x ∈ A, (b - dIn G Aᶜ x) = r := by
    have hadd : ∑ x ∈ A, (b - dIn G Aᶜ x) + ∑ x ∈ A, dIn G Aᶜ x = a * b := by
      rw [← Finset.sum_add_distrib]
      have : ∀ x ∈ A, (b - dIn G Aᶜ x) + dIn G Aᶜ x = b := fun x _ =>
        Nat.sub_add_cancel (dIn_le_card G Aᶜ x)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [← eCross_disj_eq_sum_dIn G disjoint_compl_right] at hadd
    omega
  have hsum_v : ∑ y ∈ Aᶜ, (a - dIn G A y) = r := by
    have hadd : ∑ y ∈ Aᶜ, (a - dIn G A y) + ∑ y ∈ Aᶜ, dIn G A y = b * a := by
      rw [← Finset.sum_add_distrib]
      have : ∀ y ∈ Aᶜ, (a - dIn G A y) + dIn G A y = a := fun y _ =>
        Nat.sub_add_cancel (dIn_le_card G A y)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [← eCross_disj_eq_sum_dIn G disjoint_compl_left, eCross_symm] at hadd
    rw [mul_comm] at hadd
    omega
  have hcross := crossing_triangles_bound G A
  change b * mA + a * mB ≤ (G.cliqueFinset 3).card +
      ∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x) +
      ∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y) at hcross
  have hslack := erdos1010_bipartite_slack n t a b ht ha1 hab hab_sum
  -- CASE 1: r = 0 or k ≤ a
  by_cases hcase1 : r = 0 ∨ k ≤ a
  · have hSA : ∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x) ≤ mA * r := by
      have hd_le : ∀ x ∈ A, dIn G A x ≤ mA := fun x hx => by
        have := sum_dIn_subset_le G (Finset.singleton_subset_iff.mpr hx)
        simpa using this
      calc ∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x)
          ≤ ∑ x ∈ A, mA * (b - dIn G Aᶜ x) :=
            Finset.sum_le_sum fun x hx => Nat.mul_le_mul_right _ (hd_le x hx)
        _ = mA * r := by rw [← Finset.mul_sum, hsum_u]
    have hSB : ∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y) ≤ mB * r := by
      have hd_le : ∀ y ∈ Aᶜ, dIn G Aᶜ y ≤ mB := fun y hy => by
        have := sum_dIn_subset_le G (Finset.singleton_subset_iff.mpr hy)
        simpa using this
      calc ∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y)
          ≤ ∑ y ∈ Aᶜ, mB * (a - dIn G A y) :=
            Finset.sum_le_sum fun y hy => Nat.mul_le_mul_right _ (hd_le y hy)
        _ = mB * r := by rw [← Finset.mul_sum, hsum_v]
    have hbmA : a * mA ≤ b * mA := Nat.mul_le_mul_right mA hab
    rcases hcase1 with hr0 | hka
    · rw [hr0, mul_zero] at hSA hSB
      have hk0 : k = t + Δ := by omega
      nlinarith only [hcross, hSA, hSB, hbmA, hslack, hk0, hk_def]
    · have hkr : k * r ≤ a * r := Nat.mul_le_mul_right r hka
      nlinarith only [hcross, hSA, hSB, hbmA, hslack, hkr, hk_eq, hk_def]
  have hr1 : 1 ≤ r := by omega
  have hk_gt_a : a < k := by omega
  -- CASE 2: k ≥ 2 * t
  by_cases hcase2 : 2 * t ≤ k
  · have hglob : ∀ S : Finset (Fin n), k ≤ eIn G S + eIn G Sᶜ := by
      intro S
      have hS := eIn_add_eCross_compl G S
      have hmax := hA_max S
      omega
    have hsum_glob : n * k ≤ ∑ u : Fin n, (eIn G (G.neighborFinset u) + eIn G (G.neighborFinset u)ᶜ) := by
      calc n * k = ∑ _u : Fin n, k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ u : Fin n, (eIn G (G.neighborFinset u) + eIn G (G.neighborFinset u)ᶜ) :=
          Finset.sum_le_sum fun u _ => hglob (G.neighborFinset u)
    rw [Finset.sum_add_distrib, sum_eIn_neighborFinset] at hsum_glob
    have hcompl_id := sum_eIn_compl_neighborFinset G
    -- Cauchy-Schwarz: (∑ d(v))^2 ≤ n * ∑ d(v)^2
    have hhand : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hCS : (2 * G.edgeFinset.card) ^ 2 ≤ n * ∑ v : Fin n, G.degree v ^ 2 := by
      rw [← hhand]
      suffices hZ : (∑ v : Fin n, (G.degree v : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ v : Fin n, (G.degree v : ℤ) ^ 2 by
        exact_mod_cast hZ
      have h0 : (0 : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n, ((G.degree u : ℤ) - G.degree v) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ u : Fin n, ∑ v : Fin n, ((G.degree u : ℤ) - G.degree v) ^ 2 =
          2 * ((n : ℤ) * ∑ v : Fin n, (G.degree v : ℤ) ^ 2 - (∑ v : Fin n, (G.degree v : ℤ)) ^ 2) := by
        have hstep : ∀ u v : Fin n, ((G.degree u : ℤ) - G.degree v) ^ 2 =
            (G.degree u : ℤ) ^ 2 + (G.degree v : ℤ) ^ 2 - 2 * ((G.degree u : ℤ) * G.degree v) := by
          intro u v; ring
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith only [h0, hexp]
    have h6nT : n ^ 2 * k + 4 * G.edgeFinset.card ^ 2 ≤
        6 * n * (G.cliqueFinset 3).card + n ^ 2 * G.edgeFinset.card := by
      have h1 : n * (n * k) ≤ n * (3 * (G.cliqueFinset 3).card + ∑ u : Fin n, eIn G (G.neighborFinset u)ᶜ) :=
        Nat.mul_le_mul_left n hsum_glob
      have h2 : n * (∑ u : Fin n, eIn G (G.neighborFinset u)ᶜ + ∑ v : Fin n, G.degree v ^ 2) =
          n * (n * G.edgeFinset.card + 3 * (G.cliqueFinset 3).card) := by
        rw [hcompl_id]
      nlinarith only [h1, h2, hCS]
    have harith := erdos1010_case2_arith n t a b k ht1 ht hab hab_sum hk_gt_a hcase2 (by omega)
    rw [← hedge] at harith
    have hfin : 6 * n * (t * (n / 2)) ≤ 6 * n * (G.cliqueFinset 3).card := by
      linarith only [h6nT, harith]
    exact Nat.le_of_mul_le_mul_left hfin (by omega)
  -- CASE 3: a < k < 2 * t, 1 ≤ r
  have hr_lt : r + Δ < t := by omega
  -- Subcase mA = 0
  by_cases hmA0 : mA = 0
  · have hSA0 : ∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x) = 0 := by
      have hsum0 : ∑ x ∈ A, dIn G A x = 0 := by rw [sum_dIn_eq_two_mul_eIn, ← hmA_def, hmA0]
      refine Finset.sum_eq_zero fun x hx => ?_
      have : dIn G A x = 0 := (Finset.sum_eq_zero_iff.mp hsum0) x hx
      rw [this, zero_mul]
    have hSB_le : ∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y) ≤ (a - 1) * r := by
      calc ∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y)
          ≤ ∑ y ∈ Aᶜ, (a - 1) * (a - dIn G A y) := by
            refine Finset.sum_le_sum fun y hy => ?_
            by_cases hv0 : a - dIn G A y = 0
            · rw [hv0, mul_zero, mul_zero]
            · have hdA_le : dIn G A y ≤ a - 1 := by
                have := dIn_le_card G A y; omega
              have := hlocB y hy
              exact Nat.mul_le_mul_right _ (by omega)
        _ = (a - 1) * r := by rw [← Finset.mul_sum, hsum_v]
    have hmB_eq : mB = t + Δ + r := by omega
    rw [hmA0, mul_zero, zero_add, hmB_eq] at hcross
    have ha_sub : a * (t + Δ) + (a - 1) * r + r = a * (t + Δ + r) := by
      have h1 : (a - 1) * r + r = a * r := by
        rw [← Nat.succ_mul (a - 1) r, Nat.succ_eq_add_one, Nat.sub_add_cancel ha1]
      rw [add_assoc, h1, ← Nat.mul_add]
    rw [← hΔ_def] at hslack
    linarith only [hcross, hSA0, hSB_le, hslack, ha_sub]
  -- Subcase mB = 0
  by_cases hmB0 : mB = 0
  · have hSB0 : ∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y) = 0 := by
      have hsum0 : ∑ y ∈ Aᶜ, dIn G Aᶜ y = 0 := by rw [sum_dIn_eq_two_mul_eIn, ← hmB_def, hmB0]
      refine Finset.sum_eq_zero fun y hy => ?_
      have : dIn G Aᶜ y = 0 := (Finset.sum_eq_zero_iff.mp hsum0) y hy
      rw [this, zero_mul]
    have hSA_le : ∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x) ≤ (b - 1) * r := by
      calc ∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x)
          ≤ ∑ x ∈ A, (b - 1) * (b - dIn G Aᶜ x) := by
            refine Finset.sum_le_sum fun x hx => ?_
            by_cases hu0 : b - dIn G Aᶜ x = 0
            · rw [hu0, mul_zero, mul_zero]
            · have hdB_le : dIn G Aᶜ x ≤ b - 1 := by
                have := dIn_le_card G Aᶜ x; omega
              have := hlocA x hx
              exact Nat.mul_le_mul_right _ (by omega)
        _ = (b - 1) * r := by rw [← Finset.mul_sum, hsum_u]
    have hmA_eq : mA = t + Δ + r := by omega
    rw [hmB0, mul_zero, add_zero, hmA_eq] at hcross
    have hbm : a * (t + Δ) ≤ b * (t + Δ) := Nat.mul_le_mul_right _ hab
    have hb1 : 1 ≤ b := by omega
    have hb_sub : b * (t + Δ) + (b - 1) * r + r = b * (t + Δ + r) := by
      have h1 : (b - 1) * r + r = b * r := by
        rw [← Nat.succ_mul (b - 1) r, Nat.succ_eq_add_one, Nat.sub_add_cancel hb1]
      rw [add_assoc, h1, ← Nat.mul_add]
    rw [← hΔ_def] at hslack
    linarith only [hcross, hSB0, hSA_le, hbm, hslack, hb_sub]
  -- Main Case 3: mA ≥ 1 and mB ≥ 1 -> Layer-Cake + Coupling + erdos1010_case3_alg!
  have hmA1 : 1 ≤ mA := by omega
  have hmB1 : 1 ≤ mB := by omega
  obtain ⟨hA, tA, WA, hc1_pos, hUA_eq, hsumA, hWA_lo, hWA_hi, hSA_edge, hSA_bal⟩ :=
    layer_cake_extract A (dIn G A) (fun x => b - dIn G Aᶜ x) mA b r hr1 hsum_u
      (fun x hx => by have := hlocA x hx; have := dIn_le_card G Aᶜ x; omega)
      (sum_dIn_eq_two_mul_eIn G A)
      (fun T hT => sum_dIn_subset_le G hT)
  obtain ⟨hB, tB, WB, hs1_pos, hUB_eq, hsumB, hWB_lo, hWB_hi, hSB_edge, hSB_bal⟩ :=
    layer_cake_extract Aᶜ (dIn G Aᶜ) (fun y => a - dIn G A y) mB a r hr1 hsum_v
      (fun y hy => by have := hlocB y hy; have := dIn_le_card G A y; omega)
      (sum_dIn_eq_two_mul_eIn G Aᶜ)
      (fun T hT => sum_dIn_subset_le G hT)
  -- Bipartite coupling: c1 ≥ U_B and s1 ≥ U_A
  have hcouplA : 1 + hB + tB ≤ (A.filter fun x => 1 ≤ b - dIn G Aᶜ x).card := by
    rw [hUB_eq]
    have hBne : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y0, hy0, hy0_eq⟩ := Finset.exists_mem_eq_sup Aᶜ hBne (fun y => a - dIn G A y)
    rw [hy0_eq]
    set M := A.filter fun x => ¬G.Adj x y0
    have hM_card : M.card = a - dIn G A y0 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := A) (G.Adj y0)
      have hsym : M = A.filter fun x => ¬G.Adj y0 x := by
        ext x; simp only [M, Finset.mem_filter]; exact and_congr_right fun _ => not_congr (G.adj_comm x y0)
      rw [hsym]; unfold dIn; rw [← ha_def] at hpart; omega
    rw [← hM_card]
    refine Finset.card_le_card fun x hx => ?_
    simp only [M, Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hsub : Aᶜ.filter (G.Adj x) ⊆ Aᶜ.erase y0 := fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_erase] at hy ⊢
      exact ⟨fun h => hx.2 (h ▸ hy.2), hy.1⟩
    have hlt : dIn G Aᶜ x ≤ b - 1 := by
      unfold dIn
      calc (Aᶜ.filter (G.Adj x)).card ≤ (Aᶜ.erase y0).card := Finset.card_le_card hsub
        _ = b - 1 := Finset.card_erase_of_mem hy0
    omega
  have hcouplB : 1 + hA + tA ≤ (Aᶜ.filter fun y => 1 ≤ a - dIn G A y).card := by
    rw [hUA_eq]
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0, hx0_eq⟩ := Finset.exists_mem_eq_sup A hAne (fun x => b - dIn G Aᶜ x)
    rw [hx0_eq]
    set M := Aᶜ.filter fun y => ¬G.Adj y x0
    have hM_card : M.card = b - dIn G Aᶜ x0 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Aᶜ) (G.Adj x0)
      have hsym : M = Aᶜ.filter fun y => ¬G.Adj x0 y := by
        ext y; simp only [M, Finset.mem_filter]; exact and_congr_right fun _ => not_congr (G.adj_comm y x0)
      rw [hsym]; unfold dIn; rw [← hb_def] at hpart; omega
    rw [← hM_card]
    refine Finset.card_le_card fun y hy => ?_
    simp only [M, Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    have hsub : A.filter (G.Adj y) ⊆ A.erase x0 := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
      exact ⟨fun h => hy.2 (h ▸ hx.2), hx.1⟩
    have hlt : dIn G A y ≤ a - 1 := by
      unfold dIn
      calc (A.filter (G.Adj y)).card ≤ (A.erase x0).card := Finset.card_le_card hsub
        _ = a - 1 := Finset.card_erase_of_mem hx0
    omega
  -- Invoke erdos1010_case3_alg!
  have halg := erdos1010_case3_alg n t a b r mA mB
    (A.filter fun x => 1 ≤ b - dIn G Aᶜ x).card hA tA WA
    (Aᶜ.filter fun x => 1 ≤ a - dIn G A x).card hB tB WB
    ht1 ht ha1 hab hab_sum hr1 hr_lt hmA1 hmB1 (by omega)
    hc1_pos hsumA hWA_lo hWA_hi hs1_pos hsumB hWB_lo hWB_hi hcouplA hcouplB
  dsimp only at halg
  have hsum_min : 2 * ((∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x) : ℕ) : ℤ) +
      2 * ((∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y) : ℕ) : ℤ) ≤
      2 * ((b : ℤ) * mA + (a : ℤ) * mB - (t : ℤ) * (n / 2 : ℕ)) :=
    le_trans (add_le_add (le_min hSA_edge hSA_bal) (le_min hSB_edge hSB_bal)) halg
  have hcrossZ : (b : ℤ) * mA + (a : ℤ) * mB ≤ ((G.cliqueFinset 3).card : ℤ) +
      ((∑ x ∈ A, dIn G A x * (b - dIn G Aᶜ x) : ℕ) : ℤ) +
      ((∑ y ∈ Aᶜ, dIn G Aᶜ y * (a - dIn G A y) : ℕ) : ℤ) := by
    exact_mod_cast hcross
  have hfinZ : ((t : ℤ) * (n / 2 : ℕ)) ≤ ((G.cliqueFinset 3).card : ℤ) := by
    linarith only [hsum_min, hcrossZ]
  exact_mod_cast hfinZ

end OpenProofs.Erdos1010
