import FormalConjectures.ErdosProblems.«1034»

/-!
# `Erdos1034.erdos_1034.variants.upper_bound`

Upstream: `Erdos1034.erdos_1034.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/1034.lean` line 85.
Proof idea: For `n ≥ 50000` and `k = 146 * n / 1000`, partition `Fin n` into five disjoint cliques
`B_q = {x | x < 5k ∧ x / k = q}` (`q < 5`, each of size `k ≈ 0.146 n`) and an independent set
`S = {x | 5k ≤ x}` of size `n - 5k ≈ 0.27 n`, joined completely between `S` and `⋃ B_q` with no
edges between distinct `B_q`. Handshaking gives
`2 e(G) = (n - 5k)(5k) + (5k)(n - 4k - 1) = 10nk - 45k^2 - 5k ≈ 0.50078 n^2 > n^2 / 2`.
Because `S` is independent and the `B_q` are mutually anticomplete, every triangle has at least two
vertices in a single clique `B_q`; any vertex in `B_{q'}` (`q' ≠ q`) misses both and can have at
most one neighbor in the triangle. Hence `|Y| ≤ |S| + |B_q| = n - 4k ≤ 0.416 n + 4 < 0.417 n`,
strictly below `(2 - √(5/2)) n` since `1.583^2 = 2.505889 > 5/2`.
-/

open Filter
open Erdos1034

namespace OpenProofs.Erdos1034

private def e1034u_graph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧
    ((x.val < 5 * k ∧ y.val < 5 * k ∧ x.val / k = y.val / k) ∨
     (x.val < 5 * k ∧ 5 * k ≤ y.val) ∨
     (5 * k ≤ x.val ∧ y.val < 5 * k))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma e1034u_card_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val < m)).card = m := by
  have h : (Finset.univ.filter (fun x : Fin n => x.val < m)).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (congrArg (fun j : Fin m => j.val) heq))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at h

private lemma e1034u_card_ge {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n => m ≤ x.val)).card = n - m := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun x => x.val < m)
  rw [e1034u_card_lt hm, Finset.card_univ, Fintype.card_fin] at h
  have hfeq : Finset.univ.filter (fun x : Fin n => ¬ x.val < m) =
      Finset.univ.filter (fun x : Fin n => m ≤ x.val) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hfeq] at h
  omega

private lemma e1034u_card_block {n k q : ℕ} (hk : 0 < k) (h5k : 5 * k ≤ n) (hq : q < 5) :
    (Finset.univ.filter (fun x : Fin n => x.val < 5 * k ∧ x.val / k = q)).card = k := by
  have h : (Finset.univ.filter (fun x : Fin n => x.val < 5 * k ∧ x.val / k = q)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun x _ => ⟨x.val % k, Nat.mod_lt _ hk⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy heq => by
        have hx' := (Finset.mem_filter.mp hx).2.2
        have hy' := (Finset.mem_filter.mp hy).2.2
        have hm : x.val % k = y.val % k := congrArg (fun j : Fin k => j.val) heq
        have hdx := Nat.div_add_mod x.val k
        have hdy := Nat.div_add_mod y.val k
        exact Fin.ext (by rw [← hdx, ← hdy, hx', hy', hm]))
      (fun j _ => ⟨⟨q * k + j.val, by nlinarith [j.isLt]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; nlinarith [j.isLt], by
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]⟩,
        Fin.ext (by
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem erdos_1034.variants.upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 - Real.sqrt (5 / 2) + ε) * (n : ℝ) := by
  refine eventually_atTop.mpr ⟨50000, fun n hn => ?_⟩
  classical
  let k := 146 * n / 1000
  have hk_pos : 0 < k := by dsimp only [k]; omega
  have hk_le : 1000 * k ≤ 146 * n := by dsimp only [k]; omega
  have hk_gt : 146 * n < 1000 * (k + 1) := by dsimp only [k]; omega
  have h5k : 5 * k ≤ n := by omega
  let G := e1034u_graph n k
  refine ⟨G, ?_, ?_⟩
  · have hdeg_S : ∀ x : Fin n, 5 * k ≤ x.val → G.degree x = 5 * k := fun x hx => by
      rw [← G.card_neighborFinset_eq_degree, ← e1034u_card_lt h5k]
      congr 1; ext y
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun h => ⟨Finset.mem_univ y, ?_⟩, fun h => ?_⟩
      · rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      · exact ⟨fun heq => by rw [heq] at hx; omega, Or.inr (Or.inr ⟨hx, h.2⟩)⟩
    have hdeg_B : ∀ x : Fin n, x.val < 5 * k → G.degree x = n - 4 * k - 1 := fun x hx => by
      have hq : x.val / k < 5 := Nat.div_lt_of_lt_mul (by omega)
      let Sset := Finset.univ.filter (fun y : Fin n => 5 * k ≤ y.val)
      let Bset := (Finset.univ.filter (fun y : Fin n =>
        y.val < 5 * k ∧ y.val / k = x.val / k)).erase x
      have heq : G.neighborFinset x = Sset ∪ Bset := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
        constructor
        · intro h
          rcases h.2 with ⟨_, h2, h3⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (Finset.mem_erase.mpr
              ⟨h.1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h2, h3.symm⟩⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h2⟩)
          · omega
        · rintro (h | h)
          · have hy := (Finset.mem_filter.mp h).2
            exact ⟨fun heq => by rw [heq] at hx; omega, Or.inr (Or.inl ⟨hx, hy⟩)⟩
          · obtain ⟨hyx, hyf⟩ := Finset.mem_erase.mp h
            obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hyf).2
            exact ⟨hyx.symm, Or.inl ⟨hx, hy1, hy2.symm⟩⟩
      have hdisj : Disjoint Sset Bset := by
        rw [Finset.disjoint_left]
        intro y hyS hyB
        have h1 := (Finset.mem_filter.mp hyS).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hyB).2).2.1
        omega
      have hx_in : x ∈ Finset.univ.filter (fun y : Fin n =>
          y.val < 5 * k ∧ y.val / k = x.val / k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, rfl⟩
      rw [← G.card_neighborFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj,
        e1034u_card_ge h5k, Finset.card_erase_of_mem hx_in, e1034u_card_block hk_pos h5k hq]
      omega
    have h2e : 2 * G.edgeSet.ncard = 5 * k * (n - 4 * k - 1) + (n - 5 * k) * (5 * k) := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x.val < 5 * k)]
      have hfeq : Finset.univ.filter (fun x : Fin n => ¬ x.val < 5 * k) =
          Finset.univ.filter (fun x : Fin n => 5 * k ≤ x.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hfeq,
        Finset.sum_congr rfl (fun x hx => hdeg_B x (Finset.mem_filter.mp hx).2),
        Finset.sum_congr rfl (fun x hx => hdeg_S x (Finset.mem_filter.mp hx).2),
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        e1034u_card_lt h5k, e1034u_card_ge h5k]
    have h2eR : (2 * G.edgeSet.ncard : ℝ) =
        10 * (n : ℝ) * (k : ℝ) - 45 * (k : ℝ) ^ 2 - 5 * (k : ℝ) := by
      have hsub1 : (n - 4 * k - 1 : ℕ) + (4 * k + 1) = n := by omega
      have hsub2 : (n - 5 * k : ℕ) + 5 * k = n := by omega
      have h1 : ((n - 4 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 4 * (k : ℝ) - 1 := by
        have : ((n - 4 * k - 1 : ℕ) : ℝ) + (4 * (k : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hsub1
        linarith
      have h2 : ((n - 5 * k : ℕ) : ℝ) = (n : ℝ) - 5 * (k : ℝ) := by
        have : ((n - 5 * k : ℕ) : ℝ) + 5 * (k : ℝ) = (n : ℝ) := by exact_mod_cast hsub2
        linarith
      have he : (2 * G.edgeSet.ncard : ℝ) =
          5 * (k : ℝ) * ((n - 4 * k - 1 : ℕ) : ℝ) + ((n - 5 * k : ℕ) : ℝ) * (5 * (k : ℝ)) := by
        exact_mod_cast h2e
      rw [h1, h2] at he; linarith
    have hk_leR : 1000 * (k : ℝ) ≤ 146 * (n : ℝ) := by exact_mod_cast hk_le
    have hk_gtR : 146 * (n : ℝ) < 1000 * ((k : ℝ) + 1) := by exact_mod_cast hk_gt
    have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    let r : ℝ := 146 * (n : ℝ) / 1000 - (k : ℝ)
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hk_eq : (k : ℝ) = 146 * (n : ℝ) / 1000 - r := by dsimp only [r]; ring
    rw [hk_eq] at h2eR
    nlinarith
  · intro T hT Y hY
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT.2
    have hnotSS : ∀ u v : Fin n, G.Adj u v → ¬ (5 * k ≤ u.val ∧ 5 * k ≤ v.val) :=
      fun u v huv ⟨hu, hv⟩ => by
        rcases huv.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    have hpair_B : ∃ u v : Fin n, u ∈ ({a, b, c} : Finset (Fin n)) ∧
        v ∈ ({a, b, c} : Finset (Fin n)) ∧ u ≠ v ∧ u.val < 5 * k ∧ v.val < 5 * k ∧
        u.val / k = v.val / k := by
      have hadj_ab : G.Adj a b := hT.1 (by simp) (by simp) hab
      have hadj_ac : G.Adj a c := hT.1 (by simp) (by simp) hac
      have hadj_bc : G.Adj b c := hT.1 (by simp) (by simp) hbc
      have hsame : ∀ x y : Fin n, G.Adj x y → x.val < 5 * k → y.val < 5 * k →
          x.val / k = y.val / k := fun x y hxy hx hy => by
        rcases hxy.2 with ⟨_, _, hq⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hq
        · omega
        · omega
      by_cases ha : a.val < 5 * k <;> by_cases hb : b.val < 5 * k
      · exact ⟨a, b, by simp, by simp, hab, ha, hb, hsame a b hadj_ab ha hb⟩
      · have hc : c.val < 5 * k := by
          by_contra hnc; exact hnotSS b c hadj_bc ⟨by omega, by omega⟩
        exact ⟨a, c, by simp, by simp, hac, ha, hc, hsame a c hadj_ac ha hc⟩
      · have hc : c.val < 5 * k := by
          by_contra hnc; exact hnotSS a c hadj_ac ⟨by omega, by omega⟩
        exact ⟨b, c, by simp, by simp, hbc, hb, hc, hsame b c hadj_bc hb hc⟩
      · exact (hnotSS a b hadj_ab ⟨by omega, by omega⟩).elim
    obtain ⟨u, v, huT, hvT, huv, huB, hvB, huvq⟩ := hpair_B
    let q := u.val / k
    have hq5 : q < 5 := Nat.div_lt_of_lt_mul (by omega)
    let Sset := Finset.univ.filter (fun y : Fin n => 5 * k ≤ y.val)
    let Bset := Finset.univ.filter (fun y : Fin n => y.val < 5 * k ∧ y.val / k = q)
    have hYsub : Y ⊆ Sset ∪ Bset := by
      intro y hy
      obtain ⟨w₁, hw₁, w₂, hw₂, hwne, hy1, hy2⟩ := hY y hy
      by_cases hyS : 5 * k ≤ y.val
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS⟩)
      · have hyB : y.val < 5 * k := by omega
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyB, ?_⟩)
        have hhit : w₁ = u ∨ w₁ = v ∨ w₂ = u ∨ w₂ = v := by
          by_contra hmiss
          have h1u : w₁ ≠ u := fun h => hmiss (Or.inl h)
          have h1v : w₁ ≠ v := fun h => hmiss (Or.inr (Or.inl h))
          have h2u : w₂ ≠ u := fun h => hmiss (Or.inr (Or.inr (Or.inl h)))
          have h2v : w₂ ≠ v := fun h => hmiss (Or.inr (Or.inr (Or.inr h)))
          have hsub : ({u, v, w₁, w₂} : Finset (Fin n)) ⊆ {a, b, c} := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hc4 : ({u, v, w₁, w₂} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
                Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
                Finset.card_pair hwne]
          have hle := Finset.card_le_card hsub
          rw [hc4, hT.2] at hle; omega
        have hqeq : ∀ z : Fin n, G.Adj y z → z.val < 5 * k → z.val / k = q → y.val / k = q :=
          fun z hyz hz hzq => by
            rcases hyz.2 with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · exact h.trans hzq
            · omega
            · omega
        rcases hhit with rfl | rfl | rfl | rfl
        · exact hqeq _ hy1 huB rfl
        · exact hqeq _ hy1 hvB huvq.symm
        · exact hqeq _ hy2 huB rfl
        · exact hqeq _ hy2 hvB huvq.symm
    have hdisj : Disjoint Sset Bset := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hYcard : Y.card ≤ n - 4 * k := by
      calc Y.card ≤ (Sset ∪ Bset).card := Finset.card_le_card hYsub
        _ = Sset.card + Bset.card := Finset.card_union_of_disjoint hdisj
        _ = (n - 5 * k) + k := by rw [e1034u_card_ge h5k, e1034u_card_block hk_pos h5k hq5]
        _ = n - 4 * k := by omega
    have hYcardR : (Y.card : ℝ) ≤ (n : ℝ) - 4 * (k : ℝ) := by
      have : Y.card + 4 * k ≤ n := by omega
      have hR : (Y.card : ℝ) + 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hk_gtR : 146 * (n : ℝ) < 1000 * ((k : ℝ) + 1) := by exact_mod_cast hk_gt
    have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt : Real.sqrt (5 / 2) < 1583 / 1000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith

end OpenProofs.Erdos1034
