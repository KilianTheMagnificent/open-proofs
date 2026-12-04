import FormalConjectures.ErdosProblems.«1033»

/-!
# `Erdos1033.erdos_1033.variants.erdos_laskar`

Upstream: `Erdos1033.erdos_1033.variants.erdos_laskar` (category research solved), `FormalConjectures/ErdosProblems/1033.lean` line 91.
Proof idea: For every `n ≥ 100`, let `m = ⌊n / (2√3)⌋` and `k = (4m - n)^2 / (4m) + 1`, so `1 ≤ k ≤ m` and `2m < n`. Partition `Fin n` into three independent sets `A₁ = {0..m-1}`, `A₂ = {m..2m-1}`, and `B = {2m..n-1}`. Put all edges between `A₁ ∪ A₂` and `B`, and between `A₁` and `A₂` put the `k`-regular circulant bipartite graph joining `u ∈ A₁` to `v ∈ A₂` when `(v - u) % m < k`. Each vertex in `A₁ ∪ A₂` has degree `n - 2m + k` and each vertex in `B` has degree `2m`, giving `2m(n - 2m) + mk` edges; hence `4|E(G)| = n^2 - (4m - n)^2 + 4mk > n^2`. Since `B` is an independent set, every triangle contains at most one vertex of `B`, so its degree sum is at most `2(n - 2m + k) + 2m = 2n - 2m + 2k`. Using `a = 2m ∈ (n/√3 - 2, n/√3]`, we have `2n - 2m + 2k ≤ 3a + n^2 / a - 2n + 2 = 2(√3 - 1)n + (√3 a - n)^2 / a + 2 ≤ 2(√3 - 1)n + 3`.
-/

open Filter Finset SimpleGraph
open Erdos1033

namespace OpenProofs.Erdos1033

section ErdosLaskarHelpers

open scoped Classical

private def elAdj (n m k : ℕ) (u v : Fin n) : Prop :=
  (u.val < 2 * m ∧ 2 * m ≤ v.val) ∨
  (v.val < 2 * m ∧ 2 * m ≤ u.val) ∨
  (u.val < m ∧ m ≤ v.val ∧ v.val < 2 * m ∧ (v.val - u.val) % m < k) ∨
  (v.val < m ∧ m ≤ u.val ∧ u.val < 2 * m ∧ (u.val - v.val) % m < k)

private def elGraph (n m k : ℕ) : SimpleGraph (Fin n) where
  Adj := elAdj n m k
  symm := ⟨fun u v h => by unfold elAdj at h ⊢; tauto⟩
  loopless := ⟨fun u h => by unfold elAdj at h; omega⟩

private lemma elAdj_iff (n m k : ℕ) (u v : Fin n) :
    (elGraph n m k).Adj u v ↔ elAdj n m k u v := Iff.rfl

private lemma elGraph_deg_A1 {n m k : ℕ} (hm : 2 * m ≤ n) (hk : k ≤ m)
    (u : Fin n) (hu : u.val < m) :
    (elGraph n m k).degree u = (n - 2 * m) + k := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let S1 : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 2 * m ≤ v.val
  let S2 : Finset (Fin n) := Finset.univ.filter fun v : Fin n =>
    m ≤ v.val ∧ v.val < 2 * m ∧ (v.val - u.val) % m < k
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  have heq : (elGraph n m k).neighborFinset u = S1 ∪ S2 := by
    ext v
    rw [mem_neighborFinset, Finset.mem_union]
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, elAdj_iff, elAdj]
    constructor
    · intro h; rcases h with h | h | h | h
      · exact Or.inl h.2
      · omega
      · exact Or.inr h.2
      · omega
    · rintro (h | h)
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hu, h⟩))
  have hS1 : S1.card = n - 2 * m := by
    have hbij : S1.card = (Finset.Ico (2 * m) n).card := by
      refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_Ico.mpr ⟨hv, v.isLt⟩
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro x hx
        rw [Finset.mem_Ico] at hx
        exact ⟨⟨x, hx.2⟩, by simp [S1, hx.1], rfl⟩
    rw [hbij, Nat.card_Ico]
  have hS2 : S2.card = k := by
    have hbij : S2.card = (Finset.range k).card := by
      refine Finset.card_bij (fun v _ => (v.val - u.val) % m) ?_ ?_ ?_
      · intro v hv
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_range.mpr hv.2.2
      · intro v₁ hv₁ v₂ hv₂ hmod
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        have hlt1 : v₁.val - u.val < 2 * m := by omega
        have hlt2 : v₂.val - u.val < 2 * m := by omega
        have hge1 : 1 ≤ v₁.val - u.val := by omega
        have hge2 : 1 ≤ v₂.val - u.val := by omega
        have hdiv : ∀ a : ℕ, a < 2 * m →
            a % m = if a < m then a else a - m := by
          intro a ha
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hdiv (v₁.val - u.val) hlt1, hdiv (v₂.val - u.val) hlt2] at hmod
        apply Fin.ext
        split_ifs at hmod <;> omega
      · intro r hr
        rw [Finset.mem_range] at hr
        let x : ℕ := if r < m - u.val then u.val + r + m else u.val + r
        have hx_lo : m ≤ x := by dsimp [x]; split_ifs <;> omega
        have hx_hi : x < 2 * m := by dsimp [x]; split_ifs <;> omega
        have hx_mod : (x - u.val) % m = r := by
          dsimp [x]
          split_ifs with h
          · have : u.val + r + m - u.val = r + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have : u.val + r - u.val = r := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨x, by omega⟩, ?_, hx_mod⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx_lo, hx_hi, by rw [hx_mod]; exact hr⟩
    rw [hbij, Finset.card_range]
  rw [heq, Finset.card_union_of_disjoint hdisj, hS1, hS2]

private lemma elGraph_deg_A2 {n m k : ℕ} (hm : 2 * m ≤ n) (hk : k ≤ m)
    (u : Fin n) (hu1 : m ≤ u.val) (hu2 : u.val < 2 * m) :
    (elGraph n m k).degree u = (n - 2 * m) + k := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let S1 : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 2 * m ≤ v.val
  let S2 : Finset (Fin n) := Finset.univ.filter fun v : Fin n =>
    v.val < m ∧ (u.val - v.val) % m < k
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  have heq : (elGraph n m k).neighborFinset u = S1 ∪ S2 := by
    ext v
    rw [mem_neighborFinset, Finset.mem_union]
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, elAdj_iff, elAdj]
    constructor
    · intro h; rcases h with h | h | h | h
      · exact Or.inl h.2
      · omega
      · omega
      · exact Or.inr ⟨h.1, h.2.2.2⟩
    · rintro (h | h)
      · exact Or.inl ⟨hu2, h⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, hu1, hu2, h.2⟩))
  have hS1 : S1.card = n - 2 * m := by
    have hbij : S1.card = (Finset.Ico (2 * m) n).card := by
      refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_Ico.mpr ⟨hv, v.isLt⟩
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro x hx
        rw [Finset.mem_Ico] at hx
        exact ⟨⟨x, hx.2⟩, by simp [S1, hx.1], rfl⟩
    rw [hbij, Nat.card_Ico]
  have hS2 : S2.card = k := by
    have hbij : S2.card = (Finset.range k).card := by
      refine Finset.card_bij (fun v _ => (u.val - v.val) % m) ?_ ?_ ?_
      · intro v hv
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_range.mpr hv.2
      · intro v₁ hv₁ v₂ hv₂ hmod
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        have hlt1 : u.val - v₁.val < 2 * m := by omega
        have hlt2 : u.val - v₂.val < 2 * m := by omega
        have hdiv : ∀ a : ℕ, a < 2 * m →
            a % m = if a < m then a else a - m := by
          intro a ha
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hdiv (u.val - v₁.val) hlt1, hdiv (u.val - v₂.val) hlt2] at hmod
        apply Fin.ext
        split_ifs at hmod <;> omega
      · intro r hr
        rw [Finset.mem_range] at hr
        let x : ℕ := if r ≤ u.val - m then u.val - m - r else u.val - r
        have hx_lt : x < m := by dsimp [x]; split_ifs <;> omega
        have hx_mod : (u.val - x) % m = r := by
          dsimp [x]
          split_ifs with h
          · have : u.val - (u.val - m - r) = r + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have : u.val - (u.val - r) = r := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨x, by omega⟩, ?_, hx_mod⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx_lt, by rw [hx_mod]; exact hr⟩
    rw [hbij, Finset.card_range]
  rw [heq, Finset.card_union_of_disjoint hdisj, hS1, hS2]

private lemma elGraph_deg_B {n m k : ℕ} (hm : 2 * m ≤ n)
    (u : Fin n) (hu : 2 * m ≤ u.val) :
    (elGraph n m k).degree u = 2 * m := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have heq : (elGraph n m k).neighborFinset u =
      Finset.univ.filter fun v : Fin n => v.val < 2 * m := by
    ext v
    rw [mem_neighborFinset]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, elAdj_iff, elAdj]
    constructor
    · intro h; rcases h with h | h | h | h <;> omega
    · intro h; exact Or.inr (Or.inl ⟨h, hu⟩)
  rw [heq]
  have hbij : (Finset.univ.filter fun v : Fin n => v.val < 2 * m).card = (Finset.range (2 * m)).card := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_range.mpr hv
    · intro v₁ _ v₂ _ h; exact Fin.ext h
    · intro x hx
      rw [Finset.mem_range] at hx
      exact ⟨⟨x, by omega⟩, by simp [hx], rfl⟩
  rw [hbij, Finset.card_range]

private lemma elGraph_edges {n m k : ℕ} (hm : 2 * m ≤ n) (hk : k ≤ m) :
    #(elGraph n m k).edgeFinset = 2 * m * (n - 2 * m) + m * k := by
  classical
  have hsum := (elGraph n m k).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, (elGraph n m k).degree v =
      if v.val < 2 * m then (n - 2 * m) + k else 2 * m := by
    intro v
    split_ifs with hv
    · by_cases hv1 : v.val < m
      · exact elGraph_deg_A1 hm hk v hv1
      · exact elGraph_deg_A2 hm hk v (by omega) hv
    · exact elGraph_deg_B hm v (by omega)
  simp_rw [hdeg] at hsum
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
  have hcard1 : (Finset.univ.filter fun v : Fin n => v.val < 2 * m).card = 2 * m := by
    have hbij : (Finset.univ.filter fun v : Fin n => v.val < 2 * m).card = (Finset.range (2 * m)).card := by
      refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact Finset.mem_range.mpr hv
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro x hx; rw [Finset.mem_range] at hx; exact ⟨⟨x, by omega⟩, by simp [hx], rfl⟩
    rw [hbij, Finset.card_range]
  have hcard2 : (Finset.univ.filter fun v : Fin n => ¬v.val < 2 * m).card = n - 2 * m := by
    have hunion : (Finset.univ.filter fun v : Fin n => v.val < 2 * m) ∪
        (Finset.univ.filter fun v : Fin n => ¬v.val < 2 * m) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ.filter fun v : Fin n => v.val < 2 * m)
        (Finset.univ.filter fun v : Fin n => ¬v.val < 2 * m) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2; exact hv2 hv1
    have h1 : (Finset.univ.filter fun v : Fin n => v.val < 2 * m).card +
        (Finset.univ.filter fun v : Fin n => ¬v.val < 2 * m).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard1, hcard2] at hsum
  have hcalc : 2 * m * (n - 2 * m + k) + (n - 2 * m) * (2 * m) =
      2 * (2 * m * (n - 2 * m) + m * k) := by ring
  omega

end ErdosLaskarHelpers

open scoped Classical in
theorem erdos_1033.variants.erdos_laskar :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), n ^ 2 < 4 * #G.edgeFinset ∧
      ∀ t, G.IsNClique 3 t → ∑ v ∈ t, (G.degree v : ℝ) ≤ 2 * (Real.sqrt 3 - 1) * n + C := by
  refine ⟨3, Filter.eventually_atTop.mpr ⟨100, fun n hn => ?_⟩⟩
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by nlinarith [hsqrt3_sq, hsqrt3_pos]
  have hsqrt3_lt : Real.sqrt 3 < (18 : ℝ) / 10 := by nlinarith [hsqrt3_sq, hsqrt3_pos]
  let m : ℕ := Nat.floor ((n : ℝ) / (2 * Real.sqrt 3))
  have hm_le_real : (m : ℝ) ≤ (n : ℝ) / (2 * Real.sqrt 3) :=
    Nat.floor_le (by positivity)
  have hm_gt_real : (n : ℝ) / (2 * Real.sqrt 3) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) / (2 * Real.sqrt 3))
    linarith
  have hm_mul_le : (2 * m : ℝ) * Real.sqrt 3 ≤ (n : ℝ) := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity)).mp hm_le_real
    linarith
  have hm_mul_gt : (n : ℝ) - 2 * Real.sqrt 3 < (2 * m : ℝ) * Real.sqrt 3 := by
    have h1 : (n : ℝ) / (2 * Real.sqrt 3) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ (show (0 : ℝ) < 2 * Real.sqrt 3 by positivity)).mp h1
    linarith
  have hn_real : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge20 : 20 ≤ m := by
    have h1 : (20 : ℝ) < (m : ℝ) := by
      have : (n : ℝ) / (2 * Real.sqrt 3) ≥ 100 / (2 * (18 / 10)) := by
        calc (100 : ℝ) / (2 * (18 / 10))
            ≤ (n : ℝ) / (2 * (18 / 10)) := div_le_div_of_nonneg_right hn_real (by norm_num)
          _ ≤ (n : ℝ) / (2 * Real.sqrt 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    exact_mod_cast le_of_lt h1
  have hm_4_gt : n < 4 * m := by
    have h1 : (n : ℝ) < 4 * (m : ℝ) := by nlinarith [hm_mul_gt, hsqrt3_lt, hn_real]
    exact_mod_cast h1
  have hm_2_lt : 2 * m < n := by
    have h1 : 2 * (m : ℝ) < (n : ℝ) := by nlinarith [hm_mul_le, hsqrt3_gt]
    exact_mod_cast h1
  let k : ℕ := (4 * m - n) ^ 2 / (4 * m) + 1
  have hk_le_m : k ≤ m := by
    have h4m_sub : (4 * m - n : ℕ) ≤ m := by
      have h1 : (4 * m : ℝ) - (n : ℝ) ≤ (m : ℝ) := by
        have h2 : 3 * (m : ℝ) ≤ (n : ℝ) := by nlinarith [hm_mul_le, hsqrt3_gt]
        linarith
      have h2 : 4 * m ≤ n + m := by
        have : (4 * m : ℝ) ≤ (n : ℝ) + (m : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hdiv_le : (4 * m - n) ^ 2 / (4 * m) < m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith [h4m_sub, hm_ge20]
    omega
  refine ⟨elGraph n m k, ?_, ?_⟩
  · rw [elGraph_edges (by omega) hk_le_m]
    have hdiv_gt : (4 * m - n) ^ 2 < 4 * m * k := by
      have hdm := Nat.div_add_mod ((4 * m - n) ^ 2) (4 * m)
      have hmod := Nat.mod_lt ((4 * m - n) ^ 2) (show 0 < 4 * m by omega)
      dsimp only [k]
      nlinarith
    have hid : 4 * (2 * m * (n - 2 * m) + m * k) + (4 * m - n) ^ 2 = n ^ 2 + 4 * m * k := by
      zify [le_of_lt hm_2_lt, le_of_lt hm_4_gt]
      ring
    omega
  · intro t ht
    obtain ⟨hclique, hcard⟩ := ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have h_ab : (elGraph n m k).Adj a b := hclique (by simp) (by simp) hab
    have h_ac : (elGraph n m k).Adj a c := hclique (by simp) (by simp) hac
    have h_bc : (elGraph n m k).Adj b c := hclique (by simp) (by simp) hbc
    have h_not_two_B : ∀ x y : Fin n, (elGraph n m k).Adj x y →
        2 * m ≤ x.val → 2 * m ≤ y.val → False := by
      intro x y hxy hx hy
      rw [elAdj_iff] at hxy
      unfold elAdj at hxy
      omega
    have h_not_three_A : ∀ x y z : Fin n,
        (elGraph n m k).Adj x y → (elGraph n m k).Adj x z → (elGraph n m k).Adj y z →
        x.val < 2 * m → y.val < 2 * m → z.val < 2 * m → False := by
      intro x y z hxy hxz hyz hx hy hz
      rw [elAdj_iff] at hxy hxz hyz
      unfold elAdj at hxy hxz hyz
      omega
    have hdeg_A : ∀ x : Fin n, x.val < 2 * m → (elGraph n m k).degree x = (n - 2 * m) + k := by
      intro x hx
      by_cases hx1 : x.val < m
      · exact elGraph_deg_A1 (by omega) hk_le_m x hx1
      · exact elGraph_deg_A2 (by omega) hk_le_m x (by omega) hx
    have hdeg_B : ∀ x : Fin n, 2 * m ≤ x.val → (elGraph n m k).degree x = 2 * m := by
      intro x hx
      exact elGraph_deg_B (by omega) x hx
    have htri_nat : ∑ v ∈ ({a, b, c} : Finset (Fin n)), (elGraph n m k).degree v =
        2 * (n - 2 * m + k) + 2 * m := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]
      by_cases ha : a.val < 2 * m <;> by_cases hb : b.val < 2 * m <;> by_cases hc : c.val < 2 * m
      · exact absurd (h_not_three_A a b c h_ab h_ac h_bc ha hb hc) id
      · rw [hdeg_A a ha, hdeg_A b hb, hdeg_B c (by omega)]; ring
      · rw [hdeg_A a ha, hdeg_B b (by omega), hdeg_A c hc]; ring
      · exact absurd (h_not_two_B b c h_bc (by omega) (by omega)) id
      · rw [hdeg_B a (by omega), hdeg_A b hb, hdeg_A c hc]; ring
      · exact absurd (h_not_two_B a c h_ac (by omega) (by omega)) id
      · exact absurd (h_not_two_B a b h_ab (by omega) (by omega)) id
      · exact absurd (h_not_two_B a b h_ab (by omega) (by omega)) id
    have hsum_cast : (∑ v ∈ ({a, b, c} : Finset (Fin n)), ((elGraph n m k).degree v : ℝ)) =
        ((2 * (n - 2 * m + k) + 2 * m : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, htri_nat]
    rw [hsum_cast]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hk_le_real : (k : ℝ) ≤ ((4 * (m : ℝ) - (n : ℝ)) ^ 2) / (4 * (m : ℝ)) + 1 := by
      have h1 : (4 * m) * ((4 * m - n) ^ 2 / (4 * m)) ≤ (4 * m - n) ^ 2 :=
        Nat.mul_div_le _ _
      have h1r : (4 * (m : ℝ)) * (((4 * m - n) ^ 2 / (4 * m) : ℕ) : ℝ) ≤
          (4 * (m : ℝ) - (n : ℝ)) ^ 2 := by
        have hcast : ((4 * m - n : ℕ) : ℝ) = 4 * (m : ℝ) - (n : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hm_4_gt)]; push_cast; ring
        have h1' : ((4 * m * ((4 * m - n) ^ 2 / (4 * m)) : ℕ) : ℝ) ≤
            (((4 * m - n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h1'
        rwa [hcast] at h1'
      have hdiv : (((4 * m - n) ^ 2 / (4 * m) : ℕ) : ℝ) ≤
          (4 * (m : ℝ) - (n : ℝ)) ^ 2 / (4 * (m : ℝ)) :=
        (le_div_iff₀ (show (0 : ℝ) < 4 * (m : ℝ) by positivity)).mpr (by linarith)
      dsimp only [k]
      push_cast
      linarith
    have hsub_cast : ((n - 2 * m : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hm_2_lt)]; push_cast; ring
    have htri_real : ((2 * (n - 2 * m + k) + 2 * m : ℕ) : ℝ) ≤
        6 * (m : ℝ) + (n : ℝ) ^ 2 / (2 * (m : ℝ)) - 2 * (n : ℝ) + 2 := by
      push_cast
      rw [hsub_cast]
      have h2k : 2 * (k : ℝ) ≤ (4 * (m : ℝ) - (n : ℝ)) ^ 2 / (2 * (m : ℝ)) + 2 := by
        have hrew : (4 * (m : ℝ) - (n : ℝ)) ^ 2 / (2 * (m : ℝ)) =
            2 * ((4 * (m : ℝ) - (n : ℝ)) ^ 2 / (4 * (m : ℝ))) := by
          field_simp [ne_of_gt hm_pos]
          ring
        linarith
      have halg : 2 * ((n : ℝ) - 2 * (m : ℝ)) + (4 * (m : ℝ) - (n : ℝ)) ^ 2 / (2 * (m : ℝ)) +
          2 * (m : ℝ) = 6 * (m : ℝ) + (n : ℝ) ^ 2 / (2 * (m : ℝ)) - 2 * (n : ℝ) := by
        field_simp [ne_of_gt hm_pos]
        ring
      linarith
    have herr : 6 * (m : ℝ) + (n : ℝ) ^ 2 / (2 * (m : ℝ)) - 2 * (n : ℝ) ≤
        2 * (Real.sqrt 3 - 1) * (n : ℝ) + 1 := by
      have hid : 6 * (m : ℝ) + (n : ℝ) ^ 2 / (2 * (m : ℝ)) - 2 * Real.sqrt 3 * (n : ℝ) =
          ((2 * (m : ℝ)) * Real.sqrt 3 - (n : ℝ)) ^ 2 / (2 * (m : ℝ)) := by
        field_simp [ne_of_gt hm_pos]
        nlinarith [hsqrt3_sq]
      have hdiff_sq : ((2 * (m : ℝ)) * Real.sqrt 3 - (n : ℝ)) ^ 2 ≤ 12 := by
        have h0 : 0 ≤ (n : ℝ) - (2 * (m : ℝ)) * Real.sqrt 3 := by linarith
        have h1 : (n : ℝ) - (2 * (m : ℝ)) * Real.sqrt 3 < 2 * Real.sqrt 3 := by linarith
        nlinarith [hsqrt3_sq]
      have hm_ge20_r : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge20
      have hdiv_le1 : ((2 * (m : ℝ)) * Real.sqrt 3 - (n : ℝ)) ^ 2 / (2 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    linarith

end OpenProofs.Erdos1033
