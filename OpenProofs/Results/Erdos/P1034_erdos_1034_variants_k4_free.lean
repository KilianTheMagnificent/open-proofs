import FormalConjectures.ErdosProblems.«1034»

/-!
# `Erdos1034.erdos_1034.variants.k4_free`

Upstream: `Erdos1034.erdos_1034.variants.k4_free` (category research solved), `FormalConjectures/ErdosProblems/1034.lean` line 100.
Proof idea: Given `ε > 0`, set `δ = min (ε / 2) (1 / 4)` and `β = 7 - 4√3 + δ ∈ (0, 1/2)`. For
large `n`, let `q = ⌊n / (2√3)⌋₊`, `r = ⌈β q⌉₊ ≤ q`, and `s = n - 2q`. Partition `Fin n` into
three independent sets `L = [0, q)`, `R = [q, 2q)`, `S = [2q, n)` (so `G` is 3-partite, hence
`K_4`-free by pigeonhole). Join `S` completely to `L ∪ R`, and put the `r`-regular circulant
bipartite graph between `L` and `R`: `x ∈ L` is adjacent to `y ∈ R` iff `(y - x) % q < r`.
Handshaking gives `e(G) = 2sq + qr ≈ (1/4 + δ/12) n^2 > n^2 / 4` (using the exact cancellation
`4/√3 - 1/3 + (7 - 4√3)/12 = 1/4` with `2q/n ≈ 1/√3`). Every triangle has one vertex in each of
`L, R, S` (`a, b, c`); a vertex in `L` (resp. `R`) has two neighbors in `T` iff it is adjacent to
`b` (resp. `a`), so `|Y| ≤ s + 2r ≈ (1 - 1/√3 + β/√3) n = (2√3 - 3 + δ/√3) n ≤ (2√3 - 3 + ε) n`.
-/

open Filter
open Erdos1034

namespace OpenProofs.Erdos1034

private def e1034k_graph (n q r : ℕ) : SimpleGraph (Fin n) where
  Adj x y :=
    (x.val < q ∧ q ≤ y.val ∧ y.val < 2 * q ∧ (y.val - x.val) % q < r) ∨
    (y.val < q ∧ q ≤ x.val ∧ x.val < 2 * q ∧ (x.val - y.val) % q < r) ∨
    (x.val < 2 * q ∧ 2 * q ≤ y.val) ∨
    (y.val < 2 * q ∧ 2 * q ≤ x.val)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun x h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private lemma e1034k_card_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter (fun x : Fin n => a ≤ x.val ∧ x.val < b)).card = b - a := by
  have h : (Finset.univ.filter (fun x : Fin n => a ≤ x.val ∧ x.val < b)).card =
      (Finset.univ : Finset (Fin (b - a))).card := by
    refine Finset.card_bij
      (fun x hx => ⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy heq => by
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hv : x.val - a = y.val - a := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨a + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at h

private lemma e1034k_card_R_nb {n q r : ℕ} (hrq : r ≤ q) (h2q : 2 * q ≤ n)
    {x : Fin n} (hx : x.val < q) :
    (Finset.univ.filter (fun y : Fin n =>
      q ≤ y.val ∧ y.val < 2 * q ∧ (y.val - x.val) % q < r)).card = r := by
  have hq : 0 < q := by omega
  have h : (Finset.univ.filter (fun y : Fin n =>
      q ≤ y.val ∧ y.val < 2 * q ∧ (y.val - x.val) % q < r)).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij
      (fun y hy => ⟨(y.val - x.val) % q, (Finset.mem_filter.mp hy).2.2.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ heq => by
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        have hm : (y₁.val - x.val) % q = (y₂.val - x.val) % q := congrArg Fin.val heq
        have hlt1 : 0 < y₁.val - x.val ∧ y₁.val - x.val < 2 * q := by omega
        have hlt2 : 0 < y₂.val - x.val ∧ y₂.val - x.val < 2 * q := by omega
        have hdiff : y₁.val - x.val = y₂.val - x.val := by
          by_cases c1 : y₁.val - x.val < q <;> by_cases c2 : y₂.val - x.val < q
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hm; exact hm
          · have h1m := Nat.mod_eq_of_lt c1
            have h2m : (y₂.val - x.val) % q = y₂.val - x.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · have h2m := Nat.mod_eq_of_lt c2
            have h1m : (y₁.val - x.val) % q = y₁.val - x.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · have h1m : (y₁.val - x.val) % q = y₁.val - x.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2m : (y₂.val - x.val) % q = y₂.val - x.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        exact Fin.ext (by omega))
      (fun d _ => by
        have hdq : d.val < q := lt_of_lt_of_le d.isLt hrq
        refine ⟨⟨q + (x.val + d.val) % q, by have := Nat.mod_lt (x.val + d.val) hq; omega⟩, ?_, ?_⟩
        · have hmod : (q + (x.val + d.val) % q - x.val) % q = d.val := by
            by_cases hxd : x.val + d.val < q
            · rw [Nat.mod_eq_of_lt hxd, show q + (x.val + d.val) - x.val = q + d.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hdq]
            · have hm : (x.val + d.val) % q = x.val + d.val - q := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hm, show q + (x.val + d.val - q) - x.val = d.val by omega,
                Nat.mod_eq_of_lt hdq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
            by dsimp only; have := Nat.mod_lt (x.val + d.val) hq; omega,
            by dsimp only; rw [hmod]; exact d.isLt⟩
        · refine Fin.ext ?_
          dsimp only
          by_cases hxd : x.val + d.val < q
          · rw [Nat.mod_eq_of_lt hxd, show q + (x.val + d.val) - x.val = q + d.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hdq]
          · have hm : (x.val + d.val) % q = x.val + d.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hm, show q + (x.val + d.val - q) - x.val = d.val by omega,
              Nat.mod_eq_of_lt hdq])
  rwa [Finset.card_univ, Fintype.card_fin] at h

private lemma e1034k_card_L_nb {n q r : ℕ} (hrq : r ≤ q) (h2q : 2 * q ≤ n)
    {y : Fin n} (hy1 : q ≤ y.val) (hy2 : y.val < 2 * q) :
    (Finset.univ.filter (fun x : Fin n => x.val < q ∧ (y.val - x.val) % q < r)).card = r := by
  have hq : 0 < q := by omega
  have h : (Finset.univ.filter (fun x : Fin n =>
      x.val < q ∧ (y.val - x.val) % q < r)).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij
      (fun x hx => ⟨(y.val - x.val) % q, (Finset.mem_filter.mp hx).2.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1 := (Finset.mem_filter.mp hx₁).2.1
        have h2 := (Finset.mem_filter.mp hx₂).2.1
        have hm : (y.val - x₁.val) % q = (y.val - x₂.val) % q := congrArg Fin.val heq
        have hdiff : y.val - x₁.val = y.val - x₂.val := by
          by_cases c1 : y.val - x₁.val < q <;> by_cases c2 : y.val - x₂.val < q
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hm; exact hm
          · have h1m := Nat.mod_eq_of_lt c1
            have h2m : (y.val - x₂.val) % q = y.val - x₂.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · have h2m := Nat.mod_eq_of_lt c2
            have h1m : (y.val - x₁.val) % q = y.val - x₁.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · have h1m : (y.val - x₁.val) % q = y.val - x₁.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2m : (y.val - x₂.val) % q = y.val - x₂.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        exact Fin.ext (by omega))
      (fun d _ => by
        have hdq : d.val < q := lt_of_lt_of_le d.isLt hrq
        refine ⟨⟨(y.val - d.val) % q, by have := Nat.mod_lt (y.val - d.val) hq; omega⟩, ?_, ?_⟩
        · have hmod : (y.val - (y.val - d.val) % q) % q = d.val := by
            by_cases hyd : y.val - d.val < q
            · rw [Nat.mod_eq_of_lt hyd, show y.val - (y.val - d.val) = d.val by omega,
                Nat.mod_eq_of_lt hdq]
            · have hm : (y.val - d.val) % q = y.val - d.val - q := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hm, show y.val - (y.val - d.val - q) = q + d.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hdq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ hq,
            by dsimp only; rw [hmod]; exact d.isLt⟩
        · refine Fin.ext ?_
          dsimp only
          by_cases hyd : y.val - d.val < q
          · rw [Nat.mod_eq_of_lt hyd, show y.val - (y.val - d.val) = d.val by omega,
              Nat.mod_eq_of_lt hdq]
          · have hm : (y.val - d.val) % q = y.val - d.val - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hm, show y.val - (y.val - d.val - q) = q + d.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hdq])
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem erdos_1034.variants.k4_free (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 * Real.sqrt 3 - 3 + ε) * (n : ℝ) := by
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_qtr : δ ≤ 1 / 4 := min_le_right _ _
  have hs3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs3_hi : Real.sqrt 3 < (174 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let β : ℝ := 7 - 4 * Real.sqrt 3 + δ
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt : β < 1 / 2 := by dsimp only [β]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1000 : ℝ) (100 / δ))
  refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  classical
  have hnR : (1000 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _)
    (hN₀.trans_le (by exact_mod_cast hn))
  have hnδ : (100 : ℝ) < δ * (n : ℝ) := by
    have h1 : 100 / δ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _)
      (hN₀.trans_le (by exact_mod_cast hn))
    exact (div_lt_iff₀ hδ_pos).mp h1 |>.trans_eq (mul_comm _ _)
  let q : ℕ := ⌊(n : ℝ) / (2 * Real.sqrt 3)⌋₊
  have hq_le : (q : ℝ) ≤ (n : ℝ) / (2 * Real.sqrt 3) :=
    Nat.floor_le (div_nonneg (by linarith) (by linarith))
  have hq_gt : (n : ℝ) / (2 * Real.sqrt 3) - 1 < (q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) / (2 * Real.sqrt 3))]
  have h2sq_le : 2 * Real.sqrt 3 * (q : ℝ) ≤ (n : ℝ) := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * Real.sqrt 3)).mp hq_le; linarith
  have h2sq_gt : (n : ℝ) - 2 * Real.sqrt 3 < 2 * Real.sqrt 3 * (q : ℝ) := by
    have : (n : ℝ) / (2 * Real.sqrt 3) < (q : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * Real.sqrt 3)).mp this
    have hmul : ((q : ℝ) + 1) * (2 * Real.sqrt 3) =
        2 * Real.sqrt 3 * (q : ℝ) + 2 * Real.sqrt 3 := by ring
    linarith
  have hq_pos : 10 ≤ q := by
    have h1 : 2 * Real.sqrt 3 * 10 < 2 * Real.sqrt 3 * (q : ℝ) := by linarith
    have : (10 : ℝ) < (q : ℝ) := lt_of_mul_lt_mul_left h1 (by linarith)
    exact_mod_cast this.le
  have h2q : 2 * q ≤ n := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h1 : 2 * (q : ℝ) ≤ 2 * Real.sqrt 3 * (q : ℝ) := calc
      2 * (q : ℝ) = (2 * 1) * (q : ℝ) := by ring
      _ ≤ (2 * Real.sqrt 3) * (q : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hq0
    have : ((2 * q : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let r : ℕ := ⌈β * (q : ℝ)⌉₊
  have hr_ge : β * (q : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < β * (q : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hβ_pos.le (by positivity))
  have hrq : r ≤ q := by
    have hq10 : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hβq : β * (q : ℝ) ≤ (1 / 2) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hβ_lt.le (by linarith)
    have : (r : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  let G := e1034k_graph n q r
  let part : Fin n → Fin 3 := fun x =>
    if x.val < q then 0 else if x.val < 2 * q then 1 else 2
  have hpart_ne : ∀ u v : Fin n, G.Adj u v → part u ≠ part v := fun u v huv => by
    dsimp only [part]
    rcases huv with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg (by omega), if_pos h3]; decide
    · rw [if_neg (by omega), if_pos h3, if_pos h1]; decide
    · rw [if_neg (by omega : ¬ v.val < q), if_neg (by omega : ¬ v.val < 2 * q)]
      by_cases hu : u.val < q
      · rw [if_pos hu]; decide
      · rw [if_neg hu, if_pos h1]; decide
    · rw [if_neg (by omega : ¬ u.val < q), if_neg (by omega : ¬ u.val < 2 * q)]
      by_cases hv : v.val < q
      · rw [if_pos hv]; decide
      · rw [if_neg hv, if_pos h1]; decide
  refine ⟨G, ?_, ?_, ?_⟩
  · -- K_4-free via 3-coloring `part`
    intro T hT
    have hinj : Set.InjOn part (T : Set (Fin n)) := fun u hu v hv heq => by
      by_contra hne
      exact hpart_ne u v (hT.1 hu hv hne) heq
    have hle : T.card ≤ (Finset.univ : Finset (Fin 3)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_univ _
    rw [hT.2, Finset.card_univ, Fintype.card_fin] at hle
    omega
  · -- Edge count > n^2 / 4
    let Lset := Finset.univ.filter (fun x : Fin n => 0 ≤ x.val ∧ x.val < q)
    let Rset := Finset.univ.filter (fun x : Fin n => q ≤ x.val ∧ x.val < 2 * q)
    let Sset := Finset.univ.filter (fun x : Fin n => 2 * q ≤ x.val ∧ x.val < n)
    have hdeg_L : ∀ x : Fin n, x.val < q → G.degree x = r + (n - 2 * q) := fun x hx => by
      let A := Finset.univ.filter (fun y : Fin n =>
        q ≤ y.val ∧ y.val < 2 * q ∧ (y.val - x.val) % q < r)
      have heq : G.neighborFinset x = A ∪ Sset := by
        ext y; rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
        constructor
        · rintro (⟨_, h2, h3, h4⟩ | ⟨_, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h2, h3, h4⟩)
          · omega
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h2, y.isLt⟩)
          · omega
        · rintro (h | h)
          · obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp h).2
            exact Or.inl ⟨hx, h1, h2, h3⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, (Finset.mem_filter.mp h).2.1⟩))
      have hdisj : Disjoint A Sset := by
        rw [Finset.disjoint_left]; intro y h1 h2
        have := (Finset.mem_filter.mp h1).2.2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      rw [← G.card_neighborFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj,
        e1034k_card_R_nb hrq h2q hx, e1034k_card_Ico h2q le_rfl]
    have hdeg_R : ∀ x : Fin n, q ≤ x.val → x.val < 2 * q → G.degree x = r + (n - 2 * q) :=
      fun x hx1 hx2 => by
        let A := Finset.univ.filter (fun y : Fin n => y.val < q ∧ (x.val - y.val) % q < r)
        have heq : G.neighborFinset x = A ∪ Sset := by
          ext y; rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _, _, h4⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
            · omega
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1, h4⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h2, y.isLt⟩)
            · omega
          · rintro (h | h)
            · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp h).2
              exact Or.inr (Or.inl ⟨h1, hx1, hx2, h2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hx2, (Finset.mem_filter.mp h).2.1⟩))
        have hdisj : Disjoint A Sset := by
          rw [Finset.disjoint_left]; intro y h1 h2
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
        rw [← G.card_neighborFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj,
          e1034k_card_L_nb hrq h2q hx1 hx2, e1034k_card_Ico h2q le_rfl]
    have hdeg_S : ∀ x : Fin n, 2 * q ≤ x.val → G.degree x = 2 * q := fun x hx => by
      have heq : G.neighborFinset x =
          Finset.univ.filter (fun y : Fin n => 0 ≤ y.val ∧ y.val < 2 * q) := by
        ext y; rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        refine ⟨fun h => ⟨Finset.mem_univ y, Nat.zero_le _, ?_⟩, fun h => ?_⟩
        · rcases h with ⟨h1, _⟩ | ⟨_, _, h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · exact Or.inr (Or.inr (Or.inr ⟨h.2.2, hx⟩))
      rw [← G.card_neighborFinset_eq_degree, heq, e1034k_card_Ico (Nat.zero_le _) h2q, Nat.sub_zero]
    have huniv : Finset.univ = Lset ∪ Rset ∪ Sset := by
      ext x; simp only [Lset, Rset, Sset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff]; have := x.isLt; omega
    have hdLR : Disjoint Lset Rset := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; omega
    have hdLRS : Disjoint (Lset ∪ Rset) Sset := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hs := (Finset.mem_filter.mp h2).2.1
      rcases Finset.mem_union.mp h1 with h | h <;>
        (have := (Finset.mem_filter.mp h).2.2; omega)
    have h2e : 2 * G.edgeSet.ncard =
        q * (r + (n - 2 * q)) + q * (r + (n - 2 * q)) + (n - 2 * q) * (2 * q) := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hdLRS, Finset.sum_union hdLR,
        Finset.sum_congr rfl (fun x hx => hdeg_L x (Finset.mem_filter.mp hx).2.2),
        Finset.sum_congr rfl (fun x hx =>
          hdeg_R x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2),
        Finset.sum_congr rfl (fun x hx => hdeg_S x (Finset.mem_filter.mp hx).2.1),
        Finset.sum_const, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, smul_eq_mul,
        e1034k_card_Ico (Nat.zero_le _) (by omega), Nat.sub_zero,
        e1034k_card_Ico (by omega) h2q, show 2 * q - q = q by omega,
        e1034k_card_Ico h2q le_rfl]
    have h4eR : (4 * G.edgeSet.ncard : ℝ) =
        8 * (n : ℝ) * (q : ℝ) - 16 * (q : ℝ) ^ 2 + 4 * (q : ℝ) * (r : ℝ) := by
      have hs : ((n - 2 * q : ℕ) : ℝ) = (n : ℝ) - 2 * (q : ℝ) := by
        have : ((n - 2 * q : ℕ) : ℝ) + 2 * (q : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel h2q
        linarith
      have h2eR : (2 * G.edgeSet.ncard : ℝ) =
          (q : ℝ) * ((r : ℝ) + ((n - 2 * q : ℕ) : ℝ)) +
          (q : ℝ) * ((r : ℝ) + ((n - 2 * q : ℕ) : ℝ)) +
          ((n - 2 * q : ℕ) : ℝ) * (2 * (q : ℝ)) := by exact_mod_cast h2e
      rw [hs] at h2eR; linarith
    have h4e_lb : 8 * (n : ℝ) * (q : ℝ) - (16 - 4 * β) * (q : ℝ) ^ 2 ≤
        (4 * G.edgeSet.ncard : ℝ) := by
      have hqr : β * (q : ℝ) ^ 2 ≤ (q : ℝ) * (r : ℝ) := by
        calc β * (q : ℝ) ^ 2 = (q : ℝ) * (β * (q : ℝ)) := by ring
          _ ≤ (q : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge (Nat.cast_nonneg q)
      linarith
    let e : ℝ := (n : ℝ) - 2 * Real.sqrt 3 * (q : ℝ)
    have he0 : 0 ≤ e := by dsimp only [e]; linarith
    have he4 : e < 4 := by dsimp only [e]; linarith
    have h12 : 12 * (8 * (n : ℝ) * (q : ℝ) - (16 - 4 * β) * (q : ℝ) ^ 2 - (n : ℝ) ^ 2) =
        4 * δ * (n : ℝ) ^ 2 +
          e * ((16 * Real.sqrt 3 - 24 - 8 * δ) * (n : ℝ) -
            (16 * Real.sqrt 3 - 12 - 4 * δ) * e) := by
      have hq_e : 2 * Real.sqrt 3 * (q : ℝ) = (n : ℝ) - e := by dsimp only [e]; ring
      have h12q2 : 12 * (q : ℝ) ^ 2 = ((n : ℝ) - e) ^ 2 := by
        calc 12 * (q : ℝ) ^ 2 = 4 * (Real.sqrt 3 ^ 2) * (q : ℝ) ^ 2 := by rw [hs3_sq]; ring
          _ = (2 * Real.sqrt 3 * (q : ℝ)) ^ 2 := by ring
          _ = ((n : ℝ) - e) ^ 2 := by rw [hq_e]
      have h96q : 96 * (q : ℝ) = 16 * Real.sqrt 3 * ((n : ℝ) - e) := by
        calc 96 * (q : ℝ) = 16 * (Real.sqrt 3 ^ 2) * 2 * (q : ℝ) := by rw [hs3_sq]; ring
          _ = 16 * Real.sqrt 3 * (2 * Real.sqrt 3 * (q : ℝ)) := by ring
          _ = 16 * Real.sqrt 3 * ((n : ℝ) - e) := by rw [hq_e]
      have hβ_eq : 16 - 4 * β = 16 * Real.sqrt 3 - 12 - 4 * δ := by dsimp only [β]; ring
      calc 12 * (8 * (n : ℝ) * (q : ℝ) - (16 - 4 * β) * (q : ℝ) ^ 2 - (n : ℝ) ^ 2)
          = (n : ℝ) * (96 * (q : ℝ)) - (16 - 4 * β) * (12 * (q : ℝ) ^ 2) - 12 * (n : ℝ) ^ 2 := by ring
        _ = (n : ℝ) * (16 * Real.sqrt 3 * ((n : ℝ) - e)) -
              (16 * Real.sqrt 3 - 12 - 4 * δ) * ((n : ℝ) - e) ^ 2 - 12 * (n : ℝ) ^ 2 := by
            rw [h96q, h12q2, hβ_eq]
        _ = _ := by ring
    have hc1 : (1 : ℝ) < 16 * Real.sqrt 3 - 24 - 8 * δ := by linarith
    have hc1_n : (1000 : ℝ) < (16 * Real.sqrt 3 - 24 - 8 * δ) * (n : ℝ) := calc
      (1000 : ℝ) = 1 * 1000 := by norm_num
      _ ≤ 1 * (n : ℝ) := by linarith
      _ < (16 * Real.sqrt 3 - 24 - 8 * δ) * (n : ℝ) :=
          mul_lt_mul_of_pos_right hc1 (by linarith)
    have hc2 : (16 * Real.sqrt 3 - 12 - 4 * δ) * e < 100 := by
      have hcoef_lt : 16 * Real.sqrt 3 - 12 - 4 * δ < 25 := by linarith
      calc (16 * Real.sqrt 3 - 12 - 4 * δ) * e
          ≤ 25 * e := mul_le_mul_of_nonneg_right hcoef_lt.le he0
        _ < 25 * 4 := by linarith
        _ = 100 := by norm_num
    have he_term : 0 ≤ e * ((16 * Real.sqrt 3 - 24 - 8 * δ) * (n : ℝ) -
        (16 * Real.sqrt 3 - 12 - 4 * δ) * e) :=
      mul_nonneg he0 (by linarith)
    have h4dn2 : 0 < 4 * δ * (n : ℝ) ^ 2 :=
      mul_pos (mul_pos (by norm_num) hδ_pos) (sq_pos_of_pos (by linarith))
    linarith [h12, h4e_lb, he_term, h4dn2]
  · -- For every triangle T, |Y| ≤ s + 2r ≤ (2√3 - 3 + ε) n
    intro T hT Y hY
    have hinj : Set.InjOn part (T : Set (Fin n)) := fun u hu v hv heq => by
      by_contra hne; exact hpart_ne u v (hT.1 hu hv hne) heq
    have himg : T.image part = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_image_of_injOn hinj, hT.2, Finset.card_univ, Fintype.card_fin])
    have hex0 : ∃ a ∈ T, part a = 0 :=
      Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ 0)
    have hex1 : ∃ b ∈ T, part b = 1 :=
      Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ 1)
    have hex2 : ∃ c ∈ T, part c = 2 :=
      Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ 2)
    obtain ⟨a, haT, ha0⟩ := hex0
    obtain ⟨b, hbT, hb1⟩ := hex1
    obtain ⟨c, hcT, hc2⟩ := hex2
    have haL : a.val < q := by
      by_contra h
      dsimp only [part] at ha0
      rw [if_neg h] at ha0
      by_cases h2 : a.val < 2 * q
      · rw [if_pos h2] at ha0; exact (by decide : (1 : Fin 3) ≠ 0) ha0
      · rw [if_neg h2] at ha0; exact (by decide : (2 : Fin 3) ≠ 0) ha0
    have hbR : q ≤ b.val ∧ b.val < 2 * q := by
      dsimp only [part] at hb1
      by_cases h1 : b.val < q
      · rw [if_pos h1] at hb1; exact ((by decide : (0 : Fin 3) ≠ 1) hb1).elim
      · rw [if_neg h1] at hb1
        by_cases h2 : b.val < 2 * q
        · exact ⟨by omega, h2⟩
        · rw [if_neg h2] at hb1; exact ((by decide : (2 : Fin 3) ≠ 1) hb1).elim
    have hTeq : T = {a, b, c} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · have hab : a ≠ b := fun h => by rw [h, hb1] at ha0; exact (by decide : (1 : Fin 3) ≠ 0) ha0
        have hac : a ≠ c := fun h => by rw [h, hc2] at ha0; exact (by decide : (2 : Fin 3) ≠ 0) ha0
        have hbc : b ≠ c := fun h => by rw [h, hc2] at hb1; exact (by decide : (2 : Fin 3) ≠ 1) hb1
        rw [hT.2, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
            Finset.card_pair hbc]
    let Sset := Finset.univ.filter (fun y : Fin n => 2 * q ≤ y.val ∧ y.val < n)
    let AL := Finset.univ.filter (fun y : Fin n => y.val < q ∧ (b.val - y.val) % q < r)
    let AR := Finset.univ.filter (fun y : Fin n =>
      q ≤ y.val ∧ y.val < 2 * q ∧ (y.val - a.val) % q < r)
    have hYsub : Y ⊆ Sset ∪ AL ∪ AR := by
      intro y hy
      obtain ⟨u, hu, v, hv, huv, hyu, hyv⟩ := hY y hy
      rw [hTeq] at hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      by_cases hyL : y.val < q
      · have hnot_a : ¬ G.Adj y a := fun h =>
          hpart_ne y a h (by dsimp only [part]; rw [if_pos hyL, if_pos haL])
        have hyb : G.Adj y b := by
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            first | exact (huv rfl).elim | exact (hnot_a hyu).elim | exact (hnot_a hyv).elim |
              exact hyu | exact hyv
        have hmod : (b.val - y.val) % q < r := by
          rcases hyb with ⟨_, _, _, hm⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hm
          · omega
          · omega
          · omega
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyL, hmod⟩))
      · by_cases hyR : y.val < 2 * q
        · have hnot_b : ¬ G.Adj y b := fun h =>
            hpart_ne y b h (by
              dsimp only [part]
              rw [if_neg hyL, if_pos hyR, if_neg (by omega), if_pos hbR.2])
          have hya : G.Adj y a := by
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
              first | exact (huv rfl).elim | exact (hnot_b hyu).elim | exact (hnot_b hyv).elim |
                exact hyu | exact hyv
          have hmod : (y.val - a.val) % q < r := by
            rcases hya with ⟨h1, _⟩ | ⟨_, _, _, hm⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · omega
            · exact hm
            · omega
            · omega
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, hyR, hmod⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega, y.isLt⟩))
    have hYcard : Y.card ≤ (n - 2 * q) + r + r := by
      calc Y.card ≤ (Sset ∪ AL ∪ AR).card := Finset.card_le_card hYsub
        _ ≤ (Sset ∪ AL).card + AR.card := Finset.card_union_le _ _
        _ ≤ Sset.card + AL.card + AR.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = (n - 2 * q) + r + r := by
            rw [e1034k_card_Ico h2q le_rfl, e1034k_card_L_nb hrq h2q hbR.1 hbR.2,
              e1034k_card_R_nb hrq h2q haL]
    have hYcardR : (Y.card : ℝ) ≤ (n : ℝ) - 2 * (q : ℝ) + 2 * (r : ℝ) := by
      have hs : ((n - 2 * q : ℕ) : ℝ) = (n : ℝ) - 2 * (q : ℝ) := by
        have : ((n - 2 * q : ℕ) : ℝ) + 2 * (q : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel h2q
        linarith
      have h : (Y.card : ℝ) ≤ ((n - 2 * q : ℕ) : ℝ) + (r : ℝ) + (r : ℝ) := by exact_mod_cast hYcard
      linarith
    have hbound1 : (Y.card : ℝ) ≤ (n : ℝ) - 2 * (1 - β) * (q : ℝ) + 2 := by
      have heq : (n : ℝ) - 2 * (1 - β) * (q : ℝ) + 2 =
          (n : ℝ) - 2 * (q : ℝ) + 2 * (β * (q : ℝ) + 1) := by ring
      linarith
    let e : ℝ := (n : ℝ) - 2 * Real.sqrt 3 * (q : ℝ)
    have he4 : e < 4 := by dsimp only [e]; linarith
    have h1mβ_lt : 1 - β < 1 := by linarith
    have hmul_s3 : Real.sqrt 3 * ((n : ℝ) - 2 * (1 - β) * (q : ℝ) + 2) ≤
        Real.sqrt 3 * ((2 * Real.sqrt 3 - 3 + ε) * (n : ℝ)) := by
      have hq_e : 2 * Real.sqrt 3 * (q : ℝ) = (n : ℝ) - e := by dsimp only [e]; ring
      have hlhs : Real.sqrt 3 * ((n : ℝ) - 2 * (1 - β) * (q : ℝ) + 2) =
          (6 - 3 * Real.sqrt 3 + δ) * (n : ℝ) + (1 - β) * e + 2 * Real.sqrt 3 := by
        calc Real.sqrt 3 * ((n : ℝ) - 2 * (1 - β) * (q : ℝ) + 2)
            = Real.sqrt 3 * (n : ℝ) - (1 - β) * (2 * Real.sqrt 3 * (q : ℝ)) + 2 * Real.sqrt 3 := by
              ring
          _ = Real.sqrt 3 * (n : ℝ) - (1 - β) * ((n : ℝ) - e) + 2 * Real.sqrt 3 := by rw [hq_e]
          _ = _ := by dsimp only [β]; ring
      have hrhs : Real.sqrt 3 * ((2 * Real.sqrt 3 - 3 + ε) * (n : ℝ)) =
          (6 - 3 * Real.sqrt 3 + ε * Real.sqrt 3) * (n : ℝ) := by
        calc Real.sqrt 3 * ((2 * Real.sqrt 3 - 3 + ε) * (n : ℝ))
            = (2 * (Real.sqrt 3 ^ 2) - 3 * Real.sqrt 3 + ε * Real.sqrt 3) * (n : ℝ) := by ring
          _ = _ := by rw [hs3_sq]; ring
      rw [hlhs, hrhs]
      have he0 : 0 ≤ e := by dsimp only [e]; linarith
      have h1 : (1 - β) * e < 4 := calc
        (1 - β) * e ≤ 1 * e := mul_le_mul_of_nonneg_right h1mβ_lt.le he0
        _ < 4 := by linarith
      have h2 : 2 * δ < ε * Real.sqrt 3 := calc
        2 * δ ≤ ε := by linarith
        _ = ε * 1 := by ring
        _ < ε * Real.sqrt 3 := mul_lt_mul_of_pos_left (by linarith) hε
      have h3 : (2 * δ) * (n : ℝ) ≤ (ε * Real.sqrt 3) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h2.le (by linarith)
      have hdiff : (6 - 3 * Real.sqrt 3 + ε * Real.sqrt 3) * (n : ℝ) -
          (6 - 3 * Real.sqrt 3 + δ) * (n : ℝ) =
          (ε * Real.sqrt 3) * (n : ℝ) - δ * (n : ℝ) := by ring
      have h2dn : (2 * δ) * (n : ℝ) = 2 * (δ * (n : ℝ)) := by ring
      linarith [hdiff, h2dn, h1, h3, hnδ, hs3_hi]
    have hle_fin : (n : ℝ) - 2 * (1 - β) * (q : ℝ) + 2 ≤ (2 * Real.sqrt 3 - 3 + ε) * (n : ℝ) :=
      le_of_mul_le_mul_left hmul_s3 (by linarith)
    exact hbound1.trans hle_fin

end OpenProofs.Erdos1034
