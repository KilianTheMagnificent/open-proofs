import FormalConjectures.ErdosProblems.«712»

/-!
# `Erdos712.erdos_712.variants.limit_exists`

Upstream: `Erdos712.erdos_712.variants.limit_exists` (category textbook), `FormalConjectures/ErdosProblems/712.lean` line 56.
Proof idea: By Katona–Németz–Simonovits averaging, for any `K_k^r`-free `r`-uniform hypergraph `H`
on `Fin (n + 1)`, every `r`-edge omits exactly `n + 1 - r` vertices, so double-counting pairs
`(v, e)` with `v ∉ e` gives `(n + 1 - r) * H.card = ∑ v, (H.filter (v ∉ ·)).card`. Pulling each
vertex-deleted subhypergraph back along `Fin.succAboveEmb v : Fin n ↪ Fin (n + 1)` preserves
`K_k^r`-freeness, bounding each term by `cliqueExtremalNumber n r k` and hence yielding
`(n + 1 - r) * cliqueExtremalNumber (n + 1) r k ≤ (n + 1) * cliqueExtremalNumber n r k`.
Combining this with `Nat.choose_mul_succ_eq` shows that the normalized density
`cliqueExtremalNumber n r k / n.choose r` is antitone for `n ≥ r` and lies in `[0, 1]`, so by
monotone convergence (`tendsto_atTop_ciInf`) it converges to a limit `π ∈ [0, 1]`.
-/

open Filter Asymptotics
open scoped Topology
open Erdos712

namespace OpenProofs.Erdos712

private lemma erdos712_exists_succAbove {n : ℕ} {v y : Fin (n + 1)} (hy : y ≠ v) :
    ∃ x : Fin n, v.succAbove x = y :=
  Fin.succAboveCases (α := fun z => z ≠ v → ∃ x : Fin n, v.succAbove x = z) v
    (fun h => absurd rfl h) (fun x _ => ⟨x, rfl⟩) y hy

private lemma erdos712_cliqueExtremalNumber_le_choose (n r k : ℕ) :
    Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine Finset.sup_le fun H hH => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  calc H.card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card := Finset.card_le_card hH.1
    _ = n.choose r := by simp [Finset.card_powersetCard]

private lemma erdos712_induced_card_le {n r k : ℕ}
    (H : Finset (Finset (Fin (n + 1))))
    (hHunif : H ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard r)
    (hHfree : ¬ H.ContainsCompleteHypergraph r k)
    (v : Fin (n + 1)) :
    (H.filter (fun e => v ∉ e)).card ≤ Hypergraph.cliqueExtremalNumber n r k := by
  classical
  let H' : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard r).filter
      (fun e => e.map v.succAboveEmb ∈ H)
  have hH'_sub : H' ⊆ (Finset.univ : Finset (Fin n)).powersetCard r :=
    Finset.filter_subset _ _
  have hH'_free : ¬ H'.ContainsCompleteHypergraph r k := by
    rintro ⟨S, hScard, hSpow⟩
    apply hHfree
    refine ⟨S.map v.succAboveEmb, by rw [Finset.card_map, hScard], ?_⟩
    intro e he
    rw [Finset.mem_powersetCard] at he
    let e' : Finset (Fin n) := S.filter (fun x => v.succAboveEmb x ∈ e)
    have he'_map : e'.map v.succAboveEmb = e := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, e']
      constructor
      · rintro ⟨x, ⟨_, hxe⟩, rfl⟩
        exact hxe
      · intro hy
        have hyS : y ∈ S.map v.succAboveEmb := he.1 hy
        rw [Finset.mem_map] at hyS
        rcases hyS with ⟨x, hxS, rfl⟩
        exact ⟨x, ⟨hxS, hy⟩, rfl⟩
    have he'_mem : e' ∈ S.powersetCard r := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [← he.2, ← he'_map, Finset.card_map]
    have he'_in_H' : e' ∈ H' := hSpow he'_mem
    dsimp only [H'] at he'_in_H'
    rw [Finset.mem_filter] at he'_in_H'
    simpa [he'_map] using he'_in_H'.2
  have hcard_le : (H.filter (fun e => v ∉ e)).card ≤ H'.card := by
    have hsub : H.filter (fun e => v ∉ e) ⊆ H'.image (fun e => e.map v.succAboveEmb) := by
      intro e he
      rw [Finset.mem_filter] at he
      have he_card : e.card = r := (Finset.mem_powersetCard.mp (hHunif he.1)).2
      let e' : Finset (Fin n) := Finset.univ.filter (fun x => v.succAbove x ∈ e)
      have he'_map : e'.map v.succAboveEmb = e := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, e',
          Fin.coe_succAboveEmb]
        constructor
        · rintro ⟨x, hxe, rfl⟩
          exact hxe
        · intro hy
          have hyv : y ≠ v := fun hEq => he.2 (hEq ▸ hy)
          obtain ⟨x, rfl⟩ := erdos712_exists_succAbove hyv
          exact ⟨x, hy, rfl⟩
      rw [Finset.mem_image]
      refine ⟨e', ?_, he'_map⟩
      dsimp only [H']
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [← he_card, ← he'_map, Finset.card_map]
      · rw [he'_map]
        exact he.1
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  refine hcard_le.trans ?_
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine Finset.le_sup (f := Finset.card) ?_
  exact (@Finset.mem_filter _ (fun H => ¬ H.ContainsCompleteHypergraph r k)
    (fun H => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_powerset.mpr hH'_sub, hH'_free⟩

private lemma erdos712_double_count {n r : ℕ}
    (H : Finset (Finset (Fin (n + 1))))
    (hHunif : H ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard r) :
    (n + 1 - r) * H.card = ∑ v : Fin (n + 1), (H.filter (fun e => v ∉ e)).card := by
  calc (n + 1 - r) * H.card
      = ∑ _e ∈ H, (n + 1 - r) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ H, ((Finset.univ : Finset (Fin (n + 1))).filter (fun v => v ∉ e)).card := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he_card : e.card = r := (Finset.mem_powersetCard.mp (hHunif he)).2
        have hcompl : (Finset.univ : Finset (Fin (n + 1))).filter (fun v => v ∉ e) =
            Finset.univ \ e := by
          ext v
          simp
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ,
          Fintype.card_fin, he_card]
    _ = ∑ e ∈ H, ∑ v : Fin (n + 1), if v ∉ e then 1 else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_filter]
    _ = ∑ v : Fin (n + 1), ∑ e ∈ H, if v ∉ e then 1 else 0 := Finset.sum_comm
    _ = ∑ v : Fin (n + 1), (H.filter (fun e => v ∉ e)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]

private lemma erdos712_mul_sup_le {α : Type*} (c M : ℕ) (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, c * f x ≤ M) : c * s.sup f ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    rcases le_total (f a) (s.sup f) with hle | hle
    · rw [sup_eq_right.mpr hle]
      exact ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    · rw [sup_eq_left.mpr hle]
      exact h a (Finset.mem_insert_self a s)

private lemma erdos712_averaging_nat (n r k : ℕ) :
    (n + 1 - r) * Hypergraph.cliqueExtremalNumber (n + 1) r k ≤
      (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
  conv_lhs => unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine erdos712_mul_sup_le (n + 1 - r) ((n + 1) * Hypergraph.cliqueExtremalNumber n r k)
    _ Finset.card fun H hH => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  calc (n + 1 - r) * H.card
      = ∑ v : Fin (n + 1), (H.filter (fun e => v ∉ e)).card :=
        erdos712_double_count H hH.1
    _ ≤ ∑ _v : Fin (n + 1), Hypergraph.cliqueExtremalNumber n r k :=
        Finset.sum_le_sum fun v _ => erdos712_induced_card_le H hH.1 hH.2 v
    _ = (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
        simp

private lemma erdos712_density_succ_le {n r k : ℕ} (hrn : r ≤ n) :
    (Hypergraph.cliqueExtremalNumber (n + 1) r k : ℝ) / ((n + 1).choose r : ℝ) ≤
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ) := by
  have h1 : (n + 1 - r) * Hypergraph.cliqueExtremalNumber (n + 1) r k ≤
      (n + 1) * Hypergraph.cliqueExtremalNumber n r k :=
    erdos712_averaging_nat n r k
  have hbinom : n.choose r * (n + 1) = (n + 1).choose r * (n + 1 - r) :=
    Nat.choose_mul_succ_eq n r
  have hmul : (n + 1 - r) * (Hypergraph.cliqueExtremalNumber (n + 1) r k * n.choose r) ≤
      (n + 1 - r) * (Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r) := by
    calc (n + 1 - r) * (Hypergraph.cliqueExtremalNumber (n + 1) r k * n.choose r)
        = ((n + 1 - r) * Hypergraph.cliqueExtremalNumber (n + 1) r k) * n.choose r := by ring
      _ ≤ ((n + 1) * Hypergraph.cliqueExtremalNumber n r k) * n.choose r :=
          Nat.mul_le_mul_right _ h1
      _ = Hypergraph.cliqueExtremalNumber n r k * (n.choose r * (n + 1)) := by ring
      _ = Hypergraph.cliqueExtremalNumber n r k * ((n + 1).choose r * (n + 1 - r)) := by
          rw [hbinom]
      _ = (n + 1 - r) * (Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r) := by ring
  have hcross : Hypergraph.cliqueExtremalNumber (n + 1) r k * n.choose r ≤
      Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r :=
    Nat.le_of_mul_le_mul_left hmul (by omega)
  have hpos1 : (0 : ℝ) < ((n + 1).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < (n.choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrn)
  rw [div_le_iff₀ hpos1]
  have hcrossR : (Hypergraph.cliqueExtremalNumber (n + 1) r k : ℝ) * (n.choose r : ℝ) ≤
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) * ((n + 1).choose r : ℝ) := by
    exact_mod_cast hcross
  have hdiv : (Hypergraph.cliqueExtremalNumber (n + 1) r k : ℝ) ≤
      ((Hypergraph.cliqueExtremalNumber n r k : ℝ) * ((n + 1).choose r : ℝ)) / (n.choose r : ℝ) :=
    (le_div_iff₀ hpos2).mpr hcrossR
  have hrew :
      ((Hypergraph.cliqueExtremalNumber n r k : ℝ) * ((n + 1).choose r : ℝ)) / (n.choose r : ℝ) =
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ) * ((n + 1).choose r : ℝ) := by
    ring
  rwa [hrew] at hdiv

theorem erdos_712.variants.limit_exists (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 π) := by
  let f : ℕ → ℝ := fun n => (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ)
  let g : ℕ → ℝ := fun m => f (m + r)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf_le_one : ∀ n, f n ≤ 1 := fun n =>
    div_le_one_of_le₀ (Nat.cast_le.mpr (erdos712_cliqueExtremalNumber_le_choose n r k))
      (Nat.cast_nonneg _)
  have hg_anti : Antitone g :=
    antitone_add_nat_of_succ_le (fun n hn => erdos712_density_succ_le hn)
  have hg_bdd : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hf_nonneg (m + r)
  have hg_lim : Tendsto g atTop (𝓝 (⨅ m, g m)) :=
    tendsto_atTop_ciInf hg_anti hg_bdd
  refine ⟨⨅ m, g m, ⟨?_, ?_⟩, ?_⟩
  · exact le_ciInf fun m => hf_nonneg (m + r)
  · exact (ciInf_le hg_bdd 0).trans (hf_le_one (0 + r))
  · have hsub : Tendsto (fun n : ℕ => n - r) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + r, fun n hn => by omega⟩
    have hcomp : Tendsto (fun n : ℕ => f (n - r + r)) atTop (𝓝 (⨅ m, g m)) :=
      hg_lim.comp hsub
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with n hn
    dsimp only [f]
    rw [Nat.sub_add_cancel hn]

end OpenProofs.Erdos712
