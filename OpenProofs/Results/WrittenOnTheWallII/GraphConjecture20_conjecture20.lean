import FormalConjectures.WrittenOnTheWallII.GraphConjecture20

/-!
# `WrittenOnTheWallII.GraphConjecture20.conjecture20`

Upstream: `WrittenOnTheWallII.GraphConjecture20.conjecture20` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture20.lean` line 49.
Proof idea: let `n = Fintype.card α ≥ 2` and `deg_avg = (∑ v, d(v)) / n = 2 |E(G)| / n`.
If `deg_avg < 2`, then `|E(G)| < n`; combined with connectedness (`|E(G)| ≥ n - 1`), `G` is a tree,
hence bipartite (`b G ≥ n`), and `deg_avg = 2(n - 1)/n ∈ [1, 2)` gives `⌊deg_avg⌋ = 1`, so
`n / ⌊deg_avg⌋ = n ≤ b G`.
If `deg_avg ≥ 2`, we prove the Alon–Kahn–Seymour induced-bipartite bound
`b G ≥ ∑ v, min 1 (2 / (d(v) + 1))` by induction on vertex subsets `U`: if some `v ∈ U` has
`d_U(v) ≤ 1`, delete `v` and add `v` back to the induced bipartite subgraph (extending its 2-coloring);
otherwise delete a maximum-degree vertex `v ∈ U` of degree `Δ ≥ 2`, which increases the weight of
each of its `Δ` neighbors by at least `2 / (Δ (Δ + 1))` and so does not decrease the total weight.
Since `G` is connected and nontrivial, every vertex has `d(v) ≥ 1`, so `b G ≥ ∑ v, 2 / (d(v) + 1)`.
By AM–HM (`n ^ 2 ≤ (∑ (d(v) + 1)) * (∑ (d(v) + 1)⁻¹)`), we obtain `b G ≥ 2n / (deg_avg + 1)`.
Finally `deg_avg ≥ 2` implies `⌊deg_avg⌋ ≥ 2`, hence `deg_avg + 1 < ⌊deg_avg⌋ + 2 ≤ 2 ⌊deg_avg⌋`,
giving `n / ⌊deg_avg⌋ ≤ 2n / (deg_avg + 1) ≤ b G`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture20

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture20

private noncomputable def wow20_w (d : ℕ) : ℝ :=
  min 1 (2 / ((d : ℝ) + 1))

private lemma wow20_w_le_one (d : ℕ) : wow20_w d ≤ 1 :=
  min_le_left _ _

private lemma wow20_w_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : wow20_w d₂ ≤ wow20_w d₁ := by
  unfold wow20_w
  refine min_le_min le_rfl ?_
  have h1 : (0 : ℝ) < (d₁ : ℝ) + 1 := by positivity
  have hle : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) + 1 := by
    have : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h
    linarith
  exact div_le_div_of_nonneg_left (by norm_num) h1 hle

private lemma wow20_w_of_pos {d : ℕ} (hd : 1 ≤ d) : wow20_w d = 2 / ((d : ℝ) + 1) := by
  unfold wow20_w
  refine min_eq_right ?_
  rw [div_le_one (by positivity)]
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma wow20_w_diff_ge {d Δ : ℕ} (hd : 2 ≤ d) (hΔ : d ≤ Δ) :
    2 / ((Δ : ℝ) * ((Δ : ℝ) + 1)) ≤ wow20_w (d - 1) - wow20_w d := by
  rw [wow20_w_of_pos (by omega : 1 ≤ d - 1), wow20_w_of_pos (by omega : 1 ≤ d)]
  have hsub : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rw [hsub]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hdiff : 2 / (d : ℝ) - 2 / ((d : ℝ) + 1) = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    field_simp
    ring
  rw [hdiff]
  refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hd_pos hd1_pos) ?_
  have hdΔ : (d : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  nlinarith

private lemma wow20_induce_isBipartite_insert {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {S : Finset α} {v : α}
    (hS : (G.induce S).IsBipartite)
    (hdeg : (S.filter (fun w => G.Adj v w)).card ≤ 1) :
    (G.induce ((insert v S : Finset α) : Set α)).IsBipartite := by
  rw [induce_isBipartite_iff_exists_coloring] at hS ⊢
  obtain ⟨c, hc⟩ := hS
  rcases (S.filter (fun w => G.Adj v w)).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
  · refine ⟨fun x => if x = v then 0 else c x, ?_⟩
    intro a ha b hb hab
    have hno : ∀ w ∈ S, ¬ G.Adj v w := fun w hw hvw => by
      have : w ∈ (∅ : Finset α) := hemp ▸ Finset.mem_filter.mpr ⟨hw, hvw⟩
      simp at this
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := hab.ne.symm
      exact absurd hab (hno b ((Finset.mem_insert.mp hb).resolve_left hbv))
    · by_cases hbv : b = v
      · subst hbv
        exact absurd hab.symm (hno a ((Finset.mem_insert.mp ha).resolve_left hav))
      · simp only [if_neg hav, if_neg hbv]
        exact hc a ((Finset.mem_insert.mp ha).resolve_left hav)
          b ((Finset.mem_insert.mp hb).resolve_left hbv) hab
  · let col : Fin 2 := if c y = 0 then 1 else 0
    have hcol_ne : col ≠ c y := by
      dsimp only [col]
      by_cases h0 : c y = 0
      · rw [if_pos h0, h0]
        decide
      · rw [if_neg h0]
        exact Ne.symm h0
    have huniq : ∀ w ∈ S, G.Adj v w → w = y := fun w hw hvw =>
      Finset.card_le_one_iff.mp hdeg (Finset.mem_filter.mpr ⟨hw, hvw⟩) hy
    refine ⟨fun x => if x = v then col else c x, ?_⟩
    intro a ha b hb hab
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := hab.ne.symm
      have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hbv
      have hby : b = y := huniq b hbS hab
      subst hby
      simp only [if_pos rfl, if_neg hbv]
      exact hcol_ne
    · by_cases hbv : b = v
      · subst hbv
        have haS : a ∈ S := (Finset.mem_insert.mp ha).resolve_left hav
        have hay : a = y := huniq a haS hab.symm
        subst hay
        simp only [if_neg hav, if_pos rfl]
        exact hcol_ne.symm
      · simp only [if_neg hav, if_neg hbv]
        exact hc a ((Finset.mem_insert.mp ha).resolve_left hav)
          b ((Finset.mem_insert.mp hb).resolve_left hbv) hab

private lemma wow20_aks_bipartite {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (U : Finset α), U.card ≤ m →
      ∃ S ⊆ U, (G.induce S).IsBipartite ∧
        ∑ v ∈ U, wow20_w (U.filter (fun w => G.Adj v w)).card ≤ (S.card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hU0
    refine ⟨∅, Finset.Subset.refl _, ?_, by simp⟩
    rw [induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  | succ m ih =>
    intro U hU
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · refine ⟨∅, Finset.Subset.refl _, ?_, by simp⟩
      rw [induce_isBipartite_iff_exists_coloring]
      exact ⟨fun _ => 0, by simp⟩
    · by_cases hlow : ∃ v ∈ U, (U.filter (fun w => G.Adj v w)).card ≤ 1
      · obtain ⟨v, hvU, hvdeg⟩ := hlow
        let U' := U.erase v
        have hU'_le : U'.card ≤ m := by
          have hU' : U'.card = U.card - 1 := Finset.card_erase_of_mem hvU
          omega
        obtain ⟨S', hS'U', hS'bip, hS'sum⟩ := ih U' hU'_le
        have hvS' : v ∉ S' := fun hv => Finset.notMem_erase v U (hS'U' hv)
        have hdegS' : (S'.filter (fun w => G.Adj v w)).card ≤ 1 := by
          have hsub : S'.filter (fun w => G.Adj v w) ⊆ U.filter (fun w => G.Adj v w) :=
            Finset.filter_subset_filter _ (hS'U'.trans (Finset.erase_subset v U))
          exact (Finset.card_le_card hsub).trans hvdeg
        refine ⟨insert v S',
          Finset.insert_subset_iff.mpr ⟨hvU, hS'U'.trans (Finset.erase_subset v U)⟩,
          wow20_induce_isBipartite_insert G hS'bip hdegS', ?_⟩
        rw [Finset.card_insert_of_notMem hvS', Nat.cast_add, Nat.cast_one]
        have hsplit : ∑ u ∈ U, wow20_w (U.filter (fun w => G.Adj u w)).card =
            wow20_w (U.filter (fun w => G.Adj v w)).card +
            ∑ u ∈ U', wow20_w (U.filter (fun w => G.Adj u w)).card := by
          rw [← Finset.add_sum_erase _ _ hvU]
        have hmono : ∑ u ∈ U', wow20_w (U.filter (fun w => G.Adj u w)).card ≤
            ∑ u ∈ U', wow20_w (U'.filter (fun w => G.Adj u w)).card := by
          refine Finset.sum_le_sum fun u _ => wow20_w_anti ?_
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v U))
        have hw1 : wow20_w (U.filter (fun w => G.Adj v w)).card ≤ 1 := wow20_w_le_one _
        linarith
      · have hge2 : ∀ u ∈ U, 2 ≤ (U.filter (fun w => G.Adj u w)).card := by
          intro u hu
          by_contra hlt
          exact hlow ⟨u, hu, by omega⟩
        obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U
          (fun u => (U.filter (fun w => G.Adj u w)).card) hUne
        let U' := U.erase v
        have hU'_le : U'.card ≤ m := by
          have hU' : U'.card = U.card - 1 := Finset.card_erase_of_mem hvU
          omega
        obtain ⟨S, hSU', hSbip, hSsum⟩ := ih U' hU'_le
        refine ⟨S, hSU'.trans (Finset.erase_subset v U), hSbip, ?_⟩
        let Δ : ℕ := (U.filter (fun w => G.Adj v w)).card
        have hΔge2 : 2 ≤ Δ := hge2 v hvU
        let Nv : Finset α := U.filter (fun w => G.Adj v w)
        have hNv_sub : Nv ⊆ U' := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huU, hvu⟩
          exact Finset.mem_erase.mpr ⟨hvu.ne.symm, huU⟩
        have hsplit : ∑ u ∈ U, wow20_w (U.filter (fun w => G.Adj u w)).card =
            wow20_w Δ + ∑ u ∈ U', wow20_w (U.filter (fun w => G.Adj u w)).card := by
          rw [← Finset.add_sum_erase _ _ hvU]
        have hterm_nonneg : ∀ u ∈ U',
            0 ≤ wow20_w (U'.filter (fun w => G.Adj u w)).card -
                wow20_w (U.filter (fun w => G.Adj u w)).card := by
          intro u _
          have hle : wow20_w (U.filter (fun w => G.Adj u w)).card ≤
              wow20_w (U'.filter (fun w => G.Adj u w)).card :=
            wow20_w_anti
              (Finset.card_le_card (Finset.filter_subset_filter (fun w => G.Adj u w) (Finset.erase_subset v U)))
          linarith
        have hterm_nbr : ∀ u ∈ Nv,
            2 / ((Δ : ℝ) * ((Δ : ℝ) + 1)) ≤
              wow20_w (U'.filter (fun w => G.Adj u w)).card -
              wow20_w (U.filter (fun w => G.Adj u w)).card := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huU, hvu⟩
          have hdu_ge2 : 2 ≤ (U.filter (fun w => G.Adj u w)).card := hge2 u huU
          have hdu_leΔ : (U.filter (fun w => G.Adj u w)).card ≤ Δ := hvmax u huU
          have hfilt_eq : U'.filter (fun w => G.Adj u w) =
              (U.filter (fun w => G.Adj u w)).erase v := by
            ext w
            simp only [U', Finset.mem_filter, Finset.mem_erase]
            tauto
          have hv_in : v ∈ U.filter (fun w => G.Adj u w) :=
            Finset.mem_filter.mpr ⟨hvU, hvu.symm⟩
          have hcard_eq : (U'.filter (fun w => G.Adj u w)).card =
              (U.filter (fun w => G.Adj u w)).card - 1 := by
            rw [hfilt_eq, Finset.card_erase_of_mem hv_in]
          rw [hcard_eq]
          exact wow20_w_diff_ge hdu_ge2 hdu_leΔ
        have hgain : wow20_w Δ ≤
            ∑ u ∈ U', (wow20_w (U'.filter (fun w => G.Adj u w)).card -
              wow20_w (U.filter (fun w => G.Adj u w)).card) := by
          have h1 : ∑ u ∈ Nv, (2 / ((Δ : ℝ) * ((Δ : ℝ) + 1))) ≤
              ∑ u ∈ Nv, (wow20_w (U'.filter (fun w => G.Adj u w)).card -
                wow20_w (U.filter (fun w => G.Adj u w)).card) :=
            Finset.sum_le_sum hterm_nbr
          have h2 : ∑ u ∈ Nv, (wow20_w (U'.filter (fun w => G.Adj u w)).card -
                wow20_w (U.filter (fun w => G.Adj u w)).card) ≤
              ∑ u ∈ U', (wow20_w (U'.filter (fun w => G.Adj u w)).card -
                wow20_w (U.filter (fun w => G.Adj u w)).card) :=
            Finset.sum_le_sum_of_subset_of_nonneg hNv_sub fun u hu _ => hterm_nonneg u hu
          have h3 : ∑ _u ∈ Nv, (2 / ((Δ : ℝ) * ((Δ : ℝ) + 1))) = wow20_w Δ := by
            rw [Finset.sum_const, nsmul_eq_mul, wow20_w_of_pos (by omega : 1 ≤ Δ)]
            have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
            have hΔ1_pos : (0 : ℝ) < (Δ : ℝ) + 1 := by linarith
            change (Δ : ℝ) * (2 / ((Δ : ℝ) * ((Δ : ℝ) + 1))) = 2 / ((Δ : ℝ) + 1)
            field_simp
          linarith
        rw [Finset.sum_sub_distrib] at hgain
        linarith

private lemma wow20_am_hm {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ v, 0 < f v) :
    (Fintype.card α : ℝ) ^ 2 ≤ (∑ v : α, f v) * (∑ v : α, (f v)⁻¹) := by
  have h0 : 0 ≤ ∑ u : α, ∑ v : α, (f u - f v) ^ 2 / (f u * f v) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hf u) (hf v)).le
  have hterm : ∀ u v : α,
      (f u - f v) ^ 2 / (f u * f v) = f u * (f v)⁻¹ + f v * (f u)⁻¹ - 2 := by
    intro u v
    have hu : f u ≠ 0 := (hf u).ne'
    have hv : f v ≠ 0 := (hf v).ne'
    field_simp
    ring
  have hexpand : ∑ u : α, ∑ v : α, (f u - f v) ^ 2 / (f u * f v) =
      2 * ((∑ u : α, f u) * (∑ v : α, (f v)⁻¹)) - 2 * (Fintype.card α : ℝ) ^ 2 := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma wow20_card_le_b {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {S : Finset α} (hS : (G.induce S).IsBipartite) :
    (S.card : ℝ) ≤ b G := by
  unfold b largestInducedBipartiteSubgraphSize
  norm_cast
  refine le_csSup ?_ ⟨S, hS, rfl⟩
  exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture20 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let deg_avg : ℝ := (∑ v : α, (G.degree v : ℝ)) / (Fintype.card α : ℝ)
    (Fintype.card α : ℝ) / (⌊deg_avg⌋ : ℝ) ≤ (b G : ℝ) := by
  intro deg_avg
  have hn2 : 1 < Fintype.card α := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_deg : (∑ v : α, G.degree v) = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsum_degR : (∑ v : α, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hsum_deg
  have hconn_edges : Fintype.card α ≤ G.edgeFinset.card + 1 := by
    have hc := h.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hc
  by_cases havg : deg_avg < 2
  · have hlt_edges : G.edgeFinset.card < Fintype.card α := by
      dsimp only [deg_avg] at havg
      have h1 : (∑ v : α, (G.degree v : ℝ)) < 2 * (Fintype.card α : ℝ) := by
        have := (div_lt_iff₀ hn_pos).mp havg
        linarith
      rw [hsum_degR] at h1
      have h2 : (G.edgeFinset.card : ℝ) < (Fintype.card α : ℝ) := by linarith
      exact_mod_cast h2
    have heq_edges : G.edgeFinset.card + 1 = Fintype.card α := by omega
    have htree : G.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨h, ?_⟩
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    have hbip_univ : (G.induce (Finset.univ : Finset α)).IsBipartite := by
      obtain ⟨C⟩ := htree.isBipartite
      exact ⟨Coloring.mk (fun v => C v.1) fun huv => C.valid huv⟩
    have hb_ge_n : (Fintype.card α : ℝ) ≤ b G := by
      have := wow20_card_le_b G hbip_univ
      simpa using this
    have hdeg_ge_one : 1 ≤ deg_avg := by
      dsimp only [deg_avg]
      rw [hsum_degR, one_le_div hn_pos]
      have hnat : Fintype.card α ≤ 2 * G.edgeFinset.card := by omega
      have hreal : (Fintype.card α : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hfloor : ⌊deg_avg⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hdeg_ge_one, by norm_num; exact havg⟩
    rw [hfloor]
    simp only [Int.cast_one, div_one]
    exact hb_ge_n
  · have havg_ge2 : 2 ≤ deg_avg := not_lt.mp havg
    obtain ⟨S, -, hSbip, hSsum⟩ := wow20_aks_bipartite G (Fintype.card α) Finset.univ (by simp)
    have hdeg_pos : ∀ v : α, 1 ≤ G.degree v := fun v =>
      h.preconnected.degree_pos_of_nontrivial v
    have hfilt_deg : ∀ v : α, (Finset.univ.filter (fun w => G.Adj v w)).card = G.degree v := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    have hsum_w : ∑ v : α, (2 / ((G.degree v : ℝ) + 1)) ≤ b G := by
      have h1 : ∑ v : α, wow20_w (Finset.univ.filter (fun w => G.Adj v w)).card =
          ∑ v : α, (2 / ((G.degree v : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hfilt_deg v, wow20_w_of_pos (hdeg_pos v)]
      exact (h1 ▸ hSsum).trans (wow20_card_le_b G hSbip)
    have hamhm := wow20_am_hm (fun v : α => (G.degree v : ℝ) + 1) (fun v => by positivity)
    have hsum_f : ∑ v : α, ((G.degree v : ℝ) + 1) = (Fintype.card α : ℝ) * (deg_avg + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hdeg_eq : ∑ v : α, (G.degree v : ℝ) = (Fintype.card α : ℝ) * deg_avg := by
        dsimp only [deg_avg]
        field_simp
      rw [hdeg_eq]
      ring
    have hsum_inv : ∑ v : α, ((G.degree v : ℝ) + 1)⁻¹ ≤ b G / 2 := by
      have h2 : ∑ v : α, (2 / ((G.degree v : ℝ) + 1)) =
          2 * ∑ v : α, ((G.degree v : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
      linarith
    have hprod_le : (Fintype.card α : ℝ) ^ 2 ≤
        (Fintype.card α : ℝ) * (deg_avg + 1) * (b G / 2) := by
      rw [hsum_f] at hamhm
      have hpos_mul : 0 ≤ (Fintype.card α : ℝ) * (deg_avg + 1) := by positivity
      exact hamhm.trans (mul_le_mul_of_nonneg_left hsum_inv hpos_mul)
    have hk_ge2 : (2 : ℤ) ≤ ⌊deg_avg⌋ := Int.le_floor.mpr (by norm_cast)
    have hk_pos : (0 : ℝ) < (⌊deg_avg⌋ : ℝ) := by
      have : (2 : ℝ) ≤ (⌊deg_avg⌋ : ℝ) := by exact_mod_cast hk_ge2
      linarith
    have hk_bound : deg_avg + 1 ≤ 2 * (⌊deg_avg⌋ : ℝ) := by
      have hlt : deg_avg < (⌊deg_avg⌋ : ℝ) + 1 := Int.lt_floor_add_one deg_avg
      have h2 : (2 : ℝ) ≤ (⌊deg_avg⌋ : ℝ) := by exact_mod_cast hk_ge2
      linarith
    rw [div_le_iff₀ hk_pos]
    have hstep : (Fintype.card α : ℝ) * (deg_avg + 1) ≤
        (Fintype.card α : ℝ) * (2 * (⌊deg_avg⌋ : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_bound hn_pos.le
    have hb_nonneg : 0 ≤ b G := by
      unfold b
      exact Nat.cast_nonneg _
    have hmul : (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ≤
        (Fintype.card α : ℝ) * (b G * (⌊deg_avg⌋ : ℝ)) := by
      have h1 : (Fintype.card α : ℝ) * (deg_avg + 1) * (b G / 2) ≤
          (Fintype.card α : ℝ) * (2 * (⌊deg_avg⌋ : ℝ)) * (b G / 2) :=
        mul_le_mul_of_nonneg_right hstep (by linarith)
      have h2 : (Fintype.card α : ℝ) * (2 * (⌊deg_avg⌋ : ℝ)) * (b G / 2) =
          (Fintype.card α : ℝ) * (b G * (⌊deg_avg⌋ : ℝ)) := by ring
      nlinarith
    exact le_of_mul_le_mul_left hmul hn_pos

end OpenProofs.WrittenOnTheWallII.GraphConjecture20
