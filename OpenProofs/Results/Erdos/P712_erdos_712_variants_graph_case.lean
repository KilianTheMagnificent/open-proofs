import FormalConjectures.ErdosProblems.«712»

/-!
# `Erdos712.erdos_712.variants.graph_case`

Upstream: `Erdos712.erdos_712.variants.graph_case` (category research solved), `FormalConjectures/ErdosProblems/712.lean` line 65.
Proof idea: For `k ≥ 2`, identify `2`-uniform hypergraphs on `Fin n` with simple graphs on `Fin n`
via the pair map `s(u, v) ↦ {u, v}`. Under this correspondence, `K_k`-free `2`-uniform hypergraphs
correspond exactly to `CliqueFree k` simple graphs, so Mathlib's Turán theorem
(`SimpleGraph.CliqueFree.card_edgeFinset_le` and `SimpleGraph.turanGraph_cliqueFree`) yields the
exact identity `Hypergraph.cliqueExtremalNumber n 2 k = (SimpleGraph.turanGraph n (k - 1)).edgeFinset.card`.
From `SimpleGraph.card_edgeFinset_turanGraph` and `SimpleGraph.mul_card_edgeFinset_turanGraph_le`,
for `r = k - 1` and `n ≥ max r 2` we have
`((n^2 - r^2)(r - 1) - 2r) / (r n (n - 1)) ≤ ex_2(n, K_k) / choose n 2 ≤ (r - 1) n^2 / (r n (n - 1))`.
Both bounds converge to `(r - 1) / r = 1 - 1 / (k - 1)`, so the squeeze theorem finishes the proof.
-/

open Filter Asymptotics
open scoped Topology
open Erdos712

namespace OpenProofs.Erdos712

private def erdos712Graph_sym2ToFinset {α : Type*} [DecidableEq α] : Sym2 α → Finset α :=
  Sym2.lift ⟨fun u v => ({u, v} : Finset α), fun u v => Finset.pair_comm u v⟩

private lemma erdos712Graph_cliqueExtremalNumber_le_turan (n k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.cliqueExtremalNumber n 2 k ≤
      (SimpleGraph.turanGraph n (k - 1)).edgeFinset.card := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine Finset.sup_le fun H hH => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ H
      symm := ⟨fun u v ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩ }
  let : DecidableRel G.Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ H))
  have hcf : G.CliqueFree ((k - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    intro S hS
    apply hH.2
    refine ⟨S, hS.2, ?_⟩
    intro e he
    rw [Finset.mem_powersetCard] at he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.2
    have hu : u ∈ S := he.1 (Finset.mem_insert_self u {v})
    have hv : v ∈ S := he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    exact (hS.1 hu hv huv).2
  have hsub : H ⊆ G.edgeFinset.image erdos712Graph_sym2ToFinset := by
    intro e he
    have he_card : e.card = 2 := (Finset.mem_powersetCard.mp (hH.1 he)).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he_card
    rw [Finset.mem_image]
    refine ⟨s(u, v), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨huv, he⟩
  have hcard : H.card ≤ G.edgeFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hturan := SimpleGraph.CliqueFree.card_edgeFinset_le hcf
  dsimp only at hturan
  simp only [Fintype.card_fin] at hturan
  rw [← SimpleGraph.card_edgeFinset_turanGraph] at hturan
  exact hcard.trans hturan

private lemma erdos712Graph_turan_le_cliqueExtremalNumber (n k : ℕ) (hk : 2 ≤ k) :
    (SimpleGraph.turanGraph n (k - 1)).edgeFinset.card ≤
      Hypergraph.cliqueExtremalNumber n 2 k := by
  let T := SimpleGraph.turanGraph n (k - 1)
  let H : Finset (Finset (Fin n)) := T.edgeFinset.image erdos712Graph_sym2ToFinset
  have hH_sub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro e he
    dsimp only [H] at he
    rw [Finset.mem_image] at he
    obtain ⟨s, hs, rfl⟩ := he
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs
      have huv : u ≠ v := T.ne_of_adj hs
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩
  have hH_free : ¬ H.ContainsCompleteHypergraph 2 k := by
    rintro ⟨S, hScard, hSpow⟩
    have hcf : T.CliqueFree ((k - 1) + 1) :=
      SimpleGraph.turanGraph_cliqueFree (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hcf
    refine hcf S ⟨?_, hScard⟩
    intro u hu v hv huv
    have hpair_mem : ({u, v} : Finset (Fin n)) ∈ S.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huv⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_coe.mp hu
      · exact Finset.mem_coe.mp hv
    have hpair_H : ({u, v} : Finset (Fin n)) ∈ H := hSpow hpair_mem
    dsimp only [H] at hpair_H
    rw [Finset.mem_image] at hpair_H
    obtain ⟨s, hs, hseq⟩ := hpair_H
    induction s using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs
      change ({a, b} : Finset (Fin n)) = {u, v} at hseq
      have ha : a ∈ ({u, v} : Finset (Fin n)) := hseq ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({u, v} : Finset (Fin n)) :=
        hseq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hab : a ≠ b := T.ne_of_adj hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hs
      · exact hs.symm
      · exact absurd rfl hab
  have hH_card : T.edgeFinset.card = H.card := by
    symm
    dsimp only [H]
    refine Finset.card_image_of_injOn ?_
    intro s₁ hs₁ s₂ hs₂ hseq
    induction s₁ using Sym2.ind with
    | _ a b =>
      induction s₂ using Sym2.ind with
      | _ c d =>
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs₁ hs₂
        have hab : a ≠ b := T.ne_of_adj hs₁
        change ({a, b} : Finset (Fin n)) = {c, d} at hseq
        have ha : a ∈ ({c, d} : Finset (Fin n)) := hseq ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({c, d} : Finset (Fin n)) :=
          hseq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.sound (Sym2.Rel.swap _ _)
        · exact absurd rfl hab
  rw [hH_card]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine Finset.le_sup (f := Finset.card) ?_
  exact (@Finset.mem_filter _ (fun H => ¬ H.ContainsCompleteHypergraph 2 k)
    (fun H => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_powerset.mpr hH_sub, hH_free⟩

private lemma erdos712Graph_turan_lower_nat {n r : ℕ} (hr : 0 < r) :
    (n ^ 2 - r ^ 2) * (r - 1) ≤
      2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card + 2 * r := by
  have hmod : n % r < r := Nat.mod_lt n hr
  have hmod_sq : (n % r) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hmod.le 2
  have h1 : (n ^ 2 - r ^ 2) * (r - 1) ≤ (n ^ 2 - (n % r) ^ 2) * (r - 1) :=
    Nat.mul_le_mul_right (r - 1) (Nat.sub_le_sub_left hmod_sq (n ^ 2))
  set A := (n ^ 2 - (n % r) ^ 2) * (r - 1)
  have hdiv : A ≤ 2 * r * (A / (2 * r)) + 2 * r := by
    have hdm := Nat.div_add_mod A (2 * r)
    have hlt : A % (2 * r) < 2 * r := Nat.mod_lt A (by omega)
    omega
  have hcard : A / (2 * r) ≤ (SimpleGraph.turanGraph n r).edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_turanGraph]
    exact Nat.le_add_right _ _
  have h2 : 2 * r * (A / (2 * r)) ≤ 2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card :=
    Nat.mul_le_mul_left (2 * r) hcard
  omega

private lemma erdos712Graph_two_mul_choose_two (n : ℕ) :
    2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]

theorem erdos_712.variants.graph_case (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2)
      atTop (𝓝 (1 - 1 / ((k : ℝ) - 1))) := by
  set r : ℕ := k - 1
  have hr : 0 < r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hr_cast : (r : ℝ) = (k : ℝ) - 1 := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hL : 1 - 1 / ((k : ℝ) - 1) = ((r : ℝ) - 1) / (r : ℝ) := by
    rw [← hr_cast]
    field_simp
  rw [hL]
  let low : ℕ → ℝ := fun n =>
    (((1 - (r : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * ((r : ℝ) - 1)) -
      2 * (r : ℝ) * (1 / (n : ℝ)) ^ 2) / ((r : ℝ) * (1 - 1 / (n : ℝ)))
  let high : ℕ → ℝ := fun n =>
    ((r : ℝ) - 1) / ((r : ℝ) * (1 - 1 / (n : ℝ)))
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have hden : Tendsto (fun n : ℕ => (r : ℝ) * (1 - 1 / (n : ℝ))) atTop (𝓝 (r : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    simpa using (tendsto_const_nhds (x := (r : ℝ))).mul h1
  have hhigh_lim : Tendsto high atTop (𝓝 (((r : ℝ) - 1) / (r : ℝ))) :=
    tendsto_const_nhds.div hden hr_ne
  have hlow_num : Tendsto (fun n : ℕ =>
      ((1 - (r : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * ((r : ℝ) - 1)) -
        2 * (r : ℝ) * (1 / (n : ℝ)) ^ 2) atTop (𝓝 ((r : ℝ) - 1)) := by
    have h1 : Tendsto (fun n : ℕ => (1 - (r : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * ((r : ℝ) - 1))
        atTop (𝓝 ((1 - (r : ℝ) ^ 2 * 0) * ((r : ℝ) - 1))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv2)).mul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => 2 * (r : ℝ) * (1 / (n : ℝ)) ^ 2) atTop (𝓝 (2 * (r : ℝ) * 0)) :=
      tendsto_const_nhds.mul hinv2
    simpa using h1.sub h2
  have hlow_lim : Tendsto low atTop (𝓝 (((r : ℝ) - 1) / (r : ℝ))) :=
    hlow_num.div hden hr_ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max r 2)] with n hn
    have hrn : r ≤ n := le_trans (le_max_left r 2) hn
    have h2n : 2 ≤ n := le_trans (le_max_right r 2) hn
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    have h1m_ne : (1 : ℝ) - 1 / (n : ℝ) ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = 1 / (n : ℝ) := by linarith
      have h2 : (n : ℝ) = 1 := by
        have := congr_arg (· * (n : ℝ)) h1
        simp only [one_mul, div_mul_cancel₀ _ hn_ne] at this
        exact this
      linarith
    have hEq : Hypergraph.cliqueExtremalNumber n 2 k =
        (SimpleGraph.turanGraph n r).edgeFinset.card :=
      le_antisymm (erdos712Graph_cliqueExtremalNumber_le_turan n k hk)
        (erdos712Graph_turan_le_cliqueExtremalNumber n k hk)
    have hchoose2R : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat := erdos712Graph_two_mul_choose_two n
      have hR : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hR
      linarith
    have hlowNat := erdos712Graph_turan_lower_nat (n := n) hr
    have hlowR : (((n ^ 2 - r ^ 2) * (r - 1) : ℕ) : ℝ) ≤
        ((2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card + 2 * r : ℕ) : ℝ) := by
      exact_mod_cast hlowNat
    have hsq_le : r ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hrn 2
    push_cast [Nat.cast_sub hsq_le, Nat.cast_sub (show 1 ≤ r by omega)] at hlowR
    have hnum_le : ((n : ℝ) ^ 2 - (r : ℝ) ^ 2) * ((r : ℝ) - 1) - 2 * (r : ℝ) ≤
        2 * (r : ℝ) * ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) := by
      linarith
    have hden_nonneg : (0 : ℝ) ≤ (r : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by positivity
    have hlow_eq : low n =
        (((n : ℝ) ^ 2 - (r : ℝ) ^ 2) * ((r : ℝ) - 1) - 2 * (r : ℝ)) /
          ((r : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp only [low]
      field_simp
    have hmid_eq : (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n.choose 2 : ℝ) =
        (2 * (r : ℝ) * ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ)) /
          ((r : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
      rw [hEq, hchoose2R]
      field_simp
    rw [hlow_eq, hmid_eq]
    exact div_le_div_of_nonneg_right hnum_le hden_nonneg
  · filter_upwards [Filter.eventually_ge_atTop (max r 2)] with n hn
    have h2n : 2 ≤ n := le_trans (le_max_right r 2) hn
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    have h1m_ne : (1 : ℝ) - 1 / (n : ℝ) ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = 1 / (n : ℝ) := by linarith
      have h2 : (n : ℝ) = 1 := by
        have := congr_arg (· * (n : ℝ)) h1
        simp only [one_mul, div_mul_cancel₀ _ hn_ne] at this
        exact this
      linarith
    have hEq : Hypergraph.cliqueExtremalNumber n 2 k =
        (SimpleGraph.turanGraph n r).edgeFinset.card :=
      le_antisymm (erdos712Graph_cliqueExtremalNumber_le_turan n k hk)
        (erdos712Graph_turan_le_cliqueExtremalNumber n k hk)
    have hchoose2R : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat := erdos712Graph_two_mul_choose_two n
      have hR : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hR
      linarith
    have hhighNat : 2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card ≤ (r - 1) * n ^ 2 :=
      SimpleGraph.mul_card_edgeFinset_turanGraph_le
    have hhighR : ((2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card : ℕ) : ℝ) ≤
        (((r - 1) * n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hhighNat
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at hhighR
    have hden_nonneg : (0 : ℝ) ≤ (r : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by positivity
    have hmid_eq : (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n.choose 2 : ℝ) =
        (2 * (r : ℝ) * ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ)) /
          ((r : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
      rw [hEq, hchoose2R]
      field_simp
    have hhigh_eq : high n =
        (((r : ℝ) - 1) * (n : ℝ) ^ 2) / ((r : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp only [high]
      field_simp
    rw [hmid_eq, hhigh_eq]
    exact div_le_div_of_nonneg_right hhighR hden_nonneg

end OpenProofs.Erdos712
