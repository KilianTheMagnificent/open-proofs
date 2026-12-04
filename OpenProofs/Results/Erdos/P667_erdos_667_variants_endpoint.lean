import FormalConjectures.ErdosProblems.«667»

/-!
# `Erdos667.erdos_667.variants.endpoint`

Upstream: `Erdos667.erdos_667.variants.endpoint` (category research solved), `FormalConjectures/ErdosProblems/667.lean` line 99.
Proof idea: Any `(p, choose (p - 1) 2 + 1)`-locally dense graph `G` on `n` vertices has at most `p - 2` non-neighbors per vertex, because `p - 1` non-neighbors together with the vertex itself would span at most `choose (p - 1) 2` edges. Greedily picking a vertex and restricting to its neighborhood produces a clique of size at least `n / (p - 1)`, yielding `n / (p - 1) ≤ H(n) ≤ n`. Taking logarithms and dividing by `log n` squeezes `log H(n) / log n` between `1 - log (2 * (p - 1)) / log n` and `1` for large `n`, so the sequence tends to `1` and its `liminf` equals `1`.
-/

open SimpleGraph Filter
open Erdos667

namespace OpenProofs.Erdos667

open Classical in
private lemma nonNeighbor_card_le {p n : ℕ} (hp : 2 ≤ p) {G : SimpleGraph (Fin n)}
    (hG : LocallyDense p (Nat.choose (p - 1) 2 + 1) G) (v : Fin n) :
    (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)).card ≤ p - 2 := by
  classical
  by_contra hlt
  have hle : p - 1 ≤ (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)).card := by omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hle
  have hv_not_mem : v ∉ t := by
    intro hv
    exact (Finset.mem_filter.mp (ht_sub hv)).2.1 rfl
  let s : Finset (Fin n) := insert v t
  have hs_card : s.card = p := by
    simp [s, hv_not_mem, ht_card]
    omega
  have hdense : Nat.choose (p - 1) 2 + 1 ≤ (G.induce (s : Set (Fin n))).edgeSet.ncard :=
    hG s hs_card
  have hmem_t : ∀ {x y : (s : Set (Fin n))}, G.Adj x.1 y.1 → x.1 ∈ t := by
    intro x y hadj
    rcases Finset.mem_insert.mp x.2 with hxv | hxt
    · exfalso
      have hyv : y.1 ≠ v := by
        intro h
        rw [hxv, h] at hadj
        exact G.loopless.irrefl v hadj
      have hyt : y.1 ∈ t := (Finset.mem_insert.mp y.2).resolve_left hyv
      have hno : ¬ G.Adj v y.1 := (Finset.mem_filter.mp (ht_sub hyt)).2.2
      rw [hxv] at hadj
      exact hno hadj
    · exact hxt
  let f : Sym2 (s : Set (Fin n)) → Finset (Fin n) := fun e => (e.map Subtype.val).toFinset
  have hmaps :
      Set.MapsTo f ((G.induce (s : Set (Fin n))).edgeFinset : Set (Sym2 (s : Set (Fin n))))
        (t.powersetCard 2 : Set (Finset (Fin n))) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x.1 y.1 := SimpleGraph.mem_edgeFinset.mp he
      have hx : x.1 ∈ t := hmem_t hadj
      have hy : y.1 ∈ t := hmem_t (G.symm.symm x.1 y.1 hadj)
      have hne : x.1 ≠ y.1 := G.ne_of_adj hadj
      have hfxy : f s(x, y) = {x.1, y.1} := by
        ext z
        simp [f]
      rw [Finset.mem_coe, Finset.mem_powersetCard, hfxy]
      refine ⟨?_, Finset.card_pair hne⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hinj :
      Set.InjOn f ((G.induce (s : Set (Fin n))).edgeFinset : Set (Sym2 (s : Set (Fin n)))) := by
    intro e₁ he₁ e₂ he₂ hfeq
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hne₁ : x₁.1 ≠ y₁.1 := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₁)
        have hset : ({x₁.1, y₁.1} : Finset (Fin n)) = {x₂.1, y₂.1} := by
          ext z
          have hz := Finset.ext_iff.mp hfeq z
          simpa [f] using hz
        have hx₁ : x₁.1 = x₂.1 ∨ x₁.1 = y₂.1 := by
          have : x₁.1 ∈ ({x₂.1, y₂.1} : Finset (Fin n)) := by
            rw [← hset]
            simp
          simpa using this
        have hy₁ : y₁.1 = x₂.1 ∨ y₁.1 = y₂.1 := by
          have : y₁.1 ∈ ({x₂.1, y₂.1} : Finset (Fin n)) := by
            rw [← hset]
            simp
          simpa using this
        rcases hx₁ with hx₁ | hx₁ <;> rcases hy₁ with hy₁ | hy₁
        · exact absurd (hx₁.trans hy₁.symm) hne₁
        · have hx : x₁ = x₂ := Subtype.ext hx₁
          have hy : y₁ = y₂ := Subtype.ext hy₁
          rw [hx, hy]
        · have hx : x₁ = y₂ := Subtype.ext hx₁
          have hy : y₁ = x₂ := Subtype.ext hy₁
          rw [hx, hy, Sym2.eq_swap]
        · exact absurd (hx₁.trans hy₁.symm) hne₁
  have hcard_le : (G.induce (s : Set (Fin n))).edgeFinset.card ≤ (t.powersetCard 2).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hncard_le : (G.induce (s : Set (Fin n))).edgeSet.ncard ≤ Nat.choose (p - 1) 2 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    calc
      (G.induce (s : Set (Fin n))).edgeFinset.card ≤ (t.powersetCard 2).card := hcard_le
      _ = t.card.choose 2 := Finset.card_powersetCard 2 t
      _ = Nat.choose (p - 1) 2 := by rw [ht_card]
  omega

open Classical in
private lemma exists_clique_card_mul_ge {p n : ℕ} (hp : 2 ≤ p) {G : SimpleGraph (Fin n)} :
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card ≤ m →
      (∀ v ∈ U, (U.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)).card ≤ p - 2) →
      ∃ K : Finset (Fin n), K ⊆ U ∧ G.IsClique (K : Set (Fin n)) ∧ U.card ≤ (p - 1) * K.card := by
  classical
  intro m
  induction m with
  | zero =>
    intro U hU _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    refine ⟨∅, by simp, ?_, by simp [hU0]⟩
    intro a ha
    simp at ha
  | succ m ih =>
    intro U hU hdeg
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · refine ⟨∅, by simp, ?_, by simp⟩
      intro a ha
      simp at ha
    · let U' : Finset (Fin n) := U.filter (fun u : Fin n => G.Adj v u)
      let N : Finset (Fin n) := U.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)
      have hv_not_U' : v ∉ U' := by
        simp [U']
      have hU'_sub_erase : U' ⊆ U.erase v := by
        intro u hu
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        have hadj : G.Adj v u := (Finset.mem_filter.mp hu).2
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, huU⟩
      have hU'_card : U'.card ≤ m := by
        have h1 : U'.card ≤ (U.erase v).card := Finset.card_le_card hU'_sub_erase
        have h2 : (U.erase v).card = U.card - 1 := Finset.card_erase_of_mem hv
        omega
      have hU'_deg : ∀ w ∈ U', (U'.filter (fun u : Fin n => u ≠ w ∧ ¬ G.Adj w u)).card ≤ p - 2 := by
        intro w hw
        have hwU : w ∈ U := (Finset.mem_filter.mp hw).1
        have hsub :
            U'.filter (fun u : Fin n => u ≠ w ∧ ¬ G.Adj w u) ⊆
              U.filter (fun u : Fin n => u ≠ w ∧ ¬ G.Adj w u) := by
          intro u hu
          have hu' := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu'.1).1, hu'.2⟩
        exact (Finset.card_le_card hsub).trans (hdeg w hwU)
      obtain ⟨K', hK'_sub, hK'_clique, hK'_card⟩ := ih U' hU'_card hU'_deg
      refine ⟨insert v K', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hv (hK'_sub.trans (Finset.filter_subset _ _))
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (Finset.mem_filter.mp (hK'_sub hb)).2
        · exact G.symm.symm _ _ (Finset.mem_filter.mp (hK'_sub ha)).2
        · exact hK'_clique ha hb hab
      · have hU_sub : U ⊆ insert v (U' ∪ N) := by
          intro u hu
          by_cases huv : u = v
          · exact Finset.mem_insert.mpr (Or.inl huv)
          · apply Finset.mem_insert.mpr
            right
            by_cases hadj : G.Adj v u
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hadj⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, huv, hadj⟩)
        have hU_le : U.card ≤ U'.card + (p - 1) := by
          have h1 : U.card ≤ (insert v (U' ∪ N)).card := Finset.card_le_card hU_sub
          have h2 : (insert v (U' ∪ N)).card ≤ (U' ∪ N).card + 1 := Finset.card_insert_le _ _
          have h3 : (U' ∪ N).card ≤ U'.card + N.card := Finset.card_union_le _ _
          have h4 : N.card ≤ p - 2 := hdeg v hv
          omega
        have hv_not_K' : v ∉ K' := fun h => hv_not_U' (hK'_sub h)
        have hK_card : (insert v K').card = K'.card + 1 := by
          simp [hv_not_K']
        rw [hK_card, Nat.mul_add, Nat.mul_one]
        omega

private lemma div_le_H {p n : ℕ} (hp : 2 ≤ p) :
    n / (p - 1) ≤ H p (Nat.choose (p - 1) 2 + 1) n := by
  classical
  change n / (p - 1) ≤ Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n),
      LocallyDense p (Nat.choose (p - 1) 2 + 1) G → ¬ G.CliqueFree m) n
  apply Nat.le_findGreatest (Nat.div_le_self n (p - 1))
  intro G hG
  obtain ⟨K, _, hK_clique, hK_card⟩ :=
    exists_clique_card_mul_ge hp n Finset.univ (by simp)
      (fun v _ => nonNeighbor_card_le hp hG v)
  have hn_le : n ≤ (p - 1) * K.card := by simpa using hK_card
  have hdiv : n / (p - 1) ≤ K.card := Nat.div_le_of_le_mul hn_le
  obtain ⟨K₀, hK₀_sub, hK₀_card⟩ := Finset.exists_subset_card_eq hdiv
  have hK₀ : G.IsNClique (n / (p - 1)) K₀ :=
    ⟨fun a ha b hb hab => hK_clique (hK₀_sub ha) (hK₀_sub hb) hab, hK₀_card⟩
  exact fun hcf => hcf K₀ hK₀

open Classical in
private lemma H_le_self (p q n : ℕ) : H p q n ≤ n :=
  Nat.findGreatest_le n

theorem erdos_667.variants.endpoint (p : ℕ) (hp : 2 ≤ p) :
    c p (Nat.choose (p - 1) 2 + 1) = 1 := by
  let q : ℕ := Nat.choose (p - 1) 2 + 1
  let d : ℕ := p - 1
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have htendsto :
      Tendsto (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop (nhds 1) := by
    have hlow_lim :
        Tendsto (fun n : ℕ => 1 - Real.log (2 * (d : ℝ)) / Real.log (n : ℝ)) atTop (nhds 1) := by
      have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hdiv :
          Tendsto (fun n : ℕ => Real.log (2 * (d : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog
      simpa using tendsto_const_nhds.sub hdiv
    have hle_low :
        ∀ᶠ n : ℕ in atTop,
          1 - Real.log (2 * (d : ℝ)) / Real.log (n : ℝ) ≤
            Real.log (H p q n) / Real.log (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 d)] with n hn
      have hn2 : 2 ≤ n := le_trans (le_max_left 2 d) hn
      have hnd : d ≤ n := le_trans (le_max_right 2 d) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1_lt_n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos h1_lt_n
      have hdiv_pos : 1 ≤ n / d := Nat.div_pos hnd hd_pos
      have hn_le_nat : n ≤ 2 * d * (n / d) := by
        have hmod : n % d < d := Nat.mod_lt n hd_pos
        have hd_le : d ≤ d * (n / d) := Nat.le_mul_of_pos_right d hdiv_pos
        have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
        calc
          n = d * (n / d) + n % d := hdm.symm
          _ ≤ d * (n / d) + d := Nat.add_le_add_left (le_of_lt hmod) _
          _ ≤ d * (n / d) + d * (n / d) := Nat.add_le_add_left hd_le _
          _ = 2 * d * (n / d) := by rw [two_mul, add_mul]
      have hn_le_real : (n : ℝ) ≤ (2 * (d : ℝ)) * ((n / d : ℕ) : ℝ) := by
        exact_mod_cast hn_le_nat
      have hquot_le_div : (n : ℝ) / (2 * (d : ℝ)) ≤ ((n / d : ℕ) : ℝ) :=
        (div_le_iff₀ h2d_pos).mpr (by linarith)
      have hdiv_le_H_real : ((n / d : ℕ) : ℝ) ≤ (H p q n : ℝ) := by
        exact_mod_cast div_le_H (n := n) hp
      have hquot_le_H : (n : ℝ) / (2 * (d : ℝ)) ≤ (H p q n : ℝ) :=
        hquot_le_div.trans hdiv_le_H_real
      have hquot_pos : 0 < (n : ℝ) / (2 * (d : ℝ)) := div_pos hn_pos h2d_pos
      have hlog_le : Real.log ((n : ℝ) / (2 * (d : ℝ))) ≤ Real.log (H p q n : ℝ) :=
        Real.log_le_log hquot_pos hquot_le_H
      rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt h2d_pos)] at hlog_le
      have hstep :
          (Real.log (n : ℝ) - Real.log (2 * (d : ℝ))) / Real.log (n : ℝ) ≤
            Real.log (H p q n : ℝ) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hlog_le (le_of_lt hlogn_pos)
      rwa [sub_div, div_self (ne_of_gt hlogn_pos)] at hstep
    have hle_high :
        ∀ᶠ n : ℕ in atTop,
          Real.log (H p q n) / Real.log (n : ℝ) ≤ 1 := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 d)] with n hn
      have hn2 : 2 ≤ n := le_trans (le_max_left 2 d) hn
      have hnd : d ≤ n := le_trans (le_max_right 2 d) hn
      have h1_lt_n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos h1_lt_n
      have hH_pos_nat : 0 < H p q n :=
        lt_of_lt_of_le (Nat.div_pos hnd hd_pos) (div_le_H (n := n) hp)
      have hH_pos : (0 : ℝ) < (H p q n : ℝ) := Nat.cast_pos.mpr hH_pos_nat
      have hH_le_real : (H p q n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast H_le_self p q n
      have hlog_le : Real.log (H p q n : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hH_pos hH_le_real
      exact (div_le_one hlogn_pos).mpr hlog_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hle_low hle_high
  exact htendsto.liminf_eq

end OpenProofs.Erdos667
