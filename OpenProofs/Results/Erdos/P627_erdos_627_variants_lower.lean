import FormalConjectures.ErdosProblems.«627»

/-!
# `Erdos627.erdos_627.variants.lower`

Upstream: `Erdos627.erdos_627.variants.lower` (category research solved),
`FormalConjectures/ErdosProblems/627.lean` line 85.
Proof idea: Classic Erdős (1967) counting lower bound on `maxChromaticCliqueRatio n`.
Identifying graphs on `Fin n` with Boolean functions on ordered pairs `{ (u, v) // u < v }`,
each fixed `k`-subset `s` has `C(k, 2)` internal pairs, so exactly `2 ^ (M - C(k, 2))` graphs
make `s` a clique (resp. an independent set). A union bound shows that whenever
`2 * C(n, k) < 2 ^ C(k, 2)`, there exists a graph `G` on `Fin n` with neither a `k`-clique nor
a `k`-independent set (`Gᶜ` has no `k`-clique). For `n ≥ 4`, taking `m = ⌈2 log₂ n⌉ ≥ 4` and
`k = m + 1 ≥ 5` gives `C(k, 2) = k * m / 2 ≥ k * log₂ n`, so `n ^ k ≤ 2 ^ C(k, 2)`; since
`k! * C(n, k) = n.descFactorial k ≤ n ^ k` and `k! ≥ 6 > 2`, we immediately get
`2 * C(n, k) < 2 ^ C(k, 2)`. In the resulting graph `G`, `1 ≤ ω(G) ≤ m` and every color class
of an optimal coloring has size `≤ m`, so `n ≤ χ(G) * m` and
`f(n) ≥ χ(G) / ω(G) ≥ n / m ^ 2 ≥ n / (2 * log₂ n + 1) ^ 2`. For any `ε > 0`, taking
`n ≥ 2 ^ (⌈1 / (2 * ε)⌉ + 2)` gives `(1 / 4 - ε) * (2 * log₂ n + 1) ^ 2 ≤ (log₂ n) ^ 2`.
-/

open Filter SimpleGraph
open scoped Topology Asymptotics
open Erdos627

namespace OpenProofs.Erdos627

private lemma erdos627_two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ j 1, Nat.choose_one_right, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases j with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel]
      ring

private abbrev Erdos627Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

private def erdos627PairsOf {n : ℕ} (s : Finset (Fin n)) : Finset (Erdos627Edge n) :=
  Finset.univ.filter fun p => p.1.1 ∈ s ∧ p.1.2 ∈ s

private lemma erdos627_card_pairsOf {n : ℕ} (s : Finset (Fin n)) :
    (erdos627PairsOf s).card = s.card.choose 2 := by
  let A : Finset (Fin n × Fin n) := s.offDiag.filter fun p => p.1 < p.2
  let B : Finset (Fin n × Fin n) := s.offDiag.filter fun p => p.2 < p.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    exact lt_asymm hpA.2 hpB.2
  have hunion : A ∪ B = s.offDiag := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2, hne⟩, hgt⟩
  have hB_img : B = A.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨hu, hv, huv⟩, hvu⟩
      exact ⟨(v, u), ⟨⟨hv, hu, huv.symm⟩, hvu⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy, hxy⟩, hlt⟩, heq⟩
      have hyu : y = u := congrArg Prod.fst heq
      have hxv : x = v := congrArg Prod.snd heq
      subst hyu; subst hxv
      exact ⟨⟨hy, hx, hxy.symm⟩, hlt⟩
  have hAB : B.card = A.card := by
    rw [hB_img, Finset.card_image_of_injective _ Prod.swap_injective]
  have hA_eq : A.card = (erdos627PairsOf s).card := by
    refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).symm
    · intro p hp
      simp only [erdos627PairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [A, Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hp.1, hp.2, ne_of_lt p.2⟩, p.2⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_offDiag] at hp
      refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
      simp only [erdos627PairsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1.1, hp.1.2.1⟩
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hsum : 2 * (erdos627PairsOf s).card = s.card * (s.card - 1) := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, hAB, hA_eq, hoff] at h
    omega
  have hch := erdos627_two_mul_choose_two s.card
  omega

private def erdos627Bad {n : ℕ} (s : Finset (Fin n)) (b : Bool) :
    Finset (Erdos627Edge n → Bool) :=
  Finset.univ.filter fun f => ∀ p ∈ erdos627PairsOf s, f p = b

private lemma erdos627_card_bad_mul {n : ℕ} (s : Finset (Fin n)) (b : Bool) :
    (erdos627Bad s b).card * 2 ^ s.card.choose 2 = 2 ^ Fintype.card (Erdos627Edge n) := by
  let S := erdos627PairsOf s
  let e : { f : Erdos627Edge n → Bool // f ∈ erdos627Bad s b } ≃
      ({ p : Erdos627Edge n // p ∉ S } → Bool) :=
    { toFun := fun f p => f.1 p.1
      invFun := fun g =>
        ⟨fun p => if h : p ∈ S then b else g ⟨p, h⟩, by
          simp only [erdos627Bad, Finset.mem_filter, Finset.mem_univ, true_and]
          intro p hp
          exact dif_pos hp⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext p
        change (if h : p ∈ S then b else f.1 p) = f.1 p
        by_cases h : p ∈ S
        · rw [dif_pos h]
          have hf : ∀ q ∈ S, f.1 q = b :=
            (Finset.mem_filter.mp (show f.1 ∈ Finset.univ.filter _ from f.2)).2
          exact (hf p h).symm
        · rw [dif_neg h]
      right_inv := fun g => by
        funext p
        exact dif_neg p.2 }
  have hcard_bad : (erdos627Bad s b).card = 2 ^ Sᶜ.card := by
    rw [← Fintype.card_coe (erdos627Bad s b), Fintype.card_congr e, Fintype.card_fun,
      Fintype.card_bool]
    congr 1
    rw [← Fintype.card_coe Sᶜ]
    exact Fintype.card_congr
      { toFun := fun p => ⟨p.1, Finset.mem_compl.mpr p.2⟩
        invFun := fun p => ⟨p.1, Finset.mem_compl.mp p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_bad, ← erdos627_card_pairsOf s, ← pow_add, Finset.card_compl_add_card]

private def erdos627GraphOf {n : ℕ} (f : Erdos627Edge n → Bool) : SimpleGraph (Fin n) where
  Adj u v := (∃ h : u < v, f ⟨(u, v), h⟩ = true) ∨ (∃ h : v < u, f ⟨(v, u), h⟩ = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl u h⟩

/-- Exact counting (Erdős 1947): if `2 * C(n, k) < 2 ^ C(k, 2)`, there is a graph on `Fin n`
with neither a `k`-clique nor a `k`-independent set (a `k`-clique in `Gᶜ`). -/
theorem erdos627_exists_graph_no_clique_indep {n k : ℕ}
    (h : 2 * n.choose k < 2 ^ k.choose 2) :
    ∃ G : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n), ¬ G.IsNClique k s) ∧
      (∀ s : Finset (Fin n), ¬ Gᶜ.IsNClique k s) := by
  let M : ℕ := Fintype.card (Erdos627Edge n)
  let K : Finset (Finset (Fin n)) := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let allBad : Finset (Erdos627Edge n → Bool) :=
    K.biUnion fun s => erdos627Bad s true ∪ erdos627Bad s false
  have hbad_le : allBad.card * 2 ^ k.choose 2 ≤ 2 * n.choose k * 2 ^ M := by
    calc allBad.card * 2 ^ k.choose 2
        ≤ (∑ s ∈ K, (erdos627Bad s true ∪ erdos627Bad s false).card) * 2 ^ k.choose 2 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ s ∈ K, (erdos627Bad s true ∪ erdos627Bad s false).card * 2 ^ k.choose 2 := by
          rw [Finset.sum_mul]
      _ ≤ ∑ s ∈ K, ((erdos627Bad s true).card + (erdos627Bad s false).card) * 2 ^ k.choose 2 :=
          Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
      _ = ∑ _s ∈ K, (2 * 2 ^ M) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
          rw [Nat.add_mul, ← hsc, erdos627_card_bad_mul s true, erdos627_card_bad_mul s false,
            two_mul]
      _ = K.card * (2 * 2 ^ M) := by rw [Finset.sum_const, smul_eq_mul]
      _ = n.choose k * (2 * 2 ^ M) := by
          dsimp only [K]
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = 2 * n.choose k * 2 ^ M := by ring
  have hlt_mul : allBad.card * 2 ^ k.choose 2 <
      (Finset.univ : Finset (Erdos627Edge n → Bool)).card * 2 ^ k.choose 2 := by
    have huniv : (Finset.univ : Finset (Erdos627Edge n → Bool)).card = 2 ^ M := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    rw [huniv]
    calc allBad.card * 2 ^ k.choose 2
        ≤ 2 * n.choose k * 2 ^ M := hbad_le
      _ < 2 ^ k.choose 2 * 2 ^ M := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2 ^ M * 2 ^ k.choose 2 := Nat.mul_comm _ _
  have hlt : allBad.card < (Finset.univ : Finset (Erdos627Edge n → Bool)).card :=
    Nat.lt_of_mul_lt_mul_right hlt_mul
  have hex : ∃ f : Erdos627Edge n → Bool, f ∉ allBad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Erdos627Edge n → Bool)) ⊆ allBad :=
      fun f _ => hall f
    exact not_le_of_gt hlt (Finset.card_le_card hsub)
  obtain ⟨f, hf⟩ := hex
  refine ⟨erdos627GraphOf f, ?_, ?_⟩
  · intro s hs
    apply hf
    refine Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.card_eq⟩,
        Finset.mem_union_left _ ?_⟩
    simp only [erdos627Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp
    simp only [erdos627PairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hadj : (erdos627GraphOf f).Adj p.1.1 p.1.2 := hs.isClique hp.1 hp.2 (ne_of_lt p.2)
    rcases hadj with ⟨_, htrue⟩ | ⟨h2, _⟩
    · exact htrue
    · exact absurd h2 (not_lt_of_gt p.2)
  · intro s hs
    apply hf
    refine Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.card_eq⟩,
        Finset.mem_union_right _ ?_⟩
    simp only [erdos627Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp
    simp only [erdos627PairsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hadj : (erdos627GraphOf f)ᶜ.Adj p.1.1 p.1.2 := hs.isClique hp.1 hp.2 (ne_of_lt p.2)
    have hnot : ¬ (erdos627GraphOf f).Adj p.1.1 p.1.2 := hadj.2
    cases hfp : f p with
    | false => rfl
    | true => exact absurd (Or.inl ⟨p.2, hfp⟩) hnot

/-- If a graph on `Fin n` (`n ≥ 1`) has neither an `(m + 1)`-clique nor an `(m + 1)`-independent
set (`m ≥ 1`), then `n / m^2 ≤ χ(G) / ω(G)`. -/
theorem erdos627_ratio_ge_of_no_clique_indep {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (G : SimpleGraph (Fin n))
    (hω : ∀ s : Finset (Fin n), ¬ G.IsNClique (m + 1) s)
    (hα : ∀ s : Finset (Fin n), ¬ Gᶜ.IsNClique (m + 1) s) :
    (n : ℝ) / (m : ℝ) ^ 2 ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := by
  have hω_le : G.cliqueNum ≤ m := by
    by_contra hgt
    have hge : m + 1 ≤ G.cliqueNum := by omega
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (hge.trans_eq hs.card_eq.symm)
    exact hω t ⟨hs.isClique.subset (Finset.coe_subset.mpr hts), htc⟩
  have hω_pos : 1 ≤ G.cliqueNum := by
    let v₀ : Fin n := ⟨0, by omega⟩
    have hc : G.IsClique ({v₀} : Finset (Fin n)) := by
      simp only [Finset.coe_singleton, SimpleGraph.isClique_singleton]
    have hle := hc.card_le_cliqueNum
    simpa only [Finset.card_singleton] using hle
  let c : ℕ := G.chromaticNumber.toNat
  have hcol : G.Colorable c := G.colorable_chromaticNumber_of_fintype
  let C : G.Coloring (Fin c) := hcol.some
  have hfiber_le : ∀ i : Fin c, (Finset.univ.filter fun v : Fin n => C v = i).card ≤ m := by
    intro i
    by_contra hgt
    have hge : m + 1 ≤ (Finset.univ.filter fun v : Fin n => C v = i).card := by omega
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hge
    refine hα t ⟨?_, htc⟩
    intro u hu v hv huv
    refine ⟨huv, fun hadj => ?_⟩
    have hu' := (Finset.mem_filter.mp (hts (Finset.mem_coe.mp hu))).2
    have hv' := (Finset.mem_filter.mp (hts (Finset.mem_coe.mp hv))).2
    exact C.valid hadj (hu'.trans hv'.symm)
  have hn_le : n ≤ c * m := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = ∑ i ∈ (Finset.univ : Finset (Fin c)),
            (Finset.univ.filter fun v : Fin n => C v = i).card :=
          Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (C v))
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin c)), m := Finset.sum_le_sum fun i _ => hfiber_le i
      _ = c * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω_pos_r : (0 : ℝ) < (G.cliqueNum : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (by positivity) hω_pos_r]
  have hprod_nat : n * G.cliqueNum ≤ c * m ^ 2 := by
    calc n * G.cliqueNum
        ≤ (c * m) * m := Nat.mul_le_mul hn_le hω_le
      _ = c * m ^ 2 := by ring
  have hprod_r : ((n * G.cliqueNum : ℕ) : ℝ) ≤ ((c * m ^ 2 : ℕ) : ℝ) :=
    (Nat.cast_le (α := ℝ)).mpr hprod_nat
  push_cast at hprod_r
  exact hprod_r

/-- Explicit Erdős (1967) lower bound: for all `n ≥ 4`,
`n / (2 * log₂ n + 1)^2 ≤ maxChromaticCliqueRatio n`. -/
theorem erdos627_lower_explicit {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) / (2 * Real.logb 2 (n : ℝ) + 1) ^ 2 ≤ maxChromaticCliqueRatio n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := hlog4.symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h4
  let m : ℕ := Nat.ceil (2 * Real.logb 2 (n : ℝ))
  have hm_ge_r : 2 * Real.logb 2 (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt_r : (m : ℝ) < 2 * Real.logb 2 (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hm_ge4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  let k : ℕ := m + 1
  have hpow_le : n ^ k ≤ 2 ^ k.choose 2 := by
    have hch_r : (k : ℝ) * Real.logb 2 (n : ℝ) ≤ (k.choose 2 : ℝ) := by
      have h2ch : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * (m : ℝ) := by
        have hnat := erdos627_two_mul_choose_two k
        have hkm : k - 1 = m := Nat.add_sub_cancel m 1
        rw [hkm] at hnat
        have h := congrArg (fun x : ℕ => (x : ℝ)) hnat
        push_cast at h
        exact h
      have hmul := mul_le_mul_of_nonneg_left hm_ge_r (show (0 : ℝ) ≤ (k : ℝ) by positivity)
      linarith
    have hr : ((n ^ k : ℕ) : ℝ) ≤ ((2 ^ k.choose 2 : ℕ) : ℝ) := by
      push_cast
      calc (n : ℝ) ^ k
          = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ k := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
        _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (k : ℝ)) := by
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ (k.choose 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [mul_comm (k : ℝ) (Real.logb 2 (n : ℝ))])
        _ = (2 : ℝ) ^ k.choose 2 := Real.rpow_natCast 2 (k.choose 2)
    exact (Nat.cast_le (α := ℝ)).mp hr
  have hcount : 2 * n.choose k < 2 ^ k.choose 2 := by
    have hfac_gt : 2 < k.factorial := by
      have h3k : 3 ≤ k := by omega
      have hle : (3 : ℕ).factorial ≤ k.factorial := Nat.factorial_le h3k
      have h3 : (3 : ℕ).factorial = 6 := by decide
      omega
    have hnk_pos : 0 < n ^ k := pow_pos (by omega) k
    have hchoose_le : k.factorial * n.choose k ≤ n ^ k :=
      Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k
    have hmul : k.factorial * (2 * n.choose k) < k.factorial * 2 ^ k.choose 2 := by
      calc k.factorial * (2 * n.choose k)
          = 2 * (k.factorial * n.choose k) := by ring
        _ ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 hchoose_le
        _ < k.factorial * n ^ k := Nat.mul_lt_mul_of_pos_right hfac_gt hnk_pos
        _ ≤ k.factorial * 2 ^ k.choose 2 := Nat.mul_le_mul_left _ hpow_le
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨G, hω, hα⟩ := erdos627_exists_graph_no_clique_indep hcount
  have hratio : (n : ℝ) / (m : ℝ) ^ 2 ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) :=
    erdos627_ratio_ge_of_no_clique_indep (by omega) (by omega) G hω hα
  have hmono : (n : ℝ) / (2 * Real.logb 2 (n : ℝ) + 1) ^ 2 ≤ (n : ℝ) / (m : ℝ) ^ 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    refine div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_
    nlinarith
  have hle_sup : (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤
      maxChromaticCliqueRatio n := by
    change _ ≤ ⨆ H : SimpleGraph (Fin n), (H.chromaticNumber.toNat : ℝ) / (H.cliqueNum : ℝ)
    have : Finite (SimpleGraph (Fin n)) :=
      Finite.of_injective (fun H : SimpleGraph (Fin n) => H.Adj)
        (fun H₁ H₂ h => by cases H₁; cases H₂; congr)
    exact le_ciSup (Set.finite_range
      (fun H : SimpleGraph (Fin n) => (H.chromaticNumber.toNat : ℝ) / (H.cliqueNum : ℝ))).bddAbove G
  exact hmono.trans (hratio.trans hle_sup)

theorem erdos_627.variants.lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ maxChromaticCliqueRatio n := by
  intro ε hε
  let M : ℕ := Nat.ceil (1 / (2 * ε)) + 2
  refine Filter.eventually_atTop.mpr ⟨2 ^ M, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := by
    have h4 : 4 ≤ 2 ^ M := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge_M : (M : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2M_le : (2 : ℝ) ^ M ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2M : Real.logb 2 ((2 : ℝ) ^ M) = (M : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [← hlog2M]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h2M_le
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by omega)
    linarith
  have hL_ge_inv : 1 / (2 * ε) ≤ L := by
    have hceil : 1 / (2 * ε) ≤ (Nat.ceil (1 / (2 * ε)) : ℝ) := Nat.le_ceil _
    have hleM : (Nat.ceil (1 / (2 * ε)) : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    linarith
  have h2εL : 1 ≤ 2 * ε * L := by
    have := mul_le_mul_of_nonneg_left hL_ge_inv (show (0 : ℝ) ≤ 2 * ε by linarith)
    have hcancel : 2 * ε * (1 / (2 * ε)) = 1 := by
      rw [mul_one_div, div_self (by linarith)]
    linarith
  have hpoly : (1 / 4 - ε) * (2 * L + 1) ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h2εL (show (0 : ℝ) ≤ 2 * L by linarith)]
  have hfrac : (1 / 4 - ε) * ((n : ℝ) / L ^ 2) ≤ (n : ℝ) / (2 * L + 1) ^ 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hpoly hn_pos.le
    linarith
  exact hfrac.trans (erdos627_lower_explicit hn4)

end OpenProofs.Erdos627
