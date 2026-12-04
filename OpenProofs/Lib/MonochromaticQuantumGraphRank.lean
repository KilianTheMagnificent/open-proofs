import FormalConjectures.Paper.MonochromaticQuantumGraph

/-!
# Rank obstruction `D < N` for `MonochromaticQuantumGraph.EqSystemN`

For any `4 ≤ N ≤ D`, there is no solution `W : WeightsN N D ℂ` to `EqSystemN N D W` (and hence
none over any semiring admitting a `RingHom` into `ℂ`, such as `ℝ`, `ℤ`, or `ℝ≥0`).

Proof idea: Write `N = M + 2` (`M ≥ 2`). Given `y : Fin D → ℂ`, contract vertices `2, ..., N - 1`
with `(y, 1, ..., 1)` to form the `D × D` matrix
`M(y)_{k, l} = ∑ f : Fin M → Fin D, y (f 0) * pmSumN N D W (prepend2 k l f)`.
By `EqSystemN N D W`, `M(y) = Matrix.diagonal y`. On the other hand, unfolding the first matching
step of `pmSumN` on vertex `0` splits `M(y)` into `c(y) * W_{0, 1}` (from pairing `0` with `1`,
where `c` is a linear functional on `ℂ^D`) plus a sum of `M = N - 2` rank-1 matrices (from pairing
`0` with `u ∈ {2, ..., N - 1}`, since `u` is erased from the remaining vertex list). Since `D ≥ N`,
we choose `y` with `c(y) = 0` and at least `D - 1 ≥ N - 1` nonzero entries; then `Matrix.diagonal y`
cannot have rank `≤ N - 2`, contradicting `finrank (Fin (N - 1) → ℂ) > finrank (Fin (N - 2) → ℂ)`.
-/

open MonochromaticQuantumGraph

namespace OpenProofs.Lib.MonochromaticQuantumGraphRank

private lemma mqg_pmSumListAux_zero {α : Type} [Semiring α] {N D : ℕ}
    (W : WeightsN N D α) (ι : V N → Fin D) (L : List (V N)) :
    pmSumListAux W ι 0 L = 1 := rfl

private lemma mqg_pmSumListAux_one {α : Type} [Semiring α] {N D : ℕ}
    (W : WeightsN N D α) (ι : V N → Fin D) (L : List (V N)) :
    pmSumListAux W ι 1 L = 0 := rfl

private lemma mqg_pmSumListAux_nil {α : Type} [Semiring α] {N D : ℕ}
    (W : WeightsN N D α) (ι : V N → Fin D) (n : ℕ) :
    pmSumListAux W ι (n + 2) [] = 1 := rfl

private lemma mqg_pmSumListAux_singleton {α : Type} [Semiring α] {N D : ℕ}
    (W : WeightsN N D α) (ι : V N → Fin D) (n : ℕ) (v : V N) :
    pmSumListAux W ι (n + 2) [v] = 0 := rfl

private lemma mqg_pmSumListAux_cons {α : Type} [Semiring α] {N D : ℕ}
    (W : WeightsN N D α) (ι : V N → Fin D) (n : ℕ) (v w : V N) (ws : List (V N)) :
    pmSumListAux W ι (n + 2) (v :: w :: ws) =
      ((w :: ws).map (fun u => W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι n ((w :: ws).erase u))).sum := rfl

private lemma mqg_pmSumListAux_map {α β : Type} [Semiring α] [Semiring β]
    (f : α →+* β) {N D : ℕ} (W : WeightsN N D α) (ι : V N → Fin D) :
    ∀ (n : ℕ) (L : List (V N)),
      pmSumListAux (fun e => f (W e)) ι n L = f (pmSumListAux W ι n L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L
    match n with
    | 0 => rw [mqg_pmSumListAux_zero, mqg_pmSumListAux_zero, map_one]
    | 1 => rw [mqg_pmSumListAux_one, mqg_pmSumListAux_one, map_zero]
    | n' + 2 =>
      match L with
      | [] => rw [mqg_pmSumListAux_nil, mqg_pmSumListAux_nil, map_one]
      | [v] => rw [mqg_pmSumListAux_singleton, mqg_pmSumListAux_singleton, map_zero]
      | v :: w :: ws =>
        rw [mqg_pmSumListAux_cons, mqg_pmSumListAux_cons, map_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun u _ => ?_
        simp only [Function.comp_apply, map_mul]
        rw [ih n' (by omega)]

theorem eqSystemN_map {α β : Type} [Semiring α] [Semiring β]
    (f : α →+* β) {N D : ℕ} {W : WeightsN N D α}
    (h : EqSystemN N D W) : EqSystemN N D (fun e => f (W e)) := by
  intro ι
  change pmSumListAux (fun e => f (W e)) ι (vertices N).length (vertices N) = _
  rw [mqg_pmSumListAux_map f W ι]
  have hι : pmSumListAux W ι (vertices N).length (vertices N) =
      if allEqual ι then (1 : α) else 0 := h ι
  rw [hι]
  split_ifs <;> simp

private lemma mqg_pmSumListAux_congr {α : Type} [Semiring α] {N D : ℕ}
    (W : WeightsN N D α) :
    ∀ (n : ℕ) (L : List (V N)) (ι₁ ι₂ : V N → Fin D),
      (∀ x ∈ L, ι₁ x = ι₂ x) →
      pmSumListAux W ι₁ n L = pmSumListAux W ι₂ n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L ι₁ ι₂ hagree
    match n with
    | 0 => rfl
    | 1 => rfl
    | n' + 2 =>
      match L with
      | [] => rfl
      | [_] => rfl
      | v :: w :: ws =>
        rw [mqg_pmSumListAux_cons, mqg_pmSumListAux_cons]
        congr 1
        refine List.map_congr_left fun u hu => ?_
        have hv : ι₁ v = ι₂ v := hagree v (List.mem_cons_self)
        have hu' : ι₁ u = ι₂ u := hagree u (List.mem_cons_of_mem v hu)
        rw [hv, hu']
        congr 1
        refine ih n' (by omega) ((w :: ws).erase u) ι₁ ι₂ fun x hx => ?_
        exact hagree x (List.mem_cons_of_mem v (List.mem_of_mem_erase hx))

private lemma mqg_vertices_eq_finRange : ∀ N : ℕ, vertices N = List.finRange N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    change (0 : Fin (N + 1)) :: (vertices N).map Fin.succ = List.finRange (N + 1)
    rw [ih, List.finRange_succ]

private lemma mqg_allEqual_iff {N D : ℕ} (ι : V N → Fin D) :
    allEqual ι ↔ ∀ u v : Fin N, ι u = ι v := by
  change List.IsChain (fun v w => ι v = ι w) (vertices N) ↔ _
  rw [mqg_vertices_eq_finRange, List.isChain_iff_getElem]
  constructor
  · intro h u v
    have h0 : ∀ k : ℕ, (hk : k < N) → ι ⟨k, hk⟩ = ι ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep := h k (by simp only [List.length_finRange]; omega)
        simp only [List.getElem_finRange] at hstep
        exact hstep.symm.trans (ih (by omega))
    exact (h0 u.1 u.2).trans (h0 v.1 v.2).symm
  · intro h i hi
    simp only [List.getElem_finRange]
    exact h _ _

private def mqg_prepend2 {M D : ℕ} (k l : Fin D) (f : Fin M → Fin D) : Fin (M + 2) → Fin D :=
  fun i =>
    if h0 : i.1 = 0 then k
    else if h1 : i.1 = 1 then l
    else f ⟨i.1 - 2, by omega⟩

private lemma mqg_prepend2_zero {M D : ℕ} (k l : Fin D) (f : Fin M → Fin D) :
    mqg_prepend2 k l f ⟨0, by omega⟩ = k := rfl

private lemma mqg_prepend2_one {M D : ℕ} (k l : Fin D) (f : Fin M → Fin D) :
    mqg_prepend2 k l f ⟨1, by omega⟩ = l := rfl

private lemma mqg_prepend2_add2 {M D : ℕ} (k l : Fin D) (f : Fin M → Fin D) (r : Fin M) :
    mqg_prepend2 k l f ⟨r.1 + 2, by omega⟩ = f r := by
  dsimp only [mqg_prepend2]
  have h0 : ¬ (r.1 + 2 = 0) := by omega
  have h1 : ¬ (r.1 + 2 = 1) := by omega
  rw [dif_neg h0, dif_neg h1]
  congr 1

private lemma mqg_exists_ker_many_nonzero {D : ℕ} (hD : 2 ≤ D) (c : Fin D → ℂ) :
    ∃ y : Fin D → ℂ, (∑ d : Fin D, y d * c d = 0) ∧
      D - 1 ≤ (Finset.univ.filter (fun d : Fin D => y d ≠ 0)).card := by
  by_cases hall0 : ∀ d : Fin D, c d = 0
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · simp [hall0]
    · have : Finset.univ.filter (fun _ : Fin D => (1 : ℂ) ≠ 0) = Finset.univ := by simp
      rw [this, Finset.card_univ, Fintype.card_fin]
      omega
  · push Not at hall0
    obtain ⟨d₀, hd₀⟩ := hall0
    by_cases hother : ∃ d₁ : Fin D, d₁ ≠ d₀ ∧ c d₁ ≠ 0
    · obtain ⟨d₁, hne, hd₁⟩ := hother
      let s : ℂ := ∑ d ∈ (Finset.univ.erase d₀).erase d₁, c d
      let t : ℂ := if s + c d₁ ≠ 0 then 1 else 2
      have ht_ne : t ≠ 0 := by dsimp only [t]; split_ifs <;> norm_num
      have hst_ne : s + t * c d₁ ≠ 0 := by
        dsimp only [t]
        split_ifs with h
        · simpa using h
        · push Not at h
          intro h2
          have : c d₁ = 0 := by linear_combination h2 - h
          exact hd₁ this
      let y : Fin D → ℂ := fun d =>
        if d = d₀ then -(s + t * c d₁) / c d₀
        else if d = d₁ then t
        else 1
      refine ⟨y, ?_, ?_⟩
      · have hd₁_mem : d₁ ∈ Finset.univ.erase d₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀),
          ← Finset.add_sum_erase _ _ hd₁_mem]
        have hy0 : y d₀ * c d₀ = -(s + t * c d₁) := by
          dsimp only [y]; rw [if_pos rfl, div_mul_cancel₀ _ hd₀]
        have hy1 : y d₁ * c d₁ = t * c d₁ := by
          dsimp only [y]; rw [if_neg hne, if_pos rfl]
        have hrest : ∑ x ∈ (Finset.univ.erase d₀).erase d₁, y x * c x = s := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : x ≠ d₁ := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          dsimp only [y]
          rw [if_neg hx0, if_neg hx1, one_mul]
        rw [hy0, hy1, hrest]
        ring
      · have hfilt : Finset.univ.filter (fun d : Fin D => y d ≠ 0) = Finset.univ := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          dsimp only [y]
          split_ifs with h1 h2
          · exact div_ne_zero (neg_ne_zero.mpr hst_ne) hd₀
          · exact ht_ne
          · exact one_ne_zero
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
        omega
    · push Not at hother
      let y : Fin D → ℂ := fun d => if d = d₀ then 0 else 1
      refine ⟨y, ?_, ?_⟩
      · refine Finset.sum_eq_zero fun d _ => ?_
        by_cases hd : d = d₀
        · simp [y, hd]
        · simp [y, hd, hother d hd]
      · have hfilt : Finset.univ.filter (fun d : Fin D => y d ≠ 0) = Finset.univ.erase d₀ := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y]
          by_cases hd : d = d₀ <;> simp [hd]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ d₀), Finset.card_univ, Fintype.card_fin]

private lemma mqg_rank_contradiction {M D : ℕ} (y : Fin D → ℂ)
    (A B : Fin M → Fin D → ℂ)
    (hcard : M + 1 ≤ (Finset.univ.filter (fun d : Fin D => y d ≠ 0)).card)
    (hdiag : ∀ k l : Fin D, (if k = l then y k else 0) = ∑ r : Fin M, A r k * B r l) :
    False := by
  set S := Finset.univ.filter (fun d : Fin D => y d ≠ 0)
  have hemb_exists : ∃ emb : Fin (M + 1) ↪ Fin D, ∀ j : Fin (M + 1), emb j ∈ S := by
    have hle : Fintype.card (Fin (M + 1)) ≤ Fintype.card S := by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hcard
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact ⟨f.trans (Function.Embedding.subtype (· ∈ S)), fun j => (f j).2⟩
  obtain ⟨emb, hemb⟩ := hemb_exists
  let L : (Fin (M + 1) → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
    { toFun := fun v r => ∑ j : Fin (M + 1), B r (emb j) * v j
      map_add' := fun u v => by
        ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hfinrank : Module.finrank ℂ (Fin M → ℂ) < Module.finrank ℂ (Fin (M + 1) → ℂ) := by
    simp
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hfinrank (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : ∃ v : Fin (M + 1) → ℂ, v ≠ 0 ∧ L v = 0 := by
    by_contra hall
    push Not at hall
    apply hnotinj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact hall v hv0 hv
  obtain ⟨v, hv_ne, hv_ker⟩ := hker
  have hex : ∃ j₀ : Fin (M + 1), v j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hsum_lhs : ∑ j : Fin (M + 1), (if emb j₀ = emb j then y (emb j₀) else 0) * v j =
      y (emb j₀) * v j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hjne
      have hne : emb j₀ ≠ emb j := fun h => hjne (emb.injective h).symm
      rw [if_neg hne, zero_mul]
    · intro habs; exact False.elim (habs (Finset.mem_univ j₀))
  have hsum_rhs : ∑ j : Fin (M + 1), (∑ r : Fin M, A r (emb j₀) * B r (emb j)) * v j = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hLr : ∑ j : Fin (M + 1), B r (emb j) * v j = 0 := congrFun hv_ker r
    calc ∑ j : Fin (M + 1), A r (emb j₀) * B r (emb j) * v j
        = A r (emb j₀) * ∑ j : Fin (M + 1), B r (emb j) * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hLr, mul_zero]
  have heq : y (emb j₀) * v j₀ = 0 :=
    hsum_lhs.symm.trans ((Finset.sum_congr rfl fun j _ => by rw [hdiag (emb j₀) (emb j)]).trans hsum_rhs)
  have hy_ne : y (emb j₀) ≠ 0 := (Finset.mem_filter.mp (hemb j₀)).2
  exact mul_ne_zero hy_ne hj₀ heq

theorem no_solution_complex_of_ge {N D : ℕ} (hN : 4 ≤ N) (hD : N ≤ D) :
    ¬ ∃ W : WeightsN N D ℂ, EqSystemN N D W := by
  rintro ⟨W, hW⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hM2 : 2 ≤ M := by omega
  have hD_pos : 0 < D := by omega
  let c0 : Fin D := ⟨0, hD_pos⟩
  let r0 : Fin M := ⟨0, by omega⟩
  let lift2 : Fin M → Fin (M + 2) := fun r => ⟨r.1 + 2, by omega⟩
  let rest : List (Fin (M + 2)) := (List.finRange M).map lift2
  have hverts : vertices (M + 2) = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: rest := by
    rw [mqg_vertices_eq_finRange, List.finRange_succ, List.finRange_succ, List.map_cons,
      List.map_map]
    rfl
  have hverts_len : (vertices (M + 2)).length = M + 2 := by
    rw [mqg_vertices_eq_finRange, List.length_finRange]
  have hrest_nodup : (⟨1, by omega⟩ :: rest).Nodup := by
    have hnd : (vertices (M + 2)).Nodup := by
      rw [mqg_vertices_eq_finRange]; exact List.nodup_finRange _
    rw [hverts] at hnd
    exact (List.nodup_cons.mp hnd).2
  have h0_not_rest : (⟨0, by omega⟩ : Fin (M + 2)) ∉ rest := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨r, _, hr⟩ := hmem
    have : r.1 + 2 = 0 := congrArg Fin.val hr
    omega
  have h1_not_rest : (⟨1, by omega⟩ : Fin (M + 2)) ∉ rest := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨r, _, hr⟩ := hmem
    have : r.1 + 2 = 1 := congrArg Fin.val hr
    omega
  -- Define linear functional c(d) from pairing vertex 0 with vertex 1
  let c_vec : Fin D → ℂ := fun d =>
    ∑ f ∈ Finset.univ.filter (fun f : Fin M → Fin D => f r0 = d),
      pmSumListAux W (mqg_prepend2 c0 c0 f) M rest
  obtain ⟨y, hy_ker, hy_card⟩ := mqg_exists_ker_many_nonzero (by omega : 2 ≤ D) c_vec
  have hterm1_zero : ∀ k l : Fin D,
      ∑ f : Fin M → Fin D, y (f r0) *
        (W (mkEdge ⟨0, by omega⟩ ⟨1, by omega⟩ k l) *
          pmSumListAux W (mqg_prepend2 k l f) M rest) = 0 := by
    intro k l
    have hcongr : ∀ f : Fin M → Fin D,
        pmSumListAux W (mqg_prepend2 k l f) M rest =
          pmSumListAux W (mqg_prepend2 c0 c0 f) M rest := fun f => by
      refine mqg_pmSumListAux_congr W M rest _ _ fun x hx => ?_
      have hx0 : x.1 ≠ 0 := fun h => h0_not_rest ((Fin.ext h : x = ⟨0, by omega⟩) ▸ hx)
      have hx1 : x.1 ≠ 1 := fun h => h1_not_rest ((Fin.ext h : x = ⟨1, by omega⟩) ▸ hx)
      simp only [mqg_prepend2, dif_neg hx0, dif_neg hx1]
    simp_rw [hcongr]
    have hfactor : ∑ f : Fin M → Fin D, y (f r0) *
          (W (mkEdge ⟨0, by omega⟩ ⟨1, by omega⟩ k l) *
            pmSumListAux W (mqg_prepend2 c0 c0 f) M rest) =
        W (mkEdge ⟨0, by omega⟩ ⟨1, by omega⟩ k l) *
          ∑ f : Fin M → Fin D, y (f r0) * pmSumListAux W (mqg_prepend2 c0 c0 f) M rest := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [hfactor]
    have hfiber : ∑ f : Fin M → Fin D, y (f r0) * pmSumListAux W (mqg_prepend2 c0 c0 f) M rest =
        ∑ d : Fin D, y d * c_vec d := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin M → Fin D => f r0)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [c_vec]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [(Finset.mem_filter.mp hf).2]
    rw [hfiber, hy_ker, mul_zero]
  -- Define rank-1 factors A r, B r for each r : Fin M (pairing vertex 0 with r + 2)
  let L_r : Fin M → List (Fin (M + 2)) := fun r => (⟨1, by omega⟩ :: rest).erase (lift2 r)
  let A : Fin M → Fin D → ℂ := fun r k =>
    if r = r0 then ∑ d : Fin D, y d * W (mkEdge ⟨0, by omega⟩ (lift2 r) k d)
    else ∑ d : Fin D, W (mkEdge ⟨0, by omega⟩ (lift2 r) k d)
  let B : Fin M → Fin D → ℂ := fun r l =>
    if hr : r = r0 then
      ∑ g : {j : Fin M // j ≠ r} → Fin D,
        pmSumListAux W (mqg_prepend2 c0 l ((Equiv.piSplitAt r (fun _ => Fin D)).symm (c0, g))) M (L_r r)
    else
      ∑ g : {j : Fin M // j ≠ r} → Fin D,
        y (g ⟨r0, Ne.symm hr⟩) *
          pmSumListAux W (mqg_prepend2 c0 l ((Equiv.piSplitAt r (fun _ => Fin D)).symm (c0, g))) M (L_r r)
  have hterm_r : ∀ (r : Fin M) (k l : Fin D),
      ∑ f : Fin M → Fin D, y (f r0) *
        (W (mkEdge ⟨0, by omega⟩ (lift2 r) k (f r)) *
          pmSumListAux W (mqg_prepend2 k l f) M (L_r r)) =
      A r k * B r l := by
    intro r k l
    have h0_not_Lr : (⟨0, by omega⟩ : Fin (M + 2)) ∉ L_r r := by
      intro hmem
      have := List.mem_of_mem_erase hmem
      rcases List.mem_cons.mp this with h | h
      · have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
      · exact h0_not_rest h
    have hr_not_Lr : lift2 r ∉ L_r r := by
      dsimp only [L_r]
      rw [← List.count_eq_zero, List.count_erase_self]
      have hc : List.count (lift2 r) (⟨1, by omega⟩ :: rest) ≤ 1 :=
        List.nodup_iff_count_le_one.mp hrest_nodup (lift2 r)
      omega
    let e := Equiv.piSplitAt r (fun _ : Fin M => Fin D)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hcongr_r : ∀ (d : Fin D) (g : {j : Fin M // j ≠ r} → Fin D),
        pmSumListAux W (mqg_prepend2 k l (e.symm (d, g))) M (L_r r) =
          pmSumListAux W (mqg_prepend2 c0 l (e.symm (c0, g))) M (L_r r) := by
      intro d g
      refine mqg_pmSumListAux_congr W M (L_r r) _ _ fun x hx => ?_
      have hx0 : x.1 ≠ 0 := fun h => h0_not_Lr ((Fin.ext h : x = ⟨0, by omega⟩) ▸ hx)
      by_cases hx1 : x.1 = 1
      · simp only [mqg_prepend2, dif_neg hx0, dif_pos hx1]
      · simp only [mqg_prepend2, dif_neg hx0, dif_neg hx1]
        have hxne : (⟨x.1 - 2, by omega⟩ : Fin M) ≠ r := by
          intro heq
          apply hr_not_Lr
          have : lift2 r = x := Fin.ext (by
            have hval : x.1 - 2 = r.1 := congrArg Fin.val heq
            change r.1 + 2 = x.1
            omega)
          exact this ▸ hx
        simp only [e, Equiv.piSplitAt_symm_apply, dif_neg hxne]
    have he_r : ∀ (d : Fin D) (g : {j : Fin M // j ≠ r} → Fin D), e.symm (d, g) r = d := by
      intro d g; simp [e]
    by_cases hr : r = r0
    · dsimp only [A, B]
      rw [if_pos hr, dif_pos hr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← hr, he_r d g, hcongr_r d g]
      ring
    · dsimp only [A, B]
      rw [if_neg hr, dif_neg hr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have he_r0 : e.symm (d, g) r0 = g ⟨r0, Ne.symm hr⟩ := by
        simp [e, Ne.symm hr]
      rw [he_r d g, he_r0, hcongr_r d g]
      ring
  have hdiag : ∀ k l : Fin D, (if k = l then y k else 0) = ∑ r : Fin M, A r k * B r l := by
    intro k l
    have hlhs : (if k = l then y k else 0) =
        ∑ f : Fin M → Fin D, y (f r0) * pmSumN (M + 2) D W (mqg_prepend2 k l f) := by
      have heq_f : ∀ f : Fin M → Fin D,
          pmSumN (M + 2) D W (mqg_prepend2 k l f) =
            if k = l ∧ f = fun _ => k then (1 : ℂ) else 0 := by
        intro f
        rw [hW (mqg_prepend2 k l f)]
        have hiff : allEqual (mqg_prepend2 k l f) ↔ k = l ∧ f = fun _ => k := by
          rw [mqg_allEqual_iff]
          constructor
          · intro hall
            refine ⟨?_, funext fun r => ?_⟩
            · exact (hall ⟨0, by omega⟩ ⟨1, by omega⟩)
            · have := hall ⟨r.1 + 2, by omega⟩ ⟨0, by omega⟩
              rwa [mqg_prepend2_add2, mqg_prepend2_zero] at this
          · rintro ⟨rfl, rfl⟩ u v
            have hval : ∀ w : Fin (M + 2), mqg_prepend2 k k (fun _ => k) w = k := by
              intro w; dsimp only [mqg_prepend2]; split_ifs <;> rfl
            rw [hval u, hval v]
        by_cases h1 : allEqual (mqg_prepend2 k l f)
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
      simp_rw [heq_f]
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl, Finset.sum_eq_single (fun _ : Fin M => k)]
        · simp
        · intro f _ hfne
          rw [if_neg (by intro h; exact hfne h.2), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg hkl]
        exact (Finset.sum_eq_zero fun f _ => by
          rw [if_neg (by intro h; exact hkl h.1), mul_zero]).symm
    rw [hlhs]
    have hpm_expand : ∀ f : Fin M → Fin D,
        pmSumN (M + 2) D W (mqg_prepend2 k l f) =
          W (mkEdge ⟨0, by omega⟩ ⟨1, by omega⟩ k l) *
            pmSumListAux W (mqg_prepend2 k l f) M rest +
          ∑ r : Fin M, W (mkEdge ⟨0, by omega⟩ (lift2 r) k (f r)) *
            pmSumListAux W (mqg_prepend2 k l f) M (L_r r) := by
      intro f
      change pmSumListAux W (mqg_prepend2 k l f) (vertices (M + 2)).length (vertices (M + 2)) = _
      rw [hverts_len, hverts, mqg_pmSumListAux_cons, List.map_cons, List.sum_cons,
        mqg_prepend2_zero, mqg_prepend2_one, List.erase_cons_head]
      congr 1
      rw [List.map_map]
      have hlist_eq : (List.map ((fun u =>
            W (mkEdge ⟨0, by omega⟩ u k (mqg_prepend2 k l f u)) *
              pmSumListAux W (mqg_prepend2 k l f) M ((⟨1, by omega⟩ :: rest).erase u)) ∘ lift2)
            (List.finRange M)).sum =
          ∑ r : Fin M, W (mkEdge ⟨0, by omega⟩ (lift2 r) k (f r)) *
            pmSumListAux W (mqg_prepend2 k l f) M (L_r r) := by
        rw [← Fin.sum_univ_def]
        congr 1
      exact hlist_eq
    simp_rw [hpm_expand, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hterm1_zero k l, zero_add, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => hterm_r r k l
  exact mqg_rank_contradiction y A B (by omega) hdiag

end OpenProofs.Lib.MonochromaticQuantumGraphRank
