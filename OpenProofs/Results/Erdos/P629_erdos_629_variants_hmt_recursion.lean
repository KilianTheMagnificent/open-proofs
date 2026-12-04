import FormalConjectures.ErdosProblems.«629»
import OpenProofs.Results.Erdos.P629_erdos_629_variants_property_b

/-!
# `Erdos629.erdos_629.variants.hmt_recursion`

Upstream: `Erdos629.erdos_629.variants.hmt_recursion` (category research solved), `FormalConjectures/ErdosProblems/629.lean` line 123.
Proof idea: Hanson–MacGillivray–Toft recursion `n(k) ≤ k * n(k - 2) + 2 ^ k` for `k ≥ 2`.
Take a bipartite graph `G₀` on `m = n(k - 2)` vertices (with 2-coloring `C₀ : G₀.Coloring (Fin 2)`)
admitting a non-colorable `(k - 2)`-list assignment `L₀`. Introduce `k` disjoint fresh color pairs
`{x i, y i}` (`i : Fin k`) disjoint from all `L₀ v`. Build a complete bipartite graph `G` on
`(Fin k × Fin m) ⊕ S_A ⊕ S_B` where `S_A = E` consists of the `2 ^ (k - 1)` even-parity vectors
`s : Fin k → Fin 2` (side `0`) and `S_B` consists of the `2 ^ (k - 1)` odd-parity vectors if `k`
is even, or even-parity vectors if `k` is odd (side `1`), giving `|V(G)| = k * m + 2 ^ k`.
Assign `L (inl (i, v)) = L₀ v ∪ {x i, y i}` (on side `C₀ v`) and each `s ∈ S_A ∪ S_B` its
transversal `{z_i(s) : i < k}`. In any proper list coloring `C`, letting `isRed c` mean `c` appears
on side `0`, non-colorability of `(G₀, L₀)` yields either a side-0 vertex `u` with `L₀ u` all
non-red (so every pair `{x i, y i}` contains a red color) or a side-1 vertex `v` with `L₀ v` all
red (so every pair contains a non-red color). If any pair is monochromatic of the forced color,
flipping its coordinate hits the required parity in `S_B` (resp. `S_A`); if every pair is
bichromatic, complementation ensures either the all-non-red transversal lies in `S_A` or the
all-red transversal lies in `S_B`.
-/

open Filter SimpleGraph
open Erdos629

namespace OpenProofs.Erdos629

private lemma erdos629_hmt_fin2_cases (z : Fin 2) : z = 0 ∨ z = 1 := by revert z; decide

private def erdos629_hmt_flipAt {k : ℕ} (j : Fin k) (s : Fin k → Fin 2) : Fin k → Fin 2 :=
  fun i => if i = j then (if s i = 0 then 1 else 0) else s i

private lemma erdos629_hmt_flipAt_invol {k : ℕ} (j : Fin k) (s : Fin k → Fin 2) :
    erdos629_hmt_flipAt j (erdos629_hmt_flipAt j s) = s := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp only [erdos629_hmt_flipAt, ↓reduceIte]
    rcases erdos629_hmt_fin2_cases (s i) with h | h <;> simp [h]
  · simp only [erdos629_hmt_flipAt, hij, ↓reduceIte]

private lemma erdos629_hmt_flipAt_parity {k : ℕ} (j : Fin k) (s : Fin k → Fin 2) :
    (∑ i : Fin k, (erdos629_hmt_flipAt j s i).1) % 2 =
      1 - (∑ i : Fin k, (s i).1) % 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i : Fin k => (s i).1) (Finset.mem_univ j)]
  have hrest :
      ∑ i ∈ Finset.univ.erase j, (erdos629_hmt_flipAt j s i).1 =
        ∑ i ∈ Finset.univ.erase j, (s i).1 :=
    Finset.sum_congr rfl fun i hi => by
      dsimp only [erdos629_hmt_flipAt]
      rw [if_neg (Finset.mem_erase.mp hi).1]
  rw [hrest]
  dsimp only [erdos629_hmt_flipAt]
  rw [if_pos rfl]
  rcases erdos629_hmt_fin2_cases (s j) with h | h
  · rw [h]; simp only [↓reduceIte, Fin.val_one, Fin.val_zero]; omega
  · rw [h]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Fin.val_zero, Fin.val_one]; omega

private lemma erdos629_hmt_exists_witness (j : ℕ) :
    ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ j < G.listChromaticNumber := by
  classical
  let H : Finset (Finset ℕ) := Finset.powersetCard j (Finset.range (2 * j + 1))
  let r : ℕ := H.card
  let eH : Fin r ≃ {s : Finset ℕ // s ∈ H} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let G : SimpleGraph (Fin (2 * r)) :=
    { Adj := fun u v => (u.1 < r ∧ r ≤ v.1) ∨ (r ≤ u.1 ∧ v.1 < r)
      symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  have hbip : G.Colorable 2 :=
    ⟨Coloring.mk (fun u => if u.1 < r then 0 else 1) fun {u v} hadj heq => by
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, if_neg (by omega)] at heq; exact absurd heq (by decide)
      · rw [if_neg (by omega), if_pos h2] at heq; exact absurd heq (by decide)⟩
  let L : Fin (2 * r) → Finset ℕ := fun u =>
    if h : u.1 < r then (eH ⟨u.1, h⟩).1 else (eH ⟨u.1 - r, by omega⟩).1
  have hL_card : ∀ u : Fin (2 * r), (L u).card = j := fun u => by
    dsimp only [L]
    split_ifs with h
    · exact (Finset.mem_powersetCard.mp (eH ⟨u.1, h⟩).2).2
    · exact (Finset.mem_powersetCard.mp (eH ⟨u.1 - r, by omega⟩).2).2
  have hnot_ch : ¬ G.IsKChoosable j := by
    intro hch
    obtain ⟨C, hC⟩ := hch L hL_card
    let R : Finset ℕ := (Finset.univ : Finset (Fin r)).image (fun i => C ⟨i.1, by omega⟩)
    have hR_sub : R ⊆ Finset.range (2 * j + 1) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      have hmem := hC ⟨i.1, by omega⟩
      dsimp only [L] at hmem
      rw [dif_pos i.2] at hmem
      exact (Finset.mem_powersetCard.mp (eH ⟨i.1, i.2⟩).2).1 hmem
    rcases le_or_gt j R.card with hjR | hRj
    · obtain ⟨s, hsR, hsc⟩ := Finset.exists_subset_card_eq hjR
      have hsH : s ∈ H := Finset.mem_powersetCard.mpr ⟨hsR.trans hR_sub, hsc⟩
      let i : Fin r := eH.symm ⟨s, hsH⟩
      have hei : (eH i).1 = s := congrArg Subtype.val (eH.apply_symm_apply ⟨s, hsH⟩)
      let v : Fin (2 * r) := ⟨r + i.1, by omega⟩
      have hCv : C v ∈ s := by
        have hmem := hC v
        dsimp only [L] at hmem
        rw [dif_neg (show ¬ v.1 < r by dsimp only [v]; omega)] at hmem
        rwa [show (⟨v.1 - r, by dsimp only [v]; omega⟩ : Fin r) = i from
          Fin.ext (by dsimp only [v]; omega), hei] at hmem
      rcases Finset.mem_image.mp (hsR hCv) with ⟨i', _, hi'⟩
      exact C.valid (Or.inl ⟨i'.2, by dsimp only [v]; omega⟩) hi'
    · have hdiff_ge : j ≤ (Finset.range (2 * j + 1) \ R).card := by
        rw [Finset.card_sdiff_of_subset hR_sub, Finset.card_range]
        omega
      obtain ⟨s, hsdiff, hsc⟩ := Finset.exists_subset_card_eq hdiff_ge
      have hsH : s ∈ H :=
        Finset.mem_powersetCard.mpr ⟨hsdiff.trans Finset.sdiff_subset, hsc⟩
      let i : Fin r := eH.symm ⟨s, hsH⟩
      have hei : (eH i).1 = s := congrArg Subtype.val (eH.apply_symm_apply ⟨s, hsH⟩)
      let u : Fin (2 * r) := ⟨i.1, by omega⟩
      have hCu : C u ∈ s := by
        have hmem := hC u
        dsimp only [L] at hmem
        rw [dif_pos i.2] at hmem
        rwa [show (⟨u.1, i.2⟩ : Fin r) = i from Fin.ext rfl, hei] at hmem
      exact (Finset.mem_sdiff.mp (hsdiff hCu)).2
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  exact ⟨2 * r, G, hbip,
    OpenProofs.Erdos629.erdos629_lt_listChromaticNumber_of_not_choosable hnot_ch⟩

private lemma erdos629_hmt_step {k m : ℕ} (hk : 2 ≤ k)
    (hw : ∃ G₀ : SimpleGraph (Fin m), G₀.Colorable 2 ∧ k - 2 < G₀.listChromaticNumber) :
    ∃ G : SimpleGraph (Fin (k * m + 2 ^ k)), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  classical
  obtain ⟨G₀, ⟨C₀⟩, hlt₀⟩ := hw
  have hnot_ch₀ : ¬ G₀.IsKChoosable (k - 2) :=
    fun hch => not_lt_of_ge (Nat.sInf_le hch) hlt₀
  unfold SimpleGraph.IsKChoosable at hnot_ch₀
  push Not at hnot_ch₀
  obtain ⟨L₀, hL₀_card, hL₀_bad⟩ := hnot_ch₀
  let Bcol : ℕ := (Finset.univ.biUnion L₀).sup id + 1
  have hlt_Bcol : ∀ (v : Fin m) (c : ℕ), c ∈ L₀ v → c < Bcol := by
    intro v c hc
    have hmem : c ∈ Finset.univ.biUnion L₀ :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩
    have hle : id c ≤ (Finset.univ.biUnion L₀).sup id := Finset.le_sup (f := id) hmem
    dsimp only [Bcol, id] at hle ⊢
    omega
  let x : Fin k → ℕ := fun i => Bcol + 2 * i.1
  let y : Fin k → ℕ := fun i => Bcol + 2 * i.1 + 1
  let par : (Fin k → Fin 2) → ℕ := fun s => (∑ i : Fin k, (s i).1) % 2
  let E : Finset (Fin k → Fin 2) := Finset.univ.filter (fun s => par s = 0)
  let O : Finset (Fin k → Fin 2) := Finset.univ.filter (fun s => par s = 1)
  have hEO_sum : E.card + O.card = 2 ^ k := by
    have hun : E ∪ O = Finset.univ := by
      ext s
      simp only [E, O, par, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Nat.mod_two_eq_zero_or_one _
    have hdj : Disjoint E O := Finset.disjoint_left.mpr fun s h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hEO_eq : E.card = O.card := by
    let i₀ : Fin k := ⟨0, by omega⟩
    refine Finset.card_bij (fun s _ => erdos629_hmt_flipAt i₀ s) ?_ ?_ ?_
    · intro s hs
      have hp := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [par] at hp ⊢
      rw [erdos629_hmt_flipAt_parity]
      omega
    · intro s₁ _ s₂ _ h
      have := congrArg (erdos629_hmt_flipAt i₀) h
      rwa [erdos629_hmt_flipAt_invol, erdos629_hmt_flipAt_invol] at this
    · intro t ht
      have hp := (Finset.mem_filter.mp ht).2
      refine ⟨erdos629_hmt_flipAt i₀ t,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, erdos629_hmt_flipAt_invol i₀ t⟩
      dsimp only [par] at hp ⊢
      rw [erdos629_hmt_flipAt_parity]
      omega
  let pB : ℕ := if k % 2 = 0 then 1 else 0
  let S_A : Finset (Fin k → Fin 2) := E
  let S_B : Finset (Fin k → Fin 2) := if k % 2 = 0 then O else E
  have hSB_iff : ∀ s : Fin k → Fin 2, s ∈ S_B ↔ par s = pB := by
    intro s
    dsimp only [S_B, pB]
    split_ifs <;> simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSASB_card : S_A.card + S_B.card = 2 ^ k := by
    dsimp only [S_A, S_B]
    split_ifs <;> omega
  let V := (Fin k × Fin m) ⊕ ({s : Fin k → Fin 2 // s ∈ S_A} ⊕ {s : Fin k → Fin 2 // s ∈ S_B})
  have hV_card : Fintype.card V = k * m + 2 ^ k := by
    dsimp only [V]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe, hSASB_card]
  let eqV : V ≃ Fin (k * m + 2 ^ k) := Fintype.equivFinOfCardEq hV_card
  let side : V → Fin 2 := fun w =>
    match w with
    | Sum.inl (_, v) => C₀ v
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 1
  let G : SimpleGraph (Fin (k * m + 2 ^ k)) :=
    { Adj := fun a b => side (eqV.symm a) ≠ side (eqV.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hbip : G.Colorable 2 :=
    ⟨Coloring.mk (fun a => side (eqV.symm a)) fun {_ _} hadj => hadj⟩
  let transList : (Fin k → Fin 2) → Finset ℕ := fun s =>
    Finset.univ.image (fun i : Fin k => if s i = 0 then x i else y i)
  have htrans_card : ∀ s : Fin k → Fin 2, (transList s).card = k := by
    intro s
    have hinj : Function.Injective (fun i : Fin k => if s i = 0 then x i else y i) := by
      intro i j hij
      dsimp only [x, y] at hij
      split_ifs at hij <;> exact Fin.ext (by omega)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let LV : V → Finset ℕ := fun w =>
    match w with
    | Sum.inl (i, v) => insert (x i) (insert (y i) (L₀ v))
    | Sum.inr (Sum.inl s) => transList s.1
    | Sum.inr (Sum.inr s) => transList s.1
  let L : Fin (k * m + 2 ^ k) → Finset ℕ := fun a => LV (eqV.symm a)
  have hL_card : ∀ a : Fin (k * m + 2 ^ k), (L a).card = k := by
    intro a
    dsimp only [L]
    cases eqV.symm a with
    | inl iv =>
      rcases iv with ⟨i, v⟩
      dsimp only [LV]
      have hynot : y i ∉ L₀ v := fun h => by have := hlt_Bcol v (y i) h; dsimp only [y] at this; omega
      have hxnot : x i ∉ insert (y i) (L₀ v) := by
        intro h
        rcases Finset.mem_insert.mp h with hxy | hxL
        · dsimp only [x, y] at hxy; omega
        · have := hlt_Bcol v (x i) hxL; dsimp only [x] at this; omega
      rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynot, hL₀_card v]
      omega
    | inr ss =>
      cases ss with
      | inl s => exact htrans_card s.1
      | inr s => exact htrans_card s.1
  have hnot_ch : ¬ G.IsKChoosable k := by
    intro hch
    obtain ⟨C, hC⟩ := hch L hL_card
    let CV : V → ℕ := fun w => C (eqV w)
    have hCV_mem : ∀ w : V, CV w ∈ LV w := fun w => by
      have hm := hC (eqV w)
      dsimp only [L] at hm
      rwa [eqV.symm_apply_apply] at hm
    let isRed : ℕ → Prop := fun c => ∃ w : V, side w = 0 ∧ CV w = c
    have hside0 : ∀ w : V, side w = 0 → isRed (CV w) := fun w hw => ⟨w, hw, rfl⟩
    have hside1 : ∀ w : V, side w = 1 → ¬ isRed (CV w) := by
      intro w hw ⟨w', hw', heq⟩
      have hadj : G.Adj (eqV w') (eqV w) := by
        show side (eqV.symm (eqV w')) ≠ side (eqV.symm (eqV w))
        rw [eqV.symm_apply_apply, eqV.symm_apply_apply, hw', hw]
        decide
      exact C.valid hadj heq
    have hbad_SA : ∀ s : Fin k → Fin 2, par s = 0 →
        (∀ i : Fin k, ¬ isRed (if s i = 0 then x i else y i)) → False := by
      intro s hps hnr
      let w : V := Sum.inr (Sum.inl ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps⟩⟩)
      have hmem : CV w ∈ transList s := hCV_mem w
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hnr i (hi ▸ hside0 w rfl)
    have hbad_SB : ∀ s : Fin k → Fin 2, par s = pB →
        (∀ i : Fin k, isRed (if s i = 0 then x i else y i)) → False := by
      intro s hps hr
      let w : V := Sum.inr (Sum.inr ⟨s, (hSB_iff s).mpr hps⟩)
      have hmem : CV w ∈ transList s := hCV_mem w
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hside1 w rfl (hi ▸ hr i)
    have hbichrom : (∀ i : Fin k, (isRed (x i) ∨ isRed (y i)) ∧ ¬ (isRed (x i) ∧ isRed (y i))) →
        False := by
      intro hbi
      let sR : Fin k → Fin 2 := fun i => if isRed (x i) then 0 else 1
      let sB : Fin k → Fin 2 := fun i => if isRed (x i) then 1 else 0
      have hsR_red : ∀ i : Fin k, isRed (if sR i = 0 then x i else y i) := by
        intro i
        by_cases hx : isRed (x i)
        · rw [if_pos (show sR i = 0 by dsimp only [sR]; exact if_pos hx)]
          exact hx
        · rw [if_neg (show sR i ≠ 0 by dsimp only [sR]; rw [if_neg hx]; decide)]
          exact (hbi i).1.resolve_left hx
      have hsB_nred : ∀ i : Fin k, ¬ isRed (if sB i = 0 then x i else y i) := by
        intro i
        by_cases hx : isRed (x i)
        · rw [if_neg (show sB i ≠ 0 by dsimp only [sB]; rw [if_pos hx]; decide)]
          exact fun hy => (hbi i).2 ⟨hx, hy⟩
        · rw [if_pos (show sB i = 0 by dsimp only [sB]; exact if_neg hx)]
          exact hx
      have hsum : (∑ i : Fin k, (sR i).1) + (∑ i : Fin k, (sB i).1) = k := by
        rw [← Finset.sum_add_distrib]
        have ht : ∀ i : Fin k, (sR i).1 + (sB i).1 = 1 := fun i => by
          dsimp only [sR, sB]; split_ifs <;> decide
        simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      by_cases hB0 : par sB = 0
      · exact hbad_SA sB hB0 hsB_nred
      · refine hbad_SB sR ?_ hsR_red
        dsimp only [par, pB] at hB0 ⊢
        split_ifs <;> omega
    have hfail₀ : (∃ u : Fin m, C₀ u = 0 ∧ ∀ c ∈ L₀ u, ¬ isRed c) ∨
        (∃ v : Fin m, C₀ v = 1 ∧ ∀ c ∈ L₀ v, isRed c) := by
      by_contra hok
      push Not at hok
      obtain ⟨h0, h1⟩ := hok
      have hex : ∀ v : Fin m, ∃ c ∈ L₀ v, (C₀ v = 0 → isRed c) ∧ (C₀ v = 1 → ¬ isRed c) := by
        intro v
        rcases erdos629_hmt_fin2_cases (C₀ v) with hv | hv
        · obtain ⟨c, hc, hcr⟩ := h0 v hv
          exact ⟨c, hc, fun _ => hcr, fun h => by rw [hv] at h; exact absurd h (by decide)⟩
        · obtain ⟨c, hc, hcnr⟩ := h1 v hv
          exact ⟨c, hc, fun h => by rw [hv] at h; exact absurd h (by decide), fun _ => hcnr⟩
      let f : Fin m → ℕ := fun v => Classical.choose (hex v)
      have hf_mem : ∀ v, f v ∈ L₀ v := fun v => (Classical.choose_spec (hex v)).1
      have hf_0 : ∀ v, C₀ v = 0 → isRed (f v) := fun v => (Classical.choose_spec (hex v)).2.1
      have hf_1 : ∀ v, C₀ v = 1 → ¬ isRed (f v) := fun v => (Classical.choose_spec (hex v)).2.2
      let C' : G₀.Coloring ℕ := Coloring.mk f fun {u v} hadj heq => by
        rcases erdos629_hmt_fin2_cases (C₀ u) with hu | hu <;>
          rcases erdos629_hmt_fin2_cases (C₀ v) with hv | hv
        · exact C₀.valid hadj (hu.trans hv.symm)
        · exact hf_1 v hv (heq ▸ hf_0 u hu)
        · exact hf_1 u hu (heq.symm ▸ hf_0 v hv)
        · exact C₀.valid hadj (hu.trans hv.symm)
      obtain ⟨v, hv⟩ := hL₀_bad C'
      exact hv (hf_mem v)
    rcases hfail₀ with ⟨u, hu0, hu_nred⟩ | ⟨v, hv1, hv_red⟩
    · have hall_red : ∀ i : Fin k, isRed (x i) ∨ isRed (y i) := by
        intro i
        have hmem : CV (Sum.inl (i, u)) ∈ insert (x i) (insert (y i) (L₀ u)) :=
          hCV_mem (Sum.inl (i, u))
        have hcr : isRed (CV (Sum.inl (i, u))) := hside0 (Sum.inl (i, u)) hu0
        rcases Finset.mem_insert.mp hmem with hx | hrest
        · exact Or.inl (hx ▸ hcr)
        · rcases Finset.mem_insert.mp hrest with hy | hL
          · exact Or.inr (hy ▸ hcr)
          · exact (hu_nred _ hL hcr).elim
      by_cases hmono : ∃ j : Fin k, isRed (x j) ∧ isRed (y j)
      · obtain ⟨j, hxj, hyj⟩ := hmono
        let t : Fin k → Fin 2 := fun i => if isRed (x i) then 0 else 1
        have ht_red : ∀ i : Fin k, isRed (if t i = 0 then x i else y i) := fun i => by
          by_cases hx : isRed (x i)
          · rw [if_pos (show t i = 0 by dsimp only [t]; exact if_pos hx)]
            exact hx
          · rw [if_neg (show t i ≠ 0 by dsimp only [t]; rw [if_neg hx]; decide)]
            exact (hall_red i).resolve_left hx
        by_cases hpt : par t = pB
        · exact hbad_SB t hpt ht_red
        · refine hbad_SB (erdos629_hmt_flipAt j t) ?_ ?_
          · dsimp only [par, pB] at hpt ⊢
            rw [erdos629_hmt_flipAt_parity]
            split_ifs at hpt ⊢ <;> omega
          · intro i
            by_cases hij : i = j
            · subst hij; split_ifs <;> assumption
            · have heq : erdos629_hmt_flipAt j t i = t i := by
                dsimp only [erdos629_hmt_flipAt]; exact if_neg hij
              by_cases h0 : t i = 0
              · rw [if_pos (heq.trans h0)]; have h := ht_red i; rwa [if_pos h0] at h
              · rw [if_neg (by rwa [heq])]; have h := ht_red i; rwa [if_neg h0] at h
      · push Not at hmono
        exact hbichrom fun i => ⟨hall_red i, fun ⟨hx, hy⟩ => hmono i hx hy⟩
    · have hall_nred : ∀ i : Fin k, ¬ isRed (x i) ∨ ¬ isRed (y i) := by
        intro i
        have hmem : CV (Sum.inl (i, v)) ∈ insert (x i) (insert (y i) (L₀ v)) :=
          hCV_mem (Sum.inl (i, v))
        have hcnr : ¬ isRed (CV (Sum.inl (i, v))) := hside1 (Sum.inl (i, v)) hv1
        rcases Finset.mem_insert.mp hmem with hx | hrest
        · exact Or.inl (hx ▸ hcnr)
        · rcases Finset.mem_insert.mp hrest with hy | hL
          · exact Or.inr (hy ▸ hcnr)
          · exact (hcnr (hv_red _ hL)).elim
      by_cases hmono : ∃ j : Fin k, ¬ isRed (x j) ∧ ¬ isRed (y j)
      · obtain ⟨j, hxj, hyj⟩ := hmono
        let t : Fin k → Fin 2 := fun i => if isRed (x i) then 1 else 0
        have ht_nred : ∀ i : Fin k, ¬ isRed (if t i = 0 then x i else y i) := fun i => by
          by_cases hx : isRed (x i)
          · rw [if_neg (show t i ≠ 0 by dsimp only [t]; rw [if_pos hx]; decide)]
            exact (hall_nred i).resolve_left (fun h => h hx)
          · rw [if_pos (show t i = 0 by dsimp only [t]; exact if_neg hx)]
            exact hx
        by_cases hpt : par t = 0
        · exact hbad_SA t hpt ht_nred
        · refine hbad_SA (erdos629_hmt_flipAt j t) ?_ ?_
          · dsimp only [par] at hpt ⊢
            rw [erdos629_hmt_flipAt_parity]
            omega
          · intro i
            by_cases hij : i = j
            · subst hij; split_ifs <;> assumption
            · have heq : erdos629_hmt_flipAt j t i = t i := by
                dsimp only [erdos629_hmt_flipAt]; exact if_neg hij
              by_cases h0 : t i = 0
              · rw [if_pos (heq.trans h0)]; have h := ht_nred i; rwa [if_pos h0] at h
              · rw [if_neg (by rwa [heq])]; have h := ht_nred i; rwa [if_neg h0] at h
      · push Not at hmono
        exact hbichrom fun i => ⟨by
          by_cases hx : isRed (x i)
          · exact Or.inl hx
          · exact Or.inr (hmono i hx),
          fun ⟨hx, hy⟩ => (hall_nred i).elim (fun h => h hx) (fun h => h hy)⟩
  exact ⟨G, hbip, OpenProofs.Erdos629.erdos629_lt_listChromaticNumber_of_not_choosable hnot_ch⟩

theorem erdos_629.variants.hmt_recursion (k : ℕ) (hk : 2 ≤ k) :
    n k ≤ k * n (k - 2) + 2 ^ k := by
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin m),
      G.Colorable 2 ∧ k - 2 < G.listChromaticNumber}.Nonempty :=
    erdos629_hmt_exists_witness (k - 2)
  obtain ⟨G, hcol, hlt⟩ := erdos629_hmt_step hk (Nat.sInf_mem hne)
  exact _root_.Erdos629.n_le G hcol hlt

end OpenProofs.Erdos629
