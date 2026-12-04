import FormalConjectures.ErdosProblems.«775»

/-!
# `Erdos775.erdos_775.variants.spencer`

Upstream: `Erdos775.erdos_775.variants.spencer` (category research solved), `FormalConjectures/ErdosProblems/775.lean` line 67.
Proof idea: Explicit bipartite-complement construction proving `|cliqueSizes G| ≥ n - log₂ n - 12`
for all `n ≥ 2 ^ 68` (taking `C = 2 ^ 68` handles small `n` trivially). Put `k = Nat.log 2 n + 2`,
`r = k + 4`, `m = n - r`, and `s = Nat.log 2 (4 * k) + 2` (so `4 * s + 30 ≤ k` and `2 ^ (s - 1) > 4 * k`).
Partition `V` into `A` (`|A| = r`, indices `0 .. k - 1` plus 4 tags `u₀, u₁, u₂, u₃`) and `B` (`|B| = m`),
make `A` and `B` cliques, and put an edge between `a ∈ A` and `b ∈ B` iff `a ∉ T b`. Any `R ⊆ A`
covered by `{T b | T b ⊆ R}` gives a maximal clique of size `(r - |R|) + #{b | T b ⊆ R}`. Place 4 tagged
families in `B` totaling `m`:
1. `u₁`-tagged antichain `Rd d = [k] \ ([0, d - 1) ∪ {k - 1 - d})` (`2 ≤ d ≤ k / 2 - 1`), covering
   `[6, k / 2 + 3]`; for nonempty `F ⊆ [s]`, exactly `max F` sets `Rd d` meet `F`.
2. `u₂`-tagged antichain `Pt t = [k - t + 1, k) ∪ {s + t}` (`2 ≤ t ≤ (k - s) / 2 - 1`), disjoint from `[s]`.
3. `u₃`-tagged antichain `P't t = [s, 2 s + 8) ∪ [k - t + 1, k) ∪ {2 s + 8 + t}`, disjoint from `[s]`,
   bridging families 1 and 2.
4. `u₀`-tagged `{u₀}` (weight `1`) and `{u₀, i}` (weight `v i + 1`), where `v` matches `b 0 = 1`,
   `b (i + 1) = 2 ^ i` on `[0, q)`, `L - 2 ^ (q - 1)` at `q`, and `0` above, summing to `L`.
`R = {u₀} ∪ S` covers `[r, r + L]`, and `R = A \ F` (`F ⊆ [s]`) gives `m - (∑_{i ∈ F} b i + max F)`
(for `F ≠ ∅`), covering `[m - (2 ^ (s - 1) + s - 1), m]` and overlapping `[r, r + L]`.
Thus `cliqueSizes G` contains `[6, m] \ {r - 1}`, of size `m - 6 ≥ n - log₂ n - 12`.
-/

open Filter
open Erdos775

namespace OpenProofs.Erdos775

private lemma e775s_ncard_ge_of_subset {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset ℕ)
    (hB : ∀ k ∈ B, ∃ S : Finset (Fin n),
      Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S ∧ S.card = k) :
    B.card ≤ (SimpleGraph.cliqueSizes G).ncard := by
  have hfin : (SimpleGraph.cliqueSizes G).Finite :=
    (Set.finite_Iic n).subset fun _ ⟨S, _, hcard⟩ =>
      hcard ▸ (Finset.card_le_univ S).trans (Fintype.card_fin n).le
  have hsub : (B : Set ℕ) ⊆ SimpleGraph.cliqueSizes G := fun k hk => hB k (Finset.mem_coe.mp hk)
  exact (Set.ncard_coe_finset B).symm.le.trans (Set.ncard_le_ncard hsub hfin)

private def e775s_b (i : ℕ) : ℕ := if i = 0 then 1 else 2 ^ (i - 1)

private lemma e775s_b_pos {i : ℕ} (hi : 1 ≤ i) : e775s_b i = 2 ^ (i - 1) := by
  simp [e775s_b, show i ≠ 0 by omega]

private lemma e775s_sum_b (t : ℕ) (ht : 1 ≤ t) :
    ∑ i ∈ Finset.range t, e775s_b i = 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp [e775s_b]
    · rw [Finset.sum_range_succ, ih ht_pos, e775s_b_pos ht_pos, Nat.add_sub_cancel]
      have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [pow_succ']
      omega

private lemma e775s_subset_sum_b (t : ℕ) (ht : 1 ≤ t) (x : ℕ) (hx : x ≤ 2 ^ (t - 1)) :
    ∃ S ⊆ Finset.range t, ∑ i ∈ S, e775s_b i = x := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rcases Nat.eq_zero_or_pos x with rfl | hx1
      · exact ⟨∅, Finset.empty_subset _, rfl⟩
      · have hx_eq : x = 1 := by simp at hx; omega
        subst hx_eq
        exact ⟨{0}, by simp, by simp [e775s_b]⟩
    · have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [pow_succ']
      rw [Nat.add_sub_cancel] at hx
      by_cases hle : x ≤ 2 ^ (t - 1)
      · obtain ⟨S, hS, hsum⟩ := ih ht_pos x hle
        exact ⟨S, hS.trans (Finset.range_mono (Nat.le_succ t)), hsum⟩
      · obtain ⟨S, hS, hsum⟩ := ih ht_pos (x - 2 ^ (t - 1)) (by omega)
        have ht_not : t ∉ S := fun h => by
          have := Finset.mem_range.mp (hS h); omega
        refine ⟨insert t S, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with ha_eq | ha'
          · rw [ha_eq]; exact Finset.mem_range.mpr (Nat.lt_succ_self t)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hS ha')))
        · rw [Finset.sum_insert ht_not, hsum, e775s_b_pos ht_pos]; omega

private lemma e775s_subset_sum_max_b (t : ℕ) (ht : 1 ≤ t) (y : ℕ) (hy1 : 1 ≤ y)
    (hy2 : y ≤ 2 ^ (t - 1) + (t - 1)) :
    ∃ F ⊆ Finset.range t, ∃ hF : F.Nonempty, ∑ i ∈ F, e775s_b i + F.max' hF = y := by
  induction t generalizing y with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hy_eq : y = 1 := by simp at hy2; omega
      subst hy_eq
      exact ⟨{0}, by simp, Finset.singleton_nonempty 0, by simp [e775s_b]⟩
    · have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [pow_succ']
      rw [Nat.add_sub_cancel] at hy2
      by_cases hle : y ≤ 2 ^ (t - 1) + (t - 1)
      · obtain ⟨F, hF_sub, hF_ne, hsum⟩ := ih ht_pos y hy1 hle
        exact ⟨F, hF_sub.trans (Finset.range_mono (Nat.le_succ t)), hF_ne, hsum⟩
      · obtain ⟨S, hS, hsum⟩ :=
          e775s_subset_sum_b t ht_pos (y - (2 ^ (t - 1) + t)) (by omega)
        have ht_not : t ∉ S := fun h => by
          have := Finset.mem_range.mp (hS h); omega
        have hF_sub : insert t S ⊆ Finset.range (t + 1) := fun a ha => by
          rcases Finset.mem_insert.mp ha with ha_eq | ha'
          · rw [ha_eq]; exact Finset.mem_range.mpr (Nat.lt_succ_self t)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hS ha')))
        refine ⟨insert t S, hF_sub, Finset.insert_nonempty t S, ?_⟩
        have hmax : (insert t S).max' (Finset.insert_nonempty t S) = t := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun a ha => ?_
            rcases Finset.mem_insert.mp ha with ha_eq | ha'
            · rw [ha_eq]
            · exact (Finset.mem_range.mp (hS ha')).le
          · exact Finset.le_max' _ _ (Finset.mem_insert_self t S)
        rw [hmax, Finset.sum_insert ht_not, hsum, e775s_b_pos ht_pos]
        omega

private lemma e775s_v_exists (k s L : ℕ) (hs : 2 ≤ s) (hL_ge : 2 ^ (s - 1) ≤ L)
    (hL_lt : L < 2 ^ (k - 1)) :
    ∃ v : ℕ → ℕ,
      (∑ i ∈ Finset.range k, v i = L) ∧
      (∀ z ≤ L, ∃ I ⊆ Finset.range k, ∑ i ∈ I, v i = z) ∧
      (∀ i < s, v i = e775s_b i) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  let p : ℕ := Nat.log 2 L
  have h2p_le : 2 ^ p ≤ L := Nat.pow_log_le_self 2 hL_pos.ne'
  have hL_lt_2p : L < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hp_ge : s - 1 ≤ p :=
    calc s - 1 = Nat.log 2 (2 ^ (s - 1)) := (Nat.log_pow (by decide) _).symm
      _ ≤ Nat.log 2 L := Nat.log_mono_right hL_ge
  have hp_le : p ≤ k - 2 := by
    by_contra hgt
    have h1 : 2 ^ (k - 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk_ge : 2 ≤ k := by omega
  let q : ℕ := p + 1
  have hq_ge : s ≤ q := by dsimp only [q]; omega
  have hq_lt : q < k := by dsimp only [q]; omega
  let v : ℕ → ℕ := fun i => if i < q then e775s_b i else if i = q then L - 2 ^ p else 0
  refine ⟨v, ?_, ?_, fun i hi => if_pos (lt_of_lt_of_le hi hq_ge)⟩
  · have hsplit := (Finset.sum_range_add_sum_Ico v hq_lt.le).symm
    have hlo : ∑ i ∈ Finset.range q, v i = 2 ^ p := by
      have hcongr : ∑ i ∈ Finset.range q, v i = ∑ i ∈ Finset.range q, e775s_b i :=
        Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
      rw [hcongr, e775s_sum_b q (by dsimp only [q]; omega)]
      simp [q]
    have hhi : ∑ i ∈ Finset.Ico q k, v i = L - 2 ^ p := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hq_lt⟩)]
      have hzero : ∑ i ∈ (Finset.Ico q k).erase q, v i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne : i ≠ q := (Finset.mem_erase.mp hi).1
          have hge : q ≤ i := (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).1
          dsimp only [v]
          rw [if_neg (by omega), if_neg hne]
      have hvq : v q = L - 2 ^ p := by
        dsimp only [v]
        rw [if_neg (Nat.lt_irrefl q), if_pos rfl]
      rw [hzero, zero_add, hvq]
    rw [hsplit, hlo, hhi]
    omega
  · intro z hz
    by_cases hle : z ≤ 2 ^ p
    · have hle' : z ≤ 2 ^ (q - 1) := by simpa [q] using hle
      obtain ⟨S, hS, hsum⟩ := e775s_subset_sum_b q (by dsimp only [q]; omega) z hle'
      refine ⟨S, hS.trans (Finset.range_mono hq_lt.le), ?_⟩
      rw [← hsum]
      exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp (hS hi))
    · have h2p1 : 2 ^ (p + 1) = 2 * 2 ^ p := pow_succ' 2 p
      have hsub_le : z - (L - 2 ^ p) ≤ 2 ^ (q - 1) := by
        change z - (L - 2 ^ p) ≤ 2 ^ (p + 1 - 1)
        rw [Nat.add_sub_cancel]
        omega
      obtain ⟨S, hS, hsum⟩ :=
        e775s_subset_sum_b q (by dsimp only [q]; omega) (z - (L - 2 ^ p)) hsub_le
      have hq_not : q ∉ S := fun h => by have := Finset.mem_range.mp (hS h); omega
      refine ⟨insert q S, fun a ha => ?_, ?_⟩
      · rcases Finset.mem_insert.mp ha with ha_eq | ha'
        · rw [ha_eq]; exact Finset.mem_range.mpr hq_lt
        · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hS ha')) hq_lt)
      · rw [Finset.sum_insert hq_not]
        have hvq : v q = L - 2 ^ p := by
          dsimp only [v]; rw [if_neg (Nat.lt_irrefl q), if_pos rfl]
        have hSsum : ∑ i ∈ S, v i = z - (L - 2 ^ p) := by
          rw [← hsum]
          exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp (hS hi))
        rw [hvq, hSsum]
        omega

private def e775s_bipGraph {r m : ℕ} (T : Fin m → Finset (Fin r)) :
    SimpleGraph (Fin r ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inr a, Sum.inr b => a ≠ b
    | Sum.inl a, Sum.inr b => a ∉ T b
    | Sum.inr b, Sum.inl a => a ∉ T b
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact Ne.symm h
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨fun x h => by cases x <;> exact h rfl⟩

private lemma e775s_bip_maximal {r m : ℕ} (T : Fin m → Finset (Fin r)) (R : Finset (Fin r))
    (hvalid : ∀ a ∈ R, ∃ b : Fin m, a ∈ T b ∧ T b ⊆ R) :
    ∃ K : Finset (Fin r ⊕ Fin m),
      Maximal (fun S : Finset (Fin r ⊕ Fin m) => (e775s_bipGraph T).IsClique (S : Set _)) K ∧
      K.card = (r - R.card) + (Finset.univ.filter fun b : Fin m => T b ⊆ R).card := by
  let A' : Finset (Fin r) := Finset.univ.filter (· ∉ R)
  let B' : Finset (Fin m) := Finset.univ.filter fun b => T b ⊆ R
  let K : Finset (Fin r ⊕ Fin m) := A'.image Sum.inl ∪ B'.image Sum.inr
  have hdisj : Disjoint (A'.image Sum.inl) (B'.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    cases hb
  have hcl : (e775s_bipGraph T).IsClique (K : Set _) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      exact fun h => hxy (congrArg Sum.inl h)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact fun h => (Finset.mem_filter.mp ha).2 ((Finset.mem_filter.mp hb).2 h)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact fun h => (Finset.mem_filter.mp ha).2 ((Finset.mem_filter.mp hb).2 h)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      exact fun h => hxy (congrArg Sum.inr h)
  have hmax : Maximal (fun S : Finset (Fin r ⊕ Fin m) =>
      (e775s_bipGraph T).IsClique (S : Set _)) K := by
    refine ⟨hcl, fun S hS hKS z hz => ?_⟩
    cases z with
    | inl a =>
      refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun haR => ?_⟩))
      obtain ⟨b, hab, hbR⟩ := hvalid a haR
      have hbin : Sum.inr b ∈ S := hKS (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbR⟩)))
      exact hS hz hbin Sum.inl_ne_inr hab
    | inr b =>
      refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun a hab => ?_⟩))
      by_contra haR
      have hain : Sum.inl a ∈ S := hKS (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haR⟩)))
      exact hS hain hz Sum.inl_ne_inr hab
  have hA'_card : A'.card = r - R.card := by
    have hEq : A' = Finset.univ \ R := by ext a; simp [A']
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    rw [hEq]; omega
  refine ⟨K, hmax, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, hA'_card]

private lemma e775s_card_filter_getElem {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter fun b : Fin L.length => p L[b.val] = true).card = L.countP p := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter, List.countP_cons]
    change (∑ i : Fin (xs.length + 1), if p (x :: xs)[i.val] = true then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [← Finset.card_filter, ih]
    exact Nat.add_comm _ _

private lemma e775s_card_filter_getElem_eq {α : Type*} (L : List α) {m : ℕ} (hm : L.length = m)
    (p : α → Bool) :
    (Finset.univ.filter fun b : Fin m => p (L[b.val]'(by omega)) = true).card = L.countP p := by
  subst hm
  exact e775s_card_filter_getElem L p

private lemma e775s_realize_comap {n r m : ℕ} (Tlist : List (Finset (Fin r)))
    (hTlen : Tlist.length = m) (e : Fin n ≃ Fin r ⊕ Fin m) (R : Finset (Fin r))
    (hcov : ∀ a ∈ R, ∃ X ∈ Tlist, a ∈ X ∧ X ⊆ R) :
    let T : Fin m → Finset (Fin r) := fun b => Tlist[b.val]'(by omega)
    let G : SimpleGraph (Fin n) := (e775s_bipGraph T).comap e
    ∃ S : Finset (Fin n),
      Maximal (fun W : Finset (Fin n) => G.IsClique (W : Set (Fin n))) S ∧
      S.card = (r - R.card) + Tlist.countP (fun X => decide (X ⊆ R)) := by
  intro T G
  have hval : ∀ a ∈ R, ∃ b : Fin m, a ∈ T b ∧ T b ⊆ R := by
    intro a ha
    obtain ⟨X, hX, haX, hXR⟩ := hcov a ha
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hX
    exact ⟨⟨idx, by omega⟩, haX, hXR⟩
  obtain ⟨K, hKmax, hKcard⟩ := e775s_bip_maximal T R hval
  have hcnt : (Finset.univ.filter fun b : Fin m => T b ⊆ R).card =
      Tlist.countP (fun X => decide (X ⊆ R)) := by
    have h := e775s_card_filter_getElem_eq Tlist hTlen (fun X => decide (X ⊆ R))
    simpa only [decide_eq_true_eq] using h
  refine ⟨K.map e.symm.toEmbedding, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      change (e775s_bipGraph T).Adj (e (e.symm a)) (e (e.symm b))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hKmax.1 ha hb fun h => hxy (congrArg e.symm h)
    · intro W hW hKW x hx
      have hW' : (e775s_bipGraph T).IsClique ((W.map e.toEmbedding : Finset _) : Set _) := by
        intro a ha b hb hab
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
        exact hW hu hv fun h => hab (congrArg e h)
      have hsub' : K ⊆ W.map e.toEmbedding := fun a ha =>
        Finset.mem_map.mpr ⟨e.symm a, hKW (Finset.mem_map.mpr ⟨a, ha, rfl⟩),
          e.apply_symm_apply a⟩
      have hex : e x ∈ K := hKmax.2 hW' hsub' (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      exact Finset.mem_map.mpr ⟨e x, hex, e.symm_apply_apply x⟩
  · rw [Finset.card_map, hKcard, hcnt]

private lemma e775s_countP_map {α β : Type*} (L : List α) (f : α → β) (p : β → Bool) :
    (L.map f).countP p = L.countP fun x => p (f x) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.countP_cons, ih]

private lemma e775s_countP_replicate {α : Type*} (n : ℕ) (x : α) (p : α → Bool) :
    (List.replicate n x).countP p = if p x then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih => cases hpx : p x <;> simp [List.replicate_succ, hpx, ih]

private lemma e775s_countP_flatMap {α β : Type*} (L : List α) (f : α → List β) (p : β → Bool) :
    (L.flatMap f).countP p = (L.map fun x => (f x).countP p).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.countP_append, ih]

private lemma e775s_sum_map_range (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma e775s_countP_eq_zero {α : Type*} {L : List α} {p : α → Bool}
    (h : ∀ x ∈ L, p x = false) : L.countP p = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    rfl

private lemma e775s_countP_eq_length {α : Type*} {L : List α} {p : α → Bool}
    (h : ∀ x ∈ L, p x = true) : L.countP p = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    simp

private lemma e775s_countP_eq_one {α : Type*} {L : List α} {p : α → Bool} {x₀ : α}
    (hnd : L.Nodup) (hmem : x₀ ∈ L) (hpos : p x₀ = true)
    (huniq : ∀ x ∈ L, p x = true → x = x₀) : L.countP p = 1 := by
  induction L with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hpos, e775s_countP_eq_zero (fun y hy => by
        cases hpy : p y
        · rfl
        · exact absurd (huniq y (List.mem_cons_of_mem x₀ hy) hpy) (fun heq => hnd.1 (heq ▸ hy)))]
      rfl
    · have hpx : p x = false := by
        cases h : p x
        · rfl
        · exact absurd (huniq x List.mem_cons_self h) (fun heq => hnd.1 (heq ▸ hmem'))
      rw [hpx, ih hnd.2 hmem' (fun y hy hp => huniq y (List.mem_cons_of_mem x hy) hp)]
      rfl

private lemma e775s_countP_range'_ge (a m b : ℕ) (hab : a ≤ b) (hbm : b ≤ a + m) :
    (List.range' a m).countP (fun d => decide (b ≤ d)) = a + m - b := by
  induction m generalizing a with
  | zero => simp; omega
  | succ m ih =>
    rw [List.range'_succ, List.countP_cons]
    by_cases h : b ≤ a
    · have ha_eq : a = b := by omega
      subst ha_eq
      rw [decide_eq_true le_rfl, e775s_countP_eq_length (fun d hd => by
        have := (List.mem_range'_1.mp hd).1
        exact decide_eq_true (by omega)), List.length_range']
      simp
    · rw [decide_eq_false h, ih (a + 1) (by omega) (by omega)]
      simp; omega

private lemma e775s_pow_gt_s (t : ℕ) (ht : 11 ≤ t) : 16 * t + 120 < 2 ^ (t - 2) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h11 : t < 11
    · have : t = 10 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (t + 1 - 2) = 2 * 2 ^ (t - 2) := by
        rw [show t + 1 - 2 = (t - 2) + 1 by omega, pow_succ']
      omega

private lemma e775s_pow_gt_k (k : ℕ) (hk : 10 ≤ k) : 12 * k + 10 ≤ 2 ^ (k - 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h10 : k < 10
    · have : k = 9 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
      omega

private def e775s_mk (k i : ℕ) : Fin (k + 4) := ⟨i % (k + 4), Nat.mod_lt _ (by omega)⟩
private def e775s_u0 (k : ℕ) : Fin (k + 4) := ⟨k, by omega⟩
private def e775s_u1 (k : ℕ) : Fin (k + 4) := ⟨k + 1, by omega⟩
private def e775s_u2 (k : ℕ) : Fin (k + 4) := ⟨k + 2, by omega⟩
private def e775s_u3 (k : ℕ) : Fin (k + 4) := ⟨k + 3, by omega⟩

private lemma e775s_mk_val {k i : ℕ} (hi : i < k + 4) : (e775s_mk k i).val = i :=
  Nat.mod_eq_of_lt hi

private lemma e775s_mk_inj {k i j : ℕ} (hi : i < k + 4) (hj : j < k + 4)
    (heq : e775s_mk k i = e775s_mk k j) : i = j := by
  have := congrArg Fin.val heq
  rwa [e775s_mk_val hi, e775s_mk_val hj] at this

private def e775s_baseK (k : ℕ) : Finset (Fin (k + 4)) :=
  (Finset.range k).image (e775s_mk k)

private def e775s_Md (k d : ℕ) : Finset (Fin (k + 4)) :=
  (Finset.range (d - 1)).image (e775s_mk k) ∪ {e775s_mk k (k - 1 - d)}

private def e775s_Rd (k d : ℕ) : Finset (Fin (k + 4)) :=
  e775s_baseK k \ e775s_Md k d

private def e775s_Pt (k s t : ℕ) : Finset (Fin (k + 4)) :=
  (Finset.Ico (k - t + 1) k).image (e775s_mk k) ∪ {e775s_mk k (s + t)}

private def e775s_P't (k s t : ℕ) : Finset (Fin (k + 4)) :=
  (Finset.Ico s (2 * s + 8)).image (e775s_mk k) ∪
    (Finset.Ico (k - t + 1) k).image (e775s_mk k) ∪ {e775s_mk k (2 * s + 8 + t)}

private def e775s_L0 (k : ℕ) (v : ℕ → ℕ) : List (Finset (Fin (k + 4))) :=
  [{e775s_u0 k}] ++
    (List.range k).flatMap fun i => List.replicate (v i + 1) {e775s_u0 k, e775s_mk k i}

private def e775s_L1 (k h₁ : ℕ) : List (Finset (Fin (k + 4))) :=
  (List.range' 2 (h₁ - 1)).map fun d => insert (e775s_u1 k) (e775s_Rd k d)

private def e775s_L2 (k s h₂ : ℕ) : List (Finset (Fin (k + 4))) :=
  (List.range' 2 (h₂ - 1)).map fun t => insert (e775s_u2 k) (e775s_Pt k s t)

private def e775s_L3 (k s h₃ : ℕ) : List (Finset (Fin (k + 4))) :=
  (List.range' 2 (h₃ - 1)).map fun t => insert (e775s_u3 k) (e775s_P't k s t)

private def e775s_Tlist (k s h₁ h₂ h₃ : ℕ) (v : ℕ → ℕ) : List (Finset (Fin (k + 4))) :=
  e775s_L0 k v ++ e775s_L1 k h₁ ++ e775s_L2 k s h₂ ++ e775s_L3 k s h₃

private lemma e775s_baseK_card (k : ℕ) : (e775s_baseK k).card = k := by
  unfold e775s_baseK
  rw [Finset.card_image_of_injOn (fun a ha b hb =>
    e775s_mk_inj (by have := Finset.mem_range.mp ha; omega)
      (by have := Finset.mem_range.mp hb; omega)), Finset.card_range]

private lemma e775s_Md_sub {k d : ℕ} (hd1 : 2 ≤ d) (hd2 : 2 * d ≤ k - 2) :
    e775s_Md k d ⊆ e775s_baseK k := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hi; omega))
  · rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

private lemma e775s_Md_card {k d : ℕ} (hd1 : 2 ≤ d) (hd2 : 2 * d ≤ k - 2) :
    (e775s_Md k d).card = d := by
  unfold e775s_Md
  have hdisj : Disjoint ((Finset.range (d - 1)).image (e775s_mk k)) {e775s_mk k (k - 1 - d)} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have := Finset.mem_range.mp hi
    have := e775s_mk_inj (by omega) (by omega) heq
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injOn (fun a ha b hb =>
      e775s_mk_inj (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp hb; omega)), Finset.card_range]
  omega

private lemma e775s_Rd_card {k d : ℕ} (hd1 : 2 ≤ d) (hd2 : 2 * d ≤ k - 2) :
    (e775s_Rd k d).card = k - d := by
  have hadd := Finset.card_sdiff_add_card_eq_card (e775s_Md_sub hd1 hd2)
  change (e775s_Rd k d).card + (e775s_Md k d).card = (e775s_baseK k).card at hadd
  rw [e775s_baseK_card, e775s_Md_card hd1 hd2] at hadd
  omega

private lemma e775s_Pt_card {k s t : ℕ} (ht1 : 2 ≤ t) (ht2 : s + 2 * t ≤ k - 2) :
    (e775s_Pt k s t).card = t := by
  unfold e775s_Pt
  have hdisj : Disjoint ((Finset.Ico (k - t + 1) k).image (e775s_mk k)) {e775s_mk k (s + t)} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have := Finset.mem_Ico.mp hi
    have := e775s_mk_inj (by omega) (by omega) heq
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injOn (fun a ha b hb =>
      e775s_mk_inj (by have := (Finset.mem_Ico.mp ha).2; omega)
        (by have := (Finset.mem_Ico.mp hb).2; omega)), Nat.card_Ico]
  omega

private lemma e775s_P't_card {k s t : ℕ} (ht1 : 2 ≤ t) (ht2 : 2 * s + 8 + 2 * t ≤ k - 2) :
    (e775s_P't k s t).card = s + 8 + t := by
  unfold e775s_P't
  have hd1 : Disjoint ((Finset.Ico s (2 * s + 8)).image (e775s_mk k))
      ((Finset.Ico (k - t + 1) k).image (e775s_mk k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hx2
    have := Finset.mem_Ico.mp ha
    have := Finset.mem_Ico.mp hb
    have := e775s_mk_inj (by omega) (by omega) heq
    omega
  have hd2 : Disjoint
      ((Finset.Ico s (2 * s + 8)).image (e775s_mk k) ∪
        (Finset.Ico (k - t + 1) k).image (e775s_mk k))
      {e775s_mk k (2 * s + 8 + t)} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union]
    rintro (hx | hx) <;> obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hx <;>
      have := Finset.mem_Ico.mp ha <;>
      have := e775s_mk_inj (by omega) (by omega) heq <;> omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_singleton,
    Finset.card_image_of_injOn (fun a ha b hb =>
      e775s_mk_inj (by have := (Finset.mem_Ico.mp ha).2; omega)
        (by have := (Finset.mem_Ico.mp hb).2; omega)),
    Finset.card_image_of_injOn (fun a ha b hb =>
      e775s_mk_inj (by have := (Finset.mem_Ico.mp ha).2; omega)
        (by have := (Finset.mem_Ico.mp hb).2; omega)),
    Nat.card_Ico, Nat.card_Ico]
  omega

private lemma e775s_Rd_lt {k d : ℕ} {x : Fin (k + 4)} (hx : x ∈ e775s_Rd k d) : x.val < k := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
  have hi' := Finset.mem_range.mp hi
  rw [e775s_mk_val (by omega)]
  exact hi'

private lemma e775s_Pt_lt {k s t : ℕ} (ht1 : 2 ≤ t) (ht2 : s + 2 * t ≤ k - 2) {x : Fin (k + 4)}
    (hx : x ∈ e775s_Pt k s t) : s ≤ x.val ∧ x.val < k := by
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Ico.mp hi
    rw [e775s_mk_val (by omega)]; omega
  · rw [Finset.mem_singleton.mp hx, e775s_mk_val (by omega)]; omega

private lemma e775s_P't_lt {k s t : ℕ} (ht2 : 2 * s + 8 + 2 * t ≤ k - 2) {x : Fin (k + 4)}
    (hx : x ∈ e775s_P't k s t) : s ≤ x.val ∧ x.val < k := by
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hx with hx | hx <;>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx <;>
      have := Finset.mem_Ico.mp hi <;>
      rw [e775s_mk_val (by omega)] <;> omega
  · rw [Finset.mem_singleton.mp hx, e775s_mk_val (by omega)]; omega

private lemma e775s_L0_zero {k : ℕ} {v : ℕ → ℕ} {R : Finset (Fin (k + 4))}
    (hu : e775s_u0 k ∉ R) : (e775s_L0 k v).countP (fun X => decide (X ⊆ R)) = 0 :=
  e775s_countP_eq_zero fun X hX => decide_eq_false fun hsub => hu (hsub (by
    unfold e775s_L0 at hX
    rcases List.mem_append.mp hX with h | h
    · rw [List.mem_singleton.mp h]; exact Finset.mem_singleton_self _
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      rw [List.eq_of_mem_replicate hi]; exact Finset.mem_insert_self _ _))

private lemma e775s_L1_zero {k h₁ : ℕ} {R : Finset (Fin (k + 4))}
    (hu : e775s_u1 k ∉ R) : (e775s_L1 k h₁).countP (fun X => decide (X ⊆ R)) = 0 :=
  e775s_countP_eq_zero fun X hX => by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hX
    exact decide_eq_false fun hsub => hu (hsub (Finset.mem_insert_self _ _))

private lemma e775s_L2_zero {k s h₂ : ℕ} {R : Finset (Fin (k + 4))}
    (hu : e775s_u2 k ∉ R) : (e775s_L2 k s h₂).countP (fun X => decide (X ⊆ R)) = 0 :=
  e775s_countP_eq_zero fun X hX => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hX
    exact decide_eq_false fun hsub => hu (hsub (Finset.mem_insert_self _ _))

private lemma e775s_L3_zero {k s h₃ : ℕ} {R : Finset (Fin (k + 4))}
    (hu : e775s_u3 k ∉ R) : (e775s_L3 k s h₃).countP (fun X => decide (X ⊆ R)) = 0 :=
  e775s_countP_eq_zero fun X hX => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hX
    exact decide_eq_false fun hsub => hu (hsub (Finset.mem_insert_self _ _))

private lemma e775s_Tlist_length (k s h₁ h₂ h₃ L : ℕ) (v : ℕ → ℕ)
    (hv : ∑ i ∈ Finset.range k, v i = L) :
    (e775s_Tlist k s h₁ h₂ h₃ v).length =
      1 + (L + k) + ((h₁ - 1) + (h₂ - 1) + (h₃ - 1)) := by
  unfold e775s_Tlist e775s_L0 e775s_L1 e775s_L2 e775s_L3
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_singleton, List.length_flatMap,
    List.length_map, List.length_map, List.length_map,
    List.length_range', List.length_range', List.length_range']
  have hmap : (List.range k).map
      (fun i => (List.replicate (v i + 1) ({e775s_u0 k, e775s_mk k i} : Finset (Fin (k + 4)))).length) =
      (List.range k).map (fun i => v i + 1) :=
    List.map_congr_left fun _ _ => List.length_replicate
  rw [hmap, e775s_sum_map_range, Finset.sum_add_distrib, hv, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one]
  omega

private lemma e775s_not_mem_insert_tag {k : ℕ} {u w : Fin (k + 4)} {S : Finset (Fin (k + 4))}
    (huw : u.val ≠ w.val) (hu : k ≤ u.val) (hS : ∀ x ∈ S, x.val < k) : u ∉ insert w S := by
  intro h
  rcases Finset.mem_insert.mp h with h | h
  · exact huw (congrArg Fin.val h)
  · have := hS u h; omega

private lemma e775s_case1 {k s h₁ h₂ h₃ d : ℕ} {v : ℕ → ℕ}
    (hh1 : 2 * h₁ ≤ k - 2) (hd1 : 2 ≤ d) (hd2 : d ≤ h₁) :
    let Tlist := e775s_Tlist k s h₁ h₂ h₃ v
    let R := insert (e775s_u1 k) (e775s_Rd k d)
    (∀ a ∈ R, ∃ X ∈ Tlist, a ∈ X ∧ X ⊆ R) ∧
      ((k + 4) - R.card) + Tlist.countP (fun X => decide (X ⊆ R)) = d + 4 := by
  intro Tlist R
  have hd_mem : d ∈ List.range' 2 (h₁ - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  refine ⟨fun a ha => ⟨R, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨d, hd_mem, rfl⟩))), ha, Finset.Subset.rfl⟩, ?_⟩
  have hlt : ∀ x ∈ e775s_Rd k d, x.val < k := fun _ hx => e775s_Rd_lt hx
  have hu1_not : e775s_u1 k ∉ e775s_Rd k d := fun h => by
    have := hlt _ h; dsimp only [e775s_u1] at this; omega
  have hu0 : e775s_u0 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u0, e775s_u1]; omega)
      (by dsimp only [e775s_u0]; omega) hlt
  have hu2 : e775s_u2 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u2, e775s_u1]; omega)
      (by dsimp only [e775s_u2]; omega) hlt
  have hu3 : e775s_u3 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u3, e775s_u1]; omega)
      (by dsimp only [e775s_u3]; omega) hlt
  have hL1 : (e775s_L1 k h₁).countP (fun X => decide (X ⊆ R)) = 1 := by
    unfold e775s_L1
    rw [e775s_countP_map]
    refine e775s_countP_eq_one List.nodup_range' hd_mem (decide_eq_true Finset.Subset.rfl) ?_
    intro d' hd' hsub_b
    have hd'_b := List.mem_range'_1.mp hd'
    have hsub : insert (e775s_u1 k) (e775s_Rd k d') ⊆ R := of_decide_eq_true hsub_b
    have hRd_sub : e775s_Rd k d' ⊆ e775s_Rd k d := fun z hz => by
      rcases Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem hz)) with h | h
      · have := e775s_Rd_lt hz; rw [h] at this; dsimp only [e775s_u1] at this; omega
      · exact h
    have hMd_sub : e775s_Md k d ⊆ e775s_Md k d' := fun z hz => by
      by_contra hnot
      exact (Finset.mem_sdiff.mp (hRd_sub (Finset.mem_sdiff.mpr
        ⟨e775s_Md_sub hd1 (by omega) hz, hnot⟩))).2 hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have := Finset.card_le_card hMd_sub
      rw [e775s_Md_card hd1 (by omega), e775s_Md_card (by omega) (by omega)] at this
      omega
    · have hmem' : e775s_mk k (k - 1 - d) ∈ e775s_Md k d' :=
        hMd_sub (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      rcases Finset.mem_union.mp hmem' with hmem' | hmem'
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem'
        have := Finset.mem_range.mp hi
        have := e775s_mk_inj (by omega) (by omega) heq
        omega
      · have := e775s_mk_inj (by omega) (by omega) (Finset.mem_singleton.mp hmem')
        omega
  have hRc : R.card = 1 + (k - d) := by
    rw [Finset.card_insert_of_notMem hu1_not, e775s_Rd_card hd1 (by omega)]
    omega
  dsimp only [Tlist, e775s_Tlist]
  rw [List.countP_append, List.countP_append, List.countP_append,
    e775s_L0_zero hu0, hL1, e775s_L2_zero hu2, e775s_L3_zero hu3, hRc]
  omega

private lemma e775s_case2 {k s h₁ h₂ h₃ t : ℕ} {v : ℕ → ℕ}
    (hh3 : 2 * s + 8 + 2 * h₃ ≤ k - 2) (ht1 : 2 ≤ t) (ht2 : t ≤ h₃) :
    let Tlist := e775s_Tlist k s h₁ h₂ h₃ v
    let R := insert (e775s_u3 k) (e775s_P't k s t)
    (∀ a ∈ R, ∃ X ∈ Tlist, a ∈ X ∧ X ⊆ R) ∧
      ((k + 4) - R.card) + Tlist.countP (fun X => decide (X ⊆ R)) = k - s - 4 - t := by
  intro Tlist R
  have ht_mem : t ∈ List.range' 2 (h₃ - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  refine ⟨fun a ha => ⟨R, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht_mem, rfl⟩),
    ha, Finset.Subset.rfl⟩, ?_⟩
  have hlt : ∀ x ∈ e775s_P't k s t, x.val < k := fun _ hx => (e775s_P't_lt (by omega) hx).2
  have hu3_not : e775s_u3 k ∉ e775s_P't k s t := fun h => by
    have := hlt _ h; dsimp only [e775s_u3] at this; omega
  have hu0 : e775s_u0 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u0, e775s_u3]; omega)
      (by dsimp only [e775s_u0]; omega) hlt
  have hu1 : e775s_u1 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u1, e775s_u3]; omega)
      (by dsimp only [e775s_u1]; omega) hlt
  have hu2 : e775s_u2 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u2, e775s_u3]; omega)
      (by dsimp only [e775s_u2]; omega) hlt
  have hL3 : (e775s_L3 k s h₃).countP (fun X => decide (X ⊆ R)) = 1 := by
    unfold e775s_L3
    rw [e775s_countP_map]
    refine e775s_countP_eq_one List.nodup_range' ht_mem (decide_eq_true Finset.Subset.rfl) ?_
    intro t' ht' hsub_b
    have ht'_b := List.mem_range'_1.mp ht'
    have hsub : insert (e775s_u3 k) (e775s_P't k s t') ⊆ R := of_decide_eq_true hsub_b
    have hPsub : e775s_P't k s t' ⊆ e775s_P't k s t := fun z hz => by
      rcases Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem hz)) with h | h
      · have := (e775s_P't_lt (by omega) hz).2; rw [h] at this; dsimp only [e775s_u3] at this; omega
      · exact h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hmem' : e775s_mk k (2 * s + 8 + t') ∈ e775s_P't k s t :=
        hPsub (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      rcases Finset.mem_union.mp hmem' with hmem' | hmem'
      · rcases Finset.mem_union.mp hmem' with hmem' | hmem' <;>
          obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem' <;>
          have := Finset.mem_Ico.mp hi <;>
          have := e775s_mk_inj (by omega) (by omega) heq <;> omega
      · have := e775s_mk_inj (by omega) (by omega) (Finset.mem_singleton.mp hmem')
        omega
    · have := Finset.card_le_card hPsub
      rw [e775s_P't_card (by omega) (by omega), e775s_P't_card ht1 (by omega)] at this
      omega
  have hRc : R.card = 1 + (s + 8 + t) := by
    rw [Finset.card_insert_of_notMem hu3_not, e775s_P't_card ht1 (by omega)]
    omega
  dsimp only [Tlist, e775s_Tlist]
  rw [List.countP_append, List.countP_append, List.countP_append,
    e775s_L0_zero hu0, e775s_L1_zero hu1, e775s_L2_zero hu2, hL3, hRc]
  omega

private lemma e775s_case3 {k s h₁ h₂ h₃ t : ℕ} {v : ℕ → ℕ}
    (hh2 : s + 2 * h₂ ≤ k - 2) (ht1 : 2 ≤ t) (ht2 : t ≤ h₂) :
    let Tlist := e775s_Tlist k s h₁ h₂ h₃ v
    let R := insert (e775s_u2 k) (e775s_Pt k s t)
    (∀ a ∈ R, ∃ X ∈ Tlist, a ∈ X ∧ X ⊆ R) ∧
      ((k + 4) - R.card) + Tlist.countP (fun X => decide (X ⊆ R)) = k + 4 - t := by
  intro Tlist R
  have ht_mem : t ∈ List.range' 2 (h₂ - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  refine ⟨fun a ha => ⟨R, List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨t, ht_mem, rfl⟩)), ha, Finset.Subset.rfl⟩, ?_⟩
  have hlt : ∀ x ∈ e775s_Pt k s t, x.val < k := fun _ hx => (e775s_Pt_lt ht1 (by omega) hx).2
  have hu2_not : e775s_u2 k ∉ e775s_Pt k s t := fun h => by
    have := hlt _ h; dsimp only [e775s_u2] at this; omega
  have hu0 : e775s_u0 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u0, e775s_u2]; omega)
      (by dsimp only [e775s_u0]; omega) hlt
  have hu1 : e775s_u1 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u1, e775s_u2]; omega)
      (by dsimp only [e775s_u1]; omega) hlt
  have hu3 : e775s_u3 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u3, e775s_u2]; omega)
      (by dsimp only [e775s_u3]; omega) hlt
  have hL2 : (e775s_L2 k s h₂).countP (fun X => decide (X ⊆ R)) = 1 := by
    unfold e775s_L2
    rw [e775s_countP_map]
    refine e775s_countP_eq_one List.nodup_range' ht_mem (decide_eq_true Finset.Subset.rfl) ?_
    intro t' ht' hsub_b
    have ht'_b := List.mem_range'_1.mp ht'
    have hsub : insert (e775s_u2 k) (e775s_Pt k s t') ⊆ R := of_decide_eq_true hsub_b
    have hPsub : e775s_Pt k s t' ⊆ e775s_Pt k s t := fun z hz => by
      rcases Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem hz)) with h | h
      · have := (e775s_Pt_lt (by omega) (by omega) hz).2; rw [h] at this; dsimp only [e775s_u2] at this; omega
      · exact h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hmem' : e775s_mk k (s + t') ∈ e775s_Pt k s t :=
        hPsub (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      rcases Finset.mem_union.mp hmem' with hmem' | hmem'
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem'
        have := Finset.mem_Ico.mp hi
        have := e775s_mk_inj (by omega) (by omega) heq
        omega
      · have := e775s_mk_inj (by omega) (by omega) (Finset.mem_singleton.mp hmem')
        omega
    · have := Finset.card_le_card hPsub
      rw [e775s_Pt_card (by omega) (by omega), e775s_Pt_card ht1 (by omega)] at this
      omega
  have hRc : R.card = 1 + t := by
    rw [Finset.card_insert_of_notMem hu2_not, e775s_Pt_card ht1 (by omega)]
    omega
  dsimp only [Tlist, e775s_Tlist]
  rw [List.countP_append, List.countP_append, List.countP_append,
    e775s_L0_zero hu0, e775s_L1_zero hu1, hL2, e775s_L3_zero hu3, hRc]
  omega

private lemma e775s_case4 {k s h₁ h₂ h₃ : ℕ} {v : ℕ → ℕ} {I : Finset ℕ}
    (hI_sub : I ⊆ Finset.range k) :
    let Tlist := e775s_Tlist k s h₁ h₂ h₃ v
    let R := insert (e775s_u0 k) (I.image (e775s_mk k))
    (∀ a ∈ R, ∃ X ∈ Tlist, a ∈ X ∧ X ⊆ R) ∧
      ((k + 4) - R.card) + Tlist.countP (fun X => decide (X ⊆ R)) =
        k + 4 + ∑ i ∈ I, v i := by
  intro Tlist R
  have hI_lt : ∀ z ∈ I.image (e775s_mk k), z.val < k := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hi' := Finset.mem_range.mp (hI_sub hi)
    rw [e775s_mk_val (by omega)]; exact hi'
  have hu0_not : e775s_u0 k ∉ I.image (e775s_mk k) := fun h => by
    have := hI_lt _ h; dsimp only [e775s_u0] at this; omega
  have hu1 : e775s_u1 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u1, e775s_u0]; omega)
      (by dsimp only [e775s_u1]; omega) hI_lt
  have hu2 : e775s_u2 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u2, e775s_u0]; omega)
      (by dsimp only [e775s_u2]; omega) hI_lt
  have hu3 : e775s_u3 k ∉ R :=
    e775s_not_mem_insert_tag (by dsimp only [e775s_u3, e775s_u0]; omega)
      (by dsimp only [e775s_u3]; omega) hI_lt
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨{e775s_u0 k}, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ List.mem_cons_self))), Finset.mem_singleton_self _,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
      refine ⟨{e775s_u0 k, e775s_mk k i}, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr (Finset.mem_range.mp (hI_sub hi)),
            List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩⟩)))),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  · have hL0 : (e775s_L0 k v).countP (fun X => decide (X ⊆ R)) =
        1 + ∑ i ∈ I, v i + I.card := by
      unfold e775s_L0
      rw [List.countP_append, e775s_countP_flatMap]
      have hhead : ([{e775s_u0 k}] : List (Finset (Fin (k + 4)))).countP
          (fun X => decide (X ⊆ R)) = 1 := by
        rw [List.countP_cons, List.countP_nil,
          decide_eq_true (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))]
        rfl
      have hmap : (List.range k).map (fun i =>
          (List.replicate (v i + 1) ({e775s_u0 k, e775s_mk k i} : Finset (Fin (k + 4)))).countP
            (fun X => decide (X ⊆ R))) =
          (List.range k).map (fun i => if i ∈ I then v i + 1 else 0) := by
        refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.mp hi
        rw [e775s_countP_replicate]
        have hiff : ({e775s_u0 k, e775s_mk k i} : Finset (Fin (k + 4))) ⊆ R ↔ i ∈ I := by
          constructor
          · intro hsub
            have hmi := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rcases Finset.mem_insert.mp hmi with heq | hmem
            · have := congrArg Fin.val heq
              rw [e775s_mk_val (by omega)] at this; dsimp only [e775s_u0] at this; omega
            · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
              have hj' := Finset.mem_range.mp (hI_sub hj)
              rwa [← e775s_mk_inj (by omega) (by omega) hjeq]
          · intro hiI z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiI)
        by_cases hiI : i ∈ I
        · simp [hiff.mpr hiI, hiI]
        · simp [show ¬ ({e775s_u0 k, e775s_mk k i} : Finset (Fin (k + 4))) ⊆ R from
            fun h => hiI (hiff.mp h), hiI]
      rw [hhead, hmap, e775s_sum_map_range, ← Finset.sum_filter,
        show (Finset.range k).filter (· ∈ I) = I from by
          ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hI_sub h,
        Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hRc : R.card = 1 + I.card := by
      rw [Finset.card_insert_of_notMem hu0_not,
        Finset.card_image_of_injOn (fun a ha b hb =>
          e775s_mk_inj (by have := Finset.mem_range.mp (hI_sub ha); omega)
            (by have := Finset.mem_range.mp (hI_sub hb); omega))]
      omega
    have hIc : I.card ≤ k := (Finset.card_le_card hI_sub).trans (Finset.card_range k).le
    dsimp only [Tlist, e775s_Tlist]
    rw [List.countP_append, List.countP_append, List.countP_append,
      hL0, e775s_L1_zero hu1, e775s_L2_zero hu2, e775s_L3_zero hu3, hRc]
    omega

private lemma e775s_case5 {k s h₁ h₂ h₃ L m : ℕ} {v : ℕ → ℕ} {F : Finset ℕ}
    (hs_h1 : s + 2 ≤ h₁) (hh1 : 2 * h₁ ≤ k - 2) (hh2_lo : 2 ≤ h₂) (hh2 : s + 2 * h₂ ≤ k - 2)
    (hh3_lo : 2 ≤ h₃) (hh3 : 2 * s + 8 + 2 * h₃ ≤ k - 2)
    (hv : ∑ i ∈ Finset.range k, v i = L)
    (hm : 1 + (L + k) + ((h₁ - 1) + (h₂ - 1) + (h₃ - 1)) = m)
    (hF_sub : F ⊆ Finset.range s) :
    let Tlist := e775s_Tlist k s h₁ h₂ h₃ v
    let R : Finset (Fin (k + 4)) := Finset.univ \ F.image (e775s_mk k)
    (∀ a ∈ R, ∃ X ∈ Tlist, a ∈ X ∧ X ⊆ R) ∧
      ((k + 4) - R.card) + Tlist.countP (fun X => decide (X ⊆ R)) +
        (∑ i ∈ F, v i + if hF : F.Nonempty then F.max' hF else 0) = m := by
  intro Tlist R
  have hF_lt : ∀ z ∈ F.image (e775s_mk k), z.val < s := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hi' := Finset.mem_range.mp (hF_sub hi)
    rw [e775s_mk_val (by omega)]; exact hi'
  have hge_s : ∀ z : Fin (k + 4), s ≤ z.val → z ∈ R := fun z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by have := hF_lt z h; omega⟩
  have hL2_all : ∀ t ∈ List.range' 2 (h₂ - 1), insert (e775s_u2 k) (e775s_Pt k s t) ⊆ R :=
    fun t ht z hz => by
      have := List.mem_range'_1.mp ht
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hge_s _ (by dsimp only [e775s_u2]; omega)
      · exact hge_s z (e775s_Pt_lt (by omega) (by omega) hz').1
  have hL3_all : ∀ t ∈ List.range' 2 (h₃ - 1), insert (e775s_u3 k) (e775s_P't k s t) ⊆ R :=
    fun t ht z hz => by
      have := List.mem_range'_1.mp ht
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hge_s _ (by dsimp only [e775s_u3]; omega)
      · exact hge_s z (e775s_P't_lt (by omega) hz').1
  have hRd_iff : ∀ d, 2 ≤ d → d ≤ h₁ →
      (insert (e775s_u1 k) (e775s_Rd k d) ⊆ R ↔ ∀ i ∈ F, i + 2 ≤ d) := by
    intro d hd1 hd2
    constructor
    · intro hsub i hiF
      have hi_lt : i < s := Finset.mem_range.mp (hF_sub hiF)
      have hnotR : e775s_mk k i ∉ R := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hiF)
      have hinM : e775s_mk k i ∈ e775s_Md k d := by
        by_contra h
        exact hnotR (hsub (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), h⟩)))
      rcases Finset.mem_union.mp hinM with h | h
      · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
        have := Finset.mem_range.mp ha
        have := e775s_mk_inj (by omega) (by omega) heq
        omega
      · have := e775s_mk_inj (by omega) (by omega) (Finset.mem_singleton.mp h)
        omega
    · intro hall z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hge_s _ (by dsimp only [e775s_u1]; omega)
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzF => ?_⟩
        obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hzF
        have hi_d := hall i hiF
        exact (Finset.mem_sdiff.mp hz').2 (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  refine ⟨?_, ?_⟩
  · intro a ha
    by_cases ha_k : a.val < k
    · have hmka : e775s_mk k a.val = a := Fin.ext (e775s_mk_val (by omega))
      refine ⟨{e775s_u0 k, e775s_mk k a.val}, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨a.val, List.mem_range.mpr ha_k,
            List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩⟩)))), ?_, ?_⟩
      · rw [hmka]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hge_s _ (by dsimp only [e775s_u0]; omega)
        · rw [Finset.mem_singleton.mp hz', hmka]; exact ha
    · have hval : a.val = k ∨ a.val = k + 1 ∨ a.val = k + 2 ∨ a.val = k + 3 := by
        have := a.isLt; omega
      rcases hval with h | h | h | h
      · have hae : a = e775s_u0 k := Fin.ext h
        rw [hae]
        exact ⟨{e775s_u0 k}, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ List.mem_cons_self))), Finset.mem_singleton_self _,
          Finset.singleton_subset_iff.mpr (hae ▸ ha)⟩
      · have hae : a = e775s_u1 k := Fin.ext h
        rw [hae]
        exact ⟨insert (e775s_u1 k) (e775s_Rd k h₁), List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr
            ⟨h₁, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩))),
          Finset.mem_insert_self _ _,
          (hRd_iff h₁ (by omega) le_rfl).mpr fun i hi => by
            have := Finset.mem_range.mp (hF_sub hi); omega⟩
      · have hae : a = e775s_u2 k := Fin.ext h
        rw [hae]
        exact ⟨insert (e775s_u2 k) (e775s_Pt k s 2), List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨2, List.mem_range'_1.mpr ⟨le_rfl, by omega⟩, rfl⟩)),
          Finset.mem_insert_self _ _, hL2_all 2 (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩)⟩
      · have hae : a = e775s_u3 k := Fin.ext h
        rw [hae]
        exact ⟨insert (e775s_u3 k) (e775s_P't k s 2), List.mem_append_right _
          (List.mem_map.mpr ⟨2, List.mem_range'_1.mpr ⟨le_rfl, by omega⟩, rfl⟩),
          Finset.mem_insert_self _ _, hL3_all 2 (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩)⟩
  · have hL0 : (e775s_L0 k v).countP (fun X => decide (X ⊆ R)) + ∑ i ∈ F, v i + F.card =
        1 + (L + k) := by
      unfold e775s_L0
      rw [List.countP_append, e775s_countP_flatMap]
      have hhead : ([{e775s_u0 k}] : List (Finset (Fin (k + 4)))).countP
          (fun X => decide (X ⊆ R)) = 1 := by
        rw [List.countP_cons, List.countP_nil,
          decide_eq_true (Finset.singleton_subset_iff.mpr
            (hge_s _ (by dsimp only [e775s_u0]; omega)))]
        rfl
      have hmap : (List.range k).map (fun i =>
          (List.replicate (v i + 1) ({e775s_u0 k, e775s_mk k i} : Finset (Fin (k + 4)))).countP
            (fun X => decide (X ⊆ R))) =
          (List.range k).map (fun i => if i ∉ F then v i + 1 else 0) := by
        refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.mp hi
        rw [e775s_countP_replicate]
        have hiff : ({e775s_u0 k, e775s_mk k i} : Finset (Fin (k + 4))) ⊆ R ↔ i ∉ F := by
          constructor
          · intro hsub hiF
            exact (Finset.mem_sdiff.mp
              (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
              (Finset.mem_image_of_mem _ hiF)
          · intro hnot z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hge_s _ (by dsimp only [e775s_u0]; omega)
            · rw [Finset.mem_singleton.mp hz']
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              obtain ⟨j, hjF, hjeq⟩ := Finset.mem_image.mp hmem
              have hj' := Finset.mem_range.mp (hF_sub hjF)
              exact hnot (e775s_mk_inj (by omega) (by omega) hjeq ▸ hjF)
        by_cases hnot : i ∉ F
        · simp [hiff.mpr hnot, hnot]
        · simp [show ¬ ({e775s_u0 k, e775s_mk k i} : Finset (Fin (k + 4))) ⊆ R from
            fun h => hnot (hiff.mp h), hnot]
      rw [hhead, hmap, e775s_sum_map_range]
      have hF_k : F ⊆ Finset.range k := hF_sub.trans (Finset.range_mono (by omega))
      have hcomp : ∑ i ∈ Finset.range k, (if i ∉ F then v i + 1 else 0) +
          ∑ i ∈ F, (v i + 1) = L + k := by
        have h1 : ∑ i ∈ F, (v i + 1) =
            ∑ i ∈ Finset.range k, (if i ∈ F then v i + 1 else 0) := by
          rw [← Finset.sum_filter,
            show (Finset.range k).filter (· ∈ F) = F from by
              ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hF_k h]
        rw [h1, ← Finset.sum_add_distrib]
        have h2 : ∑ i ∈ Finset.range k,
            ((if i ∉ F then v i + 1 else 0) + (if i ∈ F then v i + 1 else 0)) =
            ∑ i ∈ Finset.range k, (v i + 1) :=
          Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ F <;> simp [h]
        rw [h2, Finset.sum_add_distrib, hv, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hcomp
      omega
    have hL1 : (e775s_L1 k h₁).countP (fun X => decide (X ⊆ R)) +
        (if hF : F.Nonempty then F.max' hF else 0) = h₁ - 1 := by
      unfold e775s_L1
      rw [e775s_countP_map]
      by_cases hF : F.Nonempty
      · rw [dif_pos hF]
        set j := F.max' hF
        have hj_lt : j < s := Finset.mem_range.mp (hF_sub (Finset.max'_mem F hF))
        have hcongr : (List.range' 2 (h₁ - 1)).countP
            (fun d => decide (insert (e775s_u1 k) (e775s_Rd k d) ⊆ R)) =
            (List.range' 2 (h₁ - 1)).countP (fun d => decide (j + 2 ≤ d)) := by
          refine List.countP_congr fun d hd => ?_
          have := List.mem_range'_1.mp hd
          simp only [decide_eq_true_eq, hRd_iff d (by omega) (by omega)]
          exact ⟨fun h => h j (Finset.max'_mem F hF),
            fun h i hi => le_trans (Nat.add_le_add_right (Finset.le_max' F i hi) 2) h⟩
        rw [hcongr, e775s_countP_range'_ge 2 (h₁ - 1) (j + 2) (by omega) (by omega)]
        omega
      · rw [dif_neg hF, e775s_countP_eq_length (fun d hd => by
          have := List.mem_range'_1.mp hd
          exact decide_eq_true ((hRd_iff d (by omega) (by omega)).mpr fun i hi =>
            absurd ⟨i, hi⟩ hF)), List.length_range']
        omega
    have hL2 : (e775s_L2 k s h₂).countP (fun X => decide (X ⊆ R)) = h₂ - 1 := by
      unfold e775s_L2
      rw [e775s_countP_map, e775s_countP_eq_length (fun t ht =>
        decide_eq_true (hL2_all t ht)), List.length_range']
    have hL3 : (e775s_L3 k s h₃).countP (fun X => decide (X ⊆ R)) = h₃ - 1 := by
      unfold e775s_L3
      rw [e775s_countP_map, e775s_countP_eq_length (fun t ht =>
        decide_eq_true (hL3_all t ht)), List.length_range']
    have hRc : R.card + F.card = k + 4 := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (F.image (e775s_mk k)))
      change R.card + (F.image (e775s_mk k)).card = (Finset.univ : Finset (Fin (k + 4))).card at hadd
      rw [Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injOn (fun a ha b hb =>
          e775s_mk_inj (by have := Finset.mem_range.mp (hF_sub ha); omega)
            (by have := Finset.mem_range.mp (hF_sub hb); omega))] at hadd
      exact hadd
    dsimp only [Tlist, e775s_Tlist]
    rw [List.countP_append, List.countP_append, List.countP_append, hL2, hL3]
    omega

private lemma e775s_assemble (n k s : ℕ) (hk : 70 ≤ k) (hs : 2 ≤ s) (h4s : 4 * s + 30 ≤ k)
    (h4k_lt : 4 * k < 2 ^ (s - 1)) (h2s_hi : 2 ^ (s - 1) ≤ 8 * k)
    (h2k_le : 2 ^ (k - 2) ≤ n) (hn_lt : n < 2 ^ (k - 1)) :
    ∃ G : SimpleGraph (Fin n), ∃ B : Finset ℕ,
      (∀ x ∈ B, ∃ S : Finset (Fin n),
        Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S ∧ S.card = x) ∧
      n ≤ B.card + k + 10 := by
  have hk_pow := e775s_pow_gt_k k (by omega)
  let m : ℕ := n - (k + 4)
  let h₁ : ℕ := k / 2 - 1
  let h₂ : ℕ := (k - s) / 2 - 1
  let h₃ : ℕ := (k - 2 * s - 8) / 2 - 1
  let c_aux : ℕ := (h₁ - 1) + (h₂ - 1) + (h₃ - 1)
  let L : ℕ := m - k - 1 - c_aux
  have hc_lt : c_aux < 2 * k := by dsimp only [c_aux, h₁, h₂, h₃]; omega
  have hm_eq : 1 + (L + k) + c_aux = m := by dsimp only [L, m, c_aux, h₁, h₂, h₃]; omega
  have hL_ge : 2 ^ (s - 1) ≤ L := by dsimp only [L, m]; omega
  have hL_lt : L < 2 ^ (k - 1) := by dsimp only [L, m]; omega
  obtain ⟨v, hv_sum, hv_cov, hv_low⟩ := e775s_v_exists k s L hs hL_ge hL_lt
  let Tlist := e775s_Tlist k s h₁ h₂ h₃ v
  have hTlen : Tlist.length = m := by
    rw [e775s_Tlist_length k s h₁ h₂ h₃ L v hv_sum]; exact hm_eq
  let T : Fin m → Finset (Fin (k + 4)) := fun b => Tlist[b.val]'(by omega)
  let e : Fin n ≃ Fin (k + 4) ⊕ Fin m :=
    (finCongr (show n = (k + 4) + m by dsimp only [m]; omega)).trans finSumFinEquiv.symm
  let G : SimpleGraph (Fin n) := (e775s_bipGraph T).comap e
  let B : Finset ℕ := (Finset.Icc 6 m).erase (k + 3)
  refine ⟨G, B, ?_, ?_⟩
  · intro x hx
    have hx_ne : x ≠ k + 3 := (Finset.mem_erase.mp hx).1
    have hx_icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2
    by_cases hc1 : x ≤ h₁ + 4
    · have ⟨hcov, hsz⟩ := e775s_case1 (k := k) (s := s) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
        (d := x - 4) (v := v) (by dsimp only [h₁]; omega) (by omega) (by omega)
      obtain ⟨S, hSmax, hScard⟩ := e775s_realize_comap Tlist hTlen e _ hcov
      exact ⟨S, hSmax, by rw [hScard, hsz]; omega⟩
    · by_cases hc2 : x ≤ k - s - 6
      · have ⟨hcov, hsz⟩ := e775s_case2 (k := k) (s := s) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
          (t := k - s - 4 - x) (v := v) (by dsimp only [h₃]; omega) (by omega)
          (by dsimp only [h₁, h₃] at hc1 ⊢; omega)
        obtain ⟨S, hSmax, hScard⟩ := e775s_realize_comap Tlist hTlen e _ hcov
        exact ⟨S, hSmax, by rw [hScard, hsz]; omega⟩
      · by_cases hc3 : x ≤ k + 2
        · have ⟨hcov, hsz⟩ := e775s_case3 (k := k) (s := s) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
            (t := k + 4 - x) (v := v) (by dsimp only [h₂]; omega) (by omega)
            (by dsimp only [h₂]; omega)
          obtain ⟨S, hSmax, hScard⟩ := e775s_realize_comap Tlist hTlen e _ hcov
          exact ⟨S, hSmax, by rw [hScard, hsz]; omega⟩
        · by_cases hc4 : x ≤ k + 4 + L
          · obtain ⟨I, hI_sub, hI_sum⟩ := hv_cov (x - (k + 4)) (by omega)
            have ⟨hcov, hsz⟩ := e775s_case4 (k := k) (s := s) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
              (v := v) hI_sub
            obtain ⟨S, hSmax, hScard⟩ := e775s_realize_comap Tlist hTlen e _ hcov
            exact ⟨S, hSmax, by rw [hScard, hsz, hI_sum]; omega⟩
          · have hy_le : m - x ≤ 2 ^ (s - 1) + (s - 1) := by omega
            have hF_ex : ∃ F ⊆ Finset.range s,
                ∑ i ∈ F, v i + (if hF : F.Nonempty then F.max' hF else 0) = m - x := by
              rcases Nat.eq_zero_or_pos (m - x) with hy0 | hy1
              · exact ⟨∅, Finset.empty_subset _, by simp [hy0]⟩
              · obtain ⟨F, hF_sub, hF_ne, hsum⟩ :=
                  e775s_subset_sum_max_b s (by omega) (m - x) hy1 hy_le
                refine ⟨F, hF_sub, ?_⟩
                rw [dif_pos hF_ne, ← hsum]
                congr 1
                exact Finset.sum_congr rfl fun i hi => hv_low i (Finset.mem_range.mp (hF_sub hi))
            obtain ⟨F, hF_sub, hF_eq⟩ := hF_ex
            have ⟨hcov, hsz⟩ := e775s_case5 (k := k) (s := s) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
              (L := L) (m := m) (v := v)
              (by dsimp only [h₁]; omega) (by dsimp only [h₁]; omega)
              (by dsimp only [h₂]; omega) (by dsimp only [h₂]; omega)
              (by dsimp only [h₃]; omega) (by dsimp only [h₃]; omega)
              hv_sum hm_eq hF_sub
            obtain ⟨S, hSmax, hScard⟩ := e775s_realize_comap Tlist hTlen e _ hcov
            rw [hF_eq] at hsz
            have hSsum : S.card + (m - x) = m := by rw [hScard]; exact hsz
            exact ⟨S, hSmax, by omega⟩
  · have hmem : k + 3 ∈ Finset.Icc 6 m := Finset.mem_Icc.mpr ⟨by omega, by dsimp only [m]; omega⟩
    have hBc : B.card = m - 6 := by
      dsimp only [B]
      rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
      dsimp only [m]
      omega
    dsimp only [m] at hBc
    omega

private lemma e775s_large (n : ℕ) (hn : 2 ^ 68 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ B : Finset ℕ,
      (∀ x ∈ B, ∃ S : Finset (Fin n),
        Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S ∧ S.card = x) ∧
      (n : ℝ) - Real.logb 2 (n : ℝ) - (2 : ℝ) ^ 68 ≤ (B.card : ℝ) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog_ge : 68 ≤ Nat.log 2 n :=
    calc 68 = Nat.log 2 (2 ^ 68) := (Nat.log_pow (by decide) 68).symm
      _ ≤ Nat.log 2 n := Nat.log_mono_right hn
  let k : ℕ := Nat.log 2 n + 2
  have hk_ge : 70 ≤ k := by dsimp only [k]; omega
  have h2k_le : 2 ^ (k - 2) ≤ n := by
    rw [show k - 2 = Nat.log 2 n by dsimp only [k]; omega]
    exact Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (k - 1) := by
    rw [show k - 1 = Nat.log 2 n + 1 by dsimp only [k]; omega]
    exact Nat.lt_pow_succ_log_self (by decide) n
  let s : ℕ := Nat.log 2 (4 * k) + 2
  have hs_ge : 2 ≤ s := by dsimp only [s]; omega
  have h2s_le : 2 ^ (s - 2) ≤ 4 * k := by
    rw [show s - 2 = Nat.log 2 (4 * k) by dsimp only [s]; omega]
    exact Nat.pow_log_le_self 2 (by omega)
  have h4k_lt : 4 * k < 2 ^ (s - 1) := by
    rw [show s - 1 = Nat.log 2 (4 * k) + 1 by dsimp only [s]; omega]
    exact Nat.lt_pow_succ_log_self (by decide) (4 * k)
  have h2s_hi : 2 ^ (s - 1) ≤ 8 * k := by
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']; omega
  have h4s : 4 * s + 30 ≤ k := by
    by_cases hs10 : s ≤ 10
    · omega
    · have := e775s_pow_gt_s s (by omega); omega
  obtain ⟨G, B, hB, hcard⟩ := e775s_assemble n k s hk_ge hs_ge h4s h4k_lt h2s_hi h2k_le hn_lt
  refine ⟨G, B, hB, ?_⟩
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have hreal : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
    calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 n) :=
          (Real.log_pow 2 _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hreal
  have hnat : n ≤ B.card + Nat.log 2 n + 12 := by dsimp only [k] at hcard; omega
  have hR : (n : ℝ) ≤ (B.card : ℝ) + (Nat.log 2 n : ℝ) + 12 := by exact_mod_cast hnat
  have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ 68 := by norm_num
  linarith

theorem erdos_775.variants.spencer :
    ∃ C : ℝ, ∀ n : ℕ, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) - Real.logb 2 (n : ℝ) - C ≤ ((SimpleGraph.cliqueSizes G).ncard : ℝ) :=
  ⟨(2 : ℝ) ^ 68, fun n =>
    if hn : 2 ^ 68 ≤ n then
      let ⟨G, B, hB, hle⟩ := e775s_large n hn
      ⟨G, le_trans hle (Nat.cast_le.mpr (e775s_ncard_ge_of_subset G B hB))⟩
    else
      ⟨⊥, by
        have hlt : (n : ℝ) < (2 : ℝ) ^ 68 := by exact_mod_cast Nat.lt_of_not_ge hn
        have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
          rcases Nat.eq_zero_or_pos n with rfl | hp
          · simp [Real.logb]
          · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp))
              (Real.log_nonneg (by norm_num))
        linarith [Nat.cast_nonneg (α := ℝ) (SimpleGraph.cliqueSizes (⊥ : SimpleGraph (Fin n))).ncard]⟩⟩

end OpenProofs.Erdos775
