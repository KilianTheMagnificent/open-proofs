import FormalConjectures.ErdosProblems.«629»
import OpenProofs.Results.Erdos.P629_erdos_629_variants_property_b

/-!
# `Erdos629.erdos_629.variants.ert_bounds`

Upstream: `Erdos629.erdos_629.variants.ert_bounds` (category research solved), `FormalConjectures/ErdosProblems/629.lean` line 75.
Proof idea: Erdős–Rubin–Taylor bounds `2^(k-1) < n(k) < k^2 * 2^(k+2)` for all `k ≥ 1`. For
`k = 1`, `K_2` gives `n(1) ≤ 2 < 8` while edgeless graphs on `≤ 1` vertex are `1`-choosable, so
`1 < n(1)`. For `k ≥ 2`, via `OpenProofs.Erdos629.erdos_629.variants.property_b`
(`m(k) ≤ n(k) ≤ 2 m(k)`), we prove `2^(k-1) < m(k) < k^2 * 2^(k+1)`:
1. Lower bound: among `2^v` 2-colorings of `Fin v`, each `k`-edge is monochromatic in at most
   `2 * 2^(v-k)` colorings; when `|H| = 2^(k-1) ≥ 2`, two distinct edges both contain the all-0
   coloring in their bad sets, making the union bound strictly less than `2^v`.
2. Upper bound (Erdős 1963): take `v = 2 r` with `r = k^2` and `M = k^2 * 2^(k+1) - 1`. Under any
   2-coloring of `Fin (2 r)`, pigeonhole gives a color class of size `≥ r`, hence at least
   `C(r, k)` monochromatic `k`-sets. Counting `M`-tuples of `k`-sets, a non-2-colorable family of
   `≤ M` edges exists once `2^(2r) * (1 - p)^M < 1` (`p = C(r, k) / C(2r, k)`). Using
   `1 - p ≤ exp(-p)` and `C(2r, k) / (2^k C(r, k)) = ∏_{i<k} (1 + i / (2r - 2i)) ≤ exp(1/4)`
   with `log 2 * exp(1/4) < 0.7 * 1.3 = 0.91 < 31 / 32` handles every `k ≥ 2` uniformly.
-/

open Filter SimpleGraph
open Erdos629

namespace OpenProofs.Erdos629

private lemma erdos629_card_bad_const {v : ℕ} (e : Finset (Fin v)) (b : Fin 2) :
    (Finset.univ.filter fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = b).card * 2 ^ e.card = 2 ^ v := by
  let bad := Finset.univ.filter fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = b
  let eqv : {c : Fin v → Fin 2 // c ∈ bad} ≃ ({x : Fin v // x ∉ e} → Fin 2) :=
    { toFun := fun c x => c.1 x.1
      invFun := fun g =>
        ⟨fun x => if h : x ∈ e then b else g ⟨x, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => dif_pos hx⟩⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext x
        change (if h : x ∈ e then b else c.1 x) = c.1 x
        by_cases h : x ∈ e
        · rw [dif_pos h]
          exact ((Finset.mem_filter.mp c.2).2 x h).symm
        · rw [dif_neg h]
      right_inv := fun g => by
        funext x
        exact dif_neg x.2 }
  have hcard : bad.card = 2 ^ eᶜ.card := by
    rw [← Fintype.card_coe bad, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [← Fintype.card_coe eᶜ]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  change bad.card * 2 ^ e.card = 2 ^ v
  rw [hcard, ← pow_add, Finset.card_compl_add_card, Fintype.card_fin]

private lemma erdos629_two_colorable_of_card_le {k v : ℕ} (hk : 2 ≤ k)
    (H : Finset (Finset (Fin v))) (hunif : H.IsUniform k) (hcard : H.card ≤ 2 ^ (k - 1)) :
    H.HypergraphColorable 2 := by
  let bad : Finset (Fin v) → Finset (Fin v → Fin 2) := fun e =>
    (Finset.univ.filter fun c => ∀ x ∈ e, c x = 0) ∪
      (Finset.univ.filter fun c => ∀ x ∈ e, c x = 1)
  have hbad_le : ∀ e ∈ H, (bad e).card * 2 ^ k ≤ 2 * 2 ^ v := fun e he => by
    have hek : e.card = k := hunif e he
    calc (bad e).card * 2 ^ k
        ≤ ((Finset.univ.filter fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = 0).card +
            (Finset.univ.filter fun c : Fin v → Fin 2 => ∀ x ∈ e, c x = 1).card) * 2 ^ e.card := by
          rw [hek]; exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
      _ = 2 ^ v + 2 ^ v := by
          rw [Nat.add_mul, erdos629_card_bad_const e 0, erdos629_card_bad_const e 1]
      _ = 2 * 2 ^ v := by ring
  have hsum_le : (∑ e ∈ H, (bad e).card) * 2 ^ k ≤ H.card * (2 * 2 ^ v) := by
    rw [Finset.sum_mul]
    calc ∑ e ∈ H, (bad e).card * 2 ^ k
        ≤ ∑ _e ∈ H, (2 * 2 ^ v) := Finset.sum_le_sum fun e he => hbad_le e he
      _ = H.card * (2 * 2 ^ v) := by rw [Finset.sum_const, smul_eq_mul]
  have hpow_eq : 2 ^ (k - 1) * (2 * 2 ^ v) = 2 ^ v * 2 ^ k := by
    have h2k : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    calc 2 ^ (k - 1) * (2 * 2 ^ v) = (2 ^ (k - 1) * 2) * 2 ^ v := by ring
      _ = 2 ^ k * 2 ^ v := by rw [h2k]
      _ = 2 ^ v * 2 ^ k := Nat.mul_comm _ _
  have hlt_mul : (H.biUnion bad).card * 2 ^ k < 2 ^ v * 2 ^ k := by
    rcases lt_or_eq_of_le hcard with hlt | heq
    · calc (H.biUnion bad).card * 2 ^ k
          ≤ (∑ e ∈ H, (bad e).card) * 2 ^ k := Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ ≤ H.card * (2 * 2 ^ v) := hsum_le
        _ < 2 ^ (k - 1) * (2 * 2 ^ v) := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 2 ^ v * 2 ^ k := hpow_eq
    · have h2le : 2 ≤ H.card := by
        rw [heq]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k - 1 by omega)
        simpa only [pow_one] using this
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
      let c₀ : Fin v → Fin 2 := fun _ => 0
      have hc₀1 : c₀ ∈ bad e₁ :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
      have hc₀2 : c₀ ∈ bad e₂ :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
      have hinter_pos : 1 ≤ (bad e₁ ∩ bad e₂).card :=
        Finset.card_pos.mpr ⟨c₀, Finset.mem_inter.mpr ⟨hc₀1, hc₀2⟩⟩
      have hpair_lt : (bad e₁ ∪ bad e₂).card < (bad e₁).card + (bad e₂).card := by
        have := Finset.card_union_add_card_inter (bad e₁) (bad e₂)
        omega
      let H' : Finset (Finset (Fin v)) := (H.erase e₁).erase e₂
      have hsub : H.biUnion bad ⊆ (bad e₁ ∪ bad e₂) ∪ H'.biUnion bad := by
        intro c hc
        obtain ⟨e, heH, hce⟩ := Finset.mem_biUnion.mp hc
        by_cases h1 : e = e₁
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h1 ▸ hce))
        · by_cases h2 : e = e₂
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (h2 ▸ hce))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨e, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, heH⟩⟩, hce⟩)
      have hsum_split : (bad e₁).card + (bad e₂).card + ∑ e ∈ H', (bad e).card =
          ∑ e ∈ H, (bad e).card := by
        have h1 := Finset.add_sum_erase (H.erase e₁) (fun e => (bad e).card)
          (Finset.mem_erase.mpr ⟨hne.symm, he₂⟩)
        have h2 := Finset.add_sum_erase H (fun e => (bad e).card) he₁
        dsimp only [H']
        omega
      have hstrict : (H.biUnion bad).card < ∑ e ∈ H, (bad e).card := by
        have h1 : (H.biUnion bad).card ≤ (bad e₁ ∪ bad e₂).card + (H'.biUnion bad).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : (H'.biUnion bad).card ≤ ∑ e ∈ H', (bad e).card := Finset.card_biUnion_le
        omega
      calc (H.biUnion bad).card * 2 ^ k
          < (∑ e ∈ H, (bad e).card) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hstrict (by positivity)
        _ ≤ H.card * (2 * 2 ^ v) := hsum_le
        _ = 2 ^ v * 2 ^ k := by rw [heq, hpow_eq]
  have hlt : (H.biUnion bad).card < (Finset.univ : Finset (Fin v → Fin 2)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hex : ∃ c : Fin v → Fin 2, c ∉ H.biUnion bad := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hlt (Finset.card_le_card fun c _ => hall c)
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, fun e he => ?_⟩
  have hnot0 : ¬ ∀ x ∈ e, c x = 0 := fun h0 =>
    hc (Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)⟩)
  have hnot1 : ¬ ∀ x ∈ e, c x = 1 := fun h1 =>
    hc (Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)⟩)
  push Not at hnot0 hnot1
  obtain ⟨x, hx, hx0⟩ := hnot0
  obtain ⟨y, hy, hy1⟩ := hnot1
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hcx : c x = 1 := (hfin2 (c x)).resolve_left hx0
  have hcy : c y = 0 := (hfin2 (c y)).resolve_right hy1
  exact ⟨x, hx, y, hy, by rw [hcx, hcy]; decide⟩

private lemma erdos629_fact_mul_choose (n k : ℕ) :
    k.factorial * n.choose k = ∏ i ∈ Finset.range k, (n - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have h := Nat.choose_succ_right_eq n k
    calc (k + 1) * k.factorial * n.choose (k + 1)
        = k.factorial * (n.choose (k + 1) * (k + 1)) := by ring
      _ = k.factorial * (n.choose k * (n - k)) := by rw [h]
      _ = k.factorial * n.choose k * (n - k) := by ring

private lemma erdos629_two_mul_sum_range (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma erdos629_choose_ratio_bound {k : ℕ} (hk : 2 ≤ k) :
    (((2 * k ^ 2).choose k : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k * Real.exp (1 / 4) * (((k ^ 2).choose k : ℕ) : ℝ) := by
  set r : ℕ := k ^ 2
  have hkr : k ≤ r := by dsimp only [r]; nlinarith
  have hnum : (k.factorial : ℝ) * ((2 * r).choose k : ℝ) =
      ∏ i ∈ Finset.range k, (2 * (r : ℝ) - (i : ℝ)) := by
    have hnat := erdos629_fact_mul_choose (2 * r) k
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hc
    rw [hc]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ 2 * r)]
    push_cast
    rfl
  have hden : (2 : ℝ) ^ k * ((k.factorial : ℝ) * (r.choose k : ℝ)) =
      ∏ i ∈ Finset.range k, (2 * (r : ℝ) - 2 * (i : ℝ)) := by
    have hnat := erdos629_fact_mul_choose r k
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hc
    rw [hc]
    have h2 : (2 : ℝ) ^ k = ∏ _i ∈ Finset.range k, (2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ r)]
    ring
  have hprod_le : ∏ i ∈ Finset.range k, (2 * (r : ℝ) - (i : ℝ)) ≤
      ∏ i ∈ Finset.range k,
        ((2 * (r : ℝ) - 2 * (i : ℝ)) *
          Real.exp ((i : ℝ) / (2 * (r : ℝ) - 2 * (i : ℝ)))) := by
    refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
    · have hik : i < k := Finset.mem_range.mp hi
      have : (i : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    · have hik : i < k := Finset.mem_range.mp hi
      have hd_pos : 0 < 2 * (r : ℝ) - 2 * (i : ℝ) := by
        have : (i : ℝ) < (r : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hterm : 2 * (r : ℝ) - (i : ℝ) =
          (2 * (r : ℝ) - 2 * (i : ℝ)) * (1 + (i : ℝ) / (2 * (r : ℝ) - 2 * (i : ℝ))) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hd_pos.ne']
        ring
      rw [hterm]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp ((i : ℝ) / (2 * (r : ℝ) - 2 * (i : ℝ)))])
        hd_pos.le
  have hsum_le : ∑ i ∈ Finset.range k, (i : ℝ) / (2 * (r : ℝ) - 2 * (i : ℝ)) ≤ 1 / 4 := by
    have hD_pos : 0 < (r : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr
      linarith
    have hstep : ∀ i ∈ Finset.range k,
        (i : ℝ) / (2 * (r : ℝ) - 2 * (i : ℝ)) ≤ (i : ℝ) / (2 * ((r : ℝ) - (k : ℝ) + 1)) := by
      intro i hi
      have hik : i + 1 ≤ k := Finset.mem_range.mp hi
      have hikR : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hik
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) (by linarith) (by linarith)
    have htri : ∑ i ∈ Finset.range k, (i : ℝ) = ((r : ℝ) - (k : ℝ)) / 2 := by
      have hnat := erdos629_two_mul_sum_range k
      have hc := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hc
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hc
      have hrk : (r : ℝ) = (k : ℝ) * (k : ℝ) := by dsimp only [r]; push_cast; ring
      linarith
    calc ∑ i ∈ Finset.range k, (i : ℝ) / (2 * (r : ℝ) - 2 * (i : ℝ))
        ≤ ∑ i ∈ Finset.range k, (i : ℝ) / (2 * ((r : ℝ) - (k : ℝ) + 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ i ∈ Finset.range k, (i : ℝ)) / (2 * ((r : ℝ) - (k : ℝ) + 1)) := by
          rw [← Finset.sum_div]
      _ = (((r : ℝ) - (k : ℝ)) / 2) / (2 * ((r : ℝ) - (k : ℝ) + 1)) := by rw [htri]
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (by linarith : 0 < 2 * ((r : ℝ) - (k : ℝ) + 1))]
          linarith
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← hnum, ← hden] at hprod_le
  have hden_nn : 0 ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * (r.choose k : ℝ)) := by positivity
  have hexp_le : Real.exp (∑ i ∈ Finset.range k, (i : ℝ) / (2 * (r : ℝ) - 2 * (i : ℝ))) ≤
      Real.exp (1 / 4) := Real.exp_le_exp.mpr hsum_le
  have hcomb : (k.factorial : ℝ) * ((2 * r).choose k : ℝ) ≤
      (k.factorial : ℝ) * ((2 : ℝ) ^ k * Real.exp (1 / 4) * (r.choose k : ℝ)) := by
    have h1 := hprod_le.trans (mul_le_mul_of_nonneg_left hexp_le hden_nn)
    linarith [show (2 : ℝ) ^ k * ((k.factorial : ℝ) * (r.choose k : ℝ)) * Real.exp (1 / 4) =
      (k.factorial : ℝ) * ((2 : ℝ) ^ k * Real.exp (1 / 4) * (r.choose k : ℝ)) by ring]
  exact le_of_mul_le_mul_left hcomb hfact_pos

private lemma erdos629_exists_non_two_colorable_small {k : ℕ} (hk : 2 ≤ k) :
    ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
      H.IsUniform k ∧ ¬ H.HypergraphColorable 2 ∧ H.card < k ^ 2 * 2 ^ (k + 1) := by
  classical
  set r : ℕ := k ^ 2
  set v : ℕ := 2 * r
  have hbig32 : 32 ≤ r * 2 ^ (k + 1) := by
    have hr4 : 4 ≤ r := by dsimp only [r]; nlinarith
    have h2_8 : 8 ≤ 2 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k + 1 by omega)
      simpa only [show 2 ^ 3 = 8 by decide] using this
    exact Nat.mul_le_mul hr4 h2_8
  set M : ℕ := r * 2 ^ (k + 1) - 1
  let E := {e : Finset (Fin v) // e.card = k}
  have hE_card : Fintype.card E = v.choose k := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have hkr : k ≤ r := by dsimp only [r]; nlinarith
  have hr_le_2r : r.choose k ≤ v.choose k := by
    have hsub : (Finset.univ.filter fun x : Fin v => x.1 < r).card = r := by
      refine Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by rw [Finset.card_univ, Fintype.card_fin])
      · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin r => z.1) h)
      · intro y _
        exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, Fin.ext rfl⟩
    let S := Finset.univ.filter fun x : Fin v => x.1 < r
    calc r.choose k = (S.powersetCard k).card := by rw [Finset.card_powersetCard, hsub]
      _ ≤ ((Finset.univ : Finset (Fin v)).powersetCard k).card :=
          Finset.card_le_card (Finset.powersetCard_mono (Finset.subset_univ S))
      _ = v.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let goodE : (Fin v → Fin 2) → Finset E := fun c =>
    Finset.univ.filter fun e => ∃ x ∈ e.1, ∃ y ∈ e.1, c x ≠ c y
  have hgood_le : ∀ c : Fin v → Fin 2, (goodE c).card ≤ v.choose k - r.choose k := by
    intro c
    let A : Finset (Fin v) := Finset.univ.filter fun x => c x = 0
    let B : Finset (Fin v) := Finset.univ.filter fun x => c x = 1
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact absurd (((Finset.mem_filter.mp hxA).2).symm.trans (Finset.mem_filter.mp hxB).2)
        (by decide)
    have hunionAB : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (show ∀ z : Fin 2, z = 0 ∨ z = 1 by decide) (c x)
    have hsumAB : A.card + B.card = 2 * r := by
      rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, Finset.card_univ, Fintype.card_fin]
    have hmono_ex : ∃ (S : Finset (Fin v)) (b : Fin 2), S.card = r ∧ ∀ x ∈ S, c x = b := by
      rcases (show r ≤ A.card ∨ r ≤ B.card by omega) with hA | hB
      · obtain ⟨S, hSA, hSc⟩ := Finset.exists_subset_card_eq hA
        exact ⟨S, 0, hSc, fun x hx => (Finset.mem_filter.mp (hSA hx)).2⟩
      · obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq hB
        exact ⟨S, 1, hSc, fun x hx => (Finset.mem_filter.mp (hSB hx)).2⟩
    obtain ⟨S, b, hSc, hSb⟩ := hmono_ex
    let mono : Finset E := Finset.univ.filter fun e => e.1 ⊆ S
    have hmono_card : mono.card = r.choose k := by
      have hbij : mono.card = (S.powersetCard k).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he; exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro s hs
          obtain ⟨hsS, hsk⟩ := Finset.mem_powersetCard.mp hs
          exact ⟨⟨s, hsk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩, rfl⟩
      rw [hbij, Finset.card_powersetCard, hSc]
    have hdisj : Disjoint (goodE c) mono := by
      rw [Finset.disjoint_left]
      intro e heg hem
      obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp heg).2
      have heS := (Finset.mem_filter.mp hem).2
      exact hxy ((hSb x (heS hx)).trans (hSb y (heS hy)).symm)
    have hle : (goodE c).card + mono.card ≤ (Finset.univ : Finset E).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.subset_univ _)
    rw [hmono_card, Finset.card_univ, hE_card] at hle
    omega
  let okTuples : (Fin v → Fin 2) → Finset (Fin M → E) := fun c =>
    Finset.univ.filter fun f => ∀ i : Fin M, f i ∈ goodE c
  have hok_card : ∀ c : Fin v → Fin 2, (okTuples c).card = (goodE c).card ^ M := fun c => by
    let eqv : {f : Fin M → E // f ∈ okTuples c} ≃ (Fin M → {e : E // e ∈ goodE c}) :=
      { toFun := fun f i => ⟨f.1 i, (Finset.mem_filter.mp f.2).2 i⟩
        invFun := fun g =>
          ⟨fun i => (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe (okTuples c), Fintype.card_congr eqv, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin]
  have hcount_lt : 2 ^ v * (v.choose k - r.choose k) ^ M < v.choose k ^ M := by
    have hv_pos : (0 : ℝ) < (v.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k ≤ v by omega)
    let p : ℝ := (r.choose k : ℝ) / (v.choose k : ℝ)
    have hp_le1 : p ≤ 1 := by
      dsimp only [p]
      rw [div_le_one hv_pos]
      exact Nat.cast_le.mpr hr_le_2r
    have hexp_quarter_lt : Real.exp (1 / 4 : ℝ) < 1.3 := by
      by_contra hge
      push Not at hge
      have h4 : (1.3 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hge 4
      have hexp4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.exp_one_lt_d9]
    have hratio : 1 ≤ (2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ) * p := by
      have hr := erdos629_choose_ratio_bound hk
      dsimp only [p]
      have hmul : (2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ) * ((r.choose k : ℝ) / (v.choose k : ℝ)) =
          ((2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ) * (r.choose k : ℝ)) / (v.choose k : ℝ) := by ring
      rw [hmul, one_le_div hv_pos]
      exact hr
    have hMp : (v : ℝ) * Real.log 2 < (M : ℝ) * p := by
      have h31 : 31 * ((r : ℝ) * (2 : ℝ) ^ (k + 1)) ≤ 32 * (M : ℝ) := by
        have hnat : 31 * (r * 2 ^ (k + 1)) ≤ 32 * M := by dsimp only [M]; omega
        have hc := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hc
        exact hc
      have hlog_exp : Real.log 2 * Real.exp (1 / 4 : ℝ) < 31 / 32 := by
        have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hexp_nn : 0 ≤ Real.exp (1 / 4 : ℝ) := (Real.exp_pos _).le
        have hlog_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
        nlinarith
      have hK_pos : 0 < (r : ℝ) * (2 : ℝ) ^ (k + 1) := by
        have : 0 < r := by dsimp only [r]; nlinarith
        positivity
      have hfactor_pos : 0 < (2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ) := by positivity
      have h1 : ((v : ℝ) * Real.log 2) * ((2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ)) =
          (Real.log 2 * Real.exp (1 / 4 : ℝ)) * ((r : ℝ) * (2 : ℝ) ^ (k + 1)) := by
        have hvR : (v : ℝ) = 2 * (r : ℝ) := by dsimp only [v]; push_cast; rfl
        rw [hvR, pow_succ]
        ring
      have h2 : (Real.log 2 * Real.exp (1 / 4 : ℝ)) * ((r : ℝ) * (2 : ℝ) ^ (k + 1)) <
          (31 / 32 : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (k + 1)) :=
        mul_lt_mul_of_pos_right hlog_exp hK_pos
      have h3 : (M : ℝ) ≤ ((M : ℝ) * p) * ((2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg M)
        linarith [show (M : ℝ) * ((2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ) * p) =
          ((M : ℝ) * p) * ((2 : ℝ) ^ k * Real.exp (1 / 4 : ℝ)) by ring]
      exact lt_of_mul_lt_mul_right (by linarith) hfactor_pos.le
    have hprob : (2 : ℝ) ^ v * (1 - p) ^ M < 1 := by
      have h1p : (1 - p) ^ M ≤ Real.exp (-((M : ℝ) * p)) := by
        calc (1 - p) ^ M
            ≤ (Real.exp (-p)) ^ M :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) M
          _ = Real.exp ((M : ℝ) * (-p)) := (Real.exp_nat_mul (-p) M).symm
          _ = Real.exp (-((M : ℝ) * p)) := by congr 1; ring
      have h2v : (2 : ℝ) ^ v = Real.exp ((v : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      calc (2 : ℝ) ^ v * (1 - p) ^ M
          ≤ Real.exp ((v : ℝ) * Real.log 2) * Real.exp (-((M : ℝ) * p)) := by
            rw [← h2v]; exact mul_le_mul_of_nonneg_left h1p (by positivity)
        _ = Real.exp ((v : ℝ) * Real.log 2 - (M : ℝ) * p) := by
            rw [← Real.exp_add, sub_eq_add_neg]
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hsub_eq : ((v.choose k - r.choose k : ℕ) : ℝ) = (1 - p) * (v.choose k : ℝ) := by
      rw [Nat.cast_sub hr_le_2r]
      dsimp only [p]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne']
    have hreal : (2 : ℝ) ^ v * ((v.choose k - r.choose k : ℕ) : ℝ) ^ M <
        (v.choose k : ℝ) ^ M := by
      rw [hsub_eq, mul_pow, ← mul_assoc]
      calc ((2 : ℝ) ^ v * (1 - p) ^ M) * (v.choose k : ℝ) ^ M
          < 1 * (v.choose k : ℝ) ^ M := mul_lt_mul_of_pos_right hprob (by positivity)
        _ = (v.choose k : ℝ) ^ M := one_mul _
    rw [← @Nat.cast_lt ℝ]
    push_cast
    exact hreal
  have hunion_lt : (Finset.univ.biUnion okTuples).card <
      (Finset.univ : Finset (Fin M → E)).card := by
    calc (Finset.univ.biUnion okTuples).card
        ≤ ∑ c : Fin v → Fin 2, (okTuples c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Fin v → Fin 2, (v.choose k - r.choose k) ^ M :=
          Finset.sum_le_sum fun c _ => by
            rw [hok_card c]; exact Nat.pow_le_pow_left (hgood_le c) M
      _ = 2 ^ v * (v.choose k - r.choose k) ^ M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
      _ < v.choose k ^ M := hcount_lt
      _ = (Finset.univ : Finset (Fin M → E)).card := by
          rw [Finset.card_univ, Fintype.card_fun, hE_card, Fintype.card_fin]
  have hex : ∃ f : Fin M → E, f ∉ Finset.univ.biUnion okTuples := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hunion_lt (Finset.card_le_card fun f _ => hall f)
  obtain ⟨f, hf⟩ := hex
  let H : Finset (Finset (Fin v)) := Finset.univ.image fun i : Fin M => (f i).1
  refine ⟨v, H, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact (f i).2
  · rintro ⟨c, hc⟩
    apply hf
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun i =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hc (f i).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩⟩⟩
  · calc H.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := by rw [Finset.card_univ, Fintype.card_fin]
      _ < k ^ 2 * 2 ^ (k + 1) := by dsimp only [M, r] at *; omega

theorem erdos_629.variants.ert_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k - 1) < n k ∧ n k < k ^ 2 * 2 ^ (k + 2) := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · have hK2 : ∃ G : SimpleGraph (Fin 2), G.Colorable 2 ∧ 1 < G.listChromaticNumber := by
      refine ⟨completeGraph (Fin 2), ⟨Coloring.mk id fun h => h⟩, ?_⟩
      apply OpenProofs.Erdos629.erdos629_lt_listChromaticNumber_of_not_choosable
      intro hch
      obtain ⟨C, hC⟩ := hch (fun _ => {0}) (fun _ => Finset.card_singleton 0)
      have h0 : C 0 = 0 := Finset.mem_singleton.mp (hC 0)
      have h1 : C 1 = 0 := Finset.mem_singleton.mp (hC 1)
      exact C.valid (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)
    have hup : n 1 ≤ 2 := by
      obtain ⟨G, hbip, hlt⟩ := hK2
      exact _root_.Erdos629.n_le G hbip hlt
    have hlow : 2 ≤ n 1 := by
      unfold _root_.Erdos629.n
      refine le_csInf ⟨2, hK2⟩ fun m hm => ?_
      by_contra hlt
      obtain ⟨G, _, hklt⟩ := hm
      have hch1 : G.IsKChoosable 1 := by
        intro L hL
        refine ⟨Coloring.mk (fun v => (Finset.card_pos.mp (by rw [hL v]; decide)).choose)
          fun {u v} hadj _ => G.ne_of_adj hadj (Fin.ext (by omega)),
          fun v => (Finset.card_pos.mp (by rw [hL v]; decide)).choose_spec⟩
      exact not_lt_of_ge (Nat.sInf_le hch1) hklt
    omega
  · obtain ⟨hpb_lo, hpb_hi⟩ := OpenProofs.Erdos629.erdos_629.variants.property_b k hk2
    have hm_lo : 2 ^ (k - 1) < (Hypergraph.minChromaticEdges k 3).toNat := by
      obtain ⟨v, H, hHu, hHchr, hHcard⟩ :=
        OpenProofs.Erdos629.erdos629_exists_witness_minChromaticEdges hk2
      by_contra hle
      exact hHchr.2 2 (by decide)
        (erdos629_two_colorable_of_card_le hk2 H hHu (by omega))
    have hm_hi : (Hypergraph.minChromaticEdges k 3).toNat < k ^ 2 * 2 ^ (k + 1) := by
      obtain ⟨v, H, hHu, hHnot2, hHcard⟩ := erdos629_exists_non_two_colorable_small hk2
      exact lt_of_le_of_lt
        (OpenProofs.Erdos629.erdos629_minChromaticEdges_toNat_le_of_not_two hk2 hHu hHnot2)
        hHcard
    have hmul2 : 2 * (k ^ 2 * 2 ^ (k + 1)) = k ^ 2 * 2 ^ (k + 2) := by
      rw [pow_succ 2 (k + 1)]; ring
    omega

end OpenProofs.Erdos629
