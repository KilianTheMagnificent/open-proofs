import FormalConjectures.ErdosProblems.«834»

/-!
# `Erdos834.erdos_834.parts.i`

Upstream: `Erdos834.erdos_834.parts.i` (category research solved),
`FormalConjectures/ErdosProblems/834.lean` line 44 ([Li25]).
Proof idea: Suppose `H` is a 3-uniform hypergraph on `Fin n` with no 2-transversal such that
every `H.erase e` admits a 2-transversal `T e` (`|T e| ≤ 2`) and every vertex has degree `≥ 7`.
Since `H` has no 2-transversal, `e` and `T e` are disjoint, whereas for distinct `e, f ∈ H`,
`e` intersects `T f`. We prove the weighted LYM form of Bollobás's Two-Families Theorem
`∑ i ∈ I, 1 / C(|A i| + |B i|, |A i|) ≤ 1` by induction on `|U|` (averaging over single-vertex
deletions `I_x = {i ∈ I | x ∉ B i}`, `A'_i = (A i).erase x`). Since `|e| = 3` and `|T e| ≤ 2`,
`C(|e| + |T e|, |e|) ≤ C(5, 3) = 10`, yielding `|H| ≤ 10`. Double counting vertex-edge
incidences gives `7 * n ≤ ∑ v, deg(v) = 3 * |H| ≤ 30`, so `n ≤ 4`. For `n = 0`, `∅` is a
2-transversal; for `1 ≤ n ≤ 4`, `7 ≤ deg(0) ≤ |H| ≤ C(n, 3) ≤ 4`, contradiction.
-/

open Filter Asymptotics
open Erdos834

namespace OpenProofs.Erdos834

private lemma erdos834_choose_absorb (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  apply Nat.mul_right_cancel k.factorial_pos
  calc (n + 1) * n.choose k * k.factorial
      = (n + 1) * (k.factorial * n.choose k) := by ring
    _ = (n + 1) * n.descFactorial k := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ = (n + 1).descFactorial (k + 1) := (Nat.succ_descFactorial_succ n k).symm
    _ = (k + 1).factorial * (n + 1).choose (k + 1) :=
        Nat.descFactorial_eq_factorial_mul_choose (n + 1) (k + 1)
    _ = (k + 1) * k.factorial * (n + 1).choose (k + 1) := by rw [Nat.factorial_succ]
    _ = (n + 1).choose (k + 1) * (k + 1) * k.factorial := by ring

/-- Bollobás's Two-Families Theorem (1965): if `A_i, B_i ⊆ U` satisfy `Disjoint (A_i) (B_i)` and
`i ≠ j → ¬ Disjoint (A_i) (B_j)`, then `∑ i ∈ I, 1 / C(|A_i| + |B_i|, |A_i|) ≤ 1`. -/
theorem erdos834_bollobas_two_families {V α : Type*} [DecidableEq V] [DecidableEq α]
    (U : Finset V) (I : Finset α) (A B : α → Finset V)
    (hAU : ∀ i ∈ I, A i ⊆ U) (hBU : ∀ i ∈ I, B i ⊆ U)
    (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    ∑ i ∈ I, (1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ) ≤ 1 := by
  suffices ∀ m : ℕ, ∀ (U : Finset V) (I : Finset α) (A B : α → Finset V),
      U.card = m → (∀ i ∈ I, A i ⊆ U) → (∀ i ∈ I, B i ⊆ U) →
      (∀ i ∈ I, Disjoint (A i) (B i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) →
      ∑ i ∈ I, (1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ) ≤ 1 from
    this U.card U I A B rfl hAU hBU hdisj hcross
  intro m
  induction m with
  | zero =>
    intro U I A B hU0 hAU _ _ hcross
    have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
    subst hUe
    rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hAi₀ : A i₀ = ∅ := Finset.subset_empty.mp (hAU i₀ hi₀)
      have hIsing : I = {i₀} := by
        ext j; rw [Finset.mem_singleton]
        refine ⟨fun hj => ?_, fun h => h ▸ hi₀⟩
        by_contra hne
        exact hcross i₀ hi₀ j hj (Ne.symm hne) (hAi₀ ▸ Finset.disjoint_empty_left _)
      rw [hIsing, Finset.sum_singleton, hAi₀, Finset.card_empty, Nat.zero_add,
        Nat.choose_zero_right, Nat.cast_one, div_one]
  | succ m ih =>
    intro U I A B hUm hAU hBU hdisj hcross
    by_cases hempty : ∃ i₀ ∈ I, A i₀ = ∅
    · obtain ⟨i₀, hi₀, hAi₀⟩ := hempty
      have hIsing : I = {i₀} := by
        ext j; rw [Finset.mem_singleton]
        refine ⟨fun hj => ?_, fun h => h ▸ hi₀⟩
        by_contra hne
        exact hcross i₀ hi₀ j hj (Ne.symm hne) (hAi₀ ▸ Finset.disjoint_empty_left _)
      rw [hIsing, Finset.sum_singleton, hAi₀, Finset.card_empty, Nat.zero_add,
        Nat.choose_zero_right, Nat.cast_one, div_one]
    · push Not at hempty
      let w : V → α → ℝ := fun x i =>
        if x ∈ B i then 0
        else (1 : ℝ) / ((((A i).erase x).card + (B i).card).choose ((A i).erase x).card : ℝ)
      have hrow : ∀ x ∈ U, ∑ i ∈ I, w x i ≤ 1 := by
        intro x hx
        let Ix := I.filter fun i => x ∉ B i
        have hsum_eq : ∑ i ∈ I, w x i =
            ∑ i ∈ Ix, (1 : ℝ) /
              ((((A i).erase x).card + (B i).card).choose ((A i).erase x).card : ℝ) := by
          dsimp only [Ix, w]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : x ∈ B i <;> simp [h]
        rw [hsum_eq]
        refine ih (U.erase x) Ix (fun i => (A i).erase x) B
          (by rw [Finset.card_erase_of_mem hx, hUm, Nat.add_sub_cancel])
          (fun i hi => Finset.erase_subset_erase x (hAU i (Finset.mem_filter.mp hi).1))
          (fun i hi => by
            have h := Finset.mem_filter.mp hi
            intro v hv
            exact Finset.mem_erase.mpr ⟨fun hvx => h.2 (hvx ▸ hv), hBU i h.1 hv⟩)
          (fun i hi => (hdisj i (Finset.mem_filter.mp hi).1).mono_left (Finset.erase_subset x _))
          (fun i hi j hj hij hd => by
            have hi' := Finset.mem_filter.mp hi
            have hj' := Finset.mem_filter.mp hj
            refine hcross i hi'.1 j hj'.1 hij ?_
            rw [Finset.disjoint_left]
            intro v hvAi hvBj
            have hvx : v ≠ x := fun h => hj'.2 (h ▸ hvBj)
            exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hvx, hvAi⟩) hvBj)
      have hcol : ∀ i ∈ I, ∑ x ∈ U, w x i =
          (U.card : ℝ) * ((1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ)) := by
        intro i hi
        have hAne : (A i).Nonempty := hempty i hi
        have ha_pos : 1 ≤ (A i).card := Finset.card_pos.mpr hAne
        set a := (A i).card
        set b := (B i).card
        set a' := a - 1
        have ha_eq : a = a' + 1 := (Nat.sub_add_cancel ha_pos).symm
        let R := (U \ A i) \ B i
        have hdAB : Disjoint (A i) (B i) := hdisj i hi
        have hdABR : Disjoint (A i ∪ B i) R := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have h1 := Finset.mem_sdiff.mp hx2
          have h2 := Finset.mem_sdiff.mp h1.1
          rcases Finset.mem_union.mp hx1 with hA | hB
          · exact h2.2 hA
          · exact h1.2 hB
        have hunion : (A i ∪ B i) ∪ R = U := by
          ext x
          simp only [R, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ((hA | hB) | ⟨⟨hU, _⟩, _⟩)
            · exact hAU i hi hA
            · exact hBU i hi hB
            · exact hU
          · intro hU
            by_cases hB : x ∈ B i
            · exact Or.inl (Or.inr hB)
            · by_cases hA : x ∈ A i
              · exact Or.inl (Or.inl hA)
              · exact Or.inr ⟨⟨hU, hA⟩, hB⟩
        have hcard_part : a + b + R.card = U.card := by
          rw [← hunion, Finset.card_union_of_disjoint hdABR, Finset.card_union_of_disjoint hdAB]
        have hsumA : ∑ x ∈ A i, w x i = (a : ℝ) / ((a' + b).choose a' : ℝ) := by
          have heq : ∑ x ∈ A i, w x i =
              ∑ _x ∈ A i, ((1 : ℝ) / ((a' + b).choose a' : ℝ)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxB : x ∉ B i := Finset.disjoint_left.mp hdAB hx
            dsimp only [w]
            rw [if_neg hxB, Finset.card_erase_of_mem hx]
          rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hsumB : ∑ x ∈ B i, w x i = 0 :=
          Finset.sum_eq_zero fun x hx => by dsimp only [w]; rw [if_pos hx]
        have hsumR : ∑ x ∈ R, w x i = (R.card : ℝ) / ((a + b).choose a : ℝ) := by
          have heq : ∑ x ∈ R, w x i =
              ∑ _x ∈ R, ((1 : ℝ) / ((a + b).choose a : ℝ)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have h1 := Finset.mem_sdiff.mp hx
            have h2 := Finset.mem_sdiff.mp h1.1
            dsimp only [w]
            rw [if_neg h1.2, Finset.erase_eq_of_notMem h2.2]
          rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hc1_pos : (0 : ℝ) < ((a' + b).choose a' : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a' b))
        have hc2_pos : (0 : ℝ) < ((a + b).choose a : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
        have habsorb : (a : ℝ) / ((a' + b).choose a' : ℝ) =
            ((a : ℝ) + (b : ℝ)) / ((a + b).choose a : ℝ) := by
          rw [div_eq_div_iff hc1_pos.ne' hc2_pos.ne']
          have hnat : a * (a + b).choose a = (a + b) * (a' + b).choose a' := by
            have h := erdos834_choose_absorb (a' + b) a'
            have hsum_eq : a' + b + 1 = a + b := by omega
            rw [hsum_eq, ← ha_eq, mul_comm ((a + b).choose a) a] at h
            exact h.symm
          have hr := congrArg (fun t : ℕ => (t : ℝ)) hnat
          push_cast at hr
          exact hr
        have hcard_r : (a : ℝ) + (b : ℝ) + (R.card : ℝ) = (U.card : ℝ) := by
          have hr := congrArg (fun t : ℕ => (t : ℝ)) hcard_part
          push_cast at hr
          exact hr
        calc ∑ x ∈ U, w x i
            = ∑ x ∈ (A i ∪ B i) ∪ R, w x i := by rw [hunion]
          _ = (∑ x ∈ A i, w x i + ∑ x ∈ B i, w x i) + ∑ x ∈ R, w x i := by
              rw [Finset.sum_union hdABR, Finset.sum_union hdAB]
          _ = ((a : ℝ) + (b : ℝ)) / ((a + b).choose a : ℝ) +
                (R.card : ℝ) / ((a + b).choose a : ℝ) := by
              rw [hsumA, hsumB, add_zero, hsumR, habsorb]
          _ = ((a : ℝ) + (b : ℝ) + (R.card : ℝ)) / ((a + b).choose a : ℝ) := (add_div _ _ _).symm
          _ = (U.card : ℝ) * ((1 : ℝ) / ((a + b).choose a : ℝ)) := by
              rw [hcard_r, mul_one_div]
      have htotal : (U.card : ℝ) *
          ∑ i ∈ I, (1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ) ≤
          (U.card : ℝ) * 1 := by
        calc (U.card : ℝ) *
              ∑ i ∈ I, (1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ)
            = ∑ i ∈ I, (U.card : ℝ) *
                ((1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ)) := Finset.mul_sum _ _ _
          _ = ∑ i ∈ I, ∑ x ∈ U, w x i := Finset.sum_congr rfl fun i hi => (hcol i hi).symm
          _ = ∑ x ∈ U, ∑ i ∈ I, w x i := Finset.sum_comm
          _ ≤ ∑ _x ∈ U, (1 : ℝ) := Finset.sum_le_sum fun x hx => hrow x hx
          _ = (U.card : ℝ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
      have hU_pos : (0 : ℝ) < (U.card : ℝ) := by rw [hUm]; positivity
      exact le_of_mul_le_mul_left htotal hU_pos

theorem erdos_834.parts.i :
    ¬ ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ (H : Set (Finset (Fin n))).HasFiniteTransversal 3 ∧
      ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2 ∧
      (∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  rintro ⟨n, H, hunif, _, hno2, hcrit, hdeg⟩
  let T : Finset (Fin n) → Finset (Fin n) := fun e =>
    if h : e ∈ H then (hcrit e h).choose else ∅
  have hT_card : ∀ e ∈ H, (T e).card ≤ 2 := fun e he => by
    dsimp only [T]; rw [dif_pos he]; exact (hcrit e he).choose_spec.1
  have hT_hit : ∀ e ∈ H, ∀ f ∈ H.erase e, ∃ v ∈ T e, v ∈ f := fun e he f hf => by
    dsimp only [T]; rw [dif_pos he]; exact (hcrit e he).choose_spec.2 f hf
  have hdisj : ∀ e ∈ H, Disjoint e (T e) := by
    intro e he
    rw [Finset.disjoint_left]
    intro v hve hvT
    apply hno2
    refine ⟨T e, hT_card e he, fun f hf => ?_⟩
    by_cases hfe : f = e
    · exact ⟨v, hvT, hfe ▸ hve⟩
    · exact hT_hit e he f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
  have hcross : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → ¬ Disjoint e (T f) := by
    intro e he f hf hef hd
    obtain ⟨v, hvTf, hve⟩ := hT_hit f hf e (Finset.mem_erase.mpr ⟨hef, he⟩)
    exact Finset.disjoint_left.mp hd hve hvTf
  have hbol := erdos834_bollobas_two_families Finset.univ H id T
    (fun _ _ => Finset.subset_univ _) (fun _ _ => Finset.subset_univ _) hdisj hcross
  have hterm_ge : ∀ e ∈ H,
      (1 : ℝ) / 10 ≤ (1 : ℝ) / (((e.card + (T e).card).choose e.card) : ℝ) := by
    intro e he
    have he3 : e.card = 3 := hunif e he
    have hb2 : (T e).card ≤ 2 := hT_card e he
    have hch_le : (e.card + (T e).card).choose e.card ≤ 10 := by
      rw [he3]
      rcases (show (T e).card = 0 ∨ (T e).card = 1 ∨ (T e).card = 2 by omega) with h | h | h <;>
        rw [h] <;> decide
    have hch_pos : (0 : ℝ) < ((e.card + (T e).card).choose e.card : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
    exact one_div_le_one_div_of_le hch_pos (by exact_mod_cast hch_le)
  have hH_le10 : H.card ≤ 10 := by
    have hsum : (H.card : ℝ) / 10 ≤ 1 := by
      calc (H.card : ℝ) / 10
          = ∑ _e ∈ H, ((1 : ℝ) / 10) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ e ∈ H, (1 : ℝ) / (((e.card + (T e).card).choose e.card) : ℝ) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ 1 := hbol
    have hr : (H.card : ℝ) ≤ 10 := by linarith
    exact (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_ofNat] using hr)
  have hdouble : ∑ v : Fin n, H.hypergraphDegree v = ∑ e ∈ H, e.card := by
    simp only [Finset.hypergraphDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have heq : (Finset.univ.filter fun v : Fin n => v ∈ e) = e := by ext v; simp
    rw [← Finset.sum_filter, heq]
  have hdeg_lb : 7 * n ≤ ∑ v : Fin n, H.hypergraphDegree v := by
    calc 7 * n = n * 7 := Nat.mul_comm _ _
      _ = ∑ _v : Fin n, 7 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin n, H.hypergraphDegree v := Finset.sum_le_sum fun v _ => hdeg v
  have hedge_sum : ∑ e ∈ H, e.card = 3 * H.card := by
    calc ∑ e ∈ H, e.card = ∑ _e ∈ H, 3 := Finset.sum_congr rfl fun e he => hunif e he
      _ = H.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 3 * H.card := Nat.mul_comm _ _
  have hn_le4 : n ≤ 4 := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · apply hno2
    refine ⟨∅, by simp, fun e he => ?_⟩
    have h1 : e.card = 3 := hunif e he
    have h2 : e.card ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_card (Finset.subset_univ e)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  · let v₀ : Fin n := ⟨0, hn_pos⟩
    have hsub_pow : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hunif e he⟩
    have h7_le : 7 ≤ n.choose 3 := by
      calc 7 ≤ H.hypergraphDegree v₀ := hdeg v₀
        _ ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 3).card := Finset.card_le_card hsub_pow
        _ = n.choose 3 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hch_le4 : n.choose 3 ≤ 4 := by
      rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with h | h | h | h <;>
        rw [h] <;> decide
    omega

end OpenProofs.Erdos834
