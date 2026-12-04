import FormalConjectures.ErdosProblems.«902»

/-!
# `Erdos902.erdos_902.variants.erdos_upper`

Upstream: `Erdos902.erdos_902.variants.erdos_upper` (category research solved), `FormalConjectures/ErdosProblems/902.lean` line 151.
Proof idea: Erdős's 1963 counting proof. Parametrize tournaments on `Fin m` by maps
`c : {p : Fin m × Fin m // p.1 < p.2} → Bool`. For a fixed `n`-subset `E ⊆ Fin m`, splitting pairs
into cross-edges between `Eᶜ` and `E` and all remaining pairs gives an explicit bijection showing
that the fraction of tournaments in which no vertex outside `E` dominates `E` is exactly
`(1 - 2⁻ⁿ)^(m - n)`. By a union bound over all `m.choose n` subsets `E`, a tournament with property
`S_n` exists whenever `m.choose n * (1 - 2⁻ⁿ)^(m - n) < 1`. Setting
`m = ⌊(log 2 + ε) * n² * 2ⁿ⌋` and bounding `m.choose n ≤ mⁿ`, `1 - 2⁻ⁿ ≤ exp(-2⁻ⁿ)`, and
`log n ≤ (ε / 4) * n - log (ε / 4)` yields the strict inequality for all sufficiently large `n`.
-/

open Filter Asymptotics
open Erdos902

namespace OpenProofs.Erdos902

private abbrev e902_Pair (m : ℕ) := { p : Fin m × Fin m // p.1 < p.2 }

private def e902_tour {m : ℕ} (c : e902_Pair m → Bool) : Digraph (Fin m) :=
  ⟨fun u v =>
    if h : u < v then c ⟨(u, v), h⟩ = true
    else if h' : v < u then c ⟨(v, u), h'⟩ = false
    else False⟩

private lemma e902_tour_isTournament {m : ℕ} (c : e902_Pair m → Bool) :
    (e902_tour c).IsTournament := by
  refine ⟨fun v => by simp [e902_tour], fun u v huv => ?_⟩
  rcases lt_or_gt_of_ne huv with h | h
  · simp only [e902_tour, dif_pos h, dif_neg (not_lt.mpr h.le)]
    cases c ⟨(u, v), h⟩ <;> decide
  · simp only [e902_tour, dif_neg (not_lt.mpr h.le), dif_pos h]
    cases c ⟨(v, u), h⟩ <;> decide

private def e902_dirBit {m : ℕ} (E : Finset (Fin m)) (c : e902_Pair m → Bool)
    (x : ↑(Eᶜ : Finset (Fin m))) (e : ↑E) : Bool :=
  if h : x.1 < e.1 then c ⟨(x.1, e.1), h⟩
  else !c ⟨(e.1, x.1), lt_of_le_of_ne (not_lt.mp h)
    (fun heq => (Finset.mem_compl.mp x.2) ((show e.1 = x.1 from heq) ▸ e.2))⟩

private lemma e902_dirBit_iff {m : ℕ} (E : Finset (Fin m)) (c : e902_Pair m → Bool)
    (x : ↑(Eᶜ : Finset (Fin m))) (e : ↑E) :
    (e902_tour c).Adj x.1 e.1 ↔ e902_dirBit E c x e = true := by
  by_cases h : x.1 < e.1
  · simp only [e902_tour, e902_dirBit, dif_pos h]
  · have h' : e.1 < x.1 := lt_of_le_of_ne (not_lt.mp h)
      (fun heq => (Finset.mem_compl.mp x.2) (heq.symm ▸ e.2))
    simp only [e902_tour, e902_dirBit, dif_neg h, dif_pos h']
    cases c ⟨(e.1, x.1), h'⟩ <;> decide

private lemma e902_bad_card {m n : ℕ} (E : Finset (Fin m)) (hE : E.card = n)
    [DecidablePred fun c : e902_Pair m → Bool =>
      ¬ ∃ x ∉ E, ∀ e ∈ E, (e902_tour c).Adj x e] :
    ((Finset.univ.filter (fun c : e902_Pair m → Bool =>
        ¬ ∃ x ∉ E, ∀ e ∈ E, (e902_tour c).Adj x e)).card : ℝ) =
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n) * (Fintype.card (e902_Pair m → Bool) : ℝ) := by
  let SE : Finset (e902_Pair m) :=
    Finset.univ.filter (fun p => (p.1.1 ∈ E ∧ p.1.2 ∉ E) ∨ (p.1.1 ∉ E ∧ p.1.2 ∈ E))
  let Φ : (e902_Pair m → Bool) ≃ (↑(Eᶜ : Finset (Fin m)) → ↑E → Bool) × (↑(SEᶜ : Finset (e902_Pair m)) → Bool) :=
    { toFun := fun c => (fun x e => e902_dirBit E c x e, fun p => c p.1)
      invFun := fun gr p =>
        if h1 : p.1.1 ∈ E ∧ p.1.2 ∉ E then
          !(gr.1 ⟨p.1.2, Finset.mem_compl.mpr h1.2⟩ ⟨p.1.1, h1.1⟩)
        else if h2 : p.1.1 ∉ E ∧ p.1.2 ∈ E then
          gr.1 ⟨p.1.1, Finset.mem_compl.mpr h2.1⟩ ⟨p.1.2, h2.2⟩
        else
          gr.2 ⟨p, by
            rw [Finset.mem_compl, Finset.mem_filter]
            rintro ⟨_, h | h⟩
            · exact h1 h
            · exact h2 h⟩
      left_inv := fun c => by
        funext p
        dsimp only
        by_cases h1 : p.1.1 ∈ E ∧ p.1.2 ∉ E
        · rw [dif_pos h1]
          dsimp only [e902_dirBit]
          rw [dif_neg (not_lt.mpr p.2.le), Bool.not_not]
        · by_cases h2 : p.1.1 ∉ E ∧ p.1.2 ∈ E
          · rw [dif_neg h1, dif_pos h2]
            dsimp only [e902_dirBit]
            rw [dif_pos p.2]
          · rw [dif_neg h1, dif_neg h2]
      right_inv := fun ⟨g, r⟩ => by
        apply Prod.ext
        · funext x e
          dsimp only [e902_dirBit]
          by_cases h : x.1 < e.1
          · rw [dif_pos h, dif_neg (fun h1 => Finset.mem_compl.mp x.2 h1.1),
              dif_pos ⟨Finset.mem_compl.mp x.2, e.2⟩]
          · rw [dif_neg h, dif_pos ⟨e.2, Finset.mem_compl.mp x.2⟩, Bool.not_not]
        · funext p
          dsimp only
          have hp := p.2
          rw [Finset.mem_compl, Finset.mem_filter, not_and] at hp
          have hno := not_or.mp (hp (Finset.mem_univ _))
          rw [dif_neg hno.1, dif_neg hno.2] }
  have hcond : ∀ c : e902_Pair m → Bool,
      (¬ ∃ x ∉ E, ∀ e ∈ E, (e902_tour c).Adj x e) ↔
        ∀ x : ↑(Eᶜ : Finset (Fin m)), (Φ c).1 x ≠ fun _ => true := by
    intro c
    constructor
    · intro hno x heq
      apply hno
      refine ⟨x.1, Finset.mem_compl.mp x.2, fun e he => ?_⟩
      rw [e902_dirBit_iff E c x ⟨e, he⟩]
      exact congrFun heq ⟨e, he⟩
    · intro hall ⟨x, hx, hdom⟩
      apply hall ⟨x, Finset.mem_compl.mpr hx⟩
      funext e
      exact (e902_dirBit_iff E c ⟨x, Finset.mem_compl.mpr hx⟩ e).mp (hdom e.1 e.2)
  let Ψ : { c : e902_Pair m → Bool // ¬ ∃ x ∉ E, ∀ e ∈ E, (e902_tour c).Adj x e } ≃
      (↑(Eᶜ : Finset (Fin m)) → { h : ↑E → Bool // h ≠ fun _ => true }) ×
        (↑(SEᶜ : Finset (e902_Pair m)) → Bool) :=
    { toFun := fun c => (fun x => ⟨(Φ c.1).1 x, (hcond c.1).mp c.2 x⟩, (Φ c.1).2)
      invFun := fun gr =>
        ⟨Φ.symm (fun x => (gr.1 x).1, gr.2),
          (hcond _).mpr (by rw [Φ.apply_symm_apply]; exact fun x => (gr.1 x).2)⟩
      left_inv := fun c => Subtype.ext (Φ.symm_apply_apply c.1)
      right_inv := fun ⟨g, r⟩ => by
        apply Prod.ext
        · funext x; apply Subtype.ext
          exact congrFun (congrArg Prod.fst (Φ.apply_symm_apply (fun y => (g y).1, r))) x
        · have hsnd := congrArg Prod.snd (Φ.apply_symm_apply (fun y => (g y).1, r))
          exact hsnd }
  have hEc_card : Fintype.card ↑(Eᶜ : Finset (Fin m)) = m - n := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hE]
  have hE_card : Fintype.card ↑E = n := by rw [Fintype.card_coe, hE]
  have hcard_all : Fintype.card (e902_Pair m → Bool) =
      (2 ^ n) ^ (m - n) * 2 ^ Fintype.card ↑(SEᶜ : Finset (e902_Pair m)) := by
    rw [Fintype.card_congr Φ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, hEc_card, hE_card]
  have hcard_sub : Fintype.card { h : ↑E → Bool // h ≠ fun _ => true } = 2 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
      Fintype.card_bool, hE_card]
  have hcard_bad : (Finset.univ.filter (fun c : e902_Pair m → Bool =>
      ¬ ∃ x ∉ E, ∀ e ∈ E, (e902_tour c).Adj x e)).card =
      (2 ^ n - 1) ^ (m - n) * 2 ^ Fintype.card ↑(SEᶜ : Finset (e902_Pair m)) := by
    rw [← Fintype.card_subtype, Fintype.card_congr Ψ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, hEc_card, hcard_sub]
  have hsub_real : ((2 ^ n - 1 : ℕ) : ℝ) = (1 - ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n := by
    rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ n), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
  rw [hcard_bad, hcard_all, Nat.cast_mul, Nat.cast_pow, hsub_real, mul_pow,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma e902_exists_tour {m n : ℕ} (hnm : n ≤ m)
    (hlt : (m.choose n : ℝ) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n) < 1) :
    f n ≤ m := by
  classical
  let T : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard n
  let bad : Finset (Fin m) → Finset (e902_Pair m → Bool) := fun E =>
    Finset.univ.filter (fun c => ¬ ∃ x ∉ E, ∀ e ∈ E, (e902_tour c).Adj x e)
  have hU_lt : ((T.biUnion bad).card : ℝ) < (Fintype.card (e902_Pair m → Bool) : ℝ) := by
    calc ((T.biUnion bad).card : ℝ)
        ≤ ((∑ E ∈ T, (bad E).card : ℕ) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
      _ = ∑ E ∈ T, ((bad E).card : ℝ) := Nat.cast_sum _ _
      _ = ∑ _E ∈ T, (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n) * (Fintype.card (e902_Pair m → Bool) : ℝ) :=
          Finset.sum_congr rfl fun E hE => e902_bad_card E (Finset.mem_powersetCard.mp hE).2
      _ = (m.choose n : ℝ) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n) *
            (Fintype.card (e902_Pair m → Bool) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, mul_assoc]
      _ < 1 * (Fintype.card (e902_Pair m → Bool) : ℝ) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (Fintype.card (e902_Pair m → Bool) : ℝ) := one_mul _
  have hU_nat : (T.biUnion bad).card < (Finset.univ : Finset (e902_Pair m → Bool)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hU_lt
  have hex : ∃ c : e902_Pair m → Bool, c ∉ T.biUnion bad := by
    by_contra hall
    push Not at hall
    have hle : (Finset.univ : Finset (e902_Pair m → Bool)).card ≤ (T.biUnion bad).card :=
      Finset.card_le_card fun c _ => hall c
    omega
  obtain ⟨c, hc⟩ := hex
  refine Nat.sInf_le ⟨hnm, e902_tour c, e902_tour_isTournament c, fun E hE => ?_⟩
  have hnot : c ∉ bad E := fun hm =>
    hc (Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE⟩, hm⟩)
  by_contra hno
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)

theorem erdos_902.variants.erdos_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (Real.log 2 + ε) * n ^ 2 * 2 ^ n := by
  intro ε hε
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  let c : ℝ := ε / 4
  have hc : 0 < c := by dsimp only [c]; linarith
  let C : ℝ := max 0 (Real.log (Real.log 2 + ε) - 2 * Real.log c)
  have hC_ge : Real.log (Real.log 2 + ε) - 2 * Real.log c ≤ C := le_max_right _ _
  let N : ℕ := max 4 (Nat.ceil (2 * (C + 1) / ε) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_gt : 2 * (C + 1) / ε < (n : ℝ) := by
    have h1 : Nat.ceil (2 * (C + 1) / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : (Nat.ceil (2 * (C + 1) / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (2 * (C + 1) / ε)]
  have hεn : C + 1 < (ε / 2) * (n : ℝ) := by
    rw [div_lt_iff₀ hε] at hn_gt
    linarith
  let X : ℝ := (Real.log 2 + ε) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n
  let m : ℕ := Nat.floor X
  have hm_le : (m : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hX_lt : X - 1 < (m : ℝ) := Nat.sub_one_lt_floor X
  have h2n_ge : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hnm : n ≤ m := by
    have hX_ge : (n : ℝ) + 1 ≤ X := by
      calc (n : ℝ) + 1 ≤ (1 / 2) * (n : ℝ) ^ 2 := by nlinarith
        _ ≤ (Real.log 2 + ε) * (n : ℝ) ^ 2 := by nlinarith
        _ = (Real.log 2 + ε) * (n : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (Real.log 2 + ε) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left h2n_ge1 (by positivity)
    by_contra hlt
    push Not at hlt
    have : (m : ℝ) ≤ (n : ℝ) - 1 := by
      have : m + 1 ≤ n := hlt
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hn4 hnm
    linarith
  have hlog_m : Real.log (m : ℝ) ≤
      Real.log (Real.log 2 + ε) + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
    calc Real.log (m : ℝ)
        ≤ Real.log X := Real.log_le_log hm_pos hm_le
      _ = Real.log ((Real.log 2 + ε) * (n : ℝ) ^ 2) + Real.log ((2 : ℝ) ^ n) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log (Real.log 2 + ε) + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Nat.cast_ofNat]
  have hlog_n : Real.log (n : ℝ) ≤ c * (n : ℝ) - Real.log c := by
    have hcn := Real.log_le_sub_one_of_pos (show 0 < c * (n : ℝ) by positivity)
    rw [Real.log_mul hc.ne' (by positivity)] at hcn
    linarith
  have hlin : Real.log (Real.log 2 + ε) + 2 * Real.log (n : ℝ) ≤ (ε / 2) * (n : ℝ) + C := by
    dsimp only [c] at hlog_n
    linarith
  have hexp_lt : (n : ℝ) * Real.log (m : ℝ) < ((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [Nat.cast_sub hnm]
    have hdiv : (Real.log 2 + ε) * (n : ℝ) ^ 2 - 1 < ((m : ℝ) - (n : ℝ)) / (2 : ℝ) ^ n := by
      rw [lt_div_iff₀ (by positivity)]
      dsimp only [X] at hX_lt
      nlinarith
    have hupper : (n : ℝ) * Real.log (m : ℝ) ≤
        Real.log 2 * (n : ℝ) ^ 2 + (ε / 2) * (n : ℝ) ^ 2 + C * (n : ℝ) := by
      nlinarith
    nlinarith
  have hpow : (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n) ≤
      Real.exp (-(((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
    have h0 : 0 ≤ 1 - ((2 : ℝ) ^ n)⁻¹ := by
      have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity), one_mul]
        exact h2n_ge1
      linarith
    have h1 : 1 - ((2 : ℝ) ^ n)⁻¹ ≤ Real.exp (-((2 : ℝ) ^ n)⁻¹) := by
      have := Real.add_one_le_exp (-((2 : ℝ) ^ n)⁻¹)
      linarith
    calc (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n)
        ≤ (Real.exp (-((2 : ℝ) ^ n)⁻¹)) ^ (m - n) := pow_le_pow_left₀ h0 h1 _
      _ = Real.exp (((m - n : ℕ) : ℝ) * -((2 : ℝ) ^ n)⁻¹) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by congr 1; ring
  have hlt : (m.choose n : ℝ) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n) < 1 := by
    have hmn_exp : (m : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (m : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hm_pos]
    calc (m.choose n : ℝ) * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (m - n)
        ≤ (m : ℝ) ^ n * Real.exp (-(((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n)) :=
          mul_le_mul (by exact_mod_cast Nat.choose_le_pow m n) hpow
            (pow_nonneg (by
              have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := by
                rw [inv_le_iff_one_le_mul₀ (by positivity), one_mul]
                exact h2n_ge1
              linarith) _)
            (by positivity)
      _ = Real.exp ((n : ℝ) * Real.log (m : ℝ) - ((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
          rw [hmn_exp, ← Real.exp_add, ← sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  exact le_trans (Nat.cast_le.mpr (e902_exists_tour hnm hlt)) hm_le

end OpenProofs.Erdos902
