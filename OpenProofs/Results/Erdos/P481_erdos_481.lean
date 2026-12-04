import FormalConjectures.ErdosProblems.«481»

/-!
# `Erdos481.erdos_481`

Upstream: `Erdos481.erdos_481` (category research solved), `FormalConjectures/ErdosProblems/481.lean` line 57.
Proof idea: Klarner/Barreto's potential argument. Suppose `A k = (T a b)^[k] [1]` is `Nodup` for
all `k`. Choose `M ≥ 1` large enough that `ρ = ∑ i, 1 / (a i + b i / M) > 1`, and define the
potential `S k = ∑_{x ∈ A k} 1 / (x + M)`. Since `a i * x + b i + M ≤ (a i + b i / M) * (x + M)`
for all `x : ℕ`, we get `S (k + 1) ≥ ρ * S k`, hence `S k ≥ ρ ^ k / (1 + M)`. On the other hand,
every `x ∈ A k` satisfies `x ≤ R ^ k` for `R = max a + max b + 1`, so by `Nodup` and grouping the
harmonic sum `∑_{x=0}^{R^k} 1 / (x + 1)` into powers of `R`, we obtain `S k ≤ 2 + k * R`,
contradicting exponential growth of `ρ ^ k` via the quadratic lower bound `(1 + ε)^k ≥ k(k-1)ε²/2`.
-/

open Erdos481

namespace OpenProofs.Erdos481

private lemma list_sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_map_mul_const {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma list_sum_map_eq_toFinset_sum {l : List ℕ} (hl : l.Nodup) (f : ℕ → ℝ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hl.1), ih hl.2]

private lemma harmonic_pow_le (R : ℕ) (hR : 1 ≤ R) :
    ∀ k : ℕ, ∑ x ∈ Finset.range (R ^ k + 1), (1 : ℝ) / ((x : ℝ) + 1) ≤ 2 + (k : ℝ) * (R : ℝ) := by
  intro k
  induction k with
  | zero =>
    simp [Finset.sum_range_succ]
    norm_num
  | succ k ih =>
    have hle : R ^ k + 1 ≤ R ^ (k + 1) + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right hR (Nat.le_succ k)) 1
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hRk_pos : (0 : ℝ) < (R ^ k : ℝ) := by positivity
    have htail : ∑ x ∈ Finset.Ico (R ^ k + 1) (R ^ (k + 1) + 1), (1 : ℝ) / ((x : ℝ) + 1) ≤
        (R : ℝ) := by
      have hterm : ∀ x ∈ Finset.Ico (R ^ k + 1) (R ^ (k + 1) + 1),
          (1 : ℝ) / ((x : ℝ) + 1) ≤ (1 : ℝ) / (R ^ k : ℝ) := by
        intro x hx
        rw [Finset.mem_Ico] at hx
        exact one_div_le_one_div_of_le hRk_pos (by exact_mod_cast (by omega : R ^ k ≤ x + 1))
      have h1 := Finset.sum_le_card_nsmul _ _ _ hterm
      rw [Nat.card_Ico, nsmul_eq_mul] at h1
      have hcard : ((R ^ (k + 1) + 1 - (R ^ k + 1) : ℕ) : ℝ) ≤ (R : ℝ) * (R ^ k : ℝ) := by
        have hnat : R ^ (k + 1) + 1 - (R ^ k + 1) ≤ R * R ^ k := by
          rw [pow_succ']
          omega
        exact_mod_cast hnat
      calc ∑ x ∈ Finset.Ico (R ^ k + 1) (R ^ (k + 1) + 1), (1 : ℝ) / ((x : ℝ) + 1)
          ≤ ((R ^ (k + 1) + 1 - (R ^ k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (R ^ k : ℝ)) := h1
        _ ≤ ((R : ℝ) * (R ^ k : ℝ)) * ((1 : ℝ) / (R ^ k : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (R : ℝ) := by field_simp
    push_cast
    linarith

private lemma pow_one_add_ge_quad {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ k : ℕ, 1 + (k : ℝ) * ε + ((k : ℝ) * ((k : ℝ) - 1) / 2) * ε ^ 2 ≤ (1 + ε) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + ε) k]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + ε)
    have hk01 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        push_cast
        have : (0 : ℝ) ≤ ((m : ℝ) + 1) * (m : ℝ) := by positivity
        linarith
    have hcube : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * ε ^ 3 := by positivity
    have halg : (1 + (k : ℝ) * ε + (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 2) * (1 + ε) =
        1 + ((k : ℝ) + 1) * ε + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * ε ^ 2 +
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * ε ^ 3 := by ring
    push_cast
    linarith

theorem erdos_481 {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (hab : 1 < ∑ i, (1 : ℝ) / a i) :
    ∃ k, ¬ ((T a b)^[k] [1]).Nodup := by
  by_contra hnodup
  push_neg at hnodup
  let Amax : ℕ := Finset.univ.sup a
  let B : ℕ := Finset.univ.sup b
  let R : ℕ := Amax + B + 1
  have hR1 : 1 ≤ R := by omega
  let δ : ℝ := (∑ i : Fin r, (1 : ℝ) / (a i : ℝ)) - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := 1 + 2 * (r : ℝ) * (B : ℝ) / δ
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * (r : ℝ) * (B : ℝ) / δ := by positivity
    dsimp [M]; linarith
  have hM0 : 0 < M := by linarith
  let ρ : ℝ := ∑ i : Fin r, (1 : ℝ) / ((a i : ℝ) + (b i : ℝ) / M)
  have hρ_gt : 1 + δ / 2 ≤ ρ := by
    have hterm : ∀ i : Fin r,
        (1 : ℝ) / (a i : ℝ) - (B : ℝ) / M ≤ (1 : ℝ) / ((a i : ℝ) + (b i : ℝ) / M) := by
      intro i
      have hai : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha i
      have hbi : (b i : ℝ) ≤ (B : ℝ) := by exact_mod_cast Finset.le_sup (f := b) (Finset.mem_univ i)
      have hden : 0 < (a i : ℝ) + (b i : ℝ) / M := by positivity
      have hdiff : (1 : ℝ) / (a i : ℝ) - (1 : ℝ) / ((a i : ℝ) + (b i : ℝ) / M) =
          ((b i : ℝ) / M) / ((a i : ℝ) * ((a i : ℝ) + (b i : ℝ) / M)) := by
        field_simp
        ring
      have hprod : (1 : ℝ) ≤ (a i : ℝ) * ((a i : ℝ) + (b i : ℝ) / M) := by nlinarith [div_nonneg (Nat.cast_nonneg (b i)) hM0.le]
      have hdiv : ((b i : ℝ) / M) / ((a i : ℝ) * ((a i : ℝ) + (b i : ℝ) / M)) ≤ (b i : ℝ) / M :=
        div_le_self (by positivity) hprod
      have hBM : (b i : ℝ) / M ≤ (B : ℝ) / M := div_le_div_of_nonneg_right hbi hM0.le
      linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun i _ => hterm i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hrBM : (r : ℝ) * ((B : ℝ) / M) ≤ δ / 2 := by
      have hMge : 2 * (r : ℝ) * (B : ℝ) / δ ≤ M := by dsimp [M]; linarith
      have h1 : 2 * (r : ℝ) * (B : ℝ) ≤ M * δ := by
        have := mul_le_mul_of_nonneg_right hMge hδ.le
        rwa [div_mul_cancel₀ _ hδ.ne'] at this
      rw [mul_div_assoc', div_le_iff₀ hM0]
      linarith
    dsimp [ρ, δ] at hsum ⊢
    linarith
  let f : ℕ → ℝ := fun x => (1 : ℝ) / ((x : ℝ) + M)
  let S : ℕ → ℝ := fun k => (((T a b)^[k] [1]).map f).sum
  have hS_step : ∀ k, ρ * S k ≤ S (k + 1) := by
    intro k
    change ρ * (((T a b)^[k] [1]).map f).sum ≤ (((T a b)^[k + 1] [1]).map f).sum
    rw [Function.iterate_succ_apply', T, list_sum_map_flatMap]
    rw [← Fin.sum_univ_def (fun i : Fin r => (((T a b)^[k] [1]).map (fun x => a i * x + b i) |>.map f).sum)]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [List.map_map, ← list_sum_map_mul_const]
    refine list_sum_map_le _ _ _ fun x _ => ?_
    dsimp [f, Function.comp]
    have hai : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha i
    have hden1 : 0 < (a i : ℝ) + (b i : ℝ) / M := by positivity
    have hden2 : 0 < (x : ℝ) + M := by positivity
    have hden3 : 0 < ((a i * x + b i : ℕ) : ℝ) + M := by positivity
    rw [one_div_mul_one_div, one_div_le_one_div (mul_pos hden1 hden2) hden3]
    push_cast
    have hmulM : (b i : ℝ) / M * M = (b i : ℝ) := div_mul_cancel₀ _ hM0.ne'
    have hnonneg : 0 ≤ (b i : ℝ) / M * (x : ℝ) := by positivity
    nlinarith
  have hS_lower : ∀ k, ρ ^ k / (1 + M) ≤ S k := by
    intro k
    induction k with
    | zero =>
      simp [S, f]
    | succ k ih =>
      have hρ0 : 0 ≤ ρ := by linarith
      calc ρ ^ (k + 1) / (1 + M) = ρ * (ρ ^ k / (1 + M)) := by rw [pow_succ']; ring
        _ ≤ ρ * S k := mul_le_mul_of_nonneg_left ih hρ0
        _ ≤ S (k + 1) := hS_step k
  have hmem_le : ∀ k x, x ∈ (T a b)^[k] [1] → x ≤ R ^ k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp at hx
      subst hx
      simp
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', T, List.mem_flatMap] at hx
      obtain ⟨i, _, hx'⟩ := hx
      rw [List.mem_map] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      have hy_le : y ≤ R ^ k := ih y hy
      have h1 : 1 ≤ R ^ k := Nat.one_le_pow k R (by omega)
      have ha_le : a i ≤ Amax := Finset.le_sup (f := a) (Finset.mem_univ i)
      have hb_le : b i ≤ B := Finset.le_sup (f := b) (Finset.mem_univ i)
      calc a i * y + b i ≤ Amax * R ^ k + B * R ^ k :=
            Nat.add_le_add (Nat.mul_le_mul ha_le hy_le) (by nlinarith)
        _ = (Amax + B) * R ^ k := by ring
        _ ≤ R * R ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = R ^ (k + 1) := (pow_succ' R k).symm
  have hS_upper : ∀ k, S k ≤ 2 + (k : ℝ) * (R : ℝ) := by
    intro k
    dsimp [S]
    rw [list_sum_map_eq_toFinset_sum (hnodup k)]
    have hsub : ((T a b)^[k] [1]).toFinset ⊆ Finset.range (R ^ k + 1) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (hmem_le k x hx)
    calc ∑ x ∈ ((T a b)^[k] [1]).toFinset, f x
        ≤ ∑ x ∈ Finset.range (R ^ k + 1), f x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by dsimp [f]; positivity)
      _ ≤ ∑ x ∈ Finset.range (R ^ k + 1), (1 : ℝ) / ((x : ℝ) + 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          dsimp [f]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ 2 + (k : ℝ) * (R : ℝ) := harmonic_pow_le R hR1 k
  let ε : ℝ := ρ - 1
  have hε : 0 < ε := by dsimp [ε]; linarith
  let C : ℝ := (1 + M) * ((R : ℝ) + 2)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C / ε ^ 2 + 2)
  have hk2 : (2 : ℝ) < (k : ℝ) := by
    have : 0 ≤ 2 * C / ε ^ 2 := by positivity
    linarith
  have hk_quad := pow_one_add_ge_quad hε.le k
  rw [show 1 + ε = ρ by dsimp [ε]; ring] at hk_quad
  have hlow := hS_lower k
  have hup := hS_upper k
  have hρ_le : ρ ^ k ≤ (1 + M) * (2 + (k : ℝ) * (R : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (hlow.trans hup) (by linarith : (0 : ℝ) ≤ 1 + M)
    rwa [mul_div_cancel₀ _ (by linarith : (1 + M : ℝ) ≠ 0)] at this
  have hlin : (1 + M) * (2 + (k : ℝ) * (R : ℝ)) ≤ C * (k : ℝ) := by
    dsimp [C]
    nlinarith
  have hC_lt : C < ((k : ℝ) - 1) / 2 * ε ^ 2 := by
    have h1 : 2 * C / ε ^ 2 < (k : ℝ) - 1 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < ε ^ 2)
    rw [div_mul_cancel₀ _ (by positivity : ε ^ 2 ≠ 0)] at h2
    linarith
  have hCk_lt : C * (k : ℝ) < ((k : ℝ) * ((k : ℝ) - 1) / 2) * ε ^ 2 := by
    have := mul_lt_mul_of_pos_right hC_lt (by linarith : (0 : ℝ) < (k : ℝ))
    linarith
  nlinarith

end OpenProofs.Erdos481
