import FormalConjectures.ErdosProblems.«987»

/-!
# `Erdos987.erdos_987.variants.sqrt_lower_bound`

Upstream: `Erdos987.erdos_987.variants.sqrt_lower_bound` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 102.
Proof idea: Suppose for contradiction that for every `c > 0`, eventually `A x k < c * √k`. Fix
`K₁ ≥ 1` such that `A x k < √k` for all `k ≥ K₁`, set `ε = 1 / (16 * K₁)`, and fix `K₂ ≥ K₁` such
that `A x k < ε * √k` for all `k ≥ K₂`. Let `L = 3 * K₂ + 1` and `K = 4 * K₁ * L`, and choose `N`
large enough that for every `k ∈ [K₁, K)` the partial sums up to `N` and `N + L` satisfy the
corresponding upper bounds. Evaluating the nonnegative double sum
`Q = ∑_{j₁, j₂ ∈ [N, N + L)} ‖∑_{r < K} e(r (x j₁ - x j₂))‖ ^ 2` gives `L * K ^ 2 ≤ Q` from the
diagonal `j₁ = j₂`, while expanding by Parseval yields
`L * K ≤ L ^ 2 + 2 * ∑_{1 ≤ k < K} ‖∑_{j ∈ [N, N + L)} e(k x j)‖ ^ 2`. Splitting `[1, K)` into
`[1, K₁)` (trivial bound `L ^ 2`), `[K₁, K₂)` (bound `4 * K₂`), and `[K₂, K)` (bound
`4 * ε ^ 2 * K`) gives `K₁ * L ^ 2 ≤ 8 * K₂ ^ 2`, contradicting `L = 3 * K₂ + 1` and `K₁ ≥ 1`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

private lemma erdos987_e_zero : e 0 = 1 := by
  simp [additiveChar]

private lemma erdos987_e_add (a b : ℝ) : e (a + b) = e a * e b := by
  simp only [additiveChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma erdos987_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simpa [additiveChar] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma erdos987_conj_e (t : ℝ) : starRingEnd ℂ (e t) = e (-t) := by
  simp only [additiveChar, Complex.exp_mul_I, mul_neg, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma erdos987_norm_sq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma erdos987_norm_sum_sub_eq_dist (x : ℕ → ℝ) (I : Finset ℕ) (r s : ℕ) :
    ‖∑ j ∈ I, e (((r : ℝ) - (s : ℝ)) * x j)‖ =
      ‖∑ j ∈ I, e (((Nat.dist r s : ℕ) : ℝ) * x j)‖ := by
  rcases le_total s r with hsr | hrs
  · have hd : ((Nat.dist r s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := by
      rw [Nat.dist_eq_sub_of_le_right hsr, Nat.cast_sub hsr]
    rw [hd]
  · have hd : ((Nat.dist r s : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := by
      rw [Nat.dist_eq_sub_of_le hrs, Nat.cast_sub hrs]
    rw [hd, ← Complex.norm_conj, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [erdos987_conj_e]
    congr 1
    ring

private lemma erdos987_fejer_parseval (x : ℕ → ℝ) (I : Finset ℕ) (K : ℕ) :
    ∑ j₁ ∈ I, ∑ j₂ ∈ I, ‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))‖ ^ 2 =
      ∑ r ∈ range K, ∑ s ∈ range K,
        ‖∑ j ∈ I, e (((Nat.dist r s : ℕ) : ℝ) * x j)‖ ^ 2 := by
  have hC :
      ((∑ j₁ ∈ I, ∑ j₂ ∈ I, ‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))‖ ^ 2 : ℝ) : ℂ) =
        ((∑ r ∈ range K, ∑ s ∈ range K,
          ‖∑ j ∈ I, e (((r : ℝ) - (s : ℝ)) * x j)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum]
    calc ∑ j₁ ∈ I, ∑ j₂ ∈ I, ((‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))‖ ^ 2 : ℝ) : ℂ)
        = ∑ j₁ ∈ I, ∑ j₂ ∈ I,
            (∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))) *
              starRingEnd ℂ (∑ s ∈ range K, e ((s : ℝ) * (x j₁ - x j₂))) := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          exact erdos987_norm_sq_eq _
      _ = ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ r ∈ range K, ∑ s ∈ range K,
            e (((r : ℝ) - (s : ℝ)) * x j₁) * starRingEnd ℂ (e (((r : ℝ) - (s : ℝ)) * x j₂)) := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [erdos987_conj_e, erdos987_conj_e, ← erdos987_e_add, ← erdos987_e_add]
          congr 1
          ring
      _ = ∑ j₁ ∈ I, ∑ r ∈ range K, ∑ j₂ ∈ I, ∑ s ∈ range K,
            e (((r : ℝ) - (s : ℝ)) * x j₁) * starRingEnd ℂ (e (((r : ℝ) - (s : ℝ)) * x j₂)) := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      _ = ∑ j₁ ∈ I, ∑ r ∈ range K, ∑ s ∈ range K, ∑ j₂ ∈ I,
            e (((r : ℝ) - (s : ℝ)) * x j₁) * starRingEnd ℂ (e (((r : ℝ) - (s : ℝ)) * x j₂)) := by
          refine Finset.sum_congr rfl fun j₁ _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r ∈ range K, ∑ j₁ ∈ I, ∑ s ∈ range K, ∑ j₂ ∈ I,
            e (((r : ℝ) - (s : ℝ)) * x j₁) * starRingEnd ℂ (e (((r : ℝ) - (s : ℝ)) * x j₂)) := by
          exact Finset.sum_comm
      _ = ∑ r ∈ range K, ∑ s ∈ range K, ∑ j₁ ∈ I, ∑ j₂ ∈ I,
            e (((r : ℝ) - (s : ℝ)) * x j₁) * starRingEnd ℂ (e (((r : ℝ) - (s : ℝ)) * x j₂)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r ∈ range K, ∑ s ∈ range K,
            (∑ j₁ ∈ I, e (((r : ℝ) - (s : ℝ)) * x j₁)) *
              starRingEnd ℂ (∑ j₂ ∈ I, e (((r : ℝ) - (s : ℝ)) * x j₂)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ r ∈ range K, ∑ s ∈ range K,
            ((‖∑ j ∈ I, e (((r : ℝ) - (s : ℝ)) * x j)‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          exact (erdos987_norm_sq_eq _).symm
  have hR := Complex.ofReal_injective hC
  rw [hR]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [erdos987_norm_sum_sub_eq_dist]

private lemma erdos987_sum_dist_le {K r : ℕ} (hr : r < K) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ s ∈ range K, f (Nat.dist r s) ≤ f 0 + 2 * ∑ k ∈ Finset.Ico 1 K, f k := by
  have hsplit : ∑ s ∈ range K, f (Nat.dist r s) =
      (∑ s ∈ range r, f (Nat.dist r s)) + f (Nat.dist r r) +
        ∑ s ∈ Finset.Ico (r + 1) K, f (Nat.dist r s) := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun s => f (Nat.dist r s)) (show r ≤ K by omega)).symm
    rw [h1]
    have hsing : Finset.Ico r (r + 1) = {r} := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    have h2 : ∑ s ∈ Finset.Ico r K, f (Nat.dist r s) =
        f (Nat.dist r r) + ∑ s ∈ Finset.Ico (r + 1) K, f (Nat.dist r s) := by
      have := (Finset.sum_Ico_consecutive (fun s => f (Nat.dist r s))
        (show r ≤ r + 1 by omega) (show r + 1 ≤ K by omega)).symm
      rw [this, hsing, Finset.sum_singleton]
    rw [h2, add_assoc]
  rw [hsplit, Nat.dist_self]
  have hleft : ∑ s ∈ range r, f (Nat.dist r s) ≤ ∑ k ∈ Finset.Ico 1 K, f k := by
    have hcongr : ∑ s ∈ range r, f (Nat.dist r s) = ∑ s ∈ range r, f (r - s) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      rw [Nat.dist_eq_sub_of_le_right hs.le]
    rw [hcongr]
    have himg : ∑ s ∈ range r, f (r - s) = ∑ k ∈ (range r).image (fun s => r - s), f k := by
      symm
      refine Finset.sum_image ?_
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hf k)
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    rw [Finset.mem_range] at hs
    rw [Finset.mem_Ico]
    omega
  have hright : ∑ s ∈ Finset.Ico (r + 1) K, f (Nat.dist r s) ≤ ∑ k ∈ Finset.Ico 1 K, f k := by
    have hcongr : ∑ s ∈ Finset.Ico (r + 1) K, f (Nat.dist r s) =
        ∑ s ∈ Finset.Ico (r + 1) K, f (s - r) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      rw [Nat.dist_eq_sub_of_le (by omega)]
    rw [hcongr]
    have himg : ∑ s ∈ Finset.Ico (r + 1) K, f (s - r) =
        ∑ k ∈ (Finset.Ico (r + 1) K).image (fun s => s - r), f k := by
      symm
      refine Finset.sum_image ?_
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hf k)
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    rw [Finset.mem_Ico] at hs ⊢
    omega
  linarith

private lemma erdos987_fejer_ineq (x : ℕ → ℝ) (I : Finset ℕ) {K : ℕ} (hK : 0 < K) :
    (I.card : ℝ) * (K : ℝ) ≤
      (I.card : ℝ) ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2 := by
  have hlow : (I.card : ℝ) * (K : ℝ) ^ 2 ≤
      ∑ j₁ ∈ I, ∑ j₂ ∈ I, ‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))‖ ^ 2 := by
    calc (I.card : ℝ) * (K : ℝ) ^ 2
        = ∑ _j₁ ∈ I, (K : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I, ‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))‖ ^ 2 := by
        refine Finset.sum_le_sum fun j₁ hj₁ => ?_
        have hdiag : ‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₁))‖ ^ 2 = (K : ℝ) ^ 2 := by
          simp [erdos987_e_zero]
        rw [← hdiag]
        exact Finset.single_le_sum
          (f := fun j₂ => ‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))‖ ^ 2)
          (fun j₂ _ => sq_nonneg _) hj₁
  have hup : ∑ j₁ ∈ I, ∑ j₂ ∈ I, ‖∑ r ∈ range K, e ((r : ℝ) * (x j₁ - x j₂))‖ ^ 2 ≤
      (K : ℝ) * ((I.card : ℝ) ^ 2 +
        2 * ∑ k ∈ Finset.Ico 1 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2) := by
    rw [erdos987_fejer_parseval]
    calc ∑ r ∈ range K, ∑ s ∈ range K, ‖∑ j ∈ I, e (((Nat.dist r s : ℕ) : ℝ) * x j)‖ ^ 2
        ≤ ∑ _r ∈ range K,
            (‖∑ j ∈ I, e (((0 : ℕ) : ℝ) * x j)‖ ^ 2 +
              2 * ∑ k ∈ Finset.Ico 1 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_range] at hr
          exact erdos987_sum_dist_le hr (fun m => ‖∑ j ∈ I, e ((m : ℝ) * x j)‖ ^ 2)
            (fun _ => sq_nonneg _)
      _ = (K : ℝ) * ((I.card : ℝ) ^ 2 +
            2 * ∑ k ∈ Finset.Ico 1 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 2
          simp [erdos987_e_zero]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hcomb : (K : ℝ) * ((I.card : ℝ) * (K : ℝ)) ≤
      (K : ℝ) * ((I.card : ℝ) ^ 2 +
        2 * ∑ k ∈ Finset.Ico 1 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hcomb hKpos

private lemma erdos987_exists_bound_of_A_lt {x : ℕ → ℝ} {k : ℕ} {B : ℝ}
    (h : A x k < (B : EReal)) :
    ∃ N : ℕ, ∀ n ≥ N, ‖∑ j ∈ range n, e ((k : ℝ) * x j)‖ ≤ B := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((‖∑ j ∈ range n, e ((k : ℝ) * x j)‖ : ℝ) : EReal) < (B : EReal) :=
    Filter.eventually_lt_of_limsup_lt h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  exact (EReal.coe_lt_coe_iff.mp (hN n hn)).le

theorem erdos_987.variants.sqrt_lower_bound
    (x : ℕ → ℝ) (hx : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ᶠ k : ℕ in atTop, ((c * Real.sqrt k : ℝ) : EReal) ≤ A x k := by
  have _ := hx
  by_contra hnot
  have hall : ∀ c > 0, ∀ᶠ k : ℕ in atTop, A x k < ((c * Real.sqrt k : ℝ) : EReal) := by
    intro c hc
    have hnf : ¬ ∃ᶠ k : ℕ in atTop, ((c * Real.sqrt k : ℝ) : EReal) ≤ A x k :=
      fun hf => hnot ⟨c, hc, hf⟩
    rw [Filter.not_frequently] at hnf
    exact hnf.mono fun k hk => not_le.mp hk
  have h1 := hall 1 zero_lt_one
  rw [Filter.eventually_atTop] at h1
  obtain ⟨K1', hK1'⟩ := h1
  let K1 : ℕ := max K1' 1
  have hK1_pos : 1 ≤ K1 := le_max_right K1' 1
  have hK1_bound : ∀ k ≥ K1, A x k < ((Real.sqrt k : ℝ) : EReal) := by
    intro k hk
    have := hK1' k (le_trans (le_max_left K1' 1) hk)
    simpa only [one_mul] using this
  let ε : ℝ := 1 / (16 * (K1 : ℝ))
  have hε_pos : 0 < ε := by positivity
  have h2 := hall ε hε_pos
  rw [Filter.eventually_atTop] at h2
  obtain ⟨K2', hK2'⟩ := h2
  let K2 : ℕ := max K2' K1
  have hK12 : K1 ≤ K2 := le_max_right K2' K1
  have hK2_bound : ∀ k ≥ K2, A x k < ((ε * Real.sqrt k : ℝ) : EReal) :=
    fun k hk => hK2' k (le_trans (le_max_left K2' K1) hk)
  let L : ℕ := 3 * K2 + 1
  let K : ℕ := 4 * K1 * L
  have hK2K : K2 ≤ K := by
    dsimp only [K, L]
    have hle1 : K2 ≤ 3 * K2 + 1 := by omega
    have hle2 : 3 * K2 + 1 ≤ 4 * K1 * (3 * K2 + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hK_pos : 0 < K := by
    dsimp only [K, L]
    positivity
  let B : ℕ → ℝ := fun k => if k < K2 then Real.sqrt k else ε * Real.sqrt k
  have hA_lt_B : ∀ k ∈ Finset.Ico K1 K, A x k < (B k : EReal) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    dsimp only [B]
    split_ifs with hlt
    · exact hK1_bound k hk.1
    · exact hK2_bound k (not_lt.mp hlt)
  have hexN : ∀ k : {k // k ∈ Finset.Ico K1 K}, ∃ N : ℕ,
      ∀ n ≥ N, ‖∑ j ∈ range n, e ((k.1 : ℝ) * x j)‖ ≤ B k.1 :=
    fun k => erdos987_exists_bound_of_A_lt (hA_lt_B k.1 k.2)
  choose N_of hN_of using hexN
  let N : ℕ := (Finset.Ico K1 K).attach.sup N_of
  let I : Finset ℕ := Finset.Ico N (N + L)
  have hI_card : I.card = L := by
    dsimp only [I]
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hS_bound : ∀ k ∈ Finset.Ico K1 K,
      ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2 ≤ 4 * (B k) ^ 2 := by
    intro k hk
    have hNk_le : N_of ⟨k, hk⟩ ≤ N :=
      Finset.le_sup (f := N_of) (Finset.mem_attach _ ⟨k, hk⟩)
    have hsum1 : ‖∑ j ∈ range N, e ((k : ℝ) * x j)‖ ≤ B k :=
      hN_of ⟨k, hk⟩ N hNk_le
    have hsum2 : ‖∑ j ∈ range (N + L), e ((k : ℝ) * x j)‖ ≤ B k :=
      hN_of ⟨k, hk⟩ (N + L) (le_trans hNk_le (Nat.le_add_right N L))
    have hI_eq : ∑ j ∈ I, e ((k : ℝ) * x j) =
        (∑ j ∈ range (N + L), e ((k : ℝ) * x j)) - ∑ j ∈ range N, e ((k : ℝ) * x j) :=
      Finset.sum_Ico_eq_sub (fun j => e ((k : ℝ) * x j)) (Nat.le_add_right N L)
    have hnorm : ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ≤ 2 * B k := by
      rw [hI_eq]
      calc ‖(∑ j ∈ range (N + L), e ((k : ℝ) * x j)) - ∑ j ∈ range N, e ((k : ℝ) * x j)‖
          ≤ ‖∑ j ∈ range (N + L), e ((k : ℝ) * x j)‖ + ‖∑ j ∈ range N, e ((k : ℝ) * x j)‖ :=
            norm_sub_le _ _
        _ ≤ B k + B k := add_le_add hsum2 hsum1
        _ = 2 * B k := by ring
    have hnonneg : 0 ≤ ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ := norm_nonneg _
    nlinarith
  have hpart1 : ∑ k ∈ Finset.Ico 1 K1, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2 ≤
      ((K1 : ℝ) - 1) * (L : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Ico 1 K1, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ico 1 K1, (L : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have htriv : ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ≤ (L : ℝ) := by
            calc ‖∑ j ∈ I, e ((k : ℝ) * x j)‖
                ≤ ∑ j ∈ I, ‖e ((k : ℝ) * x j)‖ := norm_sum_le I _
              _ = ∑ _j ∈ I, (1 : ℝ) := Finset.sum_congr rfl fun j _ => erdos987_norm_e _
              _ = (L : ℝ) := by rw [Finset.sum_const, hI_card, nsmul_eq_mul, mul_one]
          have hnn : 0 ≤ ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ := norm_nonneg _
          nlinarith
      _ = ((K1 : ℝ) - 1) * (L : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hK1_pos, Nat.cast_one]
  have hpart2 : ∑ k ∈ Finset.Ico K1 K2, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2 ≤
      4 * (K2 : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Ico K1 K2, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ico K1 K2, (4 * (K2 : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_all : k ∈ Finset.Ico K1 K := by
            rw [Finset.mem_Ico] at hk ⊢
            omega
          have hsb := hS_bound k hk_all
          rw [Finset.mem_Ico] at hk
          have hBk : B k = Real.sqrt k := if_pos hk.2
          rw [hBk, Real.sq_sqrt (Nat.cast_nonneg k)] at hsb
          have hk_le : (k : ℝ) ≤ (K2 : ℝ) := by exact_mod_cast hk.2.le
          linarith
      _ = ((K2 - K1 : ℕ) : ℝ) * (4 * (K2 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (K2 : ℝ) * (4 * (K2 : ℝ)) := by
          have hle : ((K2 - K1 : ℕ) : ℝ) ≤ (K2 : ℝ) := by exact_mod_cast Nat.sub_le K2 K1
          nlinarith
      _ = 4 * (K2 : ℝ) ^ 2 := by ring
  have hpart3 : ∑ k ∈ Finset.Ico K2 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2 ≤
      4 * ε ^ 2 * (K : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Ico K2 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ico K2 K, (4 * ε ^ 2 * (K : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_all : k ∈ Finset.Ico K1 K := by
            rw [Finset.mem_Ico] at hk ⊢
            omega
          have hsb := hS_bound k hk_all
          rw [Finset.mem_Ico] at hk
          have hBk : B k = ε * Real.sqrt k := if_neg (not_lt.mpr hk.1)
          rw [hBk, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at hsb
          have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2.le
          have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
          nlinarith
      _ = ((K - K2 : ℕ) : ℝ) * (4 * ε ^ 2 * (K : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (4 * ε ^ 2 * (K : ℝ)) := by
          have hle : ((K - K2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K K2
          have hnn : 0 ≤ 4 * ε ^ 2 * (K : ℝ) := by positivity
          nlinarith
      _ = 4 * ε ^ 2 * (K : ℝ) ^ 2 := by ring
  have htotal : ∑ k ∈ Finset.Ico 1 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2 =
      (∑ k ∈ Finset.Ico 1 K1, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2) +
      (∑ k ∈ Finset.Ico K1 K2, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2) +
      (∑ k ∈ Finset.Ico K2 K, ‖∑ j ∈ I, e ((k : ℝ) * x j)‖ ^ 2) := by
    rw [Finset.sum_Ico_consecutive _ hK1_pos hK12,
      Finset.sum_Ico_consecutive _ (le_trans hK1_pos hK12) hK2K]
  have hfejer := erdos987_fejer_ineq x I hK_pos
  rw [hI_card, htotal] at hfejer
  have hK_eq : (K : ℝ) = 4 * (K1 : ℝ) * (L : ℝ) := by
    dsimp only [K]
    push_cast
    ring
  have hL_eq : (L : ℝ) = 3 * (K2 : ℝ) + 1 := by
    dsimp only [L]
    push_cast
    ring
  have hK1_ge1 : (1 : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hK1_pos
  have hK1_ne : (K1 : ℝ) ≠ 0 := by linarith
  have hεK_eq : 8 * ε ^ 2 * (K : ℝ) ^ 2 = (1 / 2 : ℝ) * (L : ℝ) ^ 2 := by
    dsimp only [ε]
    rw [hK_eq]
    field_simp; ring
  have hKL_bound : (K1 : ℝ) * (L : ℝ) ^ 2 ≤ 8 * (K2 : ℝ) ^ 2 := by
    have h1 : (L : ℝ) * (K : ℝ) = 4 * (K1 : ℝ) * (L : ℝ) ^ 2 := by rw [hK_eq]; ring
    have h2 : (L : ℝ) ^ 2 + 2 * ((K1 : ℝ) - 1) * (L : ℝ) ^ 2 + (1 / 2 : ℝ) * (L : ℝ) ^ 2 ≤
        3 * (K1 : ℝ) * (L : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (L : ℝ)]
    linarith
  have hL2_le : (L : ℝ) ^ 2 ≤ (K1 : ℝ) * (L : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (L : ℝ)]
  have hK2_nn : (0 : ℝ) ≤ (K2 : ℝ) := Nat.cast_nonneg K2
  nlinarith

end OpenProofs.Erdos987
