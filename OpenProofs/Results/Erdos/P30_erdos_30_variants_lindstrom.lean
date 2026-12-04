import FormalConjectures.ErdosProblems.«30»

/-!
# `Erdos30.erdos_30.variants.lindstrom`

Upstream: `Erdos30.erdos_30.variants.lindstrom` (category research solved), `FormalConjectures/ErdosProblems/30.lean` line 88.
Proof idea: Lindström's double-counting argument (1969). Given a Sidon set `A ⊆ {1, …, N}` of size `n`
sorted as `a_0 < a_1 < ⋯ < a_{n-1}` and a window parameter `k = ⌊N^(1/4)⌋ + 1`, if `n ≤ k` the bound
holds directly. Otherwise consider all `M = ∑_{r=1}^k (n - r)` index-bounded differences `a_{i+r} - a_i`
(`1 ≤ r ≤ k`, `0 ≤ i < n - r`). Since `A` is Sidon, these `M` positive differences are pairwise distinct,
so their sum `S` satisfies `M(M + 1) ≤ 2S`. Telescoping each `r`-step sum gives `∑_i (a_{i+r} - a_i) ≤ r N`,
hence `M(M + 1) ≤ k(k + 1) N`, which implies `M ≤ (k + 1/2) √N` and, since `(k - N^(1/4))^2 ≤ 1 ≤ k`,
yields `n ≤ √N + N^(1/4) + 1`.
-/

open Filter
open scoped Asymptotics Pointwise
open Erdos30

namespace OpenProofs.Erdos30

/-- Twice the sum of `1, …, k` equals `k * (k + 1)`. -/
theorem lindstrom_two_mul_sum_Icc (k : ℕ) :
    2 * ∑ r ∈ Finset.Icc 1 k, r = k * (k + 1) := by
  induction k with
  | zero => simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, mul_zero,
      zero_mul]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.mul_add, ih]
    ring

/-- Twice the sum of `1, …, m` indexed by `range m` equals `m * (m + 1)`. -/
theorem lindstrom_two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- The sum of `M` distinct positive natural numbers is at least `M * (M + 1) / 2`. -/
theorem lindstrom_card_mul_succ_le_two_mul_sum (D : Finset ℕ) (hpos : ∀ d ∈ D, 1 ≤ d) :
    D.card * (D.card + 1) ≤ 2 * ∑ d ∈ D, d := by
  set m := D.card
  let e : Fin m ↪o ℕ := D.orderEmbOfFin rfl
  have hbound : ∀ k (hk : k < m), k + 1 ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact hpos _ (Finset.orderEmbOfFin_mem D rfl ⟨0, hk⟩)
    | succ k ih =>
      intro hk
      have hprev : k + 1 ≤ e ⟨k, by omega⟩ := ih (by omega)
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hD_eq : Finset.univ.image (fun i : Fin m => e i) = D := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem D rfl i
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hsum_eq : ∑ d ∈ D, d = ∑ i : Fin m, e i := by
    rw [← hD_eq, Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
  have hsum_ge : ∑ i : Fin m, (i.1 + 1) ≤ ∑ i : Fin m, e i :=
    Finset.sum_le_sum fun i _ => hbound i.1 i.2
  rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) m] at hsum_ge
  have htri := lindstrom_two_mul_sum_range_succ m
  omega

/-- Telescoping upper bound for `r`-step differences of a nondecreasing sequence bounded by `N`. -/
theorem lindstrom_telescope_le (f : ℕ → ℕ) (n r N : ℕ) (hr : r ≤ n)
    (hmono : ∀ i, i + r < n → f i ≤ f (i + r)) (hle : ∀ i < n, f i ≤ N) :
    ∑ i ∈ Finset.range (n - r), (f (i + r) - f i) ≤ r * N := by
  have h1 : (∑ i ∈ Finset.range (n - r), (f (i + r) - f i)) +
      ∑ i ∈ Finset.range (n - r), f i = ∑ i ∈ Finset.range (n - r), f (i + r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Nat.sub_add_cancel (hmono i (by omega))
  have hcomm : ∑ i ∈ Finset.range (n - r), f (i + r) =
      ∑ i ∈ Finset.range (n - r), f (r + i) :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]
  have h2 : ∑ j ∈ Finset.range n, f j =
      (∑ i ∈ Finset.range r, f i) + ∑ i ∈ Finset.range (n - r), f (r + i) := by
    have hnr : r + (n - r) = n := Nat.add_sub_of_le hr
    conv_lhs => rw [← hnr]
    exact Finset.sum_range_add f r (n - r)
  have h3 : ∑ j ∈ Finset.range n, f j =
      (∑ i ∈ Finset.range (n - r), f i) + ∑ t ∈ Finset.range r, f ((n - r) + t) := by
    have hnr' : (n - r) + r = n := Nat.sub_add_cancel hr
    conv_lhs => rw [← hnr']
    exact Finset.sum_range_add f (n - r) r
  have h4 : ∑ t ∈ Finset.range r, f ((n - r) + t) ≤ r * N := by
    calc ∑ t ∈ Finset.range r, f ((n - r) + t)
        ≤ ∑ _t ∈ Finset.range r, N := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_range] at ht
          exact hle _ (by omega)
      _ = r * N := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- Lindström's combinatorial inequality for a Sidon set `A ⊆ {1, …, N}` and `k ≤ |A|`. -/
theorem lindstrom_sidon_ineq (A : Finset ℕ) (N k : ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) (hk : k ≤ A.card) :
    let M := ∑ r ∈ Finset.Icc 1 k, (A.card - r)
    2 * M + k * (k + 1) = 2 * k * A.card ∧ M * (M + 1) ≤ k * (k + 1) * N := by
  intro M
  set n := A.card
  let e : Fin n ↪o ℕ := A.orderEmbOfFin rfl
  let f : ℕ → ℕ := fun i => if h : i < n then e ⟨i, h⟩ else 0
  have hf_mem : ∀ i (hi : i < n), f i ∈ A := by
    intro i hi
    simp only [f, dif_pos hi]
    exact Finset.orderEmbOfFin_mem A rfl ⟨i, hi⟩
  have hf_le : ∀ i < n, f i ≤ N := fun i hi => (Finset.mem_Icc.mp (hA (hf_mem i hi))).2
  have hf_lt : ∀ i j, i < j → j < n → f i < f j := by
    intro i j hij hjn
    simp only [f, dif_pos (by omega : i < n), dif_pos hjn]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  have hf_inj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj hfeq
    simp only [f, dif_pos hi, dif_pos hj] at hfeq
    exact congrArg Fin.val (e.injective hfeq)
  constructor
  · have hsum_add : M + ∑ r ∈ Finset.Icc 1 k, r = k * n := by
      dsimp only [M]
      rw [← Finset.sum_add_distrib]
      have hcongr : ∀ r ∈ Finset.Icc 1 k, (n - r) + r = n := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1]
    have htri := lindstrom_two_mul_sum_Icc k
    linarith
  · let I : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 k).sigma fun r => Finset.range (n - r)
    let g : (Σ _ : ℕ, ℕ) → ℕ := fun p => f (p.2 + p.1) - f p.2
    have hI_card : I.card = M := by
      dsimp only [I, M]
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun r _ => Finset.card_range (n - r)
    have hg_inj : Set.InjOn g (I : Set (Σ _ : ℕ, ℕ)) := by
      intro ⟨r₁, i₁⟩ h₁ ⟨r₂, i₂⟩ h₂ heq
      simp only [Finset.mem_coe, I, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h₁ h₂
      have hlt₁ : f i₁ < f (i₁ + r₁) := hf_lt i₁ (i₁ + r₁) (by omega) (by omega)
      have hlt₂ : f i₂ < f (i₂ + r₂) := hf_lt i₂ (i₂ + r₂) (by omega) (by omega)
      have hpair := Finset.IsSidon.eq_of_tsub hS
        (hf_mem (i₁ + r₁) (by omega)) (hf_mem i₁ (by omega))
        (hf_mem (i₂ + r₂) (by omega)) (hf_mem i₂ (by omega))
        hlt₁ hlt₂ heq
      have hi : i₁ = i₂ := hf_inj i₁ i₂ (by omega) (by omega) hpair.2
      have hir : i₁ + r₁ = i₂ + r₂ := hf_inj (i₁ + r₁) (i₂ + r₂) (by omega) (by omega) hpair.1
      have hr : r₁ = r₂ := by omega
      subst hr
      subst hi
      rfl
    let D : Finset ℕ := I.image g
    have hD_pos : ∀ d ∈ D, 1 ≤ d := by
      intro d hd
      obtain ⟨⟨r, i⟩, hp, rfl⟩ := Finset.mem_image.mp hd
      simp only [I, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
      have hlt := hf_lt i (i + r) (by omega) (by omega)
      dsimp only [g]
      omega
    have hD_card : D.card = M := (Finset.card_image_of_injOn hg_inj).trans hI_card
    have hD_sum : ∑ d ∈ D, d = ∑ p ∈ I, g p :=
      Finset.sum_image fun x hx y hy hxy => hg_inj hx hy hxy
    have hlow : M * (M + 1) ≤ 2 * ∑ p ∈ I, g p := by
      rw [← hD_card, ← hD_sum]
      exact lindstrom_card_mul_succ_le_two_mul_sum D hD_pos
    have hup : ∑ p ∈ I, g p ≤ (∑ r ∈ Finset.Icc 1 k, r) * N := by
      dsimp only [I, g]
      rw [Finset.sum_sigma, Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      exact lindstrom_telescope_le f n r N (by omega)
        (fun i hi => (hf_lt i (i + r) (by omega) hi).le) hf_le
    have htri := lindstrom_two_mul_sum_Icc k
    calc M * (M + 1)
        ≤ 2 * ∑ p ∈ I, g p := hlow
      _ ≤ 2 * ((∑ r ∈ Finset.Icc 1 k, r) * N) := Nat.mul_le_mul_left 2 hup
      _ = (2 * ∑ r ∈ Finset.Icc 1 k, r) * N := (Nat.mul_assoc 2 _ N).symm
      _ = k * (k + 1) * N := by rw [htri]

theorem erdos_30.variants.lindstrom (N : ℕ) :
    (h N : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  set S := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)
  have hSne : S.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, ?_⟩
    intro i₁ hi₁
    exact False.elim (Finset.notMem_empty i₁ hi₁)
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup S hSne Finset.card
  rw [hA_eq]
  rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
  obtain ⟨hsub, hS⟩ := hA_mem
  set x : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hx2 : x ^ 2 = (N : ℝ).sqrt := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [x]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (4⁻¹ : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hx4 : x ^ 4 = (N : ℝ) := by
    have hsq : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [hsq, hx2, Real.sq_sqrt (Nat.cast_nonneg N)]
  set k : ℕ := ⌊x⌋₊ + 1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast this
  have hk_gt : x < (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact Nat.lt_floor_add_one x
  have hk_le : (k : ℝ) ≤ x + 1 := by
    dsimp only [k]
    push_cast
    linarith [Nat.floor_le hx0]
  rcases le_or_gt A.card k with hlek | hgtk
  · have hleR : (A.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlek
    rw [← hx2]
    nlinarith
  · obtain ⟨hMeq, hMineq⟩ := lindstrom_sidon_ineq A N k hS hsub (le_of_lt hgtk)
    set M := ∑ r ∈ Finset.Icc 1 k, (A.card - r)
    have hMeqR : 2 * (M : ℝ) + (k : ℝ) * ((k : ℝ) + 1) = 2 * (k : ℝ) * (A.card : ℝ) := by
      exact_mod_cast hMeq
    have hMineqR : (M : ℝ) * ((M : ℝ) + 1) ≤ (k : ℝ) * ((k : ℝ) + 1) * (N : ℝ) := by
      exact_mod_cast hMineq
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hM_sq : (M : ℝ) ^ 2 ≤ (((k : ℝ) + 1 / 2) * x ^ 2) ^ 2 := by
      have h1 : (M : ℝ) ^ 2 ≤ (M : ℝ) * ((M : ℝ) + 1) := by nlinarith
      have h2 : (k : ℝ) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1 / 2) ^ 2 := by nlinarith
      have h3 : 0 ≤ x ^ 4 := by positivity
      rw [← hx4] at hMineqR
      nlinarith
    have hM_le : (M : ℝ) ≤ ((k : ℝ) + 1 / 2) * x ^ 2 := by
      have hR0 : 0 ≤ ((k : ℝ) + 1 / 2) * x ^ 2 := by positivity
      nlinarith
    have hkx : ((k : ℝ) - x) ^ 2 ≤ (k : ℝ) := by nlinarith
    have hfinal : 2 * (k : ℝ) * (A.card : ℝ) ≤ 2 * (k : ℝ) * (x ^ 2 + x + 1) := by nlinarith
    rw [← hx2]
    nlinarith

end OpenProofs.Erdos30
