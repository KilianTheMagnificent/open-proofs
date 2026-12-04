import FormalConjectures.ErdosProblems.«627»
import OpenProofs.Results.Erdos.P627_erdos_627_variants_lower
import OpenProofs.Results.Erdos.P627_erdos_627_variants_upper

/-!
# `Erdos627.erdos_627.variants.conditional`

Upstream: `Erdos627.erdos_627.variants.conditional` (category research solved),
`FormalConjectures/ErdosProblems/627.lean` line 132 ([AFM25, Theorem 1.2]).
Proof idea: Assuming `R(s, t) ≤ R(k)` whenever `s * t ≤ k ^ 2` and `log₂ R(k) / k → ℓ`, we prove
`f(n) / (n / (log₂ n)^2) → ℓ ^ 2` via `tendsto_order`:
1. Bridge `completeGraph (Fin k) ⊑ G` with `∃ C, G.IsNClique k C` to transfer our exported bounds
   (`erdos627_exists_graph_no_clique_indep`, `erdos627_ramsey_choose`,
   `erdos627_choose_le_two_rpow_sqrt`) to `classicalRamsey` and `diagonalRamsey`, showing
   `1 / 2 ≤ ℓ ≤ 2` (in particular `ℓ > 0`).
2. Lower half (`a < ℓ ^ 2`): pick `b` with `0 < b < ℓ` and `a < b ^ 2`. For large `n`
   (`L = log₂ n`), setting `m = ⌊L / b⌋` gives `n = 2 ^ L < 2 ^ (b * (m + 1)) ≤ R(m + 1)`, so
   there exists a graph on `Fin n` with no `(m + 1)`-clique or `(m + 1)`-independent set; by
   `erdos627_ratio_ge_of_no_clique_indep`, `f(n) ≥ n / m ^ 2 ≥ b ^ 2 * n / L ^ 2`.
3. Upper half (`ℓ ^ 2 < d`): set `δ = d - ℓ ^ 2 > 0`, pick `b > ℓ` with `b ^ 2 ≤ ℓ ^ 2 + δ / 4`,
   large integer `M` with `((M + 1) / (M - 1)) * b ^ 2 ≤ ℓ ^ 2 + δ / 2`, and large `K`. For large
   `n`, set `r = ⌊((K - 1) / K) L⌋` and `k = ⌊r / b⌋` so `R(k) ≤ 2 ^ r` and `(M + k ^ 2) ^ M ≤ 2 ^ r`.
   For any `G` on `Fin n` with `ω = G.cliqueNum ≥ 1`:
   - `ω ≥ k ^ 2`: trivially `χ / ω ≤ n / k ^ 2`.
   - `ω < M`: Erdős–Szekeres gives `R(ω + 1, k ^ 2) ≤ (M + k ^ 2) ^ M ≤ 2 ^ r`, so greedy coloring
     yields `χ / ω ≤ n / k ^ 2 + 2 ^ r`.
   - `M ≤ ω < k ^ 2 < M * ω`: Erdős–Szekeres gives `R(ω + 1, M) ≤ (M + k ^ 2) ^ M ≤ 2 ^ r`, so
     greedy coloring yields `χ / ω ≤ n / k ^ 2 + 2 ^ r`.
   - `M ≤ ω` and `M * ω ≤ k ^ 2`: set `t = k ^ 2 / (ω + 1) ≥ 1`; then `(ω + 1) * t ≤ k ^ 2` gives
     `R(ω + 1, t) ≤ R(k) ≤ 2 ^ r`, and `(M - 1) * k ^ 2 ≤ (M + 1) * (ω * t)`, so greedy coloring
     yields `χ / ω ≤ ((M + 1) / (M - 1)) * (n / k ^ 2) + 2 ^ r`.
   Together `f(n) / (n / L ^ 2) ≤ ℓ ^ 2 + 7 * δ / 8 < d`.
-/

open Filter SimpleGraph
open scoped Topology Asymptotics
open Erdos627

namespace OpenProofs.Erdos627

private lemma erdos627_cond_two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ j 1, Nat.choose_one_right, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases j with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel]
      ring

private lemma erdos627_cond_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : 1 * n.choose k ≤ k.factorial * n.choose k :=
    Nat.mul_le_mul_right _ (Nat.factorial_pos k)
  rw [one_mul, ← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow n k)

private lemma erdos627_cond_cube_le_pow (q : ℕ) : q ^ 3 ≤ 8 * 2 ^ q := by
  induction q with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> norm_num
    · have hk4 : 4 ≤ k := by omega
      have h1 : 3 * k + 1 ≤ k ^ 2 := by nlinarith
      have h2 : 4 * k ^ 2 ≤ k ^ 3 := by
        calc 4 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk4
          _ = k ^ 3 := by ring
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        linarith [show (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 by ring]
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
        _ ≤ 2 * (8 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 8 * 2 ^ (k + 1) := by ring

private lemma erdos627_cond_sq_le_two_pow {a : ℕ} (ha : 4 ≤ a) : a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hstep : (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith
    calc (j + 1) ^ 2 ≤ 2 * j ^ 2 := hstep
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) := by ring

private lemma erdos627_cond_poly_le_two_pow {M r k : ℕ} (hM : 2 ≤ M) (hk : k ≤ 2 * r)
    (hrM : M ≤ r) (hr : 2 * M * (12 * M) ≤ r) :
    (M + k ^ 2) ^ M ≤ 2 ^ r := by
  let a : ℕ := r / (2 * M)
  have h2M_pos : 0 < 2 * M := by omega
  have ha_ge_12M : 12 * M ≤ a :=
    (Nat.le_div_iff_mul_le h2M_pos).mpr (by nlinarith)
  have ha_ge4 : 4 ≤ a := by omega
  have hdm : 2 * M * a + r % (2 * M) = r := Nat.div_add_mod r (2 * M)
  have hmod : r % (2 * M) < 2 * M := Nat.mod_lt r h2M_pos
  have hr_le : r ≤ 4 * M * a := by nlinarith
  have h3r_le_2a : 3 * r ≤ 2 ^ a := by
    have hsq : 3 * r ≤ a ^ 2 := by
      calc 3 * r ≤ 3 * (4 * M * a) := Nat.mul_le_mul_left 3 hr_le
        _ = (12 * M) * a := by ring
        _ ≤ a * a := Nat.mul_le_mul_right a ha_ge_12M
        _ = a ^ 2 := by ring
    exact hsq.trans (erdos627_cond_sq_le_two_pow ha_ge4)
  have hbase : M + k ^ 2 ≤ (3 * r) ^ 2 := by
    have hk2 : k ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have hr1 : 1 ≤ r := by omega
    nlinarith
  have hmul_le : a * (2 * M) ≤ r := by rw [mul_comm]; omega
  calc (M + k ^ 2) ^ M
      ≤ ((3 * r) ^ 2) ^ M := Nat.pow_le_pow_left hbase M
    _ = (3 * r) ^ (2 * M) := by rw [← pow_mul]
    _ ≤ (2 ^ a) ^ (2 * M) := Nat.pow_le_pow_left h3r_le_2a (2 * M)
    _ = 2 ^ (a * (2 * M)) := by rw [← pow_mul]
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hmul_le

private lemma erdos627_cond_isContained_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    (completeGraph (Fin k)).IsContained G ↔ ∃ C : Finset V, G.IsNClique k C := by
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.image f.toHom, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hij : i ≠ j := fun h => huv (congrArg f.toHom h)
      exact f.toHom.map_rel' hij
    · rw [Finset.card_image_of_injective _ f.injective', Finset.card_univ, Fintype.card_fin]
  · rintro ⟨C, hC⟩
    let e : Fin k ≃ C := (C.equivFin.trans (finCongr hC.card_eq)).symm
    have he_inj : Function.Injective (fun i : Fin k => (e i).1) :=
      fun i j h => e.injective (Subtype.ext h)
    refine ⟨⟨⟨fun i => (e i).1, fun {i j} hij => ?_⟩, he_inj⟩⟩
    exact hC.isClique (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2)
      (fun h => hij (he_inj h))

private lemma erdos627_cond_ramsey_mem {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ((s - 1) + (t - 1)).choose (s - 1) ∈
      { n : ℕ | ∀ C : SimpleGraph (Fin n),
          (completeGraph (Fin s)).IsContained C ∨ (completeGraph (Fin t)).IsContained Cᶜ } := by
  intro C
  classical
  have hcard : ((s - 1) + (t - 1)).choose (s - 1) ≤
      (Finset.univ : Finset (Fin (((s - 1) + (t - 1)).choose (s - 1)))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
  rcases erdos627_ramsey_choose C (s - 1) (t - 1) Finset.univ hcard with
      ⟨K, _, hK⟩ | ⟨I, _, hI⟩
  · refine Or.inl ((erdos627_cond_isContained_iff C s).mpr ⟨K, ?_⟩)
    rwa [Nat.sub_add_cancel hs] at hK
  · refine Or.inr ((erdos627_cond_isContained_iff Cᶜ t).mpr ⟨I, ?_⟩)
    rwa [Nat.sub_add_cancel ht] at hI

private lemma erdos627_cond_ramsey_le_choose {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    classicalRamsey s t ≤ ((s - 1) + (t - 1)).choose (s - 1) := by
  change sInf { n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin s)).IsContained C ∨ (completeGraph (Fin t)).IsContained Cᶜ } ≤ _
  exact Nat.sInf_le (erdos627_cond_ramsey_mem hs ht)

private lemma erdos627_cond_ramsey_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (S : Finset V) (hS : classicalRamsey s t ≤ S.card) :
    (∃ C : Finset V, C ⊆ S ∧ G.IsNClique s C) ∨
    (∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsNClique t I) := by
  let Rset : Set ℕ := { n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin s)).IsContained C ∨ (completeGraph (Fin t)).IsContained Cᶜ }
  have hmem : classicalRamsey s t ∈ Rset :=
    Nat.sInf_mem ⟨((s - 1) + (t - 1)).choose (s - 1), erdos627_cond_ramsey_mem hs ht⟩
  let r : ℕ := classicalRamsey s t
  let e : Fin S.card ≃ S := S.equivFin.symm
  let φ : Fin r → V := fun i => (e (Fin.castLE hS i)).1
  have hφ_inj : Function.Injective φ := fun i j h => by
    have hij : Fin.castLE hS i = Fin.castLE hS j := e.injective (Subtype.ext h)
    exact Fin.ext (by have := congrArg Fin.val hij; exact this)
  let H : SimpleGraph (Fin r) :=
    { Adj := fun i j => G.Adj (φ i) (φ j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (φ i) h⟩ }
  rcases hmem H with hC | hI
  · obtain ⟨K, hK⟩ := (erdos627_cond_isContained_iff H s).mp hC
    refine Or.inl ⟨K.image φ, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact (e (Fin.castLE hS i)).2
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hK.isClique (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj)
        (fun h => huv (congrArg φ h))
    · rw [Finset.card_image_of_injective _ hφ_inj, hK.card_eq]
  · obtain ⟨K, hK⟩ := (erdos627_cond_isContained_iff Hᶜ t).mp hI
    refine Or.inr ⟨K.image φ, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact (e (Fin.castLE hS i)).2
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hadj := hK.isClique (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj)
        (fun h => huv (congrArg φ h))
      exact ⟨huv, hadj.2⟩
    · rw [Finset.card_image_of_injective _ hφ_inj, hK.card_eq]

private lemma erdos627_cond_exists_avoiding {n k : ℕ} (h : n < diagonalRamsey k) :
    ∃ G : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n), ¬ G.IsNClique k s) ∧
      (∀ s : Finset (Fin n), ¬ Gᶜ.IsNClique k s) := by
  by_contra hall
  push Not at hall
  have hmem : n ∈ { m : ℕ | ∀ C : SimpleGraph (Fin m),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ } := by
    intro C
    by_cases hC : ∃ s : Finset (Fin n), C.IsNClique k s
    · exact Or.inl ((erdos627_cond_isContained_iff C k).mpr hC)
    · push Not at hC
      exact Or.inr ((erdos627_cond_isContained_iff Cᶜ k).mpr (hall C hC))
  have hle : diagonalRamsey k ≤ n := Nat.sInf_le hmem
  omega

private lemma erdos627_cond_ell_bounds {ℓ : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ)) :
    (1 / 2 : ℝ) ≤ ℓ ∧ ℓ ≤ 2 := by
  constructor
  · by_contra hlt
    push Not at hlt
    let ε : ℝ := (1 / 2 - ℓ) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let K₀ : ℕ := max 3 (Nat.ceil (1 / ε) + 1)
    have hev : ∀ᶠ k : ℕ in atTop,
        1 / 2 - ε ≤ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩
      have hk3 : 3 ≤ k := le_trans (le_max_left _ _) hk
      let m : ℕ := (k - 1) / 2
      let n : ℕ := 2 ^ m
      have hkm_le : k * m ≤ k.choose 2 := by
        have h2m : 2 * m ≤ k - 1 := by omega
        have hch := erdos627_cond_two_mul_choose_two k
        have : 2 * (k * m) ≤ k * (k - 1) := by
          calc 2 * (k * m) = k * (2 * m) := by ring
            _ ≤ k * (k - 1) := Nat.mul_le_mul_left k h2m
        omega
      have hpow_le : n ^ k ≤ 2 ^ k.choose 2 := by
        dsimp only [n]
        rw [← pow_mul, mul_comm m k]
        exact Nat.pow_le_pow_right (by norm_num) hkm_le
      have hcount : 2 * n.choose k < 2 ^ k.choose 2 := by
        have hfac_gt : 2 < k.factorial := by
          have hle : (3 : ℕ).factorial ≤ k.factorial := Nat.factorial_le hk3
          have h3 : (3 : ℕ).factorial = 6 := by decide
          omega
        have hnk_pos : 0 < n ^ k := pow_pos (pow_pos (by norm_num) m) k
        have hch_le : k.factorial * n.choose k ≤ n ^ k :=
          Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k
        have hmul : k.factorial * (2 * n.choose k) < k.factorial * 2 ^ k.choose 2 := by
          calc k.factorial * (2 * n.choose k)
              = 2 * (k.factorial * n.choose k) := by ring
            _ ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 hch_le
            _ < k.factorial * n ^ k := Nat.mul_lt_mul_of_pos_right hfac_gt hnk_pos
            _ ≤ k.factorial * 2 ^ k.choose 2 := Nat.mul_le_mul_left _ hpow_le
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hgt : n < diagonalRamsey k := by
        obtain ⟨G, hω, hα⟩ := erdos627_exists_graph_no_clique_indep hcount
        by_contra hle
        have hle' : classicalRamsey k k ≤ (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          change diagonalRamsey k ≤ n
          omega
        rcases erdos627_cond_ramsey_spec G (by omega) (by omega) Finset.univ hle' with
            ⟨C, _, hC⟩ | ⟨I, _, hI⟩
        · exact hω C hC
        · exact hα I hI
      have hlog_ge : (m : ℝ) ≤ Real.logb 2 (diagonalRamsey k : ℝ) := by
        have h2m_le : (2 : ℝ) ^ m ≤ (diagonalRamsey k : ℝ) := by
          have : 2 ^ m ≤ diagonalRamsey k := hgt.le
          exact_mod_cast this
        have hlog2m : Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        calc (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ m) := hlog2m.symm
          _ ≤ Real.logb 2 (diagonalRamsey k : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) h2m_le
      have h2m_ge : k - 2 ≤ 2 * m := by omega
      have h2m_ge_r : (k : ℝ) - 2 ≤ 2 * (m : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (show k ≤ 2 * m + 2 by omega)
        push_cast at h
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_ge_inv : 1 / ε ≤ (k : ℝ) := by
        have h1 : Nat.ceil (1 / ε) ≤ k := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hk)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hεk : 1 ≤ ε * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_ge_inv hε.le
        rwa [mul_one_div, div_self hε.ne'] at this
      rw [le_div_iff₀ hk_pos]
      nlinarith
    have hle := ge_of_tendsto hlim hev
    dsimp only [ε] at hle
    linarith
  · have hev : ∀ᶠ k : ℕ in atTop,
        Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ) ≤ 2 := by
      refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rcases Nat.eq_zero_or_pos (diagonalRamsey k) with h0 | hpos
      · simp only [h0, Nat.cast_zero, Real.logb_zero, zero_div]
        norm_num
      · have hle_ch : diagonalRamsey k ≤ ((k - 1) + (k - 1)).choose (k - 1) :=
          erdos627_cond_ramsey_le_choose hk hk
        have hle_pow : (diagonalRamsey k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
          calc (diagonalRamsey k : ℝ)
              ≤ (((k - 1) + (k - 1)).choose (k - 1) : ℝ) := by exact_mod_cast hle_ch
            _ ≤ (2 : ℝ) ^ (2 * Real.sqrt (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))) :=
                erdos627_choose_le_two_rpow_sqrt (k - 1) (k - 1)
            _ = (2 : ℝ) ^ (2 * ((k - 1 : ℕ) : ℝ)) := by
                rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
            _ ≤ (2 : ℝ) ^ ((2 * k : ℕ) : ℝ) := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
                push_cast; linarith
            _ = (2 : ℝ) ^ (2 * k) := Real.rpow_natCast 2 (2 * k)
        have hlog_le : Real.logb 2 (diagonalRamsey k : ℝ) ≤ 2 * (k : ℝ) := by
          have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hpos) hle_pow
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul,
            Nat.cast_ofNat] at h
          exact h
        rw [div_le_iff₀ hk_pos]
        exact hlog_le
    exact le_of_tendsto hlim hev

private lemma erdos627_cond_ratio_le
    (hR : ∀ s t k : ℕ, s * t ≤ k ^ 2 → classicalRamsey s t ≤ diagonalRamsey k)
    {n M r k : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (hr_ram : diagonalRamsey k ≤ 2 ^ r) (hr_poly : (M + k ^ 2) ^ M ≤ 2 ^ r)
    (G : SimpleGraph (Fin n)) :
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤
      ((M : ℝ) + 1) / ((M : ℝ) - 1) * ((n : ℝ) / (k : ℝ) ^ 2) + (2 : ℝ) ^ r := by
  classical
  set ω : ℕ := G.cliqueNum
  have hω_pos : 1 ≤ ω := by
    let v₀ : Fin n := ⟨0, by omega⟩
    have hc : G.IsClique ({v₀} : Finset (Fin n)) := by
      simp only [Finset.coe_singleton, SimpleGraph.isClique_singleton]
    have hle := hc.card_le_cliqueNum
    simpa only [Finset.card_singleton] using hle
  have hω_pos_r : (0 : ℝ) < (ω : ℝ) := Nat.cast_pos.mpr hω_pos
  have hω_ge1 : (1 : ℝ) ≤ (ω : ℝ) := by dsimp only [ω]; exact_mod_cast hω_pos
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM_ge2_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hcoef_ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / ((M : ℝ) - 1) := by
    rw [one_le_div (by linarith)]; linarith
  have hnk2_le : (n : ℝ) / (k : ℝ) ^ 2 ≤
      ((M : ℝ) + 1) / ((M : ℝ) - 1) * ((n : ℝ) / (k : ℝ) ^ 2) := by
    have hnn : 0 ≤ (n : ℝ) / (k : ℝ) ^ 2 := by positivity
    nlinarith
  have hno_clique : ∀ C : Finset (Fin n), ¬ G.IsNClique (ω + 1) C := by
    intro C hC
    have hle : C.card ≤ ω := hC.isClique.card_le_cliqueNum
    rw [hC.card_eq] at hle
    omega
  have hfrom_indep : ∀ t : ℕ, 1 ≤ t →
      (∀ S : Finset (Fin n), 2 ^ r ≤ S.card → ∃ I : Finset (Fin n), I ⊆ S ∧ Gᶜ.IsNClique t I) →
      (G.chromaticNumber.toNat : ℝ) / (ω : ℝ) ≤
        (n : ℝ) / ((ω : ℝ) * (t : ℝ)) + (2 : ℝ) ^ r := by
    intro t ht hstep
    have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hcol : G.Colorable (n / t + 2 ^ r) := erdos627_colorable_greedy ht G hstep
    have hχ_le : G.chromaticNumber.toNat ≤ n / t + 2 ^ r := by
      rw [hcol.chromaticNumber_eq_sInf, ENat.toNat_natCast]
      exact Nat.sInf_le hcol
    have hχ_r : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (t : ℝ) + (2 : ℝ) ^ r := by
      have h1 : (G.chromaticNumber.toNat : ℝ) ≤ ((n / t : ℕ) : ℝ) + (2 : ℝ) ^ r := by
        have := (Nat.cast_le (α := ℝ)).mpr hχ_le
        push_cast at this; exact this
      have hdiv : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos_r]
        have := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self n t)
        push_cast at this; exact this
      linarith
    rw [div_le_iff₀ hω_pos_r, add_mul]
    have heq : (n : ℝ) / ((ω : ℝ) * (t : ℝ)) * (ω : ℝ) = (n : ℝ) / (t : ℝ) := by
      rw [mul_comm (ω : ℝ) (t : ℝ), ← div_div, div_mul_cancel₀ _ hω_pos_r.ne']
    rw [heq]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
  by_cases hbig : k ^ 2 ≤ ω
  · have hχ_le_n : G.chromaticNumber.toNat ≤ n := by
      have hcol := G.colorable_of_fintype
      rw [hcol.chromaticNumber_eq_sInf, ENat.toNat_natCast]
      exact (Nat.sInf_le hcol).trans (Fintype.card_fin n).le
    have hdiv_le : (G.chromaticNumber.toNat : ℝ) / (ω : ℝ) ≤ (n : ℝ) / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hω_pos_r (by positivity)]
      have h1 : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hχ_le_n
      have h2 : (k : ℝ) ^ 2 ≤ (ω : ℝ) := by dsimp only [ω]; exact_mod_cast hbig
      nlinarith
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
  · push Not at hbig
    by_cases hsmall : ω < M
    · have hk2_pos : 1 ≤ k ^ 2 := by nlinarith
      have hbase := hfrom_indep (k ^ 2) hk2_pos fun S hS => by
        have hch : (ω + (k ^ 2 - 1)).choose ω ≤ 2 ^ r := by
          calc (ω + (k ^ 2 - 1)).choose ω
              ≤ (ω + (k ^ 2 - 1)) ^ ω := erdos627_cond_choose_le_pow _ _
            _ ≤ (M + k ^ 2) ^ ω := Nat.pow_le_pow_left (by omega) ω
            _ ≤ (M + k ^ 2) ^ M := Nat.pow_le_pow_right (by omega) hsmall.le
            _ ≤ 2 ^ r := hr_poly
        rcases erdos627_ramsey_choose G ω (k ^ 2 - 1) S (hch.trans hS) with
            ⟨C, _, hC⟩ | ⟨I, hIS, hI⟩
        · exact absurd hC (hno_clique C)
        · rw [Nat.sub_add_cancel hk2_pos] at hI
          exact ⟨I, hIS, hI⟩
      have hterm : (n : ℝ) / ((ω : ℝ) * ((k ^ 2 : ℕ) : ℝ)) ≤ (n : ℝ) / (k : ℝ) ^ 2 := by
        push_cast
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) ?_
        nlinarith [sq_pos_of_pos hk_pos_r]
      linarith
    · push Not at hsmall
      by_cases hmid : k ^ 2 < M * ω
      · have hbase := hfrom_indep M (by omega) fun S hS => by
          have hsymm : (ω + (M - 1)).choose ω = (ω + (M - 1)).choose (M - 1) := by
            have h := Nat.choose_symm (show ω ≤ ω + (M - 1) by omega)
            rw [Nat.add_sub_cancel_left] at h
            exact h.symm
          have hch : (ω + (M - 1)).choose ω ≤ 2 ^ r := by
            rw [hsymm]
            calc (ω + (M - 1)).choose (M - 1)
                ≤ (ω + (M - 1)) ^ (M - 1) := erdos627_cond_choose_le_pow _ _
              _ ≤ (M + k ^ 2) ^ (M - 1) := Nat.pow_le_pow_left (by omega) (M - 1)
              _ ≤ (M + k ^ 2) ^ M := Nat.pow_le_pow_right (by omega) (Nat.sub_le M 1)
              _ ≤ 2 ^ r := hr_poly
          rcases erdos627_ramsey_choose G ω (M - 1) S (hch.trans hS) with
              ⟨C, _, hC⟩ | ⟨I, hIS, hI⟩
          · exact absurd hC (hno_clique C)
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at hI
            exact ⟨I, hIS, hI⟩
        have hterm : (n : ℝ) / ((ω : ℝ) * (M : ℝ)) ≤ (n : ℝ) / (k : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) ?_
          have h := (Nat.cast_le (α := ℝ)).mpr hmid.le
          push_cast at h
          linarith [mul_comm (M : ℝ) (ω : ℝ)]
        linarith
      · push Not at hmid
        let t : ℕ := k ^ 2 / (ω + 1)
        have hdm : (ω + 1) * t + k ^ 2 % (ω + 1) = k ^ 2 := Nat.div_add_mod (k ^ 2) (ω + 1)
        have hmod : k ^ 2 % (ω + 1) < ω + 1 := Nat.mod_lt (k ^ 2) (by omega)
        have hprod_le : (ω + 1) * t ≤ k ^ 2 := by omega
        have hrem_r : (k : ℝ) ^ 2 ≤ ((ω : ℝ) + 1) * (t : ℝ) + (ω : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr (show k ^ 2 ≤ (ω + 1) * t + ω by omega)
          push_cast at h
          exact h
        have hMω_r : (M : ℝ) * (ω : ℝ) ≤ (k : ℝ) ^ 2 := by
          have h := (Nat.cast_le (α := ℝ)).mpr hmid
          push_cast at h
          exact h
        have hM_le_ω : (M : ℝ) ≤ (ω : ℝ) := by dsimp only [ω]; exact_mod_cast hsmall
        have hkey_r : ((M : ℝ) - 1) * (k : ℝ) ^ 2 ≤ ((M : ℝ) + 1) * ((ω : ℝ) * (t : ℝ)) := by
          have h1 : ((M : ℝ) - 1) * (k : ℝ) ^ 2 ≤ (M : ℝ) * ((k : ℝ) ^ 2 - (ω : ℝ)) := by
            linarith
          have h2 : (M : ℝ) * ((k : ℝ) ^ 2 - (ω : ℝ)) ≤ (M : ℝ) * (((ω : ℝ) + 1) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have h3 : (M : ℝ) * ((ω : ℝ) + 1) ≤ ((M : ℝ) + 1) * (ω : ℝ) := by linarith
          have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg t)
          linarith
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht_eq : t = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge ht0)
          rw [ht_eq, Nat.cast_zero, mul_zero, mul_zero] at hkey_r
          nlinarith [sq_pos_of_pos hk_pos_r]
        have hram_le : classicalRamsey (ω + 1) t ≤ 2 ^ r :=
          (hR (ω + 1) t k hprod_le).trans hr_ram
        have hbase := hfrom_indep t ht_pos fun S hS => by
          rcases erdos627_cond_ramsey_spec G (by omega) ht_pos S (hram_le.trans hS) with
              ⟨C, _, hC⟩ | ⟨I, hIS, hI⟩
          · exact absurd hC (hno_clique C)
          · exact ⟨I, hIS, hI⟩
        have hterm : (n : ℝ) / ((ω : ℝ) * (t : ℝ)) ≤
            ((M : ℝ) + 1) / ((M : ℝ) - 1) * ((n : ℝ) / (k : ℝ) ^ 2) := by
          have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hω_pos_r ht_pos_r) (mul_pos (by linarith only [hM_ge2_r]) (sq_pos_of_pos hk_pos_r))]
          have h := mul_le_mul_of_nonneg_left hkey_r (Nat.cast_nonneg n)
          linarith
        linarith

private lemma erdos627_cond_lower_half {ℓ : ℝ} (hℓ_lo : (1 / 2 : ℝ) ≤ ℓ)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ))
    (a : ℝ) (ha : a < ℓ ^ 2) :
    ∀ᶠ n : ℕ in atTop, a < maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2) := by
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_lo]
  have hex_b : ∃ b : ℝ, 0 < b ∧ b < ℓ ∧ a < b ^ 2 := by
    by_cases ha0 : a < 0
    · exact ⟨ℓ / 2, by linarith only [hℓ_pos], by linarith only [hℓ_pos],
        by nlinarith only [ha0, hℓ_pos]⟩
    · push Not at ha0
      have hsq_lt : Real.sqrt a < ℓ := by
        by_contra hge
        push Not at hge
        have : ℓ ^ 2 ≤ a := by
          have := mul_le_mul hge hge hℓ_pos.le (Real.sqrt_nonneg a)
          rw [Real.mul_self_sqrt ha0] at this
          linarith only [this, show ℓ ^ 2 = ℓ * ℓ by ring]
        linarith only [this, ha]
      refine ⟨(Real.sqrt a + ℓ) / 2, by linarith only [Real.sqrt_nonneg a, hℓ_pos],
        by linarith only [hsq_lt], ?_⟩
      nlinarith only [hsq_lt, Real.sq_sqrt ha0, Real.sqrt_nonneg a]
  obtain ⟨b, hb_pos, hbl, hab2⟩ := hex_b
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).1 b hbl)
  let E₀ : ℕ := Nat.ceil (b * ((K₀ + 1 : ℕ) : ℝ)) + 1
  refine Filter.eventually_atTop.mpr ⟨2 ^ E₀, fun n hn => ?_⟩
  have hn_ge2 : 2 ≤ n :=
    le_trans (show 2 ^ 1 ≤ 2 ^ E₀ from Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ E₀)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_ge : (E₀ : ℝ) ≤ L := by
    have h2_le : (2 : ℝ) ^ E₀ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2 : Real.logb 2 ((2 : ℝ) ^ E₀) = (E₀ : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    calc (E₀ : ℝ) = Real.logb 2 ((2 : ℝ) ^ E₀) := hlog2.symm
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2_le
  have hL_pos : 0 < L := by
    have : (1 : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast (show 1 ≤ E₀ by omega)
    linarith only [this, hL_ge]
  have hLb_ge : ((K₀ + 1 : ℕ) : ℝ) ≤ L / b := by
    rw [le_div_iff₀ hb_pos]
    have hceil : b * ((K₀ + 1 : ℕ) : ℝ) ≤ (E₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ 1))
    linarith only [hceil, hL_ge, mul_comm b ((K₀ + 1 : ℕ) : ℝ)]
  let m : ℕ := Nat.floor (L / b)
  have hm_ge : K₀ + 1 ≤ m := Nat.le_floor hLb_ge
  have hm_le : (m : ℝ) ≤ L / b := Nat.floor_le (by positivity)
  have hm_gt : L / b < ((m + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (L / b)
  have hL_lt_bk : L < b * ((m + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hb_pos).mp hm_gt
    linarith only [this, mul_comm b ((m + 1 : ℕ) : ℝ)]
  have hk_log : b * ((m + 1 : ℕ) : ℝ) < Real.logb 2 (diagonalRamsey (m + 1) : ℝ) := by
    have h := hK₀ (m + 1) (by omega)
    have hk_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    exact (lt_div_iff₀ hk_pos).mp h
  have hDk_pos : 0 < (diagonalRamsey (m + 1) : ℝ) := by
    rcases Nat.eq_zero_or_pos (diagonalRamsey (m + 1)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.logb_zero] at hk_log
      nlinarith only [hk_log, hb_pos, show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity]
    · exact Nat.cast_pos.mpr hpos
  have hn_lt_Dk : n < diagonalRamsey (m + 1) := by
    have hr : (n : ℝ) < (diagonalRamsey (m + 1) : ℝ) := by
      calc (n : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
        _ < (2 : ℝ) ^ Real.logb 2 (diagonalRamsey (m + 1) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (hL_lt_bk.trans hk_log)
        _ = (diagonalRamsey (m + 1) : ℝ) :=
            Real.rpow_logb (by norm_num) (by norm_num) hDk_pos
    exact (Nat.cast_lt (α := ℝ)).mp hr
  obtain ⟨G, hω, hα⟩ := erdos627_cond_exists_avoiding hn_lt_Dk
  have hratio := erdos627_ratio_ge_of_no_clique_indep (by omega) (by omega) G hω hα
  have hle_sup : (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤
      maxChromaticCliqueRatio n := by
    change _ ≤ ⨆ H : SimpleGraph (Fin n), (H.chromaticNumber.toNat : ℝ) / (H.cliqueNum : ℝ)
    have : Finite (SimpleGraph (Fin n)) :=
      Finite.of_injective (fun H : SimpleGraph (Fin n) => H.Adj)
        (fun H₁ H₂ h => by cases H₁; cases H₂; congr)
    exact le_ciSup (Set.finite_range
      (fun H : SimpleGraph (Fin n) =>
        (H.chromaticNumber.toNat : ℝ) / (H.cliqueNum : ℝ))).bddAbove G
  have hb2_le : b ^ 2 * ((n : ℝ) / L ^ 2) ≤ (n : ℝ) / (m : ℝ) ^ 2 := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hL_pos) (sq_pos_of_pos hm_pos_r)]
    have hbm : b * (m : ℝ) ≤ L := by
      have := (le_div_iff₀ hb_pos).mp hm_le
      linarith only [this, mul_comm b (m : ℝ)]
    have hbm_sq : b ^ 2 * (m : ℝ) ^ 2 ≤ L ^ 2 := by
      have hsq := mul_le_mul hbm hbm (by positivity) hL_pos.le
      linarith only [hsq, show (b * (m : ℝ)) * (b * (m : ℝ)) = b ^ 2 * (m : ℝ) ^ 2 by ring]
    have h := mul_le_mul_of_nonneg_left hbm_sq hn_pos.le
    linarith only [h, show b ^ 2 * (n : ℝ) * (m : ℝ) ^ 2 = (n : ℝ) * (b ^ 2 * (m : ℝ) ^ 2) by ring]
  have hg_pos : 0 < (n : ℝ) / L ^ 2 := by positivity
  have hq_ge : b ^ 2 ≤ maxChromaticCliqueRatio n / ((n : ℝ) / L ^ 2) :=
    (le_div_iff₀ hg_pos).mpr (hb2_le.trans (hratio.trans hle_sup))
  linarith only [hab2, hq_ge]

private lemma erdos627_cond_term1 {ℓ δ b L : ℝ} {M K n r k : ℕ}
    (hδ : 0 < δ) (hb_pos : 0 < b) (hb_le3 : b ≤ 3)
    (hK6_r : (6 : ℝ) ≤ (K : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ)) (hL_ge_3K : 3 * (K : ℝ) ≤ L)
    (hk_pos : 1 ≤ k)
    (hr_ge_frac : ((K : ℝ) - 2) / (K : ℝ) * L ≤ (r : ℝ))
    (hk_gt : (r : ℝ) / b - 1 < (k : ℝ))
    (hM_bound : ((M : ℝ) + 1) / ((M : ℝ) - 1) * b ^ 2 ≤ ℓ ^ 2 + δ / 2)
    (hK_bound : (K : ℝ) ^ 2 * (ℓ ^ 2 + δ / 2) ≤ ((K : ℝ) - 3) ^ 2 * (ℓ ^ 2 + 3 * δ / 4)) :
    ((M : ℝ) + 1) / ((M : ℝ) - 1) * ((n : ℝ) / (k : ℝ) ^ 2) ≤
      (ℓ ^ 2 + 3 * δ / 4) * ((n : ℝ) / L ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith only [hK6_r]
  have hL_pos : 0 < L := by linarith only [hL_ge_3K, hK_pos]
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hbk_ge : ((K : ℝ) - 3) / (K : ℝ) * L ≤ b * (k : ℝ) := by
    have hbk_gt : (r : ℝ) - b < b * (k : ℝ) := by
      have := mul_lt_mul_of_pos_left hk_gt hb_pos
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hb_pos.ne'] at this
      exact this
    have hb_le_LK : b ≤ L / (K : ℝ) :=
      (le_div_iff₀ hK_pos).mpr (by nlinarith only [hL_ge_3K, hb_le3, hK_pos])
    have hdiff : ((K : ℝ) - 2) / (K : ℝ) * L - ((K : ℝ) - 3) / (K : ℝ) * L = L / (K : ℝ) := by
      ring
    linarith only [hr_ge_frac, hbk_gt, hb_le_LK, hdiff]
  have hKbk : ((K : ℝ) - 3) * L ≤ (K : ℝ) * (b * (k : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hbk_ge hK_pos.le
    have hcancel : (K : ℝ) * (((K : ℝ) - 3) / (K : ℝ) * L) = ((K : ℝ) - 3) * L := by
      calc (K : ℝ) * (((K : ℝ) - 3) / (K : ℝ) * L)
          = ((K : ℝ) * (K : ℝ)⁻¹) * (((K : ℝ) - 3) * L) := by rw [div_eq_mul_inv]; ring
        _ = ((K : ℝ) - 3) * L := by rw [mul_inv_cancel₀ hK_pos.ne', one_mul]
    linarith only [h, hcancel]
  have hKbk_sq : ((K : ℝ) - 3) ^ 2 * L ^ 2 ≤ (K : ℝ) ^ 2 * (b ^ 2 * (k : ℝ) ^ 2) := by
    have hsq := mul_le_mul hKbk hKbk (mul_nonneg (by linarith only [hK6_r]) hL_pos.le)
      (by positivity)
    linarith only [hsq,
      show (((K : ℝ) - 3) * L) * (((K : ℝ) - 3) * L) = ((K : ℝ) - 3) ^ 2 * L ^ 2 by ring,
      show ((K : ℝ) * (b * (k : ℝ))) * ((K : ℝ) * (b * (k : ℝ))) =
        (K : ℝ) ^ 2 * (b ^ 2 * (k : ℝ) ^ 2) by ring]
  have hchain : (K : ℝ) ^ 2 * (b ^ 2 * (((M : ℝ) + 1) / ((M : ℝ) - 1) * L ^ 2)) ≤
      (K : ℝ) ^ 2 * (b ^ 2 * ((ℓ ^ 2 + 3 * δ / 4) * (k : ℝ) ^ 2)) := by
    calc (K : ℝ) ^ 2 * (b ^ 2 * (((M : ℝ) + 1) / ((M : ℝ) - 1) * L ^ 2))
        = (K : ℝ) ^ 2 * (((M : ℝ) + 1) / ((M : ℝ) - 1) * b ^ 2) * L ^ 2 := by ring
      _ ≤ (K : ℝ) ^ 2 * (ℓ ^ 2 + δ / 2) * L ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_bound (by positivity)) (by positivity)
      _ ≤ (((K : ℝ) - 3) ^ 2 * (ℓ ^ 2 + 3 * δ / 4)) * L ^ 2 :=
          mul_le_mul_of_nonneg_right hK_bound (by positivity)
      _ = (ℓ ^ 2 + 3 * δ / 4) * (((K : ℝ) - 3) ^ 2 * L ^ 2) := by ring
      _ ≤ (ℓ ^ 2 + 3 * δ / 4) * ((K : ℝ) ^ 2 * (b ^ 2 * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hKbk_sq (by positivity)
      _ = (K : ℝ) ^ 2 * (b ^ 2 * ((ℓ ^ 2 + 3 * δ / 4) * (k : ℝ) ^ 2)) := by ring
  have hcancel := le_of_mul_le_mul_left
    (le_of_mul_le_mul_left hchain (sq_pos_of_pos hK_pos)) (sq_pos_of_pos hb_pos)
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (sq_pos_of_pos hk_pos_r) (sq_pos_of_pos hL_pos)]
  have h := mul_le_mul_of_nonneg_left hcancel hn_pos.le
  linarith only [h,
    show ((M : ℝ) + 1) / ((M : ℝ) - 1) * (n : ℝ) * L ^ 2 =
      (n : ℝ) * (((M : ℝ) + 1) / ((M : ℝ) - 1) * L ^ 2) by ring,
    show (ℓ ^ 2 + 3 * δ / 4) * (n : ℝ) * (k : ℝ) ^ 2 =
      (n : ℝ) * ((ℓ ^ 2 + 3 * δ / 4) * (k : ℝ) ^ 2) by ring]

private lemma erdos627_cond_term2 {δ L : ℝ} {K Q Q₁ n r : ℕ}
    (hδ : 0 < δ) (hK_pos : (0 : ℝ) < (K : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hL_eq : L = Real.logb 2 (n : ℝ)) (hL_pos : 0 < L)
    (hQ_ge3 : 3 ≤ Q) (hQ_ge_Q1 : Q₁ ≤ Q)
    (hQ1_ge : 256 * (K : ℝ) ^ 2 / δ ≤ (Q₁ : ℝ))
    (hL_ge_KQ : ((K * Q : ℕ) : ℝ) ≤ L)
    (hr_le : (r : ℝ) ≤ ((K : ℝ) - 1) / (K : ℝ) * L) :
    (2 : ℝ) ^ r ≤ (δ / 8) * ((n : ℝ) / L ^ 2) := by
  let q : ℕ := Nat.floor (L / (K : ℝ))
  have hq_le : (q : ℝ) ≤ L / (K : ℝ) := Nat.floor_le (by positivity)
  have hq_gt : L / (K : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_ge_Q : Q ≤ q := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hK_pos]
    have hKQ_r : (K : ℝ) * (Q : ℝ) ≤ L := by simpa only [Nat.cast_mul] using hL_ge_KQ
    linarith only [hKQ_r, mul_comm (K : ℝ) (Q : ℝ)]
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hL_le_2Kq : L ≤ 2 * (K : ℝ) * (q : ℝ) := by
    have h := (div_lt_iff₀ hK_pos).mp hq_gt
    nlinarith only [h, hK_pos, hq_ge1]
  have hL_sq_le : L ^ 2 ≤ 4 * (K : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    have hsq := mul_le_mul hL_le_2Kq hL_le_2Kq hL_pos.le (by positivity)
    linarith only [hsq,
      show (2 * (K : ℝ) * (q : ℝ)) * (2 * (K : ℝ) * (q : ℝ)) =
        4 * (K : ℝ) ^ 2 * (q : ℝ) ^ 2 by ring,
      show L * L = L ^ 2 by ring]
  have hq_ge_const : 256 * (K : ℝ) ^ 2 / δ ≤ (q : ℝ) :=
    hQ1_ge.trans (by exact_mod_cast (hQ_ge_Q1.trans hq_ge_Q))
  have h4K2_le : 4 * (K : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ (δ / 8) * ((q : ℝ) ^ 3 / 8) := by
    have hmul := mul_le_mul_of_nonneg_left hq_ge_const (by linarith only [hδ] : 0 ≤ δ / 64)
    have hcancel : (δ / 64) * (256 * (K : ℝ) ^ 2 / δ) = 4 * (K : ℝ) ^ 2 := by
      calc (δ / 64) * (256 * (K : ℝ) ^ 2 / δ)
          = 4 * (K : ℝ) ^ 2 * (δ * δ⁻¹) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = 4 * (K : ℝ) ^ 2 := by rw [mul_inv_cancel₀ hδ.ne', mul_one]
    have hbase : 4 * (K : ℝ) ^ 2 ≤ (δ / 64) * (q : ℝ) := by linarith only [hmul, hcancel]
    have h := mul_le_mul_of_nonneg_right hbase (show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity)
    linarith only [h, show (δ / 64) * (q : ℝ) * (q : ℝ) ^ 2 = (δ / 8) * ((q : ℝ) ^ 3 / 8) by ring]
  have hcube : (q : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ q := by
    have := (Nat.cast_le (α := ℝ)).mpr (erdos627_cond_cube_le_pow q)
    push_cast at this; exact this
  have hqr_le_L : (q : ℝ) + (r : ℝ) ≤ L := by
    have hsum_eq : L / (K : ℝ) + ((K : ℝ) - 1) / (K : ℝ) * L = L := by
      calc L / (K : ℝ) + ((K : ℝ) - 1) / (K : ℝ) * L
          = ((K : ℝ) * (K : ℝ)⁻¹) * L := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = L := by rw [mul_inv_cancel₀ hK_pos.ne', one_mul]
    linarith only [hq_le, hr_le, hsum_eq]
  have h2qr_le_n : (2 : ℝ) ^ q * (2 : ℝ) ^ r ≤ (n : ℝ) := by
    calc (2 : ℝ) ^ q * (2 : ℝ) ^ r
        = (2 : ℝ) ^ ((q : ℝ) + (r : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) hqr_le_L
      _ = (n : ℝ) := by rw [hL_eq, Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hL_pos)]
  have hL2_le_2q : L ^ 2 ≤ (δ / 8) * (2 : ℝ) ^ q := by
    nlinarith only [hL_sq_le, h4K2_le, hcube, hδ]
  have h1 : (2 : ℝ) ^ r * L ^ 2 ≤ (δ / 8) * ((2 : ℝ) ^ q * (2 : ℝ) ^ r) := by
    have h := mul_le_mul_of_nonneg_right hL2_le_2q (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity)
    linarith only [h,
      show L ^ 2 * (2 : ℝ) ^ r = (2 : ℝ) ^ r * L ^ 2 by ring,
      show (δ / 8) * (2 : ℝ) ^ q * (2 : ℝ) ^ r = (δ / 8) * ((2 : ℝ) ^ q * (2 : ℝ) ^ r) by ring]
  have h2 : (δ / 8) * ((2 : ℝ) ^ q * (2 : ℝ) ^ r) ≤ (δ / 8) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left h2qr_le_n (by linarith only [hδ])
  linarith only [h1, h2]

private lemma erdos627_cond_upper_half {ℓ : ℝ}
    (hR : ∀ s t k : ℕ, s * t ≤ k ^ 2 → classicalRamsey s t ≤ diagonalRamsey k)
    (hℓ_lo : (1 / 2 : ℝ) ≤ ℓ) (hℓ_hi : ℓ ≤ 2)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ))
    (d : ℝ) (hd : ℓ ^ 2 < d) :
    ∀ᶠ n : ℕ in atTop, maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2) < d := by
  set δ : ℝ := d - ℓ ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hd]
  let η : ℝ := min 1 (δ / 20)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith only [hδ])
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_leδ : η ≤ δ / 20 := min_le_right _ _
  let b : ℝ := ℓ + η
  have hb_gt_ℓ : ℓ < b := by dsimp only [b]; linarith only [hη_pos]
  have hb_pos : 0 < b := by dsimp only [b]; linarith only [hℓ_lo, hη_pos]
  have hb_gt_half : (1 / 2 : ℝ) < b := by dsimp only [b]; linarith only [hℓ_lo, hη_pos]
  have hb_le3 : b ≤ 3 := by dsimp only [b]; linarith only [hℓ_hi, hη_le1]
  have hb2_le : b ^ 2 ≤ ℓ ^ 2 + δ / 4 := by
    dsimp only [b]; nlinarith only [hℓ_hi, hη_pos, hη_le1, hη_leδ]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 b hb_gt_ℓ)
  let M : ℕ := Nat.ceil (100 / δ) + 4
  have hM_ge4 : 4 ≤ M := by omega
  have hM4_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
  have hM_bound : ((M : ℝ) + 1) / ((M : ℝ) - 1) * b ^ 2 ≤ ℓ ^ 2 + δ / 2 := by
    have hM1 : 100 / δ ≤ (M : ℝ) - 1 := by
      have hle := Nat.le_ceil (100 / δ)
      dsimp only [M]; rw [Nat.cast_add, Nat.cast_ofNat]; linarith only [hle]
    have hδM : 25 ≤ (δ / 4) * ((M : ℝ) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hM1 (by linarith only [hδ] : 0 ≤ δ / 4)
      have hcancel : (δ / 4) * (100 / δ) = 25 := by
        calc (δ / 4) * (100 / δ) = 25 * (δ * δ⁻¹) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = 25 := by rw [mul_inv_cancel₀ hδ.ne', mul_one]
      linarith only [hmul, hcancel]
    have hdiv : ((M : ℝ) + 1) / ((M : ℝ) - 1) * b ^ 2 ≤ b ^ 2 + δ / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hM4_r])]
      have hb2_le9 : b ^ 2 ≤ 9 := by nlinarith only [hb_pos, hb_le3]
      linarith only [hδM, hb2_le9,
        show ((M : ℝ) + 1) * b ^ 2 = ((M : ℝ) - 1) * b ^ 2 + 2 * b ^ 2 by ring,
        show (b ^ 2 + δ / 4) * ((M : ℝ) - 1) =
          ((M : ℝ) - 1) * b ^ 2 + (δ / 4) * ((M : ℝ) - 1) by ring]
    linarith only [hdiv, hb2_le]
  let A₀ : ℝ := ℓ ^ 2 + δ / 2
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  let K : ℕ := Nat.ceil (48 * A₀ / δ) + 6
  have hK_ge6 : 6 ≤ K := by omega
  have hK6_r : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge6
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith only [hK6_r]
  have hK_bound : (K : ℝ) ^ 2 * (ℓ ^ 2 + δ / 2) ≤ ((K : ℝ) - 3) ^ 2 * (ℓ ^ 2 + 3 * δ / 4) := by
    have hKm3 : 48 * A₀ / δ ≤ (K : ℝ) - 3 := by
      have hle := Nat.le_ceil (48 * A₀ / δ)
      dsimp only [K]; rw [Nat.cast_add, Nat.cast_ofNat]; linarith only [hle]
    have hδK : 12 * A₀ ≤ (δ / 4) * ((K : ℝ) - 3) := by
      have hmul := mul_le_mul_of_nonneg_left hKm3 (by linarith only [hδ] : 0 ≤ δ / 4)
      have hcancel : (δ / 4) * (48 * A₀ / δ) = 12 * A₀ := by
        calc (δ / 4) * (48 * A₀ / δ) = 12 * A₀ * (δ * δ⁻¹) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = 12 * A₀ := by rw [mul_inv_cancel₀ hδ.ne', mul_one]
      linarith only [hmul, hcancel]
    have h1 := mul_le_mul_of_nonneg_right hδK (by linarith only [hK6_r] : 0 ≤ (K : ℝ) - 3)
    have h2 : (6 * (K : ℝ) - 9) * A₀ ≤ 12 * A₀ * ((K : ℝ) - 3) := by
      nlinarith only [hK6_r, hA₀_pos]
    dsimp only [A₀] at h1 h2
    linarith only [h1, h2,
      show (K : ℝ) ^ 2 * (ℓ ^ 2 + δ / 2) =
        ((K : ℝ) - 3) ^ 2 * (ℓ ^ 2 + δ / 2) + (6 * (K : ℝ) - 9) * (ℓ ^ 2 + δ / 2) by ring,
      show ((K : ℝ) - 3) ^ 2 * (ℓ ^ 2 + 3 * δ / 4) =
        ((K : ℝ) - 3) ^ 2 * (ℓ ^ 2 + δ / 2) + (δ / 4) * ((K : ℝ) - 3) * ((K : ℝ) - 3) by ring]
  let Q₁ : ℕ := Nat.ceil (256 * (K : ℝ) ^ 2 / δ) + 2
  have hQ1_ge : 256 * (K : ℝ) ^ 2 / δ ≤ (Q₁ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ 2))
  let R₀ : ℕ := max (3 * (K₀ + 1)) (max M (2 * M * (12 * M)))
  let Q : ℕ := max Q₁ (3 + 2 * R₀)
  refine Filter.eventually_atTop.mpr ⟨2 ^ (K * Q), fun n hn => ?_⟩
  have hQ_ge3 : 3 ≤ Q := le_trans (by omega : 3 ≤ 3 + 2 * R₀) (le_max_right _ _)
  have hQ_ge_Q1 : Q₁ ≤ Q := le_max_left _ _
  have hn_pos_nat : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  set L : ℝ := Real.logb 2 (n : ℝ) with hL_def
  have hL_ge_KQ : ((K * Q : ℕ) : ℝ) ≤ L := by
    have h2_le : (2 : ℝ) ^ (K * Q) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2 : Real.logb 2 ((2 : ℝ) ^ (K * Q)) = ((K * Q : ℕ) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    calc ((K * Q : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (K * Q)) := hlog2.symm
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2_le
  have hL_ge_3K : 3 * (K : ℝ) ≤ L := by
    have hnat : 3 * K ≤ K * Q := by rw [mul_comm]; exact Nat.mul_le_mul_left K hQ_ge3
    have h : (3 : ℝ) * (K : ℝ) ≤ ((K * Q : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [h, hL_ge_KQ]
  have hL_pos : 0 < L := by linarith only [hL_ge_3K, hK_pos]
  let r : ℕ := Nat.floor (((K : ℝ) - 1) / (K : ℝ) * L)
  have hr_le : (r : ℝ) ≤ ((K : ℝ) - 1) / (K : ℝ) * L :=
    Nat.floor_le (mul_nonneg (div_nonneg (by linarith only [hK6_r]) hK_pos.le) hL_pos.le)
  have hr_ge_frac : ((K : ℝ) - 2) / (K : ℝ) * L ≤ (r : ℝ) := by
    have hgt := Nat.lt_floor_add_one (((K : ℝ) - 1) / (K : ℝ) * L)
    have h1 : 1 ≤ L / (K : ℝ) := (one_le_div hK_pos).mpr (by linarith only [hL_ge_3K, hK_pos])
    have hdiff : ((K : ℝ) - 1) / (K : ℝ) * L - ((K : ℝ) - 2) / (K : ℝ) * L = L / (K : ℝ) := by
      ring
    linarith only [hgt, h1, hdiff]
  have hr_ge_R0 : R₀ ≤ r := by
    have hhalf : (1 / 2 : ℝ) * L ≤ ((K : ℝ) - 2) / (K : ℝ) * L := by
      refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
      rw [div_le_div_iff₀ (by norm_num) hK_pos]
      linarith only [hK6_r]
    have hL_ge_2R0 : 2 * (R₀ : ℝ) ≤ L := by
      have hnat : 2 * R₀ ≤ K * Q := by
        have h1 : 2 * R₀ ≤ Q := le_trans (by omega : 2 * R₀ ≤ 3 + 2 * R₀) (le_max_right _ _)
        calc 2 * R₀ ≤ Q := h1
          _ = 1 * Q := (one_mul Q).symm
          _ ≤ K * Q := Nat.mul_le_mul_right Q (by omega)
      have h : (2 : ℝ) * (R₀ : ℝ) ≤ ((K * Q : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [h, hL_ge_KQ]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hhalf, hL_ge_2R0, hr_ge_frac])
  let k : ℕ := Nat.floor ((r : ℝ) / b)
  have hk_le_rb : (k : ℝ) ≤ (r : ℝ) / b := Nat.floor_le (by positivity)
  have hk_gt : (r : ℝ) / b - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((r : ℝ) / b); linarith only [this]
  have hk_ge_K0 : K₀ + 1 ≤ k := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hb_pos]
    have h1 : 3 * (K₀ + 1) ≤ r := le_trans (le_max_left _ _) hr_ge_R0
    have h1_r : 3 * ((K₀ + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    nlinarith only [h1_r, hb_le3, show (0 : ℝ) ≤ ((K₀ + 1 : ℕ) : ℝ) by positivity]
  have hk_le_2r : k ≤ 2 * r := by
    have h : (k : ℝ) ≤ 2 * (r : ℝ) := by
      have hbk : (k : ℝ) * b ≤ (r : ℝ) := (le_div_iff₀ hb_pos).mp hk_le_rb
      nlinarith only [hbk, hb_gt_half, Nat.cast_nonneg (α := ℝ) k]
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; exact h)
  have hr_ram : diagonalRamsey k ≤ 2 ^ r := by
    rcases Nat.eq_zero_or_pos (diagonalRamsey k) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hlog := hK₀ k (by omega)
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_lt : Real.logb 2 (diagonalRamsey k : ℝ) < b * (k : ℝ) :=
        (div_lt_iff₀ hk_pos_r).mp hlog
      have hbk_le_r : b * (k : ℝ) ≤ (r : ℝ) := by
        have := (le_div_iff₀ hb_pos).mp hk_le_rb
        linarith only [this, mul_comm b (k : ℝ)]
      have hcast : (diagonalRamsey k : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
        push_cast
        calc (diagonalRamsey k : ℝ)
            = (2 : ℝ) ^ Real.logb 2 (diagonalRamsey k : ℝ) :=
              (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hpos)).symm
          _ ≤ (2 : ℝ) ^ (r : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlog_lt.le.trans hbk_le_r)
          _ = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
      exact (Nat.cast_le (α := ℝ)).mp hcast
  have hr_poly : (M + k ^ 2) ^ M ≤ 2 ^ r :=
    erdos627_cond_poly_le_two_pow (by omega) hk_le_2r
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr_ge_R0))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr_ge_R0))
  have hterm1 := erdos627_cond_term1 hδ hb_pos hb_le3 hK6_r hn_pos hL_ge_3K
    (by omega : 1 ≤ k) hr_ge_frac hk_gt hM_bound hK_bound
  have hterm2 := erdos627_cond_term2 hδ hK_pos hn_pos hL_def hL_pos hQ_ge3 hQ_ge_Q1
    hQ1_ge hL_ge_KQ hr_le
  have hsup_le : maxChromaticCliqueRatio n ≤ (ℓ ^ 2 + 7 * δ / 8) * ((n : ℝ) / L ^ 2) := by
    have : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
    change (⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)) ≤ _
    refine ciSup_le fun G => ?_
    have hG := erdos627_cond_ratio_le hR hn_pos_nat (by omega) (by omega) hr_ram hr_poly G
    linarith only [hG, hterm1, hterm2]
  have hg_pos : 0 < (n : ℝ) / L ^ 2 := by positivity
  have hq_le : maxChromaticCliqueRatio n / ((n : ℝ) / L ^ 2) ≤ ℓ ^ 2 + 7 * δ / 8 :=
    (div_le_iff₀ hg_pos).mpr hsup_le
  dsimp only [δ] at hq_le
  linarith only [hq_le, hd]

theorem erdos_627.variants.conditional (ℓ : ℝ)
    (hR : ∀ s t k : ℕ, s * t ≤ k ^ 2 → classicalRamsey s t ≤ diagonalRamsey k)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 (ℓ ^ 2)) := by
  obtain ⟨hℓ_lo, hℓ_hi⟩ := erdos627_cond_ell_bounds hlim
  exact tendsto_order.mpr
    ⟨erdos627_cond_lower_half hℓ_lo hlim, erdos627_cond_upper_half hR hℓ_lo hℓ_hi hlim⟩

end OpenProofs.Erdos627
