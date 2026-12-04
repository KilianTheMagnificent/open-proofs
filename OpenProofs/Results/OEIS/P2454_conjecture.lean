import FormalConjectures.OEIS.«2454»

/-!
# `OeisA2454.conjecture`

Upstream: `OeisA2454.conjecture` (category research solved), `FormalConjectures/OEIS/2454.lean` line 69.
Proof outline (elementary 4-stage proof):
1. Eulerian count palindromicity proves the permanent of the `2n × 2n` lower-triangular `+1 / -1`
   matrix `U_{2n}` vanishes for every `n ≥ 1`.
2. Polynomial pole-cancellation in `ℂ[X]` (divisibility by `∏ (X - C (x j))^2` via conjugation
   pairing of permutations) proves three identities for injective nonzero `x : Fin (2n) → ℂ`:
   - `per(Mk n k x) = 0` for `1 ≤ k ≤ 2n` (downward induction on `k` from `U_{2n}`),
   - `per(C x) = (-1)^n * det(C x)` for the Cauchy matrix `C x i j = 1 / (x i - x j)` (`0` on diag),
   - `per(M x) = 4^n * (∏ i, x i) * per(C x)` for the Cayley matrix `M x i j = (x i + x j)/(x i - x j)`.
3. Setting `x j = ζ^(-j)` for a primitive `(2n + 1)`-th root of unity `ζ` reduces `per(M x)` to
   `(-4)^n * det(D)` where `D` is the `2n × 2n` principal minor of the `(2n + 1) × (2n + 1)`
   circulant `E i j = 1 / (ζ^(i - j) - 1)` (`0` on diag).
4. DFT diagonalization gives `det(E + X • 1) = ∏_{r=0}^{2n} (X + (r - n))`; equating the
   coefficient of `X` with the sum of `(2n + 1)` equal principal minors `(2n + 1) * det(D)` yields
   `det(D) = (-1)^n * (n!)^2 / (2n + 1)` and `per(M x) = 4^n * (n!)^2 / (2n + 1)`.
-/

open OeisA2454 Polynomial
open scoped Matrix

namespace OpenProofs.OeisA2454

/- ### Stage 1: Eulerian palindromicity and `per(U_{2n}) = 0` -/

private def o2454_U (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if j ≤ i then 1 else -1

private def o2454_exc {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => i < σ i).card

private def o2454_eulerCount (m k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => o2454_exc σ = k).card

private lemma o2454_exc_lt {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) :
    o2454_exc σ < m := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have hsub : (Finset.univ.filter fun i : Fin m => i < σ i) ⊆ Finset.univ.erase last := by
    intro i hi
    rw [Finset.mem_filter] at hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
    intro heq
    subst heq
    have hlt : m - 1 < (σ last).val := hi.2
    have hbd : (σ last).val < m := (σ last).isLt
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin] at hcard
  exact Nat.lt_of_le_of_lt hcard (by omega)

private lemma o2454_exc_decomposeFin_zero {m : ℕ} (e : Equiv.Perm (Fin m)) :
    o2454_exc (Equiv.Perm.decomposeFin.symm (0, e)) = o2454_exc e := by
  unfold o2454_exc
  have heq : (Finset.univ.filter fun i : Fin (m + 1) =>
        i < Equiv.Perm.decomposeFin.symm (0, e) i) =
      (Finset.univ.filter fun x : Fin m => x < e x).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.cases ?_ (fun x => ?_) i
    · simp
    · simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        Fin.succ_lt_succ_iff, Fin.succ_inj, exists_eq_right]
  rw [heq, Finset.card_map]

private lemma o2454_exc_decomposeFin_succ {m : ℕ} (r : Fin m) (e : Equiv.Perm (Fin m)) :
    o2454_exc (Equiv.Perm.decomposeFin.symm (r.succ, e)) =
      if e.symm r < r then o2454_exc e else o2454_exc e + 1 := by
  unfold o2454_exc
  set E : Finset (Fin m) := Finset.univ.filter fun x : Fin m => x < e x
  have heq : (Finset.univ.filter fun i : Fin (m + 1) =>
        i < Equiv.Perm.decomposeFin.symm (r.succ, e) i) =
      insert (0 : Fin (m + 1)) ((E.erase (e.symm r)).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Finset.mem_erase, Function.Embedding.coeFn_mk, E]
    refine Fin.cases ?_ (fun x => ?_) i
    · simp [Fin.succ_pos]
    · simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succ_ne_zero, false_or,
        Fin.succ_inj, exists_eq_right]
      by_cases hxr : x = e.symm r
      · subst hxr
        simp only [Equiv.apply_symm_apply, Equiv.swap_apply_right, Fin.not_lt_zero, ne_eq,
          not_true_eq_false, false_and]
      · have hexr : e x ≠ r := fun h => hxr (e.symm_apply_eq.mpr h.symm).symm
        have hne1 : (e x).succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero _
        have hne2 : (e x).succ ≠ r.succ := fun h => hexr (Fin.succ_injective m h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.succ_lt_succ_iff]
        exact ⟨fun h => ⟨hxr, h⟩, fun h => h.2⟩
  have hnotmem : (0 : Fin (m + 1)) ∉ (E.erase (e.symm r)).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
    simp
  rw [heq, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  by_cases hmem : e.symm r < r
  · rw [if_pos hmem]
    have hin : e.symm r ∈ E := by simp [E, hmem]
    rw [Finset.card_erase_of_mem hin]
    have hpos : 0 < E.card := Finset.card_pos.mpr ⟨e.symm r, hin⟩
    omega
  · rw [if_neg hmem]
    have hnin : e.symm r ∉ E := by simp [E, hmem]
    rw [Finset.erase_eq_of_notMem hnin]

private lemma o2454_eulerCount_step (m j : ℕ) :
    o2454_eulerCount (m + 1) j =
      ∑ e : Equiv.Perm (Fin m),
        ((if o2454_exc e = j then o2454_exc e + 1 else 0) +
          (if o2454_exc e + 1 = j then m - o2454_exc e else 0)) := by
  unfold o2454_eulerCount
  rw [Finset.card_filter, Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Finset.sum_product_right]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.toEmbedding_apply]
  rw [Fin.sum_univ_succ]
  simp only [o2454_exc_decomposeFin_zero]
  have hcard_lt : (Finset.univ.filter fun r : Fin m => e.symm r < r).card = o2454_exc e := by
    unfold o2454_exc
    refine Finset.card_bij (fun r _ => e.symm r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      simpa [Equiv.apply_symm_apply] using hr
    · intro r₁ _ r₂ _ h
      exact e.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨e x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact hx
  have hcard_nlt : (Finset.univ.filter fun r : Fin m => ¬ e.symm r < r).card = m - o2454_exc e := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun r : Fin m => e.symm r < r)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hsplit : (∑ r : Fin m,
      if o2454_exc (Equiv.Perm.decomposeFin.symm (r.succ, e)) = j then 1 else 0) =
      (Finset.univ.filter fun r : Fin m => e.symm r < r).card * (if o2454_exc e = j then 1 else 0) +
      (Finset.univ.filter fun r : Fin m => ¬ e.symm r < r).card *
        (if o2454_exc e + 1 = j then 1 else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun r : Fin m => e.symm r < r)]
    congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => if o2454_exc e = j then 1 else 0) fun r hr => by
        simp only [o2454_exc_decomposeFin_succ, if_pos (Finset.mem_filter.mp hr).2]]
      rw [Finset.sum_const, smul_eq_mul]
    · rw [Finset.sum_congr rfl (g := fun _ => if o2454_exc e + 1 = j then 1 else 0) fun r hr => by
        simp only [o2454_exc_decomposeFin_succ, if_neg (Finset.mem_filter.mp hr).2]]
      rw [Finset.sum_const, smul_eq_mul]
  rw [hsplit, hcard_lt, hcard_nlt]
  split_ifs <;> omega

private lemma o2454_eulerCount_zero (m : ℕ) :
    o2454_eulerCount (m + 1) 0 = o2454_eulerCount m 0 := by
  rw [o2454_eulerCount_step]
  unfold o2454_eulerCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : o2454_exc e = 0 <;> simp [h]

private lemma o2454_eulerCount_succ (m k : ℕ) :
    o2454_eulerCount (m + 1) (k + 1) =
      (k + 2) * o2454_eulerCount m (k + 1) + (m - k) * o2454_eulerCount m k := by
  rw [o2454_eulerCount_step, Finset.sum_add_distrib]
  unfold o2454_eulerCount
  congr 1
  · rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : o2454_exc e = k + 1 <;> simp [h]
  · rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : o2454_exc e = k <;> simp [h]

private lemma o2454_eulerCount_eq_zero_of_ge {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    o2454_eulerCount m k = 0 := by
  unfold o2454_eulerCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  have := o2454_exc_lt hm σ
  omega

private lemma o2454_eulerCount_symm : ∀ m : ℕ, 1 ≤ m → ∀ k < m,
    o2454_eulerCount m k = o2454_eulerCount m (m - 1 - k) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ k hk
    rcases m with _ | m
    · have hk0 : k = 0 := by omega
      subst hk0; rfl
    · have hm1 : 1 ≤ m + 1 := by omega
      rcases k with _ | j
      · have hsub : m + 1 + 1 - 1 - 0 = m + 1 := by omega
        rw [hsub, o2454_eulerCount_zero, o2454_eulerCount_succ,
          o2454_eulerCount_eq_zero_of_ge hm1 (le_refl _), mul_zero, zero_add]
        have h1 : m + 1 - m = 1 := by omega
        rw [h1, one_mul]
        simpa using ih hm1 0 (by omega)
      · by_cases hj : j + 1 = m + 1
        · rw [hj, show m + 1 + 1 - 1 - (m + 1) = 0 by omega]
          rw [o2454_eulerCount_zero, o2454_eulerCount_succ,
            o2454_eulerCount_eq_zero_of_ge hm1 (le_refl _), mul_zero, zero_add]
          have h1 : m + 1 - m = 1 := by omega
          rw [h1, one_mul]
          exact (ih hm1 0 (by omega)).symm
        · set r : ℕ := m - 1 - j
          have hr1 : m + 1 + 1 - 1 - (j + 1) = r + 1 := by omega
          rw [hr1, o2454_eulerCount_succ (m + 1) j, o2454_eulerCount_succ (m + 1) r]
          have hih1 : o2454_eulerCount (m + 1) (j + 1) = o2454_eulerCount (m + 1) r := by
            have := ih hm1 (j + 1) (by omega)
            rwa [show m + 1 - 1 - (j + 1) = r by omega] at this
          have hih2 : o2454_eulerCount (m + 1) j = o2454_eulerCount (m + 1) (r + 1) := by
            have := ih hm1 j (by omega)
            rwa [show m + 1 - 1 - j = r + 1 by omega] at this
          have hc1 : m + 1 - r = j + 2 := by omega
          have hc2 : r + 2 = m + 1 - j := by omega
          rw [hih1, hih2]
          have hmul1 : (j + 2) * o2454_eulerCount (m + 1) r =
              (m + 1 - r) * o2454_eulerCount (m + 1) r := by rw [hc1]
          have hmul2 : (m + 1 - j) * o2454_eulerCount (m + 1) (r + 1) =
              (r + 2) * o2454_eulerCount (m + 1) (r + 1) := by rw [hc2]
          linarith [hmul1, hmul2]

private lemma o2454_perm_U_even (n : ℕ) (hn : 1 ≤ n) :
    (o2454_U (2 * n)).permanent = 0 := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  have hprod : ∀ σ : Equiv.Perm (Fin (2 * n)),
      (∏ i : Fin (2 * n), (o2454_U (2 * n))ᵀ (σ i) i) = (-1 : ℂ) ^ o2454_exc σ := by
    intro σ
    have hentry : ∀ i : Fin (2 * n),
        (o2454_U (2 * n))ᵀ (σ i) i = if i < σ i then (-1 : ℂ) else 1 := by
      intro i
      simp only [Matrix.transpose_apply, o2454_U]
      by_cases h : i < σ i
      · rw [if_neg (not_le.mpr h), if_pos h]
      · rw [if_pos (not_lt.mp h), if_neg h]
    simp_rw [hentry, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, o2454_exc]
  simp_rw [hprod]
  have hfib : (∑ σ : Equiv.Perm (Fin (2 * n)), (-1 : ℂ) ^ o2454_exc σ) =
      ∑ k ∈ Finset.range (2 * n), (o2454_eulerCount (2 * n) k : ℂ) * (-1 : ℂ) ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := o2454_exc) (t := Finset.range (2 * n))
      (fun σ _ => Finset.mem_range.mpr (o2454_exc_lt (by omega) σ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, nsmul_eq_mul, o2454_eulerCount]
  rw [hfib]
  set S : ℂ := ∑ k ∈ Finset.range (2 * n), (o2454_eulerCount (2 * n) k : ℂ) * (-1 : ℂ) ^ k
  have hneg : S = -S := by
    calc S = ∑ k ∈ Finset.range (2 * n),
              (o2454_eulerCount (2 * n) (2 * n - 1 - k) : ℂ) * (-1 : ℂ) ^ (2 * n - 1 - k) :=
            (Finset.sum_range_reflect _ (2 * n)).symm
      _ = ∑ k ∈ Finset.range (2 * n),
              -((o2454_eulerCount (2 * n) k : ℂ) * (-1 : ℂ) ^ k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [← o2454_eulerCount_symm (2 * n) (by omega) k hk]
            have hpow : (-1 : ℂ) ^ (2 * n - 1 - k) = -((-1 : ℂ) ^ k) := by
              have hmul : (-1 : ℂ) ^ (2 * n - 1 - k) * (-1 : ℂ) ^ k = -1 := by
                rw [← pow_add, show 2 * n - 1 - k + k = 2 * n - 1 by omega]
                have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
                exact hodd.neg_one_pow
              have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
              linear_combination (-1 : ℂ) ^ k * hmul - (-1 : ℂ) ^ (2 * n - 1 - k) * hsq
            rw [hpow, mul_neg]
      _ = -S := by rw [Finset.sum_neg_distrib]
  have h2S : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

/- ### Stage 2: Polynomial pole-cancellation and permutation partitioning -/

private lemma o2454_poly_prod_sq_dvd {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ι → ℂ) (hv : Set.InjOn v (S : Set ι))
    (P : ℂ[X]) (hdvd : ∀ j ∈ S, (X - C (v j)) ^ 2 ∣ P) :
    (∏ j ∈ S, (X - C (v j)) ^ 2) ∣ P := by
  refine Finset.prod_dvd_of_coprime ?_ hdvd
  intro i hi j hj hij
  have hne : v j - v i ≠ 0 := sub_ne_zero.mpr fun h => hij (hv hj hi h).symm
  have hcop : IsCoprime (X - C (v i)) (X - C (v j)) := by
    refine ⟨C ((v j - v i)⁻¹), -C ((v j - v i)⁻¹), ?_⟩
    have : C ((v j - v i)⁻¹) * (X - C (v i)) + -C ((v j - v i)⁻¹) * (X - C (v j)) =
        C ((v j - v i)⁻¹ * (v j - v i)) := by
      rw [map_mul, map_sub]; ring
    rw [this, inv_mul_cancel₀ hne, map_one]
  exact hcop.pow

private lemma o2454_poly_prod_sq_monic {ι : Type*} (S : Finset ι) (v : ι → ℂ) :
    (∏ j ∈ S, (X - C (v j)) ^ 2).Monic :=
  Polynomial.monic_prod_of_monic S _ fun j _ => (Polynomial.monic_X_sub_C (v j)).pow 2

private lemma o2454_poly_prod_sq_natDegree {ι : Type*} (S : Finset ι) (v : ι → ℂ) :
    (∏ j ∈ S, (X - C (v j)) ^ 2).natDegree = 2 * S.card := by
  have hne : ∀ j ∈ S, ((X - C (v j)) ^ 2 : ℂ[X]) ≠ 0 :=
    fun j _ => ((Polynomial.monic_X_sub_C (v j)).pow 2).ne_zero
  rw [Polynomial.natDegree_prod S _ hne]
  have h2 : ∀ j ∈ S, ((X - C (v j)) ^ 2 : ℂ[X]).natDegree = 2 := by
    intro j _
    rw [(Polynomial.monic_X_sub_C (v j)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma o2454_poly_eq_zero_of_lt_deg {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ι → ℂ) (hv : Set.InjOn v (S : Set ι))
    (P : ℂ[X]) (hdvd : ∀ j ∈ S, (X - C (v j)) ^ 2 ∣ P)
    (hdeg : P.natDegree < 2 * S.card) : P = 0 := by
  by_contra hP
  have hQ := o2454_poly_prod_sq_dvd S v hv P hdvd
  have hle := Polynomial.natDegree_le_of_dvd hQ hP
  rw [o2454_poly_prod_sq_natDegree] at hle
  omega

private lemma o2454_poly_eq_zero_of_le_deg_eval_zero {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ι → ℂ) (hv : Set.InjOn v (S : Set ι)) (hv0 : ∀ j ∈ S, v j ≠ 0)
    (P : ℂ[X]) (hdvd : ∀ j ∈ S, (X - C (v j)) ^ 2 ∣ P)
    (hdeg : P.natDegree ≤ 2 * S.card) (heval : P.eval 0 = 0) : P = 0 := by
  obtain ⟨R, hR⟩ := o2454_poly_prod_sq_dvd S v hv P hdvd
  by_cases hR0 : R = 0
  · rw [hR, hR0, mul_zero]
  · have hmon := o2454_poly_prod_sq_monic S v
    have hdegP : P.natDegree = 2 * S.card + R.natDegree := by
      rw [hR, hmon.natDegree_mul' hR0, o2454_poly_prod_sq_natDegree]
    have hRdeg : R.natDegree = 0 := by omega
    have hRC : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
    have hQ0 : (∏ j ∈ S, (X - C (v j)) ^ 2).eval 0 ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      simp [hv0 j hj]
    have hmul0 : (∏ j ∈ S, (X - C (v j)) ^ 2).eval 0 * R.coeff 0 = 0 := by
      have := heval
      rw [hR, hRC, Polynomial.eval_mul, Polynomial.eval_C] at this
      exact this
    have hcoeff0 : R.coeff 0 = 0 := (mul_eq_zero.mp hmul0).resolve_left hQ0
    rw [hRC, hcoeff0, map_zero] at hR0
    exact (hR0 rfl).elim

private noncomputable def o2454_remDen {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℂ)
    (a b : Fin m) : ℂ[X] :=
  ∏ r ∈ S, (X - C (x r)) ^ (2 - (if r = a then 1 else 0) - (if r = b then 1 else 0))

private lemma o2454_remDen_mul {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℂ)
    (a b : Fin m) :
    (if a ∈ S then X - C (x a) else 1) * (if b ∈ S then X - C (x b) else 1) *
        o2454_remDen S x a b =
      ∏ r ∈ S, (X - C (x r)) ^ 2 := by
  have h1 : ∀ u : Fin m, (if u ∈ S then X - C (x u) else 1) =
      ∏ r ∈ S, (X - C (x r)) ^ (if r = u then 1 else 0) := by
    intro u
    by_cases hu : u ∈ S
    · rw [if_pos hu, ← Finset.mul_prod_erase S _ hu]
      simp only [ite_true, pow_one]
      have hrest : ∏ r ∈ S.erase u, (X - C (x r)) ^ (if r = u then 1 else 0) = 1 :=
        Finset.prod_eq_one fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr), pow_zero]
      rw [hrest, mul_one]
    · rw [if_neg hu]
      symm
      exact Finset.prod_eq_one fun r hr => by
        rw [if_neg (fun h => hu (by subst h; exact hr)), pow_zero]
  rw [h1 a, h1 b, o2454_remDen, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← pow_add, ← pow_add]
  congr 1
  split_ifs <;> omega

private lemma o2454_remDen_natDegree {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℂ)
    (a b : Fin m) :
    (o2454_remDen S x a b).natDegree =
      2 * S.card - (if a ∈ S then 1 else 0) - (if b ∈ S then 1 else 0) := by
  unfold o2454_remDen
  have hne : ∀ r ∈ S,
      ((X - C (x r)) ^ (2 - (if r = a then 1 else 0) - (if r = b then 1 else 0)) : ℂ[X]) ≠ 0 :=
    fun r _ => ((Polynomial.monic_X_sub_C (x r)).pow _).ne_zero
  rw [Polynomial.natDegree_prod S _ hne]
  have hterm : ∀ r ∈ S,
      ((X - C (x r)) ^ (2 - (if r = a then 1 else 0) - (if r = b then 1 else 0)) : ℂ[X]).natDegree =
        2 - (if r = a then 1 else 0) - (if r = b then 1 else 0) := by
    intro r _
    rw [(Polynomial.monic_X_sub_C (x r)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [Finset.sum_congr rfl hterm]
  clear hne hterm
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.card_insert_of_notMem hs, ih]
    by_cases hsa : s = a <;> by_cases hsb : s = b
    · subst hsa; subst hsb; simp [hs]; omega
    · subst hsa
      have hbin : (b ∈ insert s S) ↔ b ∈ S := by simp [Ne.symm hsb]
      by_cases hbS : b ∈ S
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, hbS⟩
        simp [hs, hsb, hbin, hbS]; omega
      · simp [hs, hsb, hbin, hbS]; omega
    · subst hsb
      have hain : (a ∈ insert s S) ↔ a ∈ S := by simp [Ne.symm hsa]
      by_cases haS : a ∈ S
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
        simp [hs, hsa, hain, haS]; omega
      · simp [hs, hsa, hain, haS]; omega
    · have hain : (a ∈ insert s S) ↔ a ∈ S := by simp [Ne.symm hsa]
      have hbin : (b ∈ insert s S) ↔ b ∈ S := by simp [Ne.symm hsb]
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
        simp [hsa, hsb, hain, hbin, haS, hbS]; omega
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
        simp [hsa, hsb, hain, hbin, haS, hbS]; omega
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, hbS⟩
        simp [hsa, hsb, hain, hbin, haS, hbS]; omega
      · simp [hsa, hsb, hain, hbin, haS, hbS]; omega

private lemma o2454_remDen_dvd_sq {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℂ)
    {j₀ a b : Fin m} (hj₀ : j₀ ∈ S) (ha : a ≠ j₀) (hb : b ≠ j₀) :
    (X - C (x j₀)) ^ 2 ∣ o2454_remDen S x a b := by
  unfold o2454_remDen
  have hdvd := Finset.dvd_prod_of_mem
    (fun r => (X - C (x r)) ^ (2 - (if r = a then 1 else 0) - (if r = b then 1 else 0))) hj₀
  simpa [ha.symm, hb.symm] using hdvd

private lemma o2454_remDen_eq_erase {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℂ)
    {j₀ : Fin m} (hj₀ : j₀ ∈ S) :
    o2454_remDen S x j₀ j₀ = ∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2 := by
  unfold o2454_remDen
  rw [← Finset.mul_prod_erase S _ hj₀]
  simp only [ite_true, Nat.sub_self, pow_zero, one_mul]
  refine Finset.prod_congr rfl fun r hr => ?_
  have hne : r ≠ j₀ := Finset.ne_of_mem_erase hr
  simp [hne]

private lemma o2454_remDen_factor_left {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℂ)
    {j₀ b : Fin m} (hj₀ : j₀ ∈ S) (hb : b ≠ j₀) :
    o2454_remDen S x j₀ b =
      (X - C (x j₀)) * ∏ r ∈ S.erase j₀, (X - C (x r)) ^ (2 - (if r = b then 1 else 0)) := by
  unfold o2454_remDen
  rw [← Finset.mul_prod_erase S _ hj₀]
  simp only [ite_true, if_neg hb.symm, show 2 - 1 - 0 = 1 by rfl, pow_one]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  have hne : r ≠ j₀ := Finset.ne_of_mem_erase hr
  simp [hne]

private lemma o2454_remDen_factor_right {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℂ)
    {a j₀ : Fin m} (hj₀ : j₀ ∈ S) (ha : a ≠ j₀) :
    o2454_remDen S x a j₀ =
      (X - C (x j₀)) * ∏ r ∈ S.erase j₀, (X - C (x r)) ^ (2 - (if r = a then 1 else 0)) := by
  unfold o2454_remDen
  rw [← Finset.mul_prod_erase S _ hj₀]
  simp only [if_neg ha.symm, ite_true, show 2 - 0 - 1 = 1 by rfl, pow_one]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  have hne : r ≠ j₀ := Finset.ne_of_mem_erase hr
  simp [hne]

private def o2454_emb2 {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1)) :
    Fin (2 * n) → Fin (2 * n + 2) :=
  fun a => k₀.succAbove (j₁.succAbove a)

private lemma o2454_emb2_injective {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1)) :
    Function.Injective (o2454_emb2 k₀ j₁) :=
  (Fin.succAbove_right_injective).comp Fin.succAbove_right_injective

private lemma o2454_emb2_le_iff {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (a b : Fin (2 * n)) :
    o2454_emb2 k₀ j₁ a ≤ o2454_emb2 k₀ j₁ b ↔ a ≤ b := by
  simp only [o2454_emb2, Fin.succAbove_le_succAbove_iff]

private lemma o2454_emb2_ne_left {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (a : Fin (2 * n)) : o2454_emb2 k₀ j₁ a ≠ k₀ :=
  Fin.succAbove_ne k₀ (j₁.succAbove a)

private lemma o2454_emb2_ne_right {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (a : Fin (2 * n)) : o2454_emb2 k₀ j₁ a ≠ k₀.succAbove j₁ :=
  fun h => Fin.succAbove_ne j₁ a (Fin.succAbove_right_injective h)

private lemma o2454_emb2_lt_iff {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (h_lt : k₀ < k₀.succAbove j₁) (a : Fin (2 * n)) :
    (o2454_emb2 k₀ j₁ a).val < k₀.val ↔ a.val < k₀.val := by
  have hk_le_j1 : k₀.val ≤ j₁.val := by
    by_contra hlt
    push Not at hlt
    have hcs : j₁.castSucc < k₀ := by simpa [Fin.lt_def] using hlt
    have heq : k₀.succAbove j₁ = j₁.castSucc := Fin.succAbove_of_castSucc_lt k₀ j₁ hcs
    rw [heq] at h_lt
    exact (not_lt_of_gt hcs) h_lt
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have h1 : a.val ≤ (j₁.succAbove a).val := by
      by_cases ha : a.castSucc < j₁
      · rw [Fin.succAbove_of_castSucc_lt j₁ a ha]; simp
      · rw [Fin.succAbove_of_le_castSucc j₁ a (not_lt.mp ha)]; simp
    have h2 : k₀ ≤ (j₁.succAbove a).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc]; omega
    have h3 : o2454_emb2 k₀ j₁ a = (j₁.succAbove a).succ :=
      Fin.succAbove_of_le_castSucc k₀ (j₁.succAbove a) h2
    rw [h3, Fin.val_succ] at h
    omega
  · intro ha
    have hcs1 : a.castSucc < j₁ := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
    have hj : j₁.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt j₁ a hcs1
    have hcs2 : (j₁.succAbove a).castSucc < k₀ := by
      rw [hj]; simp only [Fin.lt_def, Fin.val_castSucc]; exact ha
    have hk : o2454_emb2 k₀ j₁ a = (j₁.succAbove a).castSucc :=
      Fin.succAbove_of_castSucc_lt k₀ (j₁.succAbove a) hcs2
    rw [hk, hj]
    exact ha

private noncomputable def o2454_equiv2 {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1)) :
    Fin (2 * n) ⊕ Fin 2 ≃ Fin (2 * n + 2) := by
  let f : Fin (2 * n) ⊕ Fin 2 → Fin (2 * n + 2) := fun z =>
    Sum.casesOn z (o2454_emb2 k₀ j₁) (fun u => if u = 0 then k₀ else k₀.succAbove j₁)
  have hinj : Function.Injective f := by
    intro z₁ z₂ h
    rcases z₁ with a₁ | u₁ <;> rcases z₂ with a₂ | u₂
    · exact congrArg Sum.inl (o2454_emb2_injective k₀ j₁ h)
    · exfalso
      dsimp only [f] at h
      split_ifs at h
      · exact o2454_emb2_ne_left k₀ j₁ a₁ h
      · exact o2454_emb2_ne_right k₀ j₁ a₁ h
    · exfalso
      dsimp only [f] at h
      split_ifs at h
      · exact o2454_emb2_ne_left k₀ j₁ a₂ h.symm
      · exact o2454_emb2_ne_right k₀ j₁ a₂ h.symm
    · dsimp only [f] at h
      fin_cases u₁ <;> fin_cases u₂
      · rfl
      · exfalso; exact (Fin.succAbove_ne k₀ j₁) h.symm
      · exfalso; exact (Fin.succAbove_ne k₀ j₁) h
      · rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  exact Equiv.ofBijective f hbij

private lemma o2454_equiv2_inl {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (a : Fin (2 * n)) : o2454_equiv2 k₀ j₁ (Sum.inl a) = o2454_emb2 k₀ j₁ a := rfl

private lemma o2454_equiv2_inr_zero {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1)) :
    o2454_equiv2 k₀ j₁ (Sum.inr 0) = k₀ := by
  simp [o2454_equiv2]

private lemma o2454_equiv2_inr_one {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1)) :
    o2454_equiv2 k₀ j₁ (Sum.inr 1) = k₀.succAbove j₁ := by
  simp [o2454_equiv2]

private noncomputable def o2454_lift2 {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (σ' : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * n + 2)) :=
  ((o2454_equiv2 k₀ j₁).symm.trans (Equiv.Perm.sumCongr σ' (Equiv.swap 0 1))).trans
    (o2454_equiv2 k₀ j₁)

private lemma o2454_lift2_apply_emb {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (σ' : Equiv.Perm (Fin (2 * n))) (a : Fin (2 * n)) :
    o2454_lift2 k₀ j₁ σ' (o2454_emb2 k₀ j₁ a) = o2454_emb2 k₀ j₁ (σ' a) := by
  rw [← o2454_equiv2_inl k₀ j₁ a, o2454_lift2]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  exact o2454_equiv2_inl k₀ j₁ (σ' a)

private lemma o2454_lift2_apply_left {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (σ' : Equiv.Perm (Fin (2 * n))) :
    o2454_lift2 k₀ j₁ σ' k₀ = k₀.succAbove j₁ := by
  calc o2454_lift2 k₀ j₁ σ' k₀
      = o2454_lift2 k₀ j₁ σ' (o2454_equiv2 k₀ j₁ (Sum.inr 0)) := by rw [o2454_equiv2_inr_zero]
    _ = o2454_equiv2 k₀ j₁ (Sum.inr 1) := by
        simp only [o2454_lift2, Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_left]
    _ = k₀.succAbove j₁ := o2454_equiv2_inr_one k₀ j₁

private lemma o2454_lift2_apply_right {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (σ' : Equiv.Perm (Fin (2 * n))) :
    o2454_lift2 k₀ j₁ σ' (k₀.succAbove j₁) = k₀ := by
  calc o2454_lift2 k₀ j₁ σ' (k₀.succAbove j₁)
      = o2454_lift2 k₀ j₁ σ' (o2454_equiv2 k₀ j₁ (Sum.inr 1)) := by rw [o2454_equiv2_inr_one]
    _ = o2454_equiv2 k₀ j₁ (Sum.inr 0) := by
        simp only [o2454_lift2, Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_right]
    _ = k₀ := o2454_equiv2_inr_zero k₀ j₁

private lemma o2454_lift2_sign {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (σ' : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign (o2454_lift2 k₀ j₁ σ') = -Equiv.Perm.sign σ' := by
  rw [o2454_lift2, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), mul_neg, mul_one]

private lemma o2454_sum_class2 {n : ℕ} {R : Type*} [AddCommMonoid R]
    (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (F : Equiv.Perm (Fin (2 * n + 2)) → R) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n + 2)) =>
        σ k₀ = k₀.succAbove j₁ ∧ σ (k₀.succAbove j₁) = k₀), F σ) =
      ∑ σ' : Equiv.Perm (Fin (2 * n)), F (o2454_lift2 k₀ j₁ σ') := by
  symm
  refine Finset.sum_bij (fun σ' _ => o2454_lift2 k₀ j₁ σ') ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ' _
    simp [o2454_lift2_apply_left, o2454_lift2_apply_right]
  · intro σ₁ _ σ₂ _ h
    ext a
    have ha := congrArg (fun τ : Equiv.Perm (Fin (2 * n + 2)) => τ (o2454_emb2 k₀ j₁ a)) h
    simp only [o2454_lift2_apply_emb] at ha
    exact congrArg Fin.val (o2454_emb2_injective k₀ j₁ ha)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    obtain ⟨_, h1, h2⟩ := hσ
    set e := o2454_equiv2 k₀ j₁
    set τ : Equiv.Perm (Fin (2 * n) ⊕ Fin 2) := (e.trans σ).trans e.symm
    have hτ0 : τ (Sum.inr 0) = Sum.inr 1 := by
      apply e.injective
      simp [τ, e, o2454_equiv2_inr_zero, o2454_equiv2_inr_one, h1]
    have hτ1 : τ (Sum.inr 1) = Sum.inr 0 := by
      apply e.injective
      simp [τ, e, o2454_equiv2_inr_zero, o2454_equiv2_inr_one, h2]
    have hex : ∀ a : Fin (2 * n), ∃ b : Fin (2 * n), τ (Sum.inl a) = Sum.inl b := by
      intro a
      cases hz : τ (Sum.inl a) with
      | inl b => exact ⟨b, rfl⟩
      | inr u =>
        exfalso
        fin_cases u
        · have : Sum.inl a = (Sum.inr 1 : Fin (2 * n) ⊕ Fin 2) :=
            τ.injective (hz.trans hτ1.symm)
          cases this
        · have : Sum.inl a = (Sum.inr 0 : Fin (2 * n) ⊕ Fin 2) :=
            τ.injective (hz.trans hτ0.symm)
          cases this
    let g : Fin (2 * n) → Fin (2 * n) := fun a => Classical.choose (hex a)
    have hg : ∀ a : Fin (2 * n), τ (Sum.inl a) = Sum.inl (g a) :=
      fun a => Classical.choose_spec (hex a)
    have hginj : Function.Injective g := by
      intro a₁ a₂ h
      have h' : τ (Sum.inl a₁) = τ (Sum.inl a₂) := by rw [hg, hg, h]
      exact Sum.inl.inj (τ.injective h')
    let σ' : Equiv.Perm (Fin (2 * n)) :=
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
    refine ⟨σ', Finset.mem_univ _, ?_⟩
    ext i
    obtain ⟨z, rfl⟩ := e.surjective i
    cases z with
    | inl a =>
      have hσ_emb : σ (e (Sum.inl a)) = e (Sum.inl (g a)) := by
        have := congrArg e (hg a)
        simpa [τ] using this
      change (o2454_lift2 k₀ j₁ σ' (o2454_emb2 k₀ j₁ a)).val = (σ (o2454_emb2 k₀ j₁ a)).val
      rw [o2454_lift2_apply_emb, ← o2454_equiv2_inl]
      exact congrArg Fin.val hσ_emb.symm
    | inr u =>
      fin_cases u
      · change (o2454_lift2 k₀ j₁ σ' (e (Sum.inr 0))).val = (σ (e (Sum.inr 0))).val
        simp only [e, o2454_equiv2_inr_zero, o2454_lift2_apply_left, h1]
      · change (o2454_lift2 k₀ j₁ σ' (e (Sum.inr 1))).val = (σ (e (Sum.inr 1))).val
        simp only [e, o2454_equiv2_inr_one, o2454_lift2_apply_right, h2]

private lemma o2454_prod_erase2_emb {n : ℕ} (k₀ : Fin (2 * n + 2)) (j₁ : Fin (2 * n + 1))
    (f : Fin (2 * n + 2) → ℂ) :
    (∏ i ∈ (Finset.univ.erase k₀).erase (k₀.succAbove j₁), f i) =
      ∏ a : Fin (2 * n), f (o2454_emb2 k₀ j₁ a) := by
  symm
  refine Finset.prod_bij (fun a _ => o2454_emb2 k₀ j₁ a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    exact Finset.mem_erase.mpr ⟨o2454_emb2_ne_right k₀ j₁ a,
      Finset.mem_erase.mpr ⟨o2454_emb2_ne_left k₀ j₁ a, Finset.mem_univ _⟩⟩
  · intro a₁ _ a₂ _ h
    exact o2454_emb2_injective k₀ j₁ h
  · intro i hi
    have hi1 : i ≠ k₀.succAbove j₁ := (Finset.mem_erase.mp hi).1
    have hi2 : i ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hi2
    have hne : i₁ ≠ j₁ := fun h => hi1 (by rw [← hi₁, h])
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
    exact ⟨a, Finset.mem_univ _, by simp [o2454_emb2, ha, hi₁]⟩

private lemma o2454_sum_split4 {m : ℕ} {R : Type*} [AddCommMonoid R]
    {k₀ j₀ : Fin m} (hkj : k₀ ≠ j₀) (F : Equiv.Perm (Fin m) → R) :
    (∑ σ : Equiv.Perm (Fin m), F σ) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀ ∧ σ j₀ = k₀), F σ) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ k₀ ≠ j₀ ∧ σ j₀ ≠ k₀), F σ) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀ ∧ σ j₀ ≠ k₀),
        (F σ + F (Equiv.swap k₀ j₀ * σ * Equiv.swap k₀ j₀))) := by
  have hpair :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ k₀ ≠ j₀ ∧ σ j₀ = k₀), F σ) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀ ∧ σ j₀ ≠ k₀),
        F (Equiv.swap k₀ j₀ * σ * Equiv.swap k₀ j₀)) := by
    symm
    refine Finset.sum_bij (fun σ _ => Equiv.swap k₀ j₀ * σ * Equiv.swap k₀ j₀) ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hne1 : σ j₀ ≠ k₀ := hσ.2.2
        have hne2 : σ j₀ ≠ j₀ := fun h => hkj.symm (σ.injective (h.trans hσ.2.1.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hne2
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hσ.2.1, Equiv.swap_apply_right]
    · intro σ₁ _ σ₂ _ h
      have h' := congrArg (fun τ => Equiv.swap k₀ j₀ * τ * Equiv.swap k₀ j₀) h
      simpa [mul_assoc, Equiv.swap_mul_self] using h'
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨Equiv.swap k₀ j₀ * τ * Equiv.swap k₀ j₀, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hτ.2.2]
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          have hne1 : τ k₀ ≠ j₀ := hτ.2.1
          have hne2 : τ k₀ ≠ k₀ := fun h => hkj (τ.injective (h.trans hτ.2.2.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hne2 hne1]
          exact hne2
      · simp [mul_assoc, Equiv.swap_mul_self]
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀) F).symm
  have hAC : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀ ∧ σ j₀ = k₀) ∪
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀ ∧ σ j₀ ≠ k₀) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have hdisjAC : Disjoint
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀ ∧ σ j₀ = k₀)
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ = j₀ ∧ σ j₀ ≠ k₀) := by
    rw [Finset.disjoint_left]; intro σ ha hc
    exact (Finset.mem_filter.mp hc).2.2 (Finset.mem_filter.mp ha).2.2
  have hDB : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => ¬ σ k₀ = j₀) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ ≠ j₀ ∧ σ j₀ = k₀) ∪
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ ≠ j₀ ∧ σ j₀ ≠ k₀) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have hdisjDB : Disjoint
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ ≠ j₀ ∧ σ j₀ = k₀)
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ k₀ ≠ j₀ ∧ σ j₀ ≠ k₀) := by
    rw [Finset.disjoint_left]; intro σ hd hb
    exact (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hd).2.2
  rw [h1, hAC, hDB, Finset.sum_union hdisjAC, Finset.sum_union hdisjDB, hpair,
    Finset.sum_add_distrib]
  ac_rfl

/- ### Stage 3: The three permanent/determinant identities (`Mk`, `C`, `M`) -/

private noncomputable def o2454_Mk (n k : ℕ) (x : Fin (2 * n) → ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun i j =>
    if i.val < k ∨ j.val < k then
      (if j ≤ i then 1 else -1)
    else if i = j then
      1
    else
      (x i + x j) / (x i - x j)

private lemma o2454_Mk_eq_U {n k : ℕ} (hk : 2 * n - 1 ≤ k) (x : Fin (2 * n) → ℂ) :
    o2454_Mk n k x = o2454_U (2 * n) := by
  ext i j
  unfold o2454_Mk o2454_U
  by_cases h : i.val < k ∨ j.val < k
  · rw [if_pos h]
  · rw [if_neg h]
    push Not at h
    have hij : i = j := Fin.ext (by omega)
    rw [if_pos hij, if_pos (le_of_eq hij.symm)]

private lemma o2454_Mk_update_zero {n k : ℕ} (hk : k < 2 * n) (x : Fin (2 * n) → ℂ)
    (hx0 : ∀ j : Fin (2 * n), k < j.val → x j ≠ 0) :
    o2454_Mk n k (Function.update x ⟨k, hk⟩ 0) = o2454_Mk n (k + 1) x := by
  ext i j
  set k₀ : Fin (2 * n) := ⟨k, hk⟩
  unfold o2454_Mk
  by_cases h1 : i.val < k ∨ j.val < k
  · have h2 : i.val < k + 1 ∨ j.val < k + 1 := by omega
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    push Not at h1
    by_cases h2 : i.val < k + 1 ∨ j.val < k + 1
    · rw [if_pos h2]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos (le_of_eq hij.symm)]
      · rw [if_neg hij]
        rcases h2 with hi | hj
        · have hik : i = k₀ := Fin.ext (by dsimp [k₀]; omega)
          have hjk : j ≠ k₀ := fun h => hij (hik.trans h.symm)
          have hlt : k < j.val := by
            have : j.val ≠ k := fun h => hjk (Fin.ext h)
            omega
          have hnotle : ¬ j ≤ i := by
            rw [hik, Fin.le_def]; dsimp [k₀]; omega
          rw [if_neg hnotle, hik, Function.update_self, Function.update_of_ne hjk]
          have hxj : x j ≠ 0 := hx0 j hlt
          field_simp [hxj]
          all_goals ring
        · have hjk : j = k₀ := Fin.ext (by dsimp [k₀]; omega)
          have hik : i ≠ k₀ := fun h => hij (h.trans hjk.symm)
          have hlt : k < i.val := by
            have : i.val ≠ k := fun h => hik (Fin.ext h)
            omega
          have hle : j ≤ i := by
            rw [hjk, Fin.le_def]; dsimp [k₀]; omega
          rw [if_pos hle, hjk, Function.update_self, Function.update_of_ne hik]
          have hxi : x i ≠ 0 := hx0 i hlt
          field_simp [hxi]
          all_goals ring
    · rw [if_neg h2]
      push Not at h2
      have hik : i ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
      have hjk : j ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
      rw [Function.update_of_ne hik, Function.update_of_ne hjk]

private noncomputable def o2454_MkPolyTerm {n : ℕ} (k : ℕ) (hk : k < 2 * n)
    (x : Fin (2 * n) → ℂ) (σ : Equiv.Perm (Fin (2 * n))) : ℂ[X] :=
  let k₀ : Fin (2 * n) := ⟨k, hk⟩
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) => k < j.val
  let A := o2454_Mk n k x
  let a := σ k₀
  let b := σ.symm k₀
  if a = k₀ then
    C (∏ i ∈ Finset.univ.erase k₀, A (σ i) i) * o2454_remDen S x k₀ k₀
  else
    let numCol : ℂ[X] := if a ∈ S then -(X + C (x a)) else C (A a k₀)
    let numRow : ℂ[X] := if b ∈ S then (X + C (x b)) else C (A k₀ b)
    let rest : ℂ := ∏ i ∈ (Finset.univ.erase k₀).erase b, A (σ i) i
    C rest * numCol * numRow * o2454_remDen S x a b

private lemma o2454_MkPolyTerm_eval {n : ℕ} (k : ℕ) (hk : k < 2 * n)
    (x : Fin (2 * n) → ℂ) (σ : Equiv.Perm (Fin (2 * n))) (t : ℂ)
    (ht : ∀ r : Fin (2 * n), k < r.val → t ≠ x r) :
    (o2454_MkPolyTerm k hk x σ).eval t =
      (∏ r ∈ Finset.univ.filter (fun j : Fin (2 * n) => k < j.val), (t - x r) ^ 2) *
        (∏ i : Fin (2 * n), o2454_Mk n k (Function.update x ⟨k, hk⟩ t) (σ i) i) := by
  set k₀ : Fin (2 * n) := ⟨k, hk⟩
  set S : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) => k < j.val
  set A := o2454_Mk n k x
  set At := o2454_Mk n k (Function.update x k₀ t)
  set a := σ k₀
  set b := σ.symm k₀
  have hAt_eq : ∀ i j : Fin (2 * n), i ≠ k₀ → j ≠ k₀ → At i j = A i j := by
    intro i j hi hj
    simp only [At, A, o2454_Mk, Function.update_of_ne hi, Function.update_of_ne hj]
  have hAt_diag : At k₀ k₀ = 1 := by
    simp [At, o2454_Mk]
  unfold o2454_MkPolyTerm
  dsimp only
  by_cases ha : a = k₀
  · rw [if_pos ha]
    have hrem : o2454_remDen S x k₀ k₀ = ∏ r ∈ S, (X - C (x r)) ^ 2 := by
      have hk0S : k₀ ∉ S := by simp [S, k₀]
      have := o2454_remDen_mul S x k₀ k₀
      simpa [hk0S] using this
    rw [hrem, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod_At : (∏ i : Fin (2 * n), At (σ i) i) =
        ∏ i ∈ Finset.univ.erase k₀, A (σ i) i := by
      have ha' : σ k₀ = k₀ := ha
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), ha', hAt_diag, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k₀ := Finset.ne_of_mem_erase hi
      have hσik : σ i ≠ k₀ := fun h => hik (σ.injective (h.trans ha.symm))
      exact hAt_eq _ _ hσik hik
    rw [hprod_At, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun r _ => by simp
  · rw [if_neg ha]
    have hbk : b ≠ k₀ := fun h => ha (by have := congrArg σ h; simpa [a, b] using this.symm)
    have hσb : σ b = k₀ := σ.apply_symm_apply k₀
    have hprod_At : (∏ i : Fin (2 * n), At (σ i) i) =
        At a k₀ * (At k₀ b * ∏ i ∈ (Finset.univ.erase k₀).erase b, A (σ i) i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase k₀) _
        (Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ b⟩)]
      rw [hσb]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hib : i ≠ b := Finset.ne_of_mem_erase hi
      have hik : i ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hσik : σ i ≠ k₀ := fun h => hib (σ.injective (h.trans hσb.symm))
      exact hAt_eq _ _ hσik hik
    have hmul_den : (∏ r ∈ S, (t - x r) ^ 2) =
        (if a ∈ S then t - x a else 1) * (if b ∈ S then t - x b else 1) *
          (o2454_remDen S x a b).eval t := by
      have h := congrArg (Polynomial.eval t) (o2454_remDen_mul S x a b)
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      rw [← h]
      congr 2
      · by_cases h' : a ∈ S <;> simp [h']
      · by_cases h' : b ∈ S <;> simp [h']
    have hcol : (if a ∈ S then t - x a else 1) * At a k₀ =
        (if a ∈ S then -(X + C (x a)) else C (A a k₀)).eval t := by
      by_cases haS : a ∈ S
      · rw [if_pos haS, if_pos haS]
        have halt : k < a.val := (Finset.mem_filter.mp haS).2
        have hnotlt : ¬ (a.val < k ∨ k₀.val < k) := by dsimp [k₀]; omega
        simp only [At, o2454_Mk, if_neg hnotlt, if_neg ha, Function.update_self,
          Function.update_of_ne ha, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        have hne : x a - t ≠ 0 := sub_ne_zero.mpr (ht a halt).symm
        field_simp [hne]
        all_goals ring
      · rw [if_neg haS, if_neg haS, one_mul, Polynomial.eval_C]
        have hale : a.val < k := by
          have : ¬ k < a.val := fun h => haS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hne : a.val ≠ k := fun h => ha (Fin.ext h)
          omega
        simp [At, A, o2454_Mk, Or.inl hale]
    have hrow : (if b ∈ S then t - x b else 1) * At k₀ b =
        (if b ∈ S then (X + C (x b)) else C (A k₀ b)).eval t := by
      by_cases hbS : b ∈ S
      · rw [if_pos hbS, if_pos hbS]
        have hblt : k < b.val := (Finset.mem_filter.mp hbS).2
        have hnotlt : ¬ (k₀.val < k ∨ b.val < k) := by dsimp [k₀]; omega
        simp only [At, o2454_Mk, if_neg hnotlt, if_neg hbk.symm, Function.update_self,
          Function.update_of_ne hbk, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        have hne : t - x b ≠ 0 := sub_ne_zero.mpr (ht b hblt)
        field_simp [hne]
      · rw [if_neg hbS, if_neg hbS, one_mul, Polynomial.eval_C]
        have hble : b.val < k := by
          have : ¬ k < b.val := fun h => hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hne : b.val ≠ k := fun h => hbk (Fin.ext h)
          omega
        simp [At, A, o2454_Mk, Or.inr hble]
    rw [hprod_At, hmul_den]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [← hcol, ← hrow]
    ring

private lemma o2454_MkPolyTerm_natDegree_le {n : ℕ} (k : ℕ) (hk : k < 2 * n)
    (x : Fin (2 * n) → ℂ) (σ : Equiv.Perm (Fin (2 * n))) :
    (o2454_MkPolyTerm k hk x σ).natDegree ≤
      2 * (Finset.univ.filter fun j : Fin (2 * n) => k < j.val).card := by
  set k₀ : Fin (2 * n) := ⟨k, hk⟩
  set S : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) => k < j.val
  set a := σ k₀
  set b := σ.symm k₀
  unfold o2454_MkPolyTerm
  dsimp only
  by_cases ha : a = k₀
  · rw [if_pos ha]
    have hk0S : k₀ ∉ S := by simp [S, k₀]
    calc (C (∏ i ∈ Finset.univ.erase k₀, o2454_Mk n k x (σ i) i) * o2454_remDen S x k₀ k₀).natDegree
        ≤ (C (∏ i ∈ Finset.univ.erase k₀, o2454_Mk n k x (σ i) i)).natDegree +
            (o2454_remDen S x k₀ k₀).natDegree := Polynomial.natDegree_mul_le
      _ = 2 * S.card := by rw [Polynomial.natDegree_C, zero_add, o2454_remDen_natDegree]; simp [hk0S]
  · rw [if_neg ha]
    have hdeg1 : (if a ∈ S then -(X + C (x a)) else C (o2454_Mk n k x a k₀)).natDegree ≤
        if a ∈ S then 1 else 0 := by
      by_cases haS : a ∈ S
      · rw [if_pos haS, if_pos haS, Polynomial.natDegree_neg, Polynomial.natDegree_X_add_C]
      · rw [if_neg haS, if_neg haS, Polynomial.natDegree_C]
    have hdeg2 : (if b ∈ S then X + C (x b) else C (o2454_Mk n k x k₀ b)).natDegree ≤
        if b ∈ S then 1 else 0 := by
      by_cases hbS : b ∈ S
      · rw [if_pos hbS, if_pos hbS, Polynomial.natDegree_X_add_C]
      · rw [if_neg hbS, if_neg hbS, Polynomial.natDegree_C]
    have hdegR := o2454_remDen_natDegree S x a b
    have hle1 := Polynomial.natDegree_mul_le
      (p := C (∏ i ∈ (Finset.univ.erase k₀).erase b, o2454_Mk n k x (σ i) i) *
        (if a ∈ S then -(X + C (x a)) else C (o2454_Mk n k x a k₀)) *
        (if b ∈ S then X + C (x b) else C (o2454_Mk n k x k₀ b)))
      (q := o2454_remDen S x a b)
    have hle2 := Polynomial.natDegree_mul_le
      (p := C (∏ i ∈ (Finset.univ.erase k₀).erase b, o2454_Mk n k x (σ i) i) *
        (if a ∈ S then -(X + C (x a)) else C (o2454_Mk n k x a k₀)))
      (q := if b ∈ S then X + C (x b) else C (o2454_Mk n k x k₀ b))
    have hle3 := Polynomial.natDegree_mul_le
      (p := C (∏ i ∈ (Finset.univ.erase k₀).erase b, o2454_Mk n k x (σ i) i))
      (q := if a ∈ S then -(X + C (x a)) else C (o2454_Mk n k x a k₀))
    rw [Polynomial.natDegree_C, zero_add] at hle3
    change (C (∏ i ∈ (Finset.univ.erase k₀).erase b, o2454_Mk n k x (σ i) i) *
        (if a ∈ S then -(X + C (x a)) else C (o2454_Mk n k x a k₀)) *
        (if b ∈ S then X + C (x b) else C (o2454_Mk n k x k₀ b)) *
        o2454_remDen S x a b).natDegree ≤ 2 * S.card
    have hsum_deg : (C (∏ i ∈ (Finset.univ.erase k₀).erase b, o2454_Mk n k x (σ i) i) *
        (if a ∈ S then -(X + C (x a)) else C (o2454_Mk n k x a k₀)) *
        (if b ∈ S then X + C (x b) else C (o2454_Mk n k x k₀ b)) *
        o2454_remDen S x a b).natDegree ≤
        (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) +
          (2 * S.card - (if a ∈ S then 1 else 0) - (if b ∈ S then 1 else 0)) := by
      omega
    refine le_trans hsum_deg ?_
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
      simp only [haS, hbS, ite_true]; omega
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
      simp only [haS, hbS, ite_true, ite_false]; omega
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, hbS⟩
      simp only [haS, hbS, ite_true, ite_false]; omega
    · simp only [haS, hbS, ite_false]; omega

private lemma o2454_MkPolyTerm_class1_dvd {n : ℕ} (k : ℕ) (hk : k < 2 * n)
    (x : Fin (2 * n) → ℂ) {j₀ : Fin (2 * n)} (hj₀ : k < j₀.val)
    {σ : Equiv.Perm (Fin (2 * n))} (h1 : σ ⟨k, hk⟩ ≠ j₀) (h2 : σ j₀ ≠ ⟨k, hk⟩) :
    (X - C (x j₀)) ^ 2 ∣ o2454_MkPolyTerm k hk x σ := by
  set k₀ : Fin (2 * n) := ⟨k, hk⟩
  set S : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) => k < j.val
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hkj : k₀ ≠ j₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
  have hb : σ.symm k₀ ≠ j₀ := fun h => h2 (by rw [← h]; exact σ.apply_symm_apply k₀)
  unfold o2454_MkPolyTerm
  dsimp only
  by_cases ha : σ k₀ = k₀
  · rw [if_pos ha]
    exact dvd_mul_of_dvd_right (o2454_remDen_dvd_sq S x hj₀S hkj hkj) _
  · rw [if_neg ha]
    exact dvd_mul_of_dvd_right (o2454_remDen_dvd_sq S x hj₀S h1 hb) _

private lemma o2454_MkPolyTerm_class3_dvd {n : ℕ} (k : ℕ) (hk : k < 2 * n)
    (x : Fin (2 * n) → ℂ) (hx : Function.Injective x)
    {j₀ : Fin (2 * n)} (hj₀ : k < j₀.val)
    {σ : Equiv.Perm (Fin (2 * n))} (h1 : σ ⟨k, hk⟩ = j₀) (h2 : σ j₀ ≠ ⟨k, hk⟩) :
    (X - C (x j₀)) ^ 2 ∣
      (o2454_MkPolyTerm k hk x σ +
        o2454_MkPolyTerm k hk x (Equiv.swap ⟨k, hk⟩ j₀ * σ * Equiv.swap ⟨k, hk⟩ j₀)) := by
  set k₀ : Fin (2 * n) := ⟨k, hk⟩
  set S : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) => k < j.val
  set A := o2454_Mk n k x
  set τ : Equiv.Perm (Fin (2 * n)) := Equiv.swap k₀ j₀ * σ * Equiv.swap k₀ j₀
  set u : Fin (2 * n) := σ.symm k₀
  set v : Fin (2 * n) := σ j₀
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hkj : k₀ ≠ j₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
  have huk : u ≠ k₀ := fun h => hkj (by have := congrArg σ h; simpa [u, h1] using this)
  have huj : u ≠ j₀ := fun h => h2 (by have := congrArg σ h; simpa [u, v] using this.symm)
  have hvk : v ≠ k₀ := h2
  have hvj : v ≠ j₀ := fun h => hkj.symm (σ.injective (h.trans h1.symm))
  have hτk : τ k₀ = v := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hvk hvj
  have hτj : τ j₀ = k₀ := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, h1, Equiv.swap_apply_right]
  have hτu : τ u = j₀ := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huk huj,
      u, Equiv.apply_symm_apply, Equiv.swap_apply_left]
  have hτsymm : τ.symm k₀ = j₀ := by
    rw [Equiv.symm_apply_eq]; exact hτj.symm
  have hτ_rest : ∀ i : Fin (2 * n), i ≠ k₀ → i ≠ j₀ → i ≠ u → τ i = σ i := by
    intro i hik hij hiu
    have hσik : σ i ≠ k₀ := fun h => hiu (σ.injective (h.trans (σ.apply_symm_apply k₀).symm))
    have hσij : σ i ≠ j₀ := fun h => hik (σ.injective (h.trans h1.symm))
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik hij,
      Equiv.swap_apply_of_ne_of_ne hσik hσij]
  set common : ℂ := ∏ i ∈ ((Finset.univ.erase k₀).erase j₀).erase u, A (σ i) i
  have hrest_σ : (∏ i ∈ (Finset.univ.erase k₀).erase u, A (σ i) i) = A v j₀ * common := by
    have hmem : j₀ ∈ (Finset.univ.erase k₀).erase u :=
      Finset.mem_erase.mpr ⟨huj.symm, Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ _⟩⟩
    have her : ((Finset.univ.erase k₀).erase u).erase j₀ =
        ((Finset.univ.erase k₀).erase j₀).erase u := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [← Finset.mul_prod_erase _ _ hmem, her]
  have hrest_τ : (∏ i ∈ (Finset.univ.erase k₀).erase j₀, A (τ i) i) = A j₀ u * common := by
    have hmem : u ∈ (Finset.univ.erase k₀).erase j₀ :=
      Finset.mem_erase.mpr ⟨huj, Finset.mem_erase.mpr ⟨huk, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hmem, hτu]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiu : i ≠ u := Finset.ne_of_mem_erase hi
    have hij : i ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hik : i ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    rw [hτ_rest i hik hij hiu]
  set numRow_u : ℂ[X] := if u ∈ S then X + C (x u) else C (A k₀ u)
  set numCol_v : ℂ[X] := if v ∈ S then -(X + C (x v)) else C (A v k₀)
  set Ru : ℂ[X] := ∏ r ∈ S.erase j₀, (X - C (x r)) ^ (2 - (if r = u then 1 else 0))
  set Rv : ℂ[X] := ∏ r ∈ S.erase j₀, (X - C (x r)) ^ (2 - (if r = v then 1 else 0))
  have hterm_σ : o2454_MkPolyTerm k hk x σ =
      (X - C (x j₀)) * (C (A v j₀ * common) * (-(X + C (x j₀))) * numRow_u * Ru) := by
    unfold o2454_MkPolyTerm
    dsimp only
    rw [if_neg (by rw [h1]; exact hkj.symm), h1, if_pos hj₀S, hrest_σ,
      o2454_remDen_factor_left S x hj₀S huj]
    ring
  have hterm_τ : o2454_MkPolyTerm k hk x τ =
      (X - C (x j₀)) * (C (A j₀ u * common) * numCol_v * (X + C (x j₀)) * Rv) := by
    unfold o2454_MkPolyTerm
    dsimp only
    rw [if_neg (by rw [hτk]; exact hvk), hτk, hτsymm, if_pos hj₀S, hrest_τ,
      o2454_remDen_factor_right S x hj₀S hvj]
    ring
  set Q : ℂ[X] :=
    C (A v j₀ * common) * (-(X + C (x j₀))) * numRow_u * Ru +
    C (A j₀ u * common) * numCol_v * (X + C (x j₀)) * Rv
  have hsum_eq : o2454_MkPolyTerm k hk x σ + o2454_MkPolyTerm k hk x τ = (X - C (x j₀)) * Q := by
    rw [hterm_σ, hterm_τ, ← mul_add]
  rw [hsum_eq, sq]
  refine mul_dvd_mul_left (X - C (x j₀)) (Polynomial.dvd_iff_isRoot.mpr ?_)
  set prodSq : ℂ := ∏ r ∈ S.erase j₀, (x j₀ - x r) ^ 2
  have hRu_eval : numRow_u.eval (x j₀) * Ru.eval (x j₀) = A j₀ u * prodSq := by
    by_cases huS : u ∈ S
    · have hu_er : u ∈ S.erase j₀ := Finset.mem_erase.mpr ⟨huj, huS⟩
      have hult : k < u.val := (Finset.mem_filter.mp huS).2
      have hnotlt : ¬ (j₀.val < k ∨ u.val < k) := by omega
      have hAju : A j₀ u = (x j₀ + x u) / (x j₀ - x u) := by
        simp [A, o2454_Mk, if_neg hnotlt, if_neg huj.symm]
      have hne : x j₀ - x u ≠ 0 := sub_ne_zero.mpr fun h => huj.symm (hx h)
      have hRu : Ru.eval (x j₀) =
          (x j₀ - x u) * ∏ r ∈ (S.erase j₀).erase u, (x j₀ - x r) ^ 2 := by
        simp only [Ru, Polynomial.eval_prod]
        rw [← Finset.mul_prod_erase (S.erase j₀) _ hu_er]
        simp only [ite_true, show 2 - 1 = 1 by rfl, pow_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hru : r ≠ u := Finset.ne_of_mem_erase hr
        simp [hru]
      have hprodSq : prodSq = (x j₀ - x u) ^ 2 * ∏ r ∈ (S.erase j₀).erase u, (x j₀ - x r) ^ 2 :=
        (Finset.mul_prod_erase (S.erase j₀) _ hu_er).symm
      rw [hRu, hprodSq, hAju]
      simp only [numRow_u, if_pos huS, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hne]
    · have hule : u.val < k := by
        have : ¬ k < u.val := fun h => huS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hne : u.val ≠ k := fun h => huk (Fin.ext h)
        omega
      have hA_eq : A k₀ u = A j₀ u := by
        have h1' : u ≤ k₀ := by rw [Fin.le_def]; dsimp [k₀]; omega
        have h2' : u ≤ j₀ := by rw [Fin.le_def]; omega
        simp [A, o2454_Mk, Or.inr hule, h1', h2']
      have hRu : Ru.eval (x j₀) = prodSq := by
        simp only [Ru, prodSq, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hru : r ≠ u := fun h => huS (h ▸ Finset.mem_of_mem_erase hr)
        simp [hru]
      simp only [numRow_u, if_neg huS, Polynomial.eval_C, hA_eq, hRu]
  have hRv_eval : numCol_v.eval (x j₀) * Rv.eval (x j₀) = A v j₀ * prodSq := by
    by_cases hvS : v ∈ S
    · have hv_er : v ∈ S.erase j₀ := Finset.mem_erase.mpr ⟨hvj, hvS⟩
      have hvlt : k < v.val := (Finset.mem_filter.mp hvS).2
      have hnotlt : ¬ (v.val < k ∨ j₀.val < k) := by omega
      have hAvj : A v j₀ = (x v + x j₀) / (x v - x j₀) := by
        simp [A, o2454_Mk, if_neg hnotlt, if_neg hvj]
      have hne : x v - x j₀ ≠ 0 := sub_ne_zero.mpr fun h => hvj (hx h)
      have hRv : Rv.eval (x j₀) =
          (x j₀ - x v) * ∏ r ∈ (S.erase j₀).erase v, (x j₀ - x r) ^ 2 := by
        simp only [Rv, Polynomial.eval_prod]
        rw [← Finset.mul_prod_erase (S.erase j₀) _ hv_er]
        simp only [ite_true, show 2 - 1 = 1 by rfl, pow_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrv : r ≠ v := Finset.ne_of_mem_erase hr
        simp [hrv]
      have hprodSq : prodSq = (x j₀ - x v) ^ 2 * ∏ r ∈ (S.erase j₀).erase v, (x j₀ - x r) ^ 2 :=
        (Finset.mul_prod_erase (S.erase j₀) _ hv_er).symm
      rw [hRv, hprodSq, hAvj]
      simp only [numCol_v, if_pos hvS, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      field_simp [hne]
      all_goals ring
    · have hvle : v.val < k := by
        have : ¬ k < v.val := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
        omega
      have hA_eq : A v k₀ = A v j₀ := by
        have h1' : ¬ k₀ ≤ v := by rw [Fin.le_def]; dsimp [k₀]; omega
        have h2' : ¬ j₀ ≤ v := by rw [Fin.le_def]; omega
        simp [A, o2454_Mk, Or.inl hvle, h1', h2']
      have hRv : Rv.eval (x j₀) = prodSq := by
        simp only [Rv, prodSq, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrv : r ≠ v := fun h => hvS (h ▸ Finset.mem_of_mem_erase hr)
        simp [hrv]
      simp only [numCol_v, if_neg hvS, Polynomial.eval_C, hA_eq, hRv]
  simp only [Polynomial.IsRoot, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_X, Polynomial.eval_C]
  calc A v j₀ * common * -(x j₀ + x j₀) * numRow_u.eval (x j₀) * Ru.eval (x j₀) +
        A j₀ u * common * numCol_v.eval (x j₀) * (x j₀ + x j₀) * Rv.eval (x j₀)
      = A v j₀ * common * -(x j₀ + x j₀) * (numRow_u.eval (x j₀) * Ru.eval (x j₀)) +
        A j₀ u * common * (x j₀ + x j₀) * (numCol_v.eval (x j₀) * Rv.eval (x j₀)) := by ring
    _ = A v j₀ * common * -(x j₀ + x j₀) * (A j₀ u * prodSq) +
        A j₀ u * common * (x j₀ + x j₀) * (A v j₀ * prodSq) := by rw [hRu_eval, hRv_eval]
    _ = 0 := by ring

private lemma o2454_MkPoly_class2 {m : ℕ} (k : ℕ) (hk : k < 2 * m + 2)
    (x : Fin (2 * m + 2) → ℂ) (j₁ : Fin (2 * m + 1))
    (hj₀ : k < ((⟨k, hk⟩ : Fin (2 * m + 2)).succAbove j₁).val) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m + 2)) =>
        σ ⟨k, hk⟩ = (⟨k, hk⟩ : Fin (2 * m + 2)).succAbove j₁ ∧
        σ ((⟨k, hk⟩ : Fin (2 * m + 2)).succAbove j₁) = ⟨k, hk⟩),
        o2454_MkPolyTerm (n := m + 1) k hk x σ) =
      -(X + C (x ((⟨k, hk⟩ : Fin (2 * m + 2)).succAbove j₁))) ^ 2 *
        (∏ r ∈ (Finset.univ.filter fun j : Fin (2 * m + 2) => k < j.val).erase
            ((⟨k, hk⟩ : Fin (2 * m + 2)).succAbove j₁), (X - C (x r)) ^ 2) *
        C (o2454_Mk m k (x ∘ o2454_emb2 ⟨k, hk⟩ j₁)).permanent := by
  set k₀ : Fin (2 * m + 2) := ⟨k, hk⟩
  set j₀ : Fin (2 * m + 2) := k₀.succAbove j₁
  set S : Finset (Fin (2 * m + 2)) := Finset.univ.filter fun j : Fin (2 * m + 2) => k < j.val
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hlt : k₀ < j₀ := by simpa [Fin.lt_def, k₀] using hj₀
  have hkj : j₀ ≠ k₀ := Fin.succAbove_ne k₀ j₁
  rw [o2454_sum_class2 k₀ j₁]
  have hsubmat : ∀ a b : Fin (2 * m),
      o2454_Mk (m + 1) k x (o2454_emb2 k₀ j₁ a) (o2454_emb2 k₀ j₁ b) =
        o2454_Mk m k (x ∘ o2454_emb2 k₀ j₁) a b := by
    intro a b
    unfold o2454_Mk
    have ha := o2454_emb2_lt_iff k₀ j₁ hlt a
    have hb := o2454_emb2_lt_iff k₀ j₁ hlt b
    have hle := o2454_emb2_le_iff k₀ j₁ b a
    have hinj := (o2454_emb2_injective k₀ j₁).eq_iff (a := a) (b := b)
    change (o2454_emb2 k₀ j₁ a).val < k ↔ a.val < k at ha
    change (o2454_emb2 k₀ j₁ b).val < k ↔ b.val < k at hb
    simp only [ha, hb, hle, hinj, Function.comp_apply]
  have hterm : ∀ σ' : Equiv.Perm (Fin (2 * m)),
      o2454_MkPolyTerm (n := m + 1) k hk x (o2454_lift2 k₀ j₁ σ') =
        -(X + C (x j₀)) ^ 2 * (∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2) *
          C (∏ a : Fin (2 * m), o2454_Mk m k (x ∘ o2454_emb2 k₀ j₁) (σ' a) a) := by
    intro σ'
    have h1 : o2454_lift2 k₀ j₁ σ' k₀ = j₀ := o2454_lift2_apply_left k₀ j₁ σ'
    have h2 : (o2454_lift2 k₀ j₁ σ').symm k₀ = j₀ := by
      rw [Equiv.symm_apply_eq]; exact (o2454_lift2_apply_right k₀ j₁ σ').symm
    have hprod : (∏ i ∈ (Finset.univ.erase k₀).erase j₀,
          o2454_Mk (m + 1) k x (o2454_lift2 k₀ j₁ σ' i) i) =
        ∏ a : Fin (2 * m), o2454_Mk m k (x ∘ o2454_emb2 k₀ j₁) (σ' a) a := by
      rw [o2454_prod_erase2_emb k₀ j₁]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [o2454_lift2_apply_emb, hsubmat]
    have hj₀S' : j₀ ∈ Finset.univ.filter (fun j : Fin (2 * (m + 1)) => k < j.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
    have hprod' : (∏ i ∈ (Finset.univ.erase (⟨k, hk⟩ : Fin (2 * (m + 1)))).erase j₀,
          o2454_Mk (m + 1) k x (o2454_lift2 k₀ j₁ σ' i) i) =
        ∏ a : Fin (2 * m), o2454_Mk m k (x ∘ o2454_emb2 k₀ j₁) (σ' a) a := hprod
    unfold o2454_MkPolyTerm
    dsimp only
    rw [if_neg (by rw [h1]; exact hkj), h1, h2, if_pos hj₀S', if_pos hj₀S', hprod',
      o2454_remDen_eq_erase _ x hj₀S']
    change _ = (-(X + C (x j₀)) ^ 2 *
        ∏ r ∈ (Finset.univ.filter fun j : Fin (2 * (m + 1)) => k < j.val).erase j₀,
          (X - C (x r)) ^ 2) *
      C (∏ a : Fin (2 * m), o2454_Mk m k (x ∘ o2454_emb2 k₀ j₁) (σ' a) a)
    ring_nf; rfl
  simp_rw [hterm, ← Finset.mul_sum, ← map_sum, Matrix.permanent]

private lemma o2454_perm_Mk_eq_zero : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
    ∀ x : Fin (2 * n) → ℂ, Function.Injective x → (∀ i, x i ≠ 0) →
      (o2454_Mk n k x).permanent = 0 := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _ k hk x hx hx0
    suffices ∀ d : ℕ, ∀ k : ℕ, 1 ≤ k → 2 * (m + 1) - k = d →
        ∀ x : Fin (2 * (m + 1)) → ℂ, Function.Injective x → (∀ i, x i ≠ 0) →
          (o2454_Mk (m + 1) k x).permanent = 0 by
      exact this (2 * (m + 1) - k) k hk rfl x hx hx0
    intro d
    induction d with
    | zero =>
      intro k hk hd x _ _
      rw [o2454_Mk_eq_U (by omega) x]
      exact o2454_perm_U_even (m + 1) (by omega)
    | succ d ihd =>
      intro k hk hd x hx hx0
      by_cases hbase : 2 * (m + 1) - 1 ≤ k
      · rw [o2454_Mk_eq_U hbase x]
        exact o2454_perm_U_even (m + 1) (by omega)
      · have hk_lt : k < 2 * (m + 1) := by omega
        have hm1 : 1 ≤ m := by omega
        set k₀ : Fin (2 * m + 2) := ⟨k, hk_lt⟩
        set S : Finset (Fin (2 * m + 2)) :=
          Finset.univ.filter fun j : Fin (2 * m + 2) => k < j.val
        set P : ℂ[X] := ∑ σ : Equiv.Perm (Fin (2 * m + 2)), o2454_MkPolyTerm k hk_lt x σ
        have hP_eval : ∀ t : ℂ, (∀ r : Fin (2 * m + 2), k < r.val → t ≠ x r) →
            P.eval t = (∏ r ∈ S, (t - x r) ^ 2) *
              (o2454_Mk (m + 1) k (Function.update x k₀ t)).permanent := by
          intro t ht
          simp only [P, Polynomial.eval_finsetSum, Matrix.permanent, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => o2454_MkPolyTerm_eval k hk_lt x σ t ht
        have hP_deg : P.natDegree ≤ 2 * S.card := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun σ _ => o2454_MkPolyTerm_natDegree_le k hk_lt x σ⟩
        have hP_eval0 : P.eval 0 = 0 := by
          rw [hP_eval 0 (fun r _ => (hx0 r).symm), o2454_Mk_update_zero hk_lt x (fun j _ => hx0 j)]
          have hnext : (o2454_Mk (m + 1) (k + 1) x).permanent = 0 :=
            ihd (k + 1) (by omega) (by omega) x hx hx0
          rw [hnext, mul_zero]
        have hP_dvd : ∀ j₀ ∈ S, (X - C (x j₀)) ^ 2 ∣ P := by
          intro j₀ hj₀
          have hj₀_lt : k < j₀.val := (Finset.mem_filter.mp hj₀).2
          have hkj : k₀ ≠ j₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
          obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hkj.symm
          dsimp only [P]; rw [o2454_sum_split4 hkj]
          refine dvd_add (dvd_add ?_ ?_) ?_
          · subst hj₁
            rw [o2454_MkPoly_class2 k hk_lt x j₁ hj₀_lt]
            have hih : (o2454_Mk m k (x ∘ o2454_emb2 k₀ j₁)).permanent = 0 :=
              ih hm1 k hk (x ∘ o2454_emb2 k₀ j₁) (hx.comp (o2454_emb2_injective k₀ j₁))
                (fun a => hx0 _)
            rw [hih, map_zero, mul_zero]
            exact dvd_zero _
          · exact Finset.dvd_sum fun σ hσ =>
              o2454_MkPolyTerm_class1_dvd k hk_lt x hj₀_lt
                (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
          · exact Finset.dvd_sum fun σ hσ =>
              o2454_MkPolyTerm_class3_dvd k hk_lt x hx hj₀_lt
                (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        have hP0 : P = 0 := o2454_poly_eq_zero_of_le_deg_eval_zero S x
          (fun a _ b _ h => hx h) (fun j _ => hx0 j) P hP_dvd hP_deg hP_eval0
        have hPx : P.eval (x k₀) = 0 := by rw [hP0, Polynomial.eval_zero]
        rw [hP_eval (x k₀) (fun r hr h => by
          have := congrArg Fin.val (hx h); dsimp [k₀] at this; omega),
          Function.update_eq_self] at hPx
        have hden_ne : (∏ r ∈ S, (x k₀ - x r) ^ 2) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero 2 (sub_ne_zero.mpr fun h => ?_)
          have h1 := (Finset.mem_filter.mp hr).2
          have h2 := congrArg Fin.val (hx h)
          dsimp [k₀] at h2
          omega
        exact (mul_eq_zero.mp hPx).resolve_left hden_ne

/- ### Identity B and Identity C (`per(C x) = (-1)^n * det(C x)`, `per(M x) = 4^n * (∏ x) * per(C x)`) -/

private noncomputable def o2454_C (n : ℕ) (x : Fin (2 * n) → ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun i j => if i = j then 0 else 1 / (x i - x j)

private noncomputable def o2454_CPolyTerm {m : ℕ} (x : Fin (2 * m + 2) → ℂ)
    (σ : Equiv.Perm (Fin (2 * m + 2))) : ℂ[X] :=
  let S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
  if σ 0 = 0 then 0
  else
    -C (∏ i ∈ (Finset.univ.erase 0).erase (σ.symm 0), o2454_C (m + 1) x (σ i) i) *
      o2454_remDen S x (σ 0) (σ.symm 0)

private lemma o2454_CPolyTerm_eval {m : ℕ} (x : Fin (2 * m + 2) → ℂ)
    (σ : Equiv.Perm (Fin (2 * m + 2))) (t : ℂ)
    (ht : ∀ r ∈ Finset.univ.erase (0 : Fin (2 * m + 2)), t ≠ x r) :
    (o2454_CPolyTerm x σ).eval t =
      (∏ r ∈ Finset.univ.erase (0 : Fin (2 * m + 2)), (t - x r) ^ 2) *
        (∏ i : Fin (2 * m + 2), o2454_C (m + 1) (Function.update x 0 t) (σ i) i) := by
  set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
  set Ct := o2454_C (m + 1) (Function.update x 0 t)
  unfold o2454_CPolyTerm
  dsimp only
  by_cases h0 : σ 0 = 0
  · rw [if_pos h0, Polynomial.eval_zero]
    have hzero : (∏ i : Fin (2 * m + 2), Ct (σ i) i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (2 * m + 2))) ?_
      simp [Ct, o2454_C, h0]
    rw [hzero, mul_zero]
  · rw [if_neg h0]
    set a := σ 0
    set b := σ.symm 0
    have haS : a ∈ S := Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩
    have hb0 : b ≠ 0 := fun h => h0 (by have := congrArg σ h; simpa [b] using this.symm)
    have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩
    have hσb : σ b = 0 := σ.apply_symm_apply 0
    have hprod_Ct : (∏ i : Fin (2 * m + 2), Ct (σ i) i) =
        Ct a 0 * (Ct 0 b * ∏ i ∈ (Finset.univ.erase 0).erase b, o2454_C (m + 1) x (σ i) i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * m + 2)))]
      rw [← Finset.mul_prod_erase (Finset.univ.erase 0) _
        (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩)]
      rw [hσb]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hib : i ≠ b := Finset.ne_of_mem_erase hi
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hσi0 : σ i ≠ 0 := fun h => hib (σ.injective (h.trans hσb.symm))
      simp only [Ct, o2454_C, Function.update_of_ne hσi0, Function.update_of_ne hi0]
    have hmul_den : (∏ r ∈ S, (t - x r) ^ 2) =
        (t - x a) * (t - x b) * (o2454_remDen S x a b).eval t := by
      have h := congrArg (Polynomial.eval t) (o2454_remDen_mul S x a b)
      simp only [if_pos haS, if_pos hbS, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      exact h.symm
    have hcol : (t - x a) * Ct a 0 = -1 := by
      simp only [Ct, o2454_C, if_neg h0, Function.update_self, Function.update_of_ne h0]
      have hne : x a - t ≠ 0 := sub_ne_zero.mpr (ht a haS).symm
      field_simp [hne]
      all_goals ring
    have hrow : (t - x b) * Ct 0 b = 1 := by
      simp only [Ct, o2454_C, if_neg hb0.symm, Function.update_self, Function.update_of_ne hb0]
      have hne : t - x b ≠ 0 := sub_ne_zero.mpr (ht b hbS)
      field_simp [hne]
    rw [hprod_Ct, hmul_den]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
    calc -(∏ i ∈ (Finset.univ.erase 0).erase b, o2454_C (m + 1) x (σ i) i) *
          (o2454_remDen S x a b).eval t
        = (-1) * 1 * (o2454_remDen S x a b).eval t *
          (∏ i ∈ (Finset.univ.erase 0).erase b, o2454_C (m + 1) x (σ i) i) := by ring
      _ = ((t - x a) * Ct a 0) * ((t - x b) * Ct 0 b) * (o2454_remDen S x a b).eval t *
          (∏ i ∈ (Finset.univ.erase 0).erase b, o2454_C (m + 1) x (σ i) i) := by rw [hcol, hrow]
      _ = (t - x a) * (t - x b) * (o2454_remDen S x a b).eval t *
          (Ct a 0 * (Ct 0 b * ∏ i ∈ (Finset.univ.erase 0).erase b, o2454_C (m + 1) x (σ i) i)) := by
        ring

private lemma o2454_CPolyTerm_natDegree_le {m : ℕ} (x : Fin (2 * m + 2) → ℂ)
    (σ : Equiv.Perm (Fin (2 * m + 2))) :
    (o2454_CPolyTerm x σ).natDegree ≤ 2 * (Finset.univ.erase (0 : Fin (2 * m + 2))).card - 2 := by
  set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
  unfold o2454_CPolyTerm
  dsimp only
  by_cases h0 : σ 0 = 0
  · rw [if_pos h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · rw [if_neg h0]
    have haS : σ 0 ∈ S := Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩
    have hb0 : σ.symm 0 ≠ 0 := fun h => h0 (by have := congrArg σ h; simpa using this.symm)
    have hbS : σ.symm 0 ∈ S := Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩
    calc (-C (∏ i ∈ (Finset.univ.erase 0).erase (σ.symm 0), o2454_C (m + 1) x (σ i) i) *
            o2454_remDen S x (σ 0) (σ.symm 0)).natDegree
        ≤ (-C (∏ i ∈ (Finset.univ.erase 0).erase (σ.symm 0), o2454_C (m + 1) x (σ i) i)).natDegree +
            (o2454_remDen S x (σ 0) (σ.symm 0)).natDegree := Polynomial.natDegree_mul_le
      _ = 2 * S.card - 2 := by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, zero_add,
            o2454_remDen_natDegree, if_pos haS, if_pos hbS]
          omega

private lemma o2454_CPolyTerm_class1_dvd {m : ℕ} (x : Fin (2 * m + 2) → ℂ)
    {j₀ : Fin (2 * m + 2)} (hj₀ : j₀ ≠ 0)
    {σ : Equiv.Perm (Fin (2 * m + 2))} (h1 : σ 0 ≠ j₀) (h2 : σ j₀ ≠ 0) :
    (X - C (x j₀)) ^ 2 ∣ o2454_CPolyTerm x σ := by
  set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
  have hj₀S : j₀ ∈ S := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩
  have hb : σ.symm 0 ≠ j₀ := fun h => h2 (by rw [← h]; exact σ.apply_symm_apply 0)
  unfold o2454_CPolyTerm
  dsimp only
  by_cases h0 : σ 0 = 0
  · rw [if_pos h0]; exact dvd_zero _
  · rw [if_neg h0]
    exact dvd_mul_of_dvd_right (o2454_remDen_dvd_sq S x hj₀S h1 hb) _

private lemma o2454_CPolyTerm_class3_dvd {m : ℕ} (x : Fin (2 * m + 2) → ℂ)
    (hx : Function.Injective x) {j₀ : Fin (2 * m + 2)} (hj₀ : j₀ ≠ 0)
    {σ : Equiv.Perm (Fin (2 * m + 2))} (h1 : σ 0 = j₀) (h2 : σ j₀ ≠ 0) :
    (X - C (x j₀)) ^ 2 ∣
      (o2454_CPolyTerm x σ + o2454_CPolyTerm x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀)) := by
  set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
  set Cmat := o2454_C (m + 1) x
  set τ : Equiv.Perm (Fin (2 * m + 2)) := Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀
  set u : Fin (2 * m + 2) := σ.symm 0
  set v : Fin (2 * m + 2) := σ j₀
  have hj₀S : j₀ ∈ S := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩
  have hu0 : u ≠ 0 := fun h => hj₀.symm (by have := congrArg σ h; simpa [u, h1] using this)
  have huj : u ≠ j₀ := fun h => h2 (by have := congrArg σ h; simpa [u, v] using this.symm)
  have hv0 : v ≠ 0 := h2
  have hvj : v ≠ j₀ := fun h => hj₀ (σ.injective (h.trans h1.symm))
  have hτ0 : τ 0 = v := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hv0 hvj
  have hτj : τ j₀ = 0 := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, h1, Equiv.swap_apply_right]
  have hτu : τ u = j₀ := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu0 huj,
      u, Equiv.apply_symm_apply, Equiv.swap_apply_left]
  have hτsymm : τ.symm 0 = j₀ := by
    rw [Equiv.symm_apply_eq]; exact hτj.symm
  have hτ_rest : ∀ i : Fin (2 * m + 2), i ≠ 0 → i ≠ j₀ → i ≠ u → τ i = σ i := by
    intro i hi0 hij hiu
    have hσi0 : σ i ≠ 0 := fun h => hiu (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
    have hσij : σ i ≠ j₀ := fun h => hi0 (σ.injective (h.trans h1.symm))
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi0 hij,
      Equiv.swap_apply_of_ne_of_ne hσi0 hσij]
  set common : ℂ := ∏ i ∈ ((Finset.univ.erase 0).erase j₀).erase u, Cmat (σ i) i
  have hrest_σ : (∏ i ∈ (Finset.univ.erase 0).erase u, Cmat (σ i) i) = Cmat v j₀ * common := by
    have hmem : j₀ ∈ (Finset.univ.erase 0).erase u :=
      Finset.mem_erase.mpr ⟨huj.symm, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩⟩
    have her : ((Finset.univ.erase (0 : Fin (2 * m + 2))).erase u).erase j₀ =
        ((Finset.univ.erase (0 : Fin (2 * m + 2))).erase j₀).erase u := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    rw [← Finset.mul_prod_erase _ _ hmem, her]
  have hrest_τ : (∏ i ∈ (Finset.univ.erase 0).erase j₀, Cmat (τ i) i) = Cmat j₀ u * common := by
    have hmem : u ∈ (Finset.univ.erase 0).erase j₀ :=
      Finset.mem_erase.mpr ⟨huj, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hmem, hτu]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiu : i ≠ u := Finset.ne_of_mem_erase hi
    have hij : i ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    rw [hτ_rest i hi0 hij hiu]
  set Ru : ℂ[X] := ∏ r ∈ S.erase j₀, (X - C (x r)) ^ (2 - (if r = u then 1 else 0))
  set Rv : ℂ[X] := ∏ r ∈ S.erase j₀, (X - C (x r)) ^ (2 - (if r = v then 1 else 0))
  have hterm_σ : o2454_CPolyTerm x σ = (X - C (x j₀)) * (-C (Cmat v j₀ * common) * Ru) := by
    unfold o2454_CPolyTerm
    dsimp only
    rw [if_neg (by rw [h1]; exact hj₀), h1, hrest_σ, o2454_remDen_factor_left S x hj₀S huj]
    ring
  have hterm_τ : o2454_CPolyTerm x τ = (X - C (x j₀)) * (-C (Cmat j₀ u * common) * Rv) := by
    unfold o2454_CPolyTerm
    dsimp only
    rw [if_neg (by rw [hτ0]; exact hv0), hτ0, hτsymm, hrest_τ, o2454_remDen_factor_right S x hj₀S hvj]
    ring
  rw [hterm_σ, hterm_τ, ← mul_add, sq]
  refine mul_dvd_mul_left (X - C (x j₀)) (Polynomial.dvd_iff_isRoot.mpr ?_)
  set prodSq : ℂ := ∏ r ∈ S.erase j₀, (x j₀ - x r) ^ 2
  have hu_er : u ∈ S.erase j₀ := Finset.mem_erase.mpr ⟨huj, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩⟩
  have hv_er : v ∈ S.erase j₀ := Finset.mem_erase.mpr ⟨hvj, Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩⟩
  have hRu_eval : Ru.eval (x j₀) = Cmat j₀ u * prodSq := by
    have hne : x j₀ - x u ≠ 0 := sub_ne_zero.mpr fun h => huj.symm (hx h)
    have hCju : Cmat j₀ u = 1 / (x j₀ - x u) := by simp [Cmat, o2454_C, if_neg huj.symm]
    have hRu : Ru.eval (x j₀) = (x j₀ - x u) * ∏ r ∈ (S.erase j₀).erase u, (x j₀ - x r) ^ 2 := by
      simp only [Ru, Polynomial.eval_prod]
      rw [← Finset.mul_prod_erase (S.erase j₀) _ hu_er]
      simp only [ite_true, show 2 - 1 = 1 by rfl, pow_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hru : r ≠ u := Finset.ne_of_mem_erase hr
      simp [hru]
    have hprodSq : prodSq = (x j₀ - x u) ^ 2 * ∏ r ∈ (S.erase j₀).erase u, (x j₀ - x r) ^ 2 :=
      (Finset.mul_prod_erase (S.erase j₀) _ hu_er).symm
    rw [hRu, hprodSq, hCju]
    field_simp [hne]
  have hRv_eval : Rv.eval (x j₀) = -(Cmat v j₀ * prodSq) := by
    have hne : x v - x j₀ ≠ 0 := sub_ne_zero.mpr fun h => hvj (hx h)
    have hCvj : Cmat v j₀ = 1 / (x v - x j₀) := by simp [Cmat, o2454_C, if_neg hvj]
    have hRv : Rv.eval (x j₀) = (x j₀ - x v) * ∏ r ∈ (S.erase j₀).erase v, (x j₀ - x r) ^ 2 := by
      simp only [Rv, Polynomial.eval_prod]
      rw [← Finset.mul_prod_erase (S.erase j₀) _ hv_er]
      simp only [ite_true, show 2 - 1 = 1 by rfl, pow_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrv : r ≠ v := Finset.ne_of_mem_erase hr
      simp [hrv]
    have hprodSq : prodSq = (x j₀ - x v) ^ 2 * ∏ r ∈ (S.erase j₀).erase v, (x j₀ - x r) ^ 2 :=
      (Finset.mul_prod_erase (S.erase j₀) _ hv_er).symm
    rw [hRv, hprodSq, hCvj]
    field_simp [hne]
    all_goals ring
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, hRu_eval, hRv_eval]
  ring

private lemma o2454_CPoly_class2 {m : ℕ} (x : Fin (2 * m + 2) → ℂ) (j₁ : Fin (2 * m + 1)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m + 2)) =>
        σ 0 = (0 : Fin (2 * m + 2)).succAbove j₁ ∧
        σ ((0 : Fin (2 * m + 2)).succAbove j₁) = 0),
        o2454_CPolyTerm x σ) =
      -(∏ r ∈ (Finset.univ.erase (0 : Fin (2 * m + 2))).erase
            ((0 : Fin (2 * m + 2)).succAbove j₁), (X - C (x r)) ^ 2) *
        C (o2454_C m (x ∘ o2454_emb2 0 j₁)).permanent := by
  set j₀ : Fin (2 * m + 2) := (0 : Fin (2 * m + 2)).succAbove j₁
  set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
  have hj₀ : j₀ ≠ 0 := Fin.succAbove_ne 0 j₁
  have hj₀S : j₀ ∈ S := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩
  rw [o2454_sum_class2 0 j₁]
  have hsubmat : ∀ a b : Fin (2 * m),
      o2454_C (m + 1) x (o2454_emb2 0 j₁ a) (o2454_emb2 0 j₁ b) =
        o2454_C m (x ∘ o2454_emb2 0 j₁) a b := by
    intro a b
    simp only [o2454_C, (o2454_emb2_injective 0 j₁).eq_iff, Function.comp_apply]
  have hterm : ∀ σ' : Equiv.Perm (Fin (2 * m)),
      o2454_CPolyTerm x (o2454_lift2 0 j₁ σ') =
        -(∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2) *
          C (∏ a : Fin (2 * m), o2454_C m (x ∘ o2454_emb2 0 j₁) (σ' a) a) := by
    intro σ'
    have h1 : o2454_lift2 0 j₁ σ' 0 = j₀ := o2454_lift2_apply_left 0 j₁ σ'
    have h2 : (o2454_lift2 0 j₁ σ').symm 0 = j₀ := by
      rw [Equiv.symm_apply_eq]; exact (o2454_lift2_apply_right 0 j₁ σ').symm
    have hprod : (∏ i ∈ (Finset.univ.erase 0).erase j₀,
          o2454_C (m + 1) x (o2454_lift2 0 j₁ σ' i) i) =
        ∏ a : Fin (2 * m), o2454_C m (x ∘ o2454_emb2 0 j₁) (σ' a) a := by
      rw [o2454_prod_erase2_emb 0 j₁]
      refine Finset.prod_congr rfl fun a _ => by rw [o2454_lift2_apply_emb, hsubmat]
    unfold o2454_CPolyTerm
    dsimp only
    rw [if_neg (by rw [h1]; exact hj₀), h1, h2, hprod, o2454_remDen_eq_erase S x hj₀S]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← map_sum, Matrix.permanent]

private lemma o2454_CPoly_det_class2 {m : ℕ} (x : Fin (2 * m + 2) → ℂ) (j₁ : Fin (2 * m + 1)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m + 2)) =>
        σ 0 = (0 : Fin (2 * m + 2)).succAbove j₁ ∧
        σ ((0 : Fin (2 * m + 2)).succAbove j₁) = 0),
        (Equiv.Perm.sign σ : ℤ) • o2454_CPolyTerm x σ) =
      (∏ r ∈ (Finset.univ.erase (0 : Fin (2 * m + 2))).erase
            ((0 : Fin (2 * m + 2)).succAbove j₁), (X - C (x r)) ^ 2) *
        C (o2454_C m (x ∘ o2454_emb2 0 j₁)).det := by
  set j₀ : Fin (2 * m + 2) := (0 : Fin (2 * m + 2)).succAbove j₁
  set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
  have hj₀ : j₀ ≠ 0 := Fin.succAbove_ne 0 j₁
  have hj₀S : j₀ ∈ S := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩
  rw [o2454_sum_class2 0 j₁]
  have hsubmat : ∀ a b : Fin (2 * m),
      o2454_C (m + 1) x (o2454_emb2 0 j₁ a) (o2454_emb2 0 j₁ b) =
        o2454_C m (x ∘ o2454_emb2 0 j₁) a b := by
    intro a b
    simp only [o2454_C, (o2454_emb2_injective 0 j₁).eq_iff, Function.comp_apply]
  have hterm : ∀ σ' : Equiv.Perm (Fin (2 * m)),
      (Equiv.Perm.sign (o2454_lift2 0 j₁ σ') : ℤ) • o2454_CPolyTerm x (o2454_lift2 0 j₁ σ') =
        (∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2) *
          C ((Equiv.Perm.sign σ' : ℤ) •
            ∏ a : Fin (2 * m), o2454_C m (x ∘ o2454_emb2 0 j₁) (σ' a) a) := by
    intro σ'
    have h1 : o2454_lift2 0 j₁ σ' 0 = j₀ := o2454_lift2_apply_left 0 j₁ σ'
    have h2 : (o2454_lift2 0 j₁ σ').symm 0 = j₀ := by
      rw [Equiv.symm_apply_eq]; exact (o2454_lift2_apply_right 0 j₁ σ').symm
    have hprod : (∏ i ∈ (Finset.univ.erase 0).erase j₀,
          o2454_C (m + 1) x (o2454_lift2 0 j₁ σ' i) i) =
        ∏ a : Fin (2 * m), o2454_C m (x ∘ o2454_emb2 0 j₁) (σ' a) a := by
      rw [o2454_prod_erase2_emb 0 j₁]
      refine Finset.prod_congr rfl fun a _ => by rw [o2454_lift2_apply_emb, hsubmat]
    unfold o2454_CPolyTerm
    dsimp only
    rw [if_neg (by rw [h1]; exact hj₀), h1, h2, hprod, o2454_remDen_eq_erase S x hj₀S,
      o2454_lift2_sign, Units.val_neg, neg_smul, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← map_sum, Matrix.det_apply, Units.smul_def]

private lemma o2454_perm_cauchy_eq_det : ∀ n : ℕ, ∀ x : Fin (2 * n) → ℂ, Function.Injective x →
    (o2454_C n x).permanent = (-1 : ℂ) ^ n * (o2454_C n x).det := by
  intro n
  induction n with
  | zero =>
    intro x _
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i => Nat.not_lt_zero i.val i.isLt⟩
    rw [Matrix.permanent_isEmpty, Matrix.det_isEmpty, pow_zero, one_mul]
  | succ m ih =>
    intro x hx
    set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
    set P : ℂ[X] := ∑ σ : Equiv.Perm (Fin (2 * m + 2)),
      (o2454_CPolyTerm x σ - C ((-1 : ℂ) ^ (m + 1)) * ((Equiv.Perm.sign σ : ℤ) • o2454_CPolyTerm x σ))
    have hP_eval : ∀ t : ℂ, (∀ r ∈ S, t ≠ x r) →
        P.eval t = (∏ r ∈ S, (t - x r) ^ 2) *
          ((o2454_C (m + 1) (Function.update x 0 t)).permanent -
            (-1 : ℂ) ^ (m + 1) * (o2454_C (m + 1) (Function.update x 0 t)).det) := by
      intro t ht
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, zsmul_eq_mul, Polynomial.eval_intCast]
      rw [Matrix.permanent, Matrix.det_apply, mul_sub, Finset.mul_sum, ← mul_assoc,
        mul_comm _ ((-1 : ℂ) ^ (m + 1)), mul_assoc, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hCe : (o2454_CPolyTerm x σ).eval t =
          (∏ r ∈ S, (t - x r) ^ 2) *
            ∏ i : Fin (2 * (m + 1)), o2454_C (m + 1) (Function.update x 0 t) (σ i) i :=
        o2454_CPolyTerm_eval x σ t ht
      rw [hCe, Units.smul_def, zsmul_eq_mul]
      ring
    have hP_deg : P.natDegree < 2 * S.card := by
      have hScard : 1 ≤ S.card := by simp [S]
      have hle : P.natDegree ≤ 2 * S.card - 2 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (o2454_CPolyTerm_natDegree_le x σ) ?_)
        rw [zsmul_eq_mul]
        calc (C ((-1 : ℂ) ^ (m + 1)) * (((Equiv.Perm.sign σ : ℤ) : ℂ[X]) * o2454_CPolyTerm x σ)).natDegree
            ≤ (C ((-1 : ℂ) ^ (m + 1))).natDegree +
                (((Equiv.Perm.sign σ : ℤ) : ℂ[X]) * o2454_CPolyTerm x σ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (((Equiv.Perm.sign σ : ℤ) : ℂ[X]).natDegree + (o2454_CPolyTerm x σ).natDegree) := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left Polynomial.natDegree_mul_le 0
          _ ≤ 2 * S.card - 2 := by
              have hci : (((Equiv.Perm.sign σ : ℤ) : ℂ[X])).natDegree = 0 := by
                rw [← map_intCast (Polynomial.C (R := ℂ)), Polynomial.natDegree_C]
              rw [zero_add, hci, zero_add]
              exact o2454_CPolyTerm_natDegree_le x σ
      omega
    have hP_dvd : ∀ j₀ ∈ S, (X - C (x j₀)) ^ 2 ∣ P := by
      intro j₀ hj₀
      have hj₀_ne : j₀ ≠ 0 := (Finset.mem_erase.mp hj₀).1
      obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hj₀_ne
      dsimp only [P]; rw [o2454_sum_split4 hj₀_ne.symm]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · subst hj₁
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, o2454_CPoly_class2 x j₁,
          o2454_CPoly_det_class2 x j₁]
        rw [ih (x ∘ o2454_emb2 0 j₁) (hx.comp (o2454_emb2_injective 0 j₁))]
        have hzero :
            -(∏ r ∈ S.erase ((0 : Fin (2 * m + 2)).succAbove j₁), (X - C (x r)) ^ 2) *
                C ((-1 : ℂ) ^ m * (o2454_C m (x ∘ o2454_emb2 0 j₁)).det) -
              C ((-1 : ℂ) ^ (m + 1)) *
                ((∏ r ∈ S.erase ((0 : Fin (2 * m + 2)).succAbove j₁), (X - C (x r)) ^ 2) *
                  C (o2454_C m (x ∘ o2454_emb2 0 j₁)).det) = 0 := by
          rw [pow_succ, map_mul, map_mul, map_neg, map_one]
          ring
        rw [hzero]
        exact dvd_zero _
      · refine Finset.dvd_sum fun σ hσ => ?_
        have hd := o2454_CPolyTerm_class1_dvd x hj₀_ne
          (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        rw [zsmul_eq_mul]
        exact dvd_sub hd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
      · refine Finset.dvd_sum fun σ hσ => ?_
        have hd := o2454_CPolyTerm_class3_dvd x hx hj₀_ne
          (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        have hsign : Equiv.Perm.sign (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀) =
            Equiv.Perm.sign σ := by
          simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hj₀_ne.symm]
        have hrew :
            (o2454_CPolyTerm x σ - C ((-1 : ℂ) ^ (m + 1)) * ((Equiv.Perm.sign σ : ℤ) • o2454_CPolyTerm x σ)) +
            (o2454_CPolyTerm x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀) -
              C ((-1 : ℂ) ^ (m + 1)) *
                ((Equiv.Perm.sign (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀) : ℤ) •
                  o2454_CPolyTerm x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀))) =
            (1 - C ((-1 : ℂ) ^ (m + 1)) * ((Equiv.Perm.sign σ : ℤ) : ℂ[X])) *
              (o2454_CPolyTerm x σ + o2454_CPolyTerm x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀)) := by
          rw [hsign, zsmul_eq_mul, zsmul_eq_mul]
          ring
        rw [hrew]
        exact dvd_mul_of_dvd_right hd _
    have hP0 : P = 0 := o2454_poly_eq_zero_of_lt_deg S x (fun a _ b _ h => hx h) P hP_dvd hP_deg
    have hPx : P.eval (x 0) = 0 := by rw [hP0, Polynomial.eval_zero]
    rw [hP_eval (x 0) (fun r hr h => (Finset.mem_erase.mp hr).1 (hx h).symm),
      Function.update_eq_self] at hPx
    have hden_ne : (∏ r ∈ S, (x 0 - x r) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr =>
        pow_ne_zero 2 (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (hx h).symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hPx).resolve_left hden_ne)

set_option maxHeartbeats 800000 in
private lemma o2454_perm_cayley_eq : ∀ n : ℕ, ∀ x : Fin (2 * n) → ℂ,
    Function.Injective x → (∀ i, x i ≠ 0) →
      (o2454_Mk n 0 x).permanent = 4 ^ n * (∏ i : Fin (2 * n), x i) * (o2454_C n x).permanent := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i => Nat.not_lt_zero i.val i.isLt⟩
    rw [Matrix.permanent_isEmpty, Matrix.permanent_isEmpty]
    simp
  | succ m ih =>
    intro x hx hx0
    have h0lt : 0 < 2 * (m + 1) := by omega
    set S : Finset (Fin (2 * m + 2)) := Finset.univ.erase 0
    have hS_eq : (Finset.univ.filter fun j : Fin (2 * m + 2) => 0 < j.val) = S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_erase, and_true]
      constructor
      · intro h heq; subst heq; exact Nat.lt_irrefl 0 h
      · intro h; exact Nat.pos_of_ne_zero fun hval => h (Fin.ext hval)
    set prodS : ℂ := ∏ j ∈ S, x j
    set P : ℂ[X] := ∑ σ : Equiv.Perm (Fin (2 * m + 2)),
      (o2454_MkPolyTerm (n := m + 1) 0 h0lt x σ - C ((4 : ℂ) ^ (m + 1) * prodS) * X * o2454_CPolyTerm x σ)
    have hP_eval : ∀ t : ℂ, (∀ r ∈ S, t ≠ x r) →
        P.eval t = (∏ r ∈ S, (t - x r) ^ 2) *
          ((o2454_Mk (m + 1) 0 (Function.update x 0 t)).permanent -
            (4 : ℂ) ^ (m + 1) * (t * prodS) *
              (o2454_C (m + 1) (Function.update x 0 t)).permanent) := by
      intro t ht
      have ht' : ∀ r : Fin (2 * m + 2), 0 < r.val → t ≠ x r :=
        fun r hr => ht r (hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [Matrix.permanent, Matrix.permanent, mul_sub, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hMe : (o2454_MkPolyTerm (n := m + 1) 0 h0lt x σ).eval t =
          (∏ r ∈ S, (t - x r) ^ 2) *
            ∏ i : Fin (2 * (m + 1)), o2454_Mk (m + 1) 0 (Function.update x 0 t) (σ i) i := by
        have h := o2454_MkPolyTerm_eval (n := m + 1) 0 h0lt x σ t ht'
        change (o2454_MkPolyTerm (n := m + 1) 0 h0lt x σ).eval t =
          (∏ r ∈ Finset.univ.filter (fun j : Fin (2 * m + 2) => 0 < j.val), (t - x r) ^ 2) *
            ∏ i : Fin (2 * (m + 1)), o2454_Mk (m + 1) 0 (Function.update x 0 t) (σ i) i at h
        rwa [hS_eq] at h
      have hCe : (o2454_CPolyTerm x σ).eval t =
          (∏ r ∈ S, (t - x r) ^ 2) *
            ∏ i : Fin (2 * (m + 1)), o2454_C (m + 1) (Function.update x 0 t) (σ i) i :=
        o2454_CPolyTerm_eval x σ t ht
      rw [hMe, hCe]
      ring
    have hP_deg : P.natDegree ≤ 2 * S.card := by
      have hScard : 1 ≤ S.card := by simp [S]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [← hS_eq]; exact o2454_MkPolyTerm_natDegree_le (n := m + 1) 0 h0lt x σ
      · calc (C ((4 : ℂ) ^ (m + 1) * prodS) * X * o2454_CPolyTerm x σ).natDegree
            ≤ (C ((4 : ℂ) ^ (m + 1) * prodS) * X).natDegree + (o2454_CPolyTerm x σ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((C ((4 : ℂ) ^ (m + 1) * prodS)).natDegree + X.natDegree) +
                (o2454_CPolyTerm x σ).natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ 2 * S.card := by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
              have hC : (o2454_CPolyTerm x σ).natDegree ≤ 2 * S.card - 2 :=
                o2454_CPolyTerm_natDegree_le x σ
              omega
    have hP_eval0 : P.eval 0 = 0 := by
      rw [hP_eval 0 (fun r _ => (hx0 r).symm), zero_mul, mul_zero, zero_mul, sub_zero,
        show (0 : Fin (2 * m + 2)) = ⟨0, h0lt⟩ from rfl,
        o2454_Mk_update_zero h0lt x (fun j _ => hx0 j),
        o2454_perm_Mk_eq_zero (m + 1) (by omega) 1 (le_refl 1) x hx hx0, mul_zero]
    have hP_dvd : ∀ j₀ ∈ S, (X - C (x j₀)) ^ 2 ∣ P := by
      intro j₀ hj₀
      have hj₀_ne : j₀ ≠ 0 := (Finset.mem_erase.mp hj₀).1
      have hj₀_pos : 0 < j₀.val := Nat.pos_of_ne_zero fun h => hj₀_ne (Fin.ext h)
      obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hj₀_ne
      dsimp only [P]; rw [o2454_sum_split4 hj₀_ne.symm]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · subst hj₁
        set j₀ := (0 : Fin (2 * m + 2)).succAbove j₁
        have hM2 := o2454_MkPoly_class2 0 h0lt x j₁ hj₀_pos
        have hC2 := o2454_CPoly_class2 x j₁
        change (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m + 2)) =>
            σ 0 = j₀ ∧ σ j₀ = 0), o2454_MkPolyTerm (n := m + 1) 0 h0lt x σ) =
          -(X + C (x j₀)) ^ 2 *
            (∏ r ∈ (Finset.univ.filter fun j : Fin (2 * m + 2) => 0 < j.val).erase j₀,
              (X - C (x r)) ^ 2) *
            C (o2454_Mk m 0 (x ∘ o2454_emb2 0 j₁)).permanent at hM2
        rw [hS_eq] at hM2
        change (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m + 2)) =>
            σ 0 = j₀ ∧ σ j₀ = 0), o2454_CPolyTerm x σ) =
          -(∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2) *
            C (o2454_C m (x ∘ o2454_emb2 0 j₁)).permanent at hC2
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hM2, hC2]
        rw [ih (x ∘ o2454_emb2 0 j₁) (hx.comp (o2454_emb2_injective 0 j₁)) (fun a => hx0 _)]
        have hprodS : prodS = x j₀ * ∏ a : Fin (2 * m), (x ∘ o2454_emb2 0 j₁) a := by
          calc prodS = x j₀ * ∏ i ∈ S.erase j₀, x i := (Finset.mul_prod_erase S x hj₀).symm
            _ = x j₀ * ∏ a : Fin (2 * m), (x ∘ o2454_emb2 0 j₁) a := by
              congr 1; exact o2454_prod_erase2_emb 0 j₁ x
        have hC4pow : C ((4 : ℂ) ^ (m + 1)) = C ((4 : ℂ) ^ m) * 4 := by
          rw [pow_succ, map_mul, map_ofNat]
        have hrew :
            -(X + C (x j₀)) ^ 2 * (∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2) *
                C ((4 : ℂ) ^ m * (∏ a : Fin (2 * m), (x ∘ o2454_emb2 0 j₁) a) *
                  (o2454_C m (x ∘ o2454_emb2 0 j₁)).permanent) -
              C ((4 : ℂ) ^ (m + 1) * prodS) * X *
                (-(∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2) *
                  C (o2454_C m (x ∘ o2454_emb2 0 j₁)).permanent) =
            (X - C (x j₀)) ^ 2 *
              (-(∏ r ∈ S.erase j₀, (X - C (x r)) ^ 2) *
                C ((4 : ℂ) ^ m * (∏ a : Fin (2 * m), (x ∘ o2454_emb2 0 j₁) a) *
                  (o2454_C m (x ∘ o2454_emb2 0 j₁)).permanent)) := by
          rw [hprodS]
          simp only [map_mul, hC4pow]
          ring
        rw [hrew]
        exact dvd_mul_right _ _
      · refine Finset.dvd_sum fun σ hσ => ?_
        have hM := o2454_MkPolyTerm_class1_dvd (n := m + 1) 0 h0lt x hj₀_pos
          (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        have hC := o2454_CPolyTerm_class1_dvd x hj₀_ne
          (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        exact dvd_sub hM (dvd_mul_of_dvd_right hC _)
      · refine Finset.dvd_sum fun σ hσ => ?_
        have hM := o2454_MkPolyTerm_class3_dvd (n := m + 1) 0 h0lt x hx hj₀_pos
          (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        have hC := o2454_CPolyTerm_class3_dvd x hx hj₀_ne
          (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        have hrew :
            (o2454_MkPolyTerm (n := m + 1) 0 h0lt x σ - C ((4 : ℂ) ^ (m + 1) * prodS) * X * o2454_CPolyTerm x σ) +
            (o2454_MkPolyTerm (n := m + 1) 0 h0lt x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀) -
              C ((4 : ℂ) ^ (m + 1) * prodS) * X *
                o2454_CPolyTerm x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀)) =
            (o2454_MkPolyTerm (n := m + 1) 0 h0lt x σ +
              o2454_MkPolyTerm (n := m + 1) 0 h0lt x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀)) -
            C ((4 : ℂ) ^ (m + 1) * prodS) * X *
              (o2454_CPolyTerm x σ +
                o2454_CPolyTerm x (Equiv.swap 0 j₀ * σ * Equiv.swap 0 j₀)) := by ring
        rw [hrew]
        exact dvd_sub hM (dvd_mul_of_dvd_right hC _)
    have hP0 : P = 0 := o2454_poly_eq_zero_of_le_deg_eval_zero S x
      (fun a _ b _ h => hx h) (fun j _ => hx0 j) P hP_dvd hP_deg hP_eval0
    have hPx : P.eval (x 0) = 0 := by rw [hP0, Polynomial.eval_zero]
    rw [hP_eval (x 0) (fun r hr h => (Finset.mem_erase.mp hr).1 (hx h).symm),
      Function.update_eq_self] at hPx
    have hden_ne : (∏ r ∈ S, (x 0 - x r) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr =>
        pow_ne_zero 2 (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (hx h).symm)
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hPx).resolve_left hden_ne)
    have hprod_all : x 0 * prodS = ∏ i : Fin (2 * m + 2), x i :=
      Finset.mul_prod_erase Finset.univ x (Finset.mem_univ (0 : Fin (2 * m + 2)))
    rw [hprod_all] at heq
    exact heq

/- ### Stage 4: Circulant determinant via DFT and final assembly -/

private lemma o2454_zpow_mod {K : ℕ} (hK : K ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ K)
    {a b : ℤ} (h : (K : ℤ) ∣ a - b) : ζ ^ a = ζ ^ b := by
  obtain ⟨q, hq⟩ := h
  have ha : a = b + (K : ℤ) * q := by linarith
  rw [ha, zpow_add₀ (hζ.ne_zero hK), zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

private lemma o2454_geom_sum_zero {K : ℕ} {w : ℂ} (hw1 : w ≠ 1) (hwK : w ^ K = 1) :
    ∑ j ∈ Finset.range K, w ^ j = 0 := by
  have h := geom_sum_mul w K
  rw [hwK, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw1)

private noncomputable def o2454_E (n : ℕ) (ζ : ℂ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  fun i j => if i = j then 0 else 1 / (ζ ^ ((i : ℤ) - (j : ℤ)) - 1)

private noncomputable def o2454_D (n : ℕ) (ζ : ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun i j => if i = j then 0 else 1 / (ζ ^ ((i : ℤ) - (j : ℤ)) - 1)

private noncomputable def o2454_V (K : ℕ) (ζ : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  fun j r => ζ ^ (j.val * r.val)

private noncomputable def o2454_W (K : ℕ) (ζ : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  fun r k => ζ ^ (-((r.val * k.val : ℕ) : ℤ))

private lemma o2454_W_mul_V {K : ℕ} (hK : K ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ K) :
    o2454_W K ζ * o2454_V K ζ = (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hK
  ext r s
  simp only [Matrix.mul_apply, o2454_W, o2454_V, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ j : Fin K,
      ζ ^ (-((r.val * j.val : ℕ) : ℤ)) * ζ ^ (j.val * s.val) =
        (ζ ^ ((s : ℤ) - (r : ℤ))) ^ j.val := by
    intro j
    rw [← zpow_natCast ζ (j.val * s.val), ← zpow_add₀ hζ0, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (ζ ^ ((s : ℤ) - (r : ℤ))) ^ j) K]
  by_cases hrs : r = s
  · subst hrs
    simp
  · rw [if_neg hrs, mul_zero]
    refine o2454_geom_sum_zero ?_ ?_
    · intro h1
      have hdvd : (K : ℤ) ∣ (s : ℤ) - (r : ℤ) := (hζ.zpow_eq_one_iff_dvd _).mp h1
      obtain ⟨q, hq⟩ := hdvd
      have hsr : (s : ℤ) - (r : ℤ) = 0 := by
        have hs : (s.val : ℤ) < K := Int.ofNat_lt.mpr s.isLt
        have hr : (r.val : ℤ) < K := Int.ofNat_lt.mpr r.isLt
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        exact hq
      exact hrs (Fin.ext (by omega))
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hζ.zpow_eq_one, one_zpow]

private lemma o2454_eig_sum {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n + 1)) :
    ∀ r : ℕ, r < 2 * n + 1 →
      (∑ d ∈ Finset.Ico 1 (2 * n + 1),
          ζ ^ (-((d * r : ℕ) : ℤ)) / (ζ ^ d - 1)) = (r : ℂ) - (n : ℂ) := by
  set K : ℕ := 2 * n + 1
  have hK0 : K ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hK0
  have hd_ne : ∀ d ∈ Finset.Ico 1 K, ζ ^ d - 1 ≠ 0 := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hd.2)
  intro r
  induction r with
  | zero =>
    intro _
    simp only [mul_zero, Nat.cast_zero, neg_zero, zpow_zero, zero_sub]
    set S0 : ℂ := ∑ d ∈ Finset.Ico 1 K, (1 : ℂ) / (ζ ^ d - 1)
    have hflip : S0 = ∑ d ∈ Finset.Ico 1 K, (1 : ℂ) / (ζ ^ (K - d) - 1) := by
      refine Finset.sum_bij (fun d _ => K - d) ?_ ?_ ?_
        (fun d hd => by rw [Nat.sub_sub_self (le_of_lt (Finset.mem_Ico.mp hd).2)])
      · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
      · intro d₁ hd₁ d₂ hd₂ h; rw [Finset.mem_Ico] at hd₁ hd₂; omega
      · intro d hd; rw [Finset.mem_Ico] at hd
        exact ⟨K - d, Finset.mem_Ico.mpr (by omega), by omega⟩
    have h2S : (2 : ℂ) * S0 = -((2 * n : ℕ) : ℂ) := by
      calc (2 : ℂ) * S0 = S0 + S0 := by ring
        _ = (∑ d ∈ Finset.Ico 1 K, (1 : ℂ) / (ζ ^ d - 1)) +
              (∑ d ∈ Finset.Ico 1 K, (1 : ℂ) / (ζ ^ (K - d) - 1)) := by
            conv_rhs => rw [← hflip]
        _ = ∑ d ∈ Finset.Ico 1 K, ((1 : ℂ) / (ζ ^ d - 1) + (1 : ℂ) / (ζ ^ (K - d) - 1)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ d ∈ Finset.Ico 1 K, (-1 : ℂ) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd' : K - d ∈ Finset.Ico 1 K := by rw [Finset.mem_Ico] at hd ⊢; omega
            have hne1 : ζ ^ d - 1 ≠ 0 := hd_ne d hd
            have hne2 : ζ ^ (K - d) - 1 ≠ 0 := hd_ne (K - d) hd'
            have hprod : ζ ^ d * ζ ^ (K - d) = 1 := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt (Finset.mem_Ico.mp hd).2), hζ.pow_eq_one]
            field_simp [hne1, hne2]
            linear_combination hprod
        _ = -((2 * n : ℕ) : ℂ) := by
            rw [Finset.sum_const, Nat.card_Ico, show K - 1 = 2 * n by omega, nsmul_eq_mul]
            ring
    push_cast at h2S
    linear_combination (1 / 2 : ℂ) * h2S
  | succ r ih =>
    intro hr
    have hdiff :
        (∑ d ∈ Finset.Ico 1 K, ζ ^ (-((d * (r + 1) : ℕ) : ℤ)) / (ζ ^ d - 1)) -
        (∑ d ∈ Finset.Ico 1 K, ζ ^ (-((d * r : ℕ) : ℤ)) / (ζ ^ d - 1)) = 1 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ d ∈ Finset.Ico 1 K,
          ζ ^ (-((d * (r + 1) : ℕ) : ℤ)) / (ζ ^ d - 1) -
            ζ ^ (-((d * r : ℕ) : ℤ)) / (ζ ^ d - 1) =
            -((ζ ^ (-((r + 1 : ℕ) : ℤ))) ^ d) := by
        intro d hd
        have hne : ζ ^ d - 1 ≠ 0 := hd_ne d hd
        have hpow1 : (ζ ^ (-((r + 1 : ℕ) : ℤ))) ^ d = ζ ^ (-((d * (r + 1) : ℕ) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
        have hpow2 : (ζ ^ (-((r + 1 : ℕ) : ℤ))) ^ d * ζ ^ d = ζ ^ (-((d * r : ℕ) : ℤ)) := by
          rw [hpow1, ← zpow_natCast ζ d, ← zpow_add₀ hζ0]; congr 1; push_cast; ring
        rw [← sub_div, div_eq_iff hne]
        linear_combination hpow2 - hpow1
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      set u : ℂ := ζ ^ (-((r + 1 : ℕ) : ℤ))
      have hu1 : u ≠ 1 := by
        intro h1
        have hdvd : (K : ℤ) ∣ -((r + 1 : ℕ) : ℤ) := (hζ.zpow_eq_one_iff_dvd _).mp h1
        have hdvd' : K ∣ r + 1 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd)
        have hle := Nat.le_of_dvd (by omega) hdvd'
        omega
      have huK : u ^ K = 1 := by
        simp only [u]
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hζ.zpow_eq_one, one_zpow]
      have hfull : ∑ d ∈ Finset.range K, u ^ d = 0 := o2454_geom_sum_zero hu1 huK
      have hsplit : ∑ d ∈ Finset.range K, u ^ d = 1 + ∑ d ∈ Finset.Ico 1 K, u ^ d := by
        have hrange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
          ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_insert (by simp), pow_zero]
      linear_combination -(hsplit.symm.trans hfull)
    have hprev := ih (by omega)
    calc (∑ d ∈ Finset.Ico 1 K, ζ ^ (-((d * (r + 1) : ℕ) : ℤ)) / (ζ ^ d - 1))
        = ((∑ d ∈ Finset.Ico 1 K, ζ ^ (-((d * (r + 1) : ℕ) : ℤ)) / (ζ ^ d - 1)) -
            (∑ d ∈ Finset.Ico 1 K, ζ ^ (-((d * r : ℕ) : ℤ)) / (ζ ^ d - 1))) +
          (∑ d ∈ Finset.Ico 1 K, ζ ^ (-((d * r : ℕ) : ℤ)) / (ζ ^ d - 1)) := by ring
      _ = 1 + ((r : ℂ) - (n : ℂ)) := by rw [hdiff, hprev]
      _ = ((r + 1 : ℕ) : ℂ) - (n : ℂ) := by push_cast; ring

private lemma o2454_E_mul_V {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n + 1)) :
    o2454_E n ζ * o2454_V (2 * n + 1) ζ =
      o2454_V (2 * n + 1) ζ * Matrix.diagonal (fun r : Fin (2 * n + 1) => (r.val : ℂ) - (n : ℂ)) := by
  set K : ℕ := 2 * n + 1
  have hK0 : K ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hK0
  ext i r
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, o2454_E, o2454_V]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, zero_mul, zero_add]
  have hsum : (∑ j ∈ Finset.univ.erase i,
      (if i = j then (0 : ℂ) else 1 / (ζ ^ ((i : ℤ) - (j : ℤ)) - 1)) * ζ ^ (j.val * r.val)) =
      ζ ^ (i.val * r.val) *
        ∑ d ∈ Finset.Ico 1 K, ζ ^ (-((d * r.val : ℕ) : ℤ)) / (ζ ^ d - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => (i.val + K - j.val) % K) ?_ ?_ ?_ ?_
    · intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rw [Finset.mem_Ico]
      by_cases hlt : j.val < i.val
      · have hmod : (i.val + K - j.val) % K = i.val - j.val := by
          rw [show i.val + K - j.val = (i.val - j.val) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have hmod : (i.val + K - j.val) % K = i.val + K - j.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.val ≠ i.val := fun h => Finset.ne_of_mem_erase hj₁ (Fin.ext h)
      have h2 : j₂.val ≠ i.val := fun h => Finset.ne_of_mem_erase hj₂ (Fin.ext h)
      have hval : j₁.val = j₂.val := by
        by_cases c1 : j₁.val < i.val <;> by_cases c2 : j₂.val < i.val
        · have m1 : (i.val + K - j₁.val) % K = i.val - j₁.val := by
            rw [show i.val + K - j₁.val = (i.val - j₁.val) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have m2 : (i.val + K - j₂.val) % K = i.val - j₂.val := by
            rw [show i.val + K - j₂.val = (i.val - j₂.val) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          omega
        · have m1 : (i.val + K - j₁.val) % K = i.val - j₁.val := by
            rw [show i.val + K - j₁.val = (i.val - j₁.val) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          have m2 : (i.val + K - j₂.val) % K = i.val + K - j₂.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
        · have m1 : (i.val + K - j₁.val) % K = i.val + K - j₁.val :=
            Nat.mod_eq_of_lt (by omega)
          have m2 : (i.val + K - j₂.val) % K = i.val - j₂.val := by
            rw [show i.val + K - j₂.val = (i.val - j₂.val) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          omega
        · have m1 : (i.val + K - j₁.val) % K = i.val + K - j₁.val :=
            Nat.mod_eq_of_lt (by omega)
          have m2 : (i.val + K - j₂.val) % K = i.val + K - j₂.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
      exact Fin.ext hval
    · intro d hd
      rw [Finset.mem_Ico] at hd
      let j : Fin K := ⟨(i.val + K - d) % K, Nat.mod_lt _ (by omega)⟩
      have hji : j ≠ i := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [j] at hval
        by_cases hlt : d ≤ i.val
        · have hm : (i.val + K - d) % K = i.val - d := by
            rw [show i.val + K - d = (i.val - d) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          omega
        · have hm : (i.val + K - d) % K = i.val + K - d := Nat.mod_eq_of_lt (by omega)
          omega
      refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩
      dsimp [j]
      by_cases hlt : d ≤ i.val
      · have hm : (i.val + K - d) % K = i.val - d := by
          rw [show i.val + K - d = (i.val - d) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hm, show i.val + K - (i.val - d) = d + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hd.2]
      · have hm : (i.val + K - d) % K = i.val + K - d := Nat.mod_eq_of_lt (by omega)
        rw [hm, show i.val + K - (i.val + K - d) = d by omega, Nat.mod_eq_of_lt hd.2]
    · intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [if_neg hji.symm]
      set d : ℕ := (i.val + K - j.val) % K
      have hdvd1 : (K : ℤ) ∣ ((i : ℤ) - (j : ℤ)) - (d : ℤ) := by
        have hdiv := Nat.mod_add_div (i.val + K - j.val) K
        have hcast : ((d : ℤ) + (K : ℤ) * ((i.val + K - j.val) / K : ℕ)) + (j : ℤ) =
            (i : ℤ) + (K : ℤ) := by
          exact_mod_cast (by omega : d + K * ((i.val + K - j.val) / K) + j.val = i.val + K)
        refine ⟨((i.val + K - j.val) / K : ℕ) - 1, ?_⟩
        linear_combination -hcast
      have hζ1 : ζ ^ ((i : ℤ) - (j : ℤ)) = ζ ^ d := by
        rw [← zpow_natCast ζ d]
        exact o2454_zpow_mod hK0 hζ hdvd1
      have hdvd2 : (K : ℤ) ∣ ((j.val * r.val : ℕ) : ℤ) -
          (((i.val * r.val : ℕ) : ℤ) + -((d * r.val : ℕ) : ℤ)) := by
        obtain ⟨q, hq⟩ := hdvd1
        refine ⟨-q * (r.val : ℤ), ?_⟩
        push_cast
        nlinarith
      have hζ2 : ζ ^ (j.val * r.val) = ζ ^ (i.val * r.val) * ζ ^ (-((d * r.val : ℕ) : ℤ)) := by
        rw [← zpow_natCast ζ (j.val * r.val), ← zpow_natCast ζ (i.val * r.val), ← zpow_add₀ hζ0]
        exact o2454_zpow_mod hK0 hζ hdvd2
      rw [hζ1, hζ2]
      ring
  rw [hsum, o2454_eig_sum hζ r.val r.isLt]

private noncomputable def o2454_equiv1 {N : ℕ} (i₀ : Fin (N + 1)) :
    Fin N ⊕ Fin 1 ≃ Fin (N + 1) := by
  let f : Fin N ⊕ Fin 1 → Fin (N + 1) := fun z => Sum.casesOn z i₀.succAbove (fun _ => i₀)
  have hinj : Function.Injective f := by
    intro z₁ z₂ h
    rcases z₁ with a₁ | u₁ <;> rcases z₂ with a₂ | u₂
    · exact congrArg Sum.inl (Fin.succAbove_right_injective h)
    · exfalso; exact Fin.succAbove_ne i₀ a₁ h
    · exfalso; exact Fin.succAbove_ne i₀ a₂ h.symm
    · exact congrArg Sum.inr (Subsingleton.elim u₁ u₂)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)

private noncomputable def o2454_lift1 {N : ℕ} (i₀ : Fin (N + 1)) (σ' : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N + 1)) :=
  ((o2454_equiv1 i₀).symm.trans (Equiv.Perm.sumCongr σ' 1)).trans (o2454_equiv1 i₀)

private lemma o2454_lift1_apply_succAbove {N : ℕ} (i₀ : Fin (N + 1)) (σ' : Equiv.Perm (Fin N))
    (a : Fin N) : o2454_lift1 i₀ σ' (i₀.succAbove a) = i₀.succAbove (σ' a) := by
  have h : o2454_equiv1 i₀ (Sum.inl a) = i₀.succAbove a := rfl
  rw [← h, o2454_lift1]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  rfl

private lemma o2454_lift1_apply_self {N : ℕ} (i₀ : Fin (N + 1)) (σ' : Equiv.Perm (Fin N)) :
    o2454_lift1 i₀ σ' i₀ = i₀ := by
  have h : o2454_equiv1 i₀ (Sum.inr 0) = i₀ := rfl
  calc o2454_lift1 i₀ σ' i₀
      = o2454_lift1 i₀ σ' (o2454_equiv1 i₀ (Sum.inr 0)) := by rw [h]
    _ = o2454_equiv1 i₀ (Sum.inr 0) := by
        simp only [o2454_lift1, Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.coe_one, id_eq]
    _ = i₀ := h

private lemma o2454_lift1_sign {N : ℕ} (i₀ : Fin (N + 1)) (σ' : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (o2454_lift1 i₀ σ') = Equiv.Perm.sign σ' := by
  rw [o2454_lift1, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_one, mul_one]

private lemma o2454_det_char_coeff_one {N : ℕ} (E : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hdiag : ∀ i, E i i = 0) :
    (E.map (Polynomial.C (R := ℂ)) + (X : ℂ[X]) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ[X])).det.coeff 1 =
      ∑ i₀ : Fin (N + 1), (E.submatrix i₀.succAbove i₀.succAbove).det := by
  set A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ[X] :=
    E.map (Polynomial.C (R := ℂ)) + (X : ℂ[X]) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ[X])
  have hA_eq : ∀ i j : Fin (N + 1), A i j = if i = j then X else C (E i j) := by
    intro i j
    by_cases h : i = j
    · subst h; simp [A, hdiag]
    · simp [A, h]
  have hterm_coeff : ∀ σ : Equiv.Perm (Fin (N + 1)),
      (∏ i : Fin (N + 1), A (σ i) i).coeff 1 =
        if (Finset.univ.filter fun i : Fin (N + 1) => σ i = i).card = 1 then
          ∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => σ i ≠ i), E (σ i) i
        else 0 := by
    intro σ
    set F := Finset.univ.filter fun i : Fin (N + 1) => σ i = i
    have hprod : (∏ i : Fin (N + 1), A (σ i) i) =
        C (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => σ i ≠ i), E (σ i) i) * X ^ F.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (N + 1) => σ i = i)]
      rw [mul_comm]
      congr 1
      · rw [map_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hA_eq, if_neg (Finset.mem_filter.mp hi).2]
      · rw [Finset.prod_congr rfl fun i hi => by rw [hA_eq, if_pos (Finset.mem_filter.mp hi).2]]
        rw [Finset.prod_const]
    rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : F.card = 1
    · rw [if_pos h1.symm, if_pos h1, mul_one]
    · rw [if_neg (Ne.symm h1), if_neg h1, mul_zero]
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  have hcoeff_term : ∀ σ : Equiv.Perm (Fin (N + 1)),
      ((Equiv.Perm.sign σ • ∏ i : Fin (N + 1), A (σ i) i) : ℂ[X]).coeff 1 =
        (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin (N + 1), A (σ i) i).coeff 1 := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← map_intCast (Polynomial.C (R := ℂ)),
      Polynomial.coeff_C_mul]
  simp_rw [hcoeff_term, hterm_coeff]
  set U1 : Finset (Equiv.Perm (Fin (N + 1))) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (N + 1)) =>
      (Finset.univ.filter fun i : Fin (N + 1) => σ i = i).card = 1
  have hLHS :
      (∑ σ : Equiv.Perm (Fin (N + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          if (Finset.univ.filter fun i : Fin (N + 1) => σ i = i).card = 1 then
            ∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => σ i ≠ i), E (σ i) i
          else 0) =
      ∑ σ ∈ U1, (Equiv.Perm.sign σ : ℤ) •
        ∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => σ i ≠ i), E (σ i) i := by
    rw [← Finset.sum_subset (Finset.subset_univ U1)]
    · refine Finset.sum_congr rfl fun σ hσ => by rw [if_pos (Finset.mem_filter.mp hσ).2]
    · intro σ _ hσ
      have hne : (Finset.univ.filter fun i : Fin (N + 1) => σ i = i).card ≠ 1 :=
        fun h => hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [if_neg hne, smul_zero]
  rw [hLHS]
  set der : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun σ' : Equiv.Perm (Fin N) => ∀ a : Fin N, σ' a ≠ a
  have hRHS : (∑ i₀ : Fin (N + 1), (E.submatrix i₀.succAbove i₀.succAbove).det) =
      ∑ p ∈ (Finset.univ : Finset (Fin (N + 1))) ×ˢ der,
        (Equiv.Perm.sign p.2 : ℤ) •
          ∏ a : Fin N, E (p.1.succAbove (p.2 a)) (p.1.succAbove a) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [Matrix.det_apply]
    simp_rw [Units.smul_def]
    symm
    refine Finset.sum_subset (Finset.subset_univ der) fun σ' _ hσ' => ?_
    have hex : ∃ a : Fin N, σ' a = a := by
      by_contra hall
      push Not at hall
      exact hσ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨a, ha⟩ := hex
    have hz : (∏ x : Fin N, E (i₀.succAbove (σ' x)) (i₀.succAbove x)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [ha]
      exact hdiag (i₀.succAbove a)
    rw [hz, smul_zero]
  rw [hRHS]
  symm
  refine Finset.sum_bij (fun p _ => o2454_lift1 p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨i₀, σ'⟩ hp
    have hder : ∀ a : Fin N, σ' a ≠ a := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hfix : (Finset.univ.filter fun i : Fin (N + 1) => o2454_lift1 i₀ σ' i = i) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
        rw [o2454_lift1_apply_succAbove] at hi
        exact hder a (Fin.succAbove_right_injective hi)
      · rintro rfl; exact o2454_lift1_apply_self i σ'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfix, Finset.card_singleton]⟩
  · rintro ⟨i₁, σ₁⟩ hp₁ ⟨i₂, σ₂⟩ hp₂ heq
    have hder2 : ∀ a : Fin N, σ₂ a ≠ a := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have hi : i₁ = i₂ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
      have h1 : o2454_lift1 i₁ σ₁ i₁ = i₁ := o2454_lift1_apply_self i₁ σ₁
      rw [heq, ← ha, o2454_lift1_apply_succAbove] at h1
      exact hder2 a (Fin.succAbove_right_injective h1)
    subst hi
    ext1
    · rfl
    · ext a
      have ha := congrArg (fun τ : Equiv.Perm (Fin (N + 1)) => τ (i₁.succAbove a)) heq
      simp only [o2454_lift1_apply_succAbove] at ha
      exact congrArg Fin.val (Fin.succAbove_right_injective ha)
  · intro σ hσ
    obtain ⟨i₀, hfix⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hσ).2
    have hσi0 : σ i₀ = i₀ := by
      have : i₀ ∈ Finset.univ.filter (fun i : Fin (N + 1) => σ i = i) := by rw [hfix]; simp
      exact (Finset.mem_filter.mp this).2
    have hσne : ∀ i : Fin (N + 1), i ≠ i₀ → σ i ≠ i := by
      intro i hi hEq
      have : i ∈ ({i₀} : Finset (Fin (N + 1))) := by
        rw [← hfix]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
      exact hi (Finset.mem_singleton.mp this)
    set e := o2454_equiv1 i₀
    set τ : Equiv.Perm (Fin N ⊕ Fin 1) := (e.trans σ).trans e.symm
    have hτ0 : τ (Sum.inr 0) = Sum.inr 0 := by
      apply e.injective
      have he0 : e (Sum.inr 0) = i₀ := rfl
      simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, he0]
      exact hσi0
    have hex : ∀ a : Fin N, ∃ b : Fin N, τ (Sum.inl a) = Sum.inl b := by
      intro a
      cases hz : τ (Sum.inl a) with
      | inl b => exact ⟨b, rfl⟩
      | inr u =>
        exfalso
        have hu : u = 0 := Subsingleton.elim u 0
        subst hu
        have : Sum.inl a = (Sum.inr 0 : Fin N ⊕ Fin 1) := τ.injective (hz.trans hτ0.symm)
        cases this
    let g : Fin N → Fin N := fun a => Classical.choose (hex a)
    have hg : ∀ a : Fin N, τ (Sum.inl a) = Sum.inl (g a) :=
      fun a => Classical.choose_spec (hex a)
    have hginj : Function.Injective g := by
      intro a₁ a₂ h
      exact Sum.inl.inj (τ.injective (by rw [hg, hg, h]))
    let σ' : Equiv.Perm (Fin N) :=
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
    have hσ'_der : σ' ∈ der := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩
      have h1 : σ (i₀.succAbove a) = i₀.succAbove (g a) := by
        have := congrArg e (hg a)
        simpa [τ, e, o2454_equiv1] using this
      have hga : g a = a := ha
      rw [hga] at h1
      exact hσne (i₀.succAbove a) (Fin.succAbove_ne i₀ a) h1
    refine ⟨(i₀, σ'), Finset.mem_product.mpr ⟨Finset.mem_univ _, hσ'_der⟩, ?_⟩
    ext i
    obtain ⟨z, rfl⟩ := e.surjective i
    cases z with
    | inl a =>
      have h1 : σ (i₀.succAbove a) = i₀.succAbove (g a) := by
        have := congrArg e (hg a)
        simpa [τ, e, o2454_equiv1] using this
      change (o2454_lift1 i₀ σ' (i₀.succAbove a)).val = (σ (i₀.succAbove a)).val
      rw [o2454_lift1_apply_succAbove, h1]
      rfl
    | inr u =>
      have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      change (o2454_lift1 i₀ σ' i₀).val = (σ i₀).val
      rw [o2454_lift1_apply_self, hσi0]
  · rintro ⟨i₀, σ'⟩ hp
    have hder : ∀ a : Fin N, σ' a ≠ a := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    rw [o2454_lift1_sign]
    congr 1
    refine Finset.prod_bij (fun a _ => i₀.succAbove a) ?_ ?_ ?_ ?_
    · intro a _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [o2454_lift1_apply_succAbove]
      exact fun h => hder a (Fin.succAbove_right_injective h)
    · intro a₁ _ a₂ _ h; exact Fin.succAbove_right_injective h
    · intro i hi
      have hne : i ≠ i₀ := by
        rintro rfl
        exact (Finset.mem_filter.mp hi).2 (o2454_lift1_apply_self i σ')
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
      exact ⟨a, Finset.mem_univ _, ha⟩
    · intro a _; rw [o2454_lift1_apply_succAbove]

private lemma o2454_minor_eq_det_D {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n + 1))
    (i₀ : Fin (2 * n + 1)) :
    ((o2454_E n ζ).submatrix i₀.succAbove i₀.succAbove).det = (o2454_D n ζ).det := by
  let K : ℕ := 2 * n + 1
  have hK0 : K ≠ 0 := by omega
  let c : ℕ := K - 1 - i₀.val
  let shift : Fin K → Fin K := fun x => ⟨(x.val + c) % K, Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro x y h
    have hval := congrArg Fin.val h
    dsimp [shift] at hval
    have hxy : x.val = y.val := by
      by_cases cx : x.val + c < K <;> by_cases cy : y.val + c < K
      · rw [Nat.mod_eq_of_lt cx, Nat.mod_eq_of_lt cy] at hval; omega
      · rw [Nat.mod_eq_of_lt cx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt cy] at hval
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
    exact Fin.ext hxy
  have hshift_i0 : shift i₀ = ⟨2 * n, by omega⟩ := by
    apply Fin.ext
    dsimp [shift, c]
    rw [show i₀.val + (K - 1 - i₀.val) = 2 * n by omega, Nat.mod_eq_of_lt (by omega)]
  have hE_inv : ∀ x y : Fin K, o2454_E n ζ (shift x) (shift y) = o2454_E n ζ x y := by
    intro x y
    unfold o2454_E
    simp only [hshift_inj.eq_iff]
    by_cases hxy : x = y
    · simp [hxy]
    · rw [if_neg hxy, if_neg hxy]
      have hdvd : (K : ℤ) ∣ (((shift x : Fin K) : ℤ) - ((shift y : Fin K) : ℤ)) -
          ((x : ℤ) - (y : ℤ)) := by
        have hx := Nat.mod_add_div (x.val + c) K
        have hy := Nat.mod_add_div (y.val + c) K
        refine ⟨(((y.val + c) / K : ℕ) : ℤ) - (((x.val + c) / K : ℕ) : ℤ), ?_⟩
        have hxz : (((shift x).val : ℤ) + (K : ℤ) * ((x.val + c) / K : ℕ)) = (x.val : ℤ) + (c : ℤ) := by
          exact_mod_cast hx
        have hyz : (((shift y).val : ℤ) + (K : ℤ) * ((y.val + c) / K : ℕ)) = (y.val : ℤ) + (c : ℤ) := by
          exact_mod_cast hy
        linarith
      rw [o2454_zpow_mod hK0 hζ hdvd]
  let ψ_fun : Fin (2 * n) → Fin (2 * n) := fun a =>
    ⟨(shift (i₀.succAbove a)).val, by
      have hne : shift (i₀.succAbove a) ≠ ⟨2 * n, by omega⟩ := by
        rw [← hshift_i0]
        exact fun h => Fin.succAbove_ne i₀ a (hshift_inj h)
      have hlt := (shift (i₀.succAbove a)).isLt
      have hnv : (shift (i₀.succAbove a)).val ≠ 2 * n := fun h => hne (Fin.ext h)
      omega⟩
  have hψ_inj : Function.Injective ψ_fun := by
    intro a b h
    have hval := congrArg Fin.val h
    exact Fin.succAbove_right_injective (hshift_inj (Fin.ext hval))
  let ψ : Fin (2 * n) ≃ Fin (2 * n) :=
    Equiv.ofBijective ψ_fun ((Fintype.bijective_iff_injective_and_card ψ_fun).mpr ⟨hψ_inj, rfl⟩)
  have hmat : (o2454_E n ζ).submatrix i₀.succAbove i₀.succAbove = (o2454_D n ζ).submatrix ψ ψ := by
    ext a b
    simp only [Matrix.submatrix_apply]
    rw [← hE_inv (i₀.succAbove a) (i₀.succAbove b)]
    unfold o2454_E o2454_D
    have hval_a : (shift (i₀.succAbove a)).val = (ψ a).val := rfl
    have hval_b : (shift (i₀.succAbove b)).val = (ψ b).val := rfl
    have heq_iff : shift (i₀.succAbove a) = shift (i₀.succAbove b) ↔ ψ a = ψ b := by
      rw [Fin.ext_iff, Fin.ext_iff, hval_a, hval_b]
    by_cases h : ψ a = ψ b
    · rw [if_pos (heq_iff.mpr h), if_pos h]
    · rw [if_neg (mt heq_iff.mp h), if_neg h, hval_a, hval_b]
  rw [hmat, Matrix.det_submatrix_equiv_self]

private lemma o2454_prod_range_succ_eq_factorial (n : ℕ) :
    (∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℂ)) = (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma o2454_det_D {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n + 1)) :
    (o2454_D n ζ).det = (-1 : ℂ) ^ n * (n.factorial : ℂ) ^ 2 / ((2 * n + 1 : ℕ) : ℂ) := by
  set K : ℕ := 2 * n + 1
  have hK0 : K ≠ 0 := by omega
  set E := o2454_E n ζ
  set V := o2454_V K ζ
  set W := o2454_W K ζ
  set P : ℂ[X] := (E.map (Polynomial.C (R := ℂ)) + (X : ℂ[X]) • (1 : Matrix (Fin K) (Fin K) ℂ[X])).det
  have hmap_mul : ∀ A B : Matrix (Fin K) (Fin K) ℂ,
      A.map (Polynomial.C (R := ℂ)) * B.map (Polynomial.C (R := ℂ)) =
        (A * B).map (Polynomial.C (R := ℂ)) := by
    intro A B; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hWV : W * V = (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := o2454_W_mul_V hK0 hζ
  have hEV : E * V = V * Matrix.diagonal (fun r : Fin K => (r.val : ℂ) - (n : ℂ)) :=
    o2454_E_mul_V hζ
  have hWEV : W * E * V = (K : ℂ) • Matrix.diagonal (fun r : Fin K => (r.val : ℂ) - (n : ℂ)) := by
    rw [Matrix.mul_assoc, hEV, ← Matrix.mul_assoc, hWV, smul_mul_assoc, one_mul]
  have hmat_eq : W.map (Polynomial.C (R := ℂ)) *
        (E.map (Polynomial.C (R := ℂ)) + (X : ℂ[X]) • (1 : Matrix (Fin K) (Fin K) ℂ[X])) *
        V.map (Polynomial.C (R := ℂ)) =
      C (K : ℂ) • Matrix.diagonal (fun r : Fin K => X + C ((r.val : ℂ) - (n : ℂ))) := by
    have h1 : W.map (Polynomial.C (R := ℂ)) *
          (E.map (Polynomial.C (R := ℂ)) + (X : ℂ[X]) • (1 : Matrix (Fin K) (Fin K) ℂ[X])) *
          V.map (Polynomial.C (R := ℂ)) =
        (W * E * V).map (Polynomial.C (R := ℂ)) + (X : ℂ[X]) • (W * V).map (Polynomial.C (R := ℂ)) := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        hmap_mul, hmap_mul, hmap_mul]
    rw [h1, hWEV, hWV]
    ext r s
    by_cases h : r = s
    · subst h; simp [Matrix.diagonal]; ring
    · simp [Matrix.diagonal, h]
  have hP_eq : P = ∏ r : Fin K, (X + C ((r.val : ℂ) - (n : ℂ))) := by
    have hdet := congrArg Matrix.det hmat_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_diagonal,
      Fintype.card_fin] at hdet
    have hWV_det : (W.map (Polynomial.C (R := ℂ))).det * (V.map (Polynomial.C (R := ℂ))).det =
        (C (K : ℂ)) ^ K := by
      rw [← Matrix.det_mul, hmap_mul, hWV]
      have h2 : ((K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).map (Polynomial.C (R := ℂ)) =
          C (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ[X]) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [h2, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hLHS : (W.map (Polynomial.C (R := ℂ))).det * P * (V.map (Polynomial.C (R := ℂ))).det =
        (C (K : ℂ)) ^ K * P := by
      calc (W.map (Polynomial.C (R := ℂ))).det * P * (V.map (Polynomial.C (R := ℂ))).det
          = ((W.map (Polynomial.C (R := ℂ))).det * (V.map (Polynomial.C (R := ℂ))).det) * P := by ring
        _ = (C (K : ℂ)) ^ K * P := by rw [hWV_det]
    rw [hLHS] at hdet
    have hCK_ne : (C (K : ℂ)) ^ K ≠ 0 :=
      pow_ne_zero K (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hK0))
    exact mul_left_cancel₀ hCK_ne hdet
  have hP_coeff1 : P.coeff 1 = (-1 : ℂ) ^ n * (n.factorial : ℂ) ^ 2 := by
    let r₀ : Fin K := ⟨n, by omega⟩
    have hr0_fac : X + C ((r₀.val : ℂ) - (n : ℂ)) = X := by simp [r₀]
    rw [hP_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), hr0_fac,
      Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    set S1 : Finset (Fin K) := Finset.univ.filter fun r : Fin K => r.val < n
    set S2 : Finset (Fin K) := Finset.univ.filter fun r : Fin K => n < r.val
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (Finset.mem_filter.mp hr1).2
      have h2 := (Finset.mem_filter.mp hr2).2
      omega
    have hunion : Finset.univ.erase r₀ = S1 ∪ S2 := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, S1, S2,
        Finset.mem_filter, true_and]
      constructor
      · intro hne
        have : r.val ≠ n := fun h => hne (Fin.ext h)
        omega
      · rintro (h | h) heq <;> (subst heq; dsimp [r₀] at h; omega)
    rw [hunion, Finset.prod_union hdisj]
    have hprod1 : (∏ r ∈ S1, ((r.val : ℂ) - (n : ℂ))) = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
      have hbij : (∏ r ∈ S1, ((r.val : ℂ) - (n : ℂ))) =
          ∏ j ∈ Finset.range n, (-((j + 1 : ℕ) : ℂ)) := by
        symm
        refine Finset.prod_bij (fun j _ => ⟨n - 1 - j, by omega⟩) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_range] at hj₁ hj₂
          have hval := congrArg Fin.val h; dsimp at hval; omega
        · intro r hr
          have hlt := (Finset.mem_filter.mp hr).2
          refine ⟨n - 1 - r.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          have hsub : (n - 1 - j : ℕ) + (j + 1) = n := by omega
          have hcast : ((n - 1 - j : ℕ) : ℂ) + ((j + 1 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hsub
          linear_combination -hcast
      have hneg : (∏ j ∈ Finset.range n, (-((j + 1 : ℕ) : ℂ))) =
          (-1 : ℂ) ^ n * ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℂ) := by
        have h1 : ∀ j ∈ Finset.range n, -((j + 1 : ℕ) : ℂ) = (-1 : ℂ) * ((j + 1 : ℕ) : ℂ) :=
          fun _ _ => by ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hbij, hneg, o2454_prod_range_succ_eq_factorial]
    have hprod2 : (∏ r ∈ S2, ((r.val : ℂ) - (n : ℂ))) = (n.factorial : ℂ) := by
      have hbij : (∏ r ∈ S2, ((r.val : ℂ) - (n : ℂ))) =
          ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℂ) := by
        symm
        refine Finset.prod_bij (fun j hj => ⟨n + 1 + j, by have := Finset.mem_range.mp hj; omega⟩) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j₁ _ j₂ _ h
          have hval := congrArg Fin.val h; dsimp at hval; omega
        · intro r hr
          have hgt := (Finset.mem_filter.mp hr).2
          refine ⟨r.val - (n + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
        · intro j _
          push_cast; ring
      rw [hbij, o2454_prod_range_succ_eq_factorial]
    rw [hprod1, hprod2]
    ring
  have hP_coeff1' : P.coeff 1 = (K : ℂ) * (o2454_D n ζ).det := by
    rw [show P.coeff 1 = _ from o2454_det_char_coeff_one E (fun i => by simp [E, o2454_E])]
    rw [Finset.sum_congr rfl fun i₀ _ => o2454_minor_eq_det_D hζ i₀, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
  rw [eq_div_iff hK_ne, mul_comm]
  exact hP_coeff1'.symm.trans hP_coeff1

theorem conjecture (n : ℕ) :
    let N : ℕ := 2 * n
    let K : ℕ := N + 1
    ∀ (ζ : ℂ), IsPrimitiveRoot ζ K →
      Matrix.permanent (fun (j k : Fin N) =>
        if j = k then
          (1 : ℂ)
        else
          let pow : ℤ := (j : ℤ) - (k : ℤ)
          (1 + ζ ^ pow) / (1 - ζ ^ pow)
      ) = (a n : ℂ) / (K : ℂ) := by
  intro N K ζ hζ
  have hK0 : K ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hK0
  let x : Fin N → ℂ := fun j => ζ ^ (-(j : ℤ))
  have hx0 : ∀ j : Fin N, x j ≠ 0 := fun j => zpow_ne_zero _ hζ0
  have hx_inj : Function.Injective x := by
    intro j k hjk
    have h1 : ζ ^ ((k : ℤ) - (j : ℤ)) = 1 := by
      have hmul : ζ ^ (-(j : ℤ)) * ζ ^ (k : ℤ) = ζ ^ (-(k : ℤ)) * ζ ^ (k : ℤ) :=
        congrArg (· * ζ ^ (k : ℤ)) hjk
      rw [← zpow_add₀ hζ0, ← zpow_add₀ hζ0, neg_add_cancel, zpow_zero,
        show -(j : ℤ) + (k : ℤ) = (k : ℤ) - (j : ℤ) by ring] at hmul
      exact hmul
    have hdvd : (K : ℤ) ∣ (k : ℤ) - (j : ℤ) := (hζ.zpow_eq_one_iff_dvd _).mp h1
    obtain ⟨q, hq⟩ := hdvd
    have hkj : (k : ℤ) - (j : ℤ) = 0 := by
      have hj : (j.val : ℤ) < K := Int.ofNat_lt.mpr (by omega)
      have hk : (k.val : ℤ) < K := Int.ofNat_lt.mpr (by omega)
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      exact hq
    exact Fin.ext (by omega)
  have hmat_eq :
      (fun (j k : Fin N) =>
        if j = k then
          (1 : ℂ)
        else
          let pow : ℤ := (j : ℤ) - (k : ℤ)
          (1 + ζ ^ pow) / (1 - ζ ^ pow)) = o2454_Mk n 0 x := by
    ext j k
    unfold o2454_Mk
    simp only [Nat.not_lt_zero, or_self, ↓reduceIte]
    by_cases hjk : j = k
    · simp [hjk]
    · rw [if_neg hjk, if_neg hjk]
      simp only [x]
      have hne1 : 1 - ζ ^ ((j : ℤ) - (k : ℤ)) ≠ 0 := by
        intro h
        have h1 : ζ ^ ((j : ℤ) - (k : ℤ)) = 1 := (sub_eq_zero.mp h).symm
        have hdvd : (K : ℤ) ∣ (j : ℤ) - (k : ℤ) := (hζ.zpow_eq_one_iff_dvd _).mp h1
        obtain ⟨q, hq⟩ := hdvd
        have hj : (j.val : ℤ) < K := Int.ofNat_lt.mpr (by omega)
        have hk : (k.val : ℤ) < K := Int.ofNat_lt.mpr (by omega)
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        exact hjk (Fin.ext (by omega))
      have hne2 : ζ ^ (-(j : ℤ)) - ζ ^ (-(k : ℤ)) ≠ 0 :=
        sub_ne_zero.mpr fun h => hjk (hx_inj h)
      have hm1 : ζ ^ (j : ℤ) * ζ ^ (-(j : ℤ)) = 1 := by
        rw [← zpow_add₀ hζ0, add_neg_cancel, zpow_zero]
      have hm2 : ζ ^ (j : ℤ) * ζ ^ (-(k : ℤ)) = ζ ^ ((j : ℤ) - (k : ℤ)) := by
        rw [← zpow_add₀ hζ0, sub_eq_add_neg]
      rw [div_eq_div_iff hne1 hne2]
      have hscale : ζ ^ (j : ℤ) * ((1 + ζ ^ ((j : ℤ) - (k : ℤ))) *
          (ζ ^ (-(j : ℤ)) - ζ ^ (-(k : ℤ)))) =
          ζ ^ (j : ℤ) * ((ζ ^ (-(j : ℤ)) + ζ ^ (-(k : ℤ))) *
            (1 - ζ ^ ((j : ℤ) - (k : ℤ)))) := by
        linear_combination (1 + ζ ^ ((j : ℤ) - (k : ℤ))) * hm1 -
          (1 + ζ ^ ((j : ℤ) - (k : ℤ))) * hm2 -
          (1 - ζ ^ ((j : ℤ) - (k : ℤ))) * hm1 -
          (1 - ζ ^ ((j : ℤ) - (k : ℤ))) * hm2
      exact mul_left_cancel₀ (zpow_ne_zero _ hζ0) hscale
  have hC_eq : o2454_C n x = Matrix.of (fun i j : Fin N => ζ ^ (i : ℤ) * ((-(o2454_D n ζ)) i j)) := by
    ext i j
    simp only [o2454_C, o2454_D, Matrix.of_apply, Matrix.neg_apply]
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, if_neg hij]
      simp only [x]
      have hne1 : ζ ^ (-(i : ℤ)) - ζ ^ (-(j : ℤ)) ≠ 0 :=
        sub_ne_zero.mpr fun h => hij (hx_inj h)
      have hne2 : ζ ^ ((i : ℤ) - (j : ℤ)) - 1 ≠ 0 := by
        intro h
        have h1 : ζ ^ ((i : ℤ) - (j : ℤ)) = 1 := sub_eq_zero.mp h
        have hdvd : (K : ℤ) ∣ (i : ℤ) - (j : ℤ) := (hζ.zpow_eq_one_iff_dvd _).mp h1
        obtain ⟨q, hq⟩ := hdvd
        have hi : (i.val : ℤ) < K := Int.ofNat_lt.mpr (by omega)
        have hj : (j.val : ℤ) < K := Int.ofNat_lt.mpr (by omega)
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        exact hij (Fin.ext (by omega))
      have hm1 : ζ ^ (i : ℤ) * ζ ^ (-(i : ℤ)) = 1 := by
        rw [← zpow_add₀ hζ0, add_neg_cancel, zpow_zero]
      have hm2 : ζ ^ (i : ℤ) * ζ ^ (-(j : ℤ)) = ζ ^ ((i : ℤ) - (j : ℤ)) := by
        rw [← zpow_add₀ hζ0, sub_eq_add_neg]
      field_simp [hne1, hne2]
      linear_combination hm1 - hm2
  have hdetC : (o2454_C n x).det = (∏ i : Fin N, ζ ^ (i : ℤ)) * (o2454_D n ζ).det := by
    rw [hC_eq, Matrix.det_mul_column, Matrix.det_neg, Fintype.card_fin]
    have heven : (-1 : ℂ) ^ N = 1 := by
      simp only [N, pow_mul]; norm_num
    rw [heven, one_mul]
  have hprod_cancel : (∏ i : Fin N, x i) * (∏ i : Fin N, ζ ^ (i : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      simp only [x]
      rw [← zpow_add₀ hζ0, neg_add_cancel, zpow_zero]
  rw [hmat_eq, o2454_perm_cayley_eq n x hx_inj hx0, o2454_perm_cauchy_eq_det n x hx_inj,
    hdetC, o2454_det_D hζ]
  have h4 : (4 : ℂ) ^ n * (∏ i : Fin N, x i) * ((-1 : ℂ) ^ n *
      ((∏ i : Fin N, ζ ^ (i : ℤ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ) ^ 2 / (K : ℂ)))) =
      ((4 : ℂ) ^ n * (n.factorial : ℂ) ^ 2) / (K : ℂ) := by
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (4 : ℂ) ^ n * (∏ i : Fin N, x i) * ((-1 : ℂ) ^ n *
          ((∏ i : Fin N, ζ ^ (i : ℤ)) * ((-1 : ℂ) ^ n * (n.factorial : ℂ) ^ 2 / (K : ℂ))))
        = ((∏ i : Fin N, x i) * (∏ i : Fin N, ζ ^ (i : ℤ))) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (((4 : ℂ) ^ n * (n.factorial : ℂ) ^ 2) / (K : ℂ)) := by ring
      _ = ((4 : ℂ) ^ n * (n.factorial : ℂ) ^ 2) / (K : ℂ) := by rw [hprod_cancel, hsq, one_mul, one_mul]
  rw [h4]
  simp only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end OpenProofs.OeisA2454
