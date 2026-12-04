import FormalConjectures.Wikipedia.NoetherProblem

/-!
# `NoetherProblem.noether_problem.variants.two`

Upstream: `NoetherProblem.noether_problem.variants.two` (category research solved), `FormalConjectures/Wikipedia/NoetherProblem.lean` line 82.
Proof idea: Works in all characteristics (including `char K = 2`). Identifying `ι ≃ Fin 2`, the
symmetric group `Equiv.Perm (Fin 2)` has only two elements (`1` and `Equiv.swap 0 1`), so any
permutation subgroup `H` is either `⊥` (giving `fixedField ⊥ = ⊤ ≃ₐ[K] L`) or conjugate to
`⟨swap⟩` on `F = FractionRing (MvPolynomial (Fin 2) K)`. Define `φ : K[X₀, X₁] →ₐ[K] K[X₀, X₁]`
by `X₀ ↦ X₀ + X₁`, `X₁ ↦ X₀ * X₁`. Evaluating `X₁ ↦ 0` gives `ev0 ∘ φ = ev0`, so strong induction
on `totalDegree` yields both injectivity of `φ` (factoring out `X₁`) and surjectivity of `φ` onto
symmetric polynomials (subtracting `g(X₀ + X₁)` where `g = ev0 f`, then factoring out `X₀ * X₁`).
Lifting `φ` to `Ψ : F →ₐ[K] F` gives a `K`-algebra isomorphism onto `F^{swap}`: any `swap`-invariant
fraction `a / b` equals `(a * swap b) / (b * swap b)`, whose numerator and denominator are both
symmetric polynomials.
-/

open NoetherProblem

namespace OpenProofs.NoetherProblem

private lemma np_map_aeval {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (x : A) (g : Polynomial K) :
    f (Polynomial.aeval x g) = Polynomial.aeval (f x) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma np_ev_coeff {K : Type} [Field K] (i₀ : Fin 2)
    (p : MvPolynomial (Fin 2) K) (k : ℕ) :
    (MvPolynomial.aeval
        (fun i : Fin 2 => if i = i₀ then (Polynomial.X : Polynomial K) else 0) p).coeff k =
      p.coeff (Finsupp.single i₀ k) := by
  classical
  let ev : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval fun i : Fin 2 => if i = i₀ then Polynomial.X else 0
  change (ev p).coeff k = p.coeff (Finsupp.single i₀ k)
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m : Fin 2 →₀ ℕ,
      (ev (MvPolynomial.monomial m (p.coeff m))).coeff k =
        if m = Finsupp.single i₀ k then p.coeff m else 0 := fun m => by
    dsimp only [ev]
    rw [MvPolynomial.aeval_monomial,
      show algebraMap K (Polynomial K) (p.coeff m) = Polynomial.C (p.coeff m) from rfl,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    fin_cases i₀
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.isValue]
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      by_cases hm1 : m 1 = 0
      · rw [hm1, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
        have hiff : k = m 0 ↔ m = Finsupp.single 0 k := by
          constructor
          · rintro rfl; ext i; fin_cases i
            · simp
            · simp [hm1]
          · rintro rfl; simp
        by_cases h1 : k = m 0
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
      · rw [zero_pow hm1, mul_zero, mul_zero, Polynomial.coeff_zero, if_neg]
        rintro rfl; exact hm1 (by simp)
    · simp only [Fin.mk_one, ↓reduceIte, Fin.isValue]
      rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
      by_cases hm0 : m 0 = 0
      · rw [hm0, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow]
        have hiff : k = m 1 ↔ m = Finsupp.single 1 k := by
          constructor
          · rintro rfl; ext i; fin_cases i
            · simp [hm0]
            · simp
          · rintro rfl; simp
        by_cases h1 : k = m 1
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
      · rw [zero_pow hm0, zero_mul, mul_zero, Polynomial.coeff_zero, if_neg]
        rintro rfl; exact hm0 (by simp)
  rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hm).symm

private lemma np_factor_monomial {K : Type} [Field K] (s : Fin 2 →₀ ℕ)
    (p : MvPolynomial (Fin 2) K) (hdiv : ∀ m ∈ p.support, s ≤ m) :
    ∃ q : MvPolynomial (Fin 2) K,
      MvPolynomial.monomial s 1 * q = p ∧
        (q ≠ 0 → 0 < s 0 + s 1 → q.totalDegree < p.totalDegree) := by
  classical
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - s) (p.coeff m), ?_, ?_⟩
  · rw [Finset.mul_sum]
    conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le (hdiv m hm)]
  · intro hq hs_pos
    have hsum2 : ∀ u : Fin 2 →₀ ℕ, u.sum (fun _ e => e) = u 0 + u 1 := fun u => by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have hp_ne : p ≠ 0 := fun h0 => hq (by simp [h0])
    have hsupp_ne : p.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hp_ne (MvPolynomial.support_eq_empty.mp h)
    obtain ⟨m₀, hm₀⟩ := hsupp_ne
    have hp_ge : s 0 + s 1 ≤ p.totalDegree := by
      have hm₀_le : m₀ 0 + m₀ 1 ≤ p.totalDegree := by
        rw [← hsum2 m₀]; exact MvPolynomial.le_totalDegree hm₀
      have hs0 := hdiv m₀ hm₀ 0
      have hs1 := hdiv m₀ hm₀ 1
      omega
    have hq_le : (∑ m ∈ p.support, MvPolynomial.monomial (m - s) (p.coeff m)).totalDegree ≤
        p.totalDegree - (s 0 + s 1) := by
      refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
      have h1 := MvPolynomial.totalDegree_monomial_le (m - s) (p.coeff m)
      have h2 : (m - s).sum (fun _ => id) = (m 0 - s 0) + (m 1 - s 1) := by
        rw [show (m - s).sum (fun _ => id) = (m - s).sum (fun _ e => e) from rfl, hsum2]; rfl
      have h3 : m 0 + m 1 ≤ p.totalDegree := by
        rw [← hsum2 m]; exact MvPolynomial.le_totalDegree hm
      have hs0 := hdiv m hm 0
      have hs1 := hdiv m hm 1
      omega
    omega

private lemma np_X_ne_zero {K : Type} [Field K] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) K) ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
  simp [MvPolynomial.coeff_X] at this

private noncomputable def npPhi (K : Type) [Field K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i : Fin 2 =>
    if i = 0 then MvPolynomial.X 0 + MvPolynomial.X 1
    else MvPolynomial.X 0 * MvPolynomial.X 1

private lemma np_ev0_comp_phi (K : Type) [Field K] (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (Polynomial.X : Polynomial K) else 0)
        (npPhi K p) =
      MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (Polynomial.X : Polynomial K) else 0) p := by
  let ev0 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval fun i : Fin 2 => if i = 0 then Polynomial.X else 0
  change (ev0.comp (npPhi K)) p = ev0 p
  refine congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K => f p) ?_
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [ev0, npPhi]

private lemma np_swap_phi (K : Type) [Field K] (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (npPhi K p) = npPhi K p := by
  change ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).comp (npPhi K)) p = npPhi K p
  refine congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K => f p) ?_
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i
  · simp [npPhi, add_comm]
  · simp [npPhi, mul_comm]

private lemma np_phi_injective (K : Type) [Field K] : Function.Injective (npPhi K) := by
  have hker : ∀ d : ℕ, ∀ p : MvPolynomial (Fin 2) K, p.totalDegree ≤ d → npPhi K p = 0 → p = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hpd hp0
      have hev0 : MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (Polynomial.X : Polynomial K) else 0) p = 0 := by
        rw [← np_ev0_comp_phi, hp0, map_zero]
      have hdiv : ∀ m ∈ p.support, Finsupp.single (1 : Fin 2) 1 ≤ m := by
        intro m hm i
        fin_cases i
        · simp
        · by_contra hlt
          have hm1 : m 1 = 0 := by simp at hlt; omega
          have hmeq : m = Finsupp.single 0 (m 0) := by
            ext j; fin_cases j
            · simp
            · simp [hm1]
          have hc : p.coeff m = 0 := by
            rw [hmeq, ← np_ev_coeff 0 p (m 0), hev0, Polynomial.coeff_zero]
          exact MvPolynomial.mem_support_iff.mp hm hc
      obtain ⟨q, hq_mul, hq_deg⟩ := np_factor_monomial (Finsupp.single 1 1) p hdiv
      by_cases hq0 : q = 0
      · rw [← hq_mul, hq0, mul_zero]
      · have hlt : q.totalDegree < d :=
          lt_of_lt_of_le (hq_deg hq0 (by simp)) hpd
        have hX1 : MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : K) =
            MvPolynomial.X 1 := rfl
        rw [hX1] at hq_mul
        have hmul0 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) *
            npPhi K q = 0 := by
          have : npPhi K (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
            simp [npPhi]
          rw [← this, ← map_mul, hq_mul, hp0]
        have hX01_ne : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 :=
          mul_ne_zero (np_X_ne_zero 0) (np_X_ne_zero 1)
        have hfq0 : npPhi K q = 0 := (mul_eq_zero.mp hmul0).resolve_left hX01_ne
        exact absurd (ih q.totalDegree hlt q le_rfl hfq0) hq0
  exact (injective_iff_map_eq_zero (npPhi K)).mpr fun p hp => hker p.totalDegree p le_rfl hp

private lemma np_phi_surj_symm (K : Type) [Field K] :
    ∀ f : MvPolynomial (Fin 2) K,
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f = f → ∃ u, npPhi K u = f := by
  have hmain : ∀ d : ℕ, ∀ f : MvPolynomial (Fin 2) K, f.totalDegree ≤ d →
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f = f → ∃ u, npPhi K u = f := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hfd hfsym
      let ev0 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
        MvPolynomial.aeval fun i : Fin 2 => if i = 0 then Polynomial.X else 0
      let ev1 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
        MvPolynomial.aeval fun i : Fin 2 => if i = 1 then Polynomial.X else 0
      let g : Polynomial K := ev0 f
      let g_in : MvPolynomial (Fin 2) K := Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) g
      let h : MvPolynomial (Fin 2) K := f - npPhi K g_in
      have hhsym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) h = h := by
        dsimp only [h]; rw [map_sub, hfsym, np_swap_phi]
      have hXid : Polynomial.aeval (Polynomial.X : Polynomial K) g = g := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
        rw [map_sum]
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      have hev0_h : ev0 h = 0 := by
        dsimp only [h]
        rw [map_sub, show ev0 (npPhi K g_in) = ev0 g_in from np_ev0_comp_phi K g_in]
        dsimp only [g_in]
        rw [np_map_aeval, show ev0 (MvPolynomial.X 0) = Polynomial.X by simp [ev0], hXid, sub_self]
      have hev1_eq : ev1.comp (AlgHom.id K _) =
          ev0.comp (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [ev0, ev1]
      have hev1_h : ev1 h = 0 := by
        have := congrArg (fun m : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K => m h) hev1_eq
        simpa [hhsym, hev0_h] using this
      let s : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hdiv : ∀ m ∈ h.support, s ≤ m := by
        intro m hm i
        fin_cases i
        · by_contra hlt
          have hm0 : m 0 = 0 := by simp [s] at hlt; omega
          have hmeq : m = Finsupp.single 1 (m 1) := by
            ext j; fin_cases j
            · simp [hm0]
            · simp
          have hc : h.coeff m = 0 := by
            rw [hmeq, ← np_ev_coeff 1 h (m 1), show MvPolynomial.aeval _ h = ev1 h from rfl,
              hev1_h, Polynomial.coeff_zero]
          exact MvPolynomial.mem_support_iff.mp hm hc
        · by_contra hlt
          have hm1 : m 1 = 0 := by simp [s] at hlt; omega
          have hmeq : m = Finsupp.single 0 (m 0) := by
            ext j; fin_cases j
            · simp
            · simp [hm1]
          have hc : h.coeff m = 0 := by
            rw [hmeq, ← np_ev_coeff 0 h (m 0), show MvPolynomial.aeval _ h = ev0 h from rfl,
              hev0_h, Polynomial.coeff_zero]
          exact MvPolynomial.mem_support_iff.mp hm hc
      have hdeg_g : g.natDegree ≤ f.totalDegree := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        dsimp only [g, ev0]
        rw [np_ev_coeff 0 f k]
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        simp [Finsupp.sum_single_index] at hle
        omega
      have hdeg_phi_g : (npPhi K g_in).totalDegree ≤ g.natDegree := by
        dsimp only [g_in]
        rw [np_map_aeval, show npPhi K (MvPolynomial.X 0) =
            MvPolynomial.X 0 + MvPolynomial.X 1 by simp [npPhi]]
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
        rw [map_sum]
        refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          show algebraMap K (MvPolynomial (Fin 2) K) (g.coeff k) =
            MvPolynomial.C (g.coeff k) from rfl]
        have h12 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans (by simp)
        calc ((MvPolynomial.C (g.coeff k) : MvPolynomial (Fin 2) K) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) ^ k).totalDegree
            ≤ (MvPolynomial.C (g.coeff k) : MvPolynomial (Fin 2) K).totalDegree +
                ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ k).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + k * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) K).totalDegree := by
              rw [MvPolynomial.totalDegree_C]
              exact Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) 0
          _ ≤ k * 1 := by simpa using Nat.mul_le_mul_left k h12
          _ ≤ g.natDegree := by omega
      have hdeg_h : h.totalDegree ≤ f.totalDegree := by
        rw [show h = f + -(npPhi K g_in) from sub_eq_add_neg _ _]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le le_rfl ?_)
        have hneg : (-(npPhi K g_in)).totalDegree ≤ (npPhi K g_in).totalDegree :=
          MvPolynomial.totalDegree_le_of_support_subset fun m hm => by
            simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero] at hm ⊢
            exact hm
        exact hneg.trans (hdeg_phi_g.trans hdeg_g)
      obtain ⟨q, hq_mul, hq_deg⟩ := np_factor_monomial s h hdiv
      have hs_mon : MvPolynomial.monomial s (1 : K) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
        dsimp only [s]; rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      rw [hs_mon] at hq_mul
      by_cases hq0 : q = 0
      · have hh0 : h = 0 := by rw [← hq_mul, hq0, mul_zero]
        exact ⟨g_in, (sub_eq_zero.mp hh0).symm⟩
      · have hq_lt : q.totalDegree < d :=
          lt_of_lt_of_le (hq_deg hq0 (by simp [s])) (hdeg_h.trans hfd)
        have hqsym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q = q := by
          have hX01_ne : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 :=
            mul_ne_zero (np_X_ne_zero 0) (np_X_ne_zero 1)
          apply mul_left_cancel₀ hX01_ne
          have hswap_X01 : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
              (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
              MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [mul_comm]
          calc (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) *
                MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q
              = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
                  ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) * q) := by
                rw [map_mul, hswap_X01]
            _ = h := by rw [hq_mul, hhsym]
            _ = (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) * q := hq_mul.symm
        obtain ⟨v, hv⟩ := ih q.totalDegree hq_lt q le_rfl hqsym
        refine ⟨g_in + MvPolynomial.X 1 * v, ?_⟩
        rw [map_add, map_mul, show npPhi K (MvPolynomial.X 1) =
            MvPolynomial.X 0 * MvPolynomial.X 1 by simp [npPhi], hv, hq_mul]
        dsimp only [h]; ring
  exact fun f hf => hmain f.totalDegree f le_rfl hf

theorem noether_problem.variants.two {K L ι : Type}
    [Field K] [Field L] [Fintype ι] [Algebra K L]
    [IsRationalExtension K L ι] (hι : Fintype.card ι = 2) :
    HasNoetherProperty K L ι := by
  intro e H hH
  by_cases hbot : H = ⊥
  · refine ⟨ι, ⟨Nonempty.intro ?_⟩⟩
    exact (IntermediateField.equivOfEq
        (show IntermediateField.fixedField H = ⊤ by rw [hbot, IntermediateField.fixedField_bot])).trans
      (IntermediateField.topEquiv.trans e)
  have ⟨h₀, hh₀H, hh₀_ne⟩ : ∃ h₀ ∈ H, h₀ ≠ 1 := by
    by_contra hall; push Not at hall
    exact hbot (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
  let eι : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hι
  let P := MvPolynomial (Fin 2) K
  let F := FractionRing P
  let reι : FractionRing (MvPolynomial ι K) ≃ₐ[K] F :=
    IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K eι)
  let e' : L ≃ₐ[K] F := e.trans reι
  let swapP : P ≃ₐ[K] P := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  let swapF : F ≃ₐ[K] F := IsFractionRing.algEquivOfAlgEquiv swapP
  have hperm2 : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  have hconj : ∀ (σ : Equiv.Perm ι) (x : L),
      e' (((AlgEquiv.autCongr e).symm
        (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ))) x) =
      IsFractionRing.algEquivOfAlgEquiv
        (MvPolynomial.renameEquiv K (eι.symm.trans (σ.trans eι))) (e' x) := by
    intro σ x
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (MvPolynomial ι K) (e x)
    have hre : ∀ p : MvPolynomial ι K,
        reι (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ)
            (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p)) =
        IsFractionRing.algEquivOfAlgEquiv
          (MvPolynomial.renameEquiv K (eι.symm.trans (σ.trans eι)))
          (reι (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p)) := fun p => by
      dsimp only [reι]
      simp only [IsFractionRing.algEquivOfAlgEquiv_algebraMap, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_rename]
      have hfn : (⇑eι ∘ ⇑σ) = (⇑(eι.symm.trans (σ.trans eι)) ∘ ⇑eι) := by
        funext i
        change eι (σ i) = eι (σ (eι.symm (eι i)))
        rw [eι.symm_apply_apply]
      rw [hfn]
    have hsimp : e' (((AlgEquiv.autCongr e).symm
        (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ))) x) =
        reι (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ) (e x)) := by
      dsimp only [e']
      change reι (e (e.symm (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ) (e x)))) = _
      rw [e.apply_symm_apply]
    rw [hsimp, show e' x = reι (e x) from rfl, ← hab,
      map_div₀, map_div₀, map_div₀, map_div₀, hre a, hre b]
  have hact_cases : ∀ h ∈ H, (∀ x : L, e' (h x) = e' x) ∨ (∀ x : L, e' (h x) = swapF (e' x)) := by
    intro h hh
    obtain ⟨σ, rfl⟩ := hH h hh
    rcases hperm2 (eι.symm.trans (σ.trans eι)) with h1 | hsw
    · left; intro x
      rw [hconj σ x, h1]
      change IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K (Equiv.refl (Fin 2)))
          (e' x) = e' x
      obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective P (e' x)
      rw [← hab, map_div₀, IsFractionRing.algEquivOfAlgEquiv_algebraMap,
        IsFractionRing.algEquivOfAlgEquiv_algebraMap, MvPolynomial.renameEquiv_refl]
      rfl
    · right; intro x
      rw [hconj σ x, hsw]
  have hh₀_swap : ∀ x : L, e' (h₀ x) = swapF (e' x) := by
    rcases hact_cases h₀ hh₀H with hid | hsw
    · exfalso; exact hh₀_ne (AlgEquiv.ext fun x => e'.injective (hid x))
    · exact hsw
  have hmem_iff : ∀ x : L, x ∈ IntermediateField.fixedField H ↔ swapF (e' x) = e' x := by
    intro x
    rw [IntermediateField.mem_fixedField_iff]
    constructor
    · intro hx; rw [← hh₀_swap x, hx h₀ hh₀H]
    · intro hfx h hh
      rcases hact_cases h hh with hid | hsw
      · exact e'.injective (hid x)
      · exact e'.injective ((hsw x).trans hfx)
  let g : P →ₐ[K] F := (IsScalarTower.toAlgHom K P F).comp (npPhi K)
  have hg_inj : Function.Injective g :=
    (IsFractionRing.injective P F).comp (np_phi_injective K)
  let Ψ : F →ₐ[K] F := IsFractionRing.liftAlgHom hg_inj
  have hΨ_alg : ∀ p : P, Ψ (algebraMap P F p) = algebraMap P F (npPhi K p) := fun p => by
    dsimp only [Ψ]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hΨ_fixed : ∀ z : F, swapF (Ψ z) = Ψ z := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective P z
    rw [map_div₀, map_div₀, hΨ_alg, hΨ_alg]
    dsimp only [swapF]
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    dsimp only [swapP]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply,
      np_swap_phi, np_swap_phi]
  have hswapP_inv : ∀ p : P, swapP (swapP p) = p := fun p => by
    dsimp only [swapP]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename,
      show (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id by
        funext i; fin_cases i <;> decide,
      MvPolynomial.rename_id_apply]
  have hΨ_surj : ∀ z : F, swapF z = z → ∃ w : F, Ψ w = z := by
    intro z hz
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective P z
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hsb_ne : swapP b ≠ 0 := fun h =>
      hb_ne (swapP.injective (h.trans (map_zero swapP).symm))
    have hfb_ne : algebraMap P F b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr hb_ne
    have hfsb_ne : algebraMap P F (swapP b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr hsb_ne
    have hdiv_eq : algebraMap P F (swapP a) / algebraMap P F (swapP b) =
        algebraMap P F a / algebraMap P F b := by
      simpa [swapF, map_div₀, IsFractionRing.algEquivOfAlgEquiv_algebraMap] using hz
    have hcrossF : algebraMap P F (swapP a) * algebraMap P F b =
        algebraMap P F a * algebraMap P F (swapP b) :=
      (div_eq_div_iff hfsb_ne hfb_ne).mp hdiv_eq
    have hcross : swapP a * b = a * swapP b :=
      IsFractionRing.injective P F (by simpa [map_mul] using hcrossF)
    have ha'_sym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (a * swapP b) = a * swapP b := by
      change swapP (a * swapP b) = a * swapP b
      rw [map_mul, hswapP_inv, hcross]
    have hb'_sym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (b * swapP b) = b * swapP b := by
      change swapP (b * swapP b) = b * swapP b
      rw [map_mul, hswapP_inv, mul_comm]
    obtain ⟨u, hu⟩ := np_phi_surj_symm K (a * swapP b) ha'_sym
    obtain ⟨v, hv⟩ := np_phi_surj_symm K (b * swapP b) hb'_sym
    refine ⟨algebraMap P F u / algebraMap P F v, ?_⟩
    rw [map_div₀, hΨ_alg, hΨ_alg, hu, hv, map_mul, map_mul, mul_div_mul_right _ _ hfsb_ne]
  let Θ : F →ₐ[K] IntermediateField.fixedField H :=
    { toFun := fun z => ⟨e'.symm (Ψ z), (hmem_iff _).mpr (by rw [e'.apply_symm_apply]; exact hΨ_fixed z)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (by
        change e'.symm (Ψ (algebraMap K F r)) = algebraMap K L r
        rw [Ψ.commutes, e'.symm.commutes]) }
  have hΘ_bij : Function.Bijective Θ := by
    constructor
    · intro x y h
      exact Ψ.toRingHom.injective (e'.symm.injective (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := hΨ_surj (e' x) ((hmem_iff x).mp hx)
      exact ⟨w, Subtype.ext (by change e'.symm (Ψ w) = x; rw [hw, e'.symm_apply_apply])⟩
  exact ⟨Fin 2, ⟨Nonempty.intro (AlgEquiv.ofBijective Θ hΘ_bij).symm⟩⟩

end OpenProofs.NoetherProblem
