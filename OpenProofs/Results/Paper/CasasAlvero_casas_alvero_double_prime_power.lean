import FormalConjectures.Paper.CasasAlvero

/-!
# `CasasAlvero.casas_alvero.double_prime_power`

Upstream: `CasasAlvero.casas_alvero.double_prime_power` (category research solved), `FormalConjectures/Paper/CasasAlvero.lean` line 146.

Proof idea: Following Graf von Bothmer, Labs, Schicho, and van de Woestijne (2007), pass to the
algebraic closure `L` of `K` (descending the root back via `-P.nextCoeff / P.natDegree`). If `P`
has two distinct roots in `L`, extend the ideal `(p)` of `ℤ ⊆ L` to a valuation subring `V` of `L`
whose residue field `F` has characteristic `p`. Pick roots `α, β` maximizing `V.valuation (β - α)`
and normalize `P` by the affine change of variables sending `0 ↦ α` and `1 ↦ β` to obtain a monic
polynomial `Q_V ∈ V[X]` of degree `2 * p ^ k` with roots `0` and `1` that shares a root in `V` with
each of its Hasse derivatives of order `< 2 * p ^ k`. Reducing into `F[X]` yields a monic
polynomial `Q̄` of degree `2 * p ^ k` with `Q̄(0) = Q̄(1) = 0`. In characteristic `p`, Frobenius gives
`(X + 1) ^ (2 * p ^ k) = X ^ (2 * p ^ k) + 2 * X ^ (p ^ k) + 1`, so `((2 * p ^ k).choose i : F)`
vanishes for all `0 < i < 2 * p ^ k` except `i = p ^ k` (where it equals `2`), and
`((p ^ k).choose i : F) = 0` for `0 < i < p ^ k`. Downward induction first on `p ^ k < i < 2 * p ^ k`
and then on `1 ≤ i < p ^ k` forces `Q̄.hasseDeriv i = C (Q̄.coeff i)` and hence `Q̄.coeff i = 0`,
leaving `Q̄ = X ^ (2 * p ^ k) - X ^ (p ^ k)` from `Q̄(1) = 0`. Then
`Q̄.hasseDeriv (p ^ k) = 2 * X ^ (p ^ k) - 1`, which cannot share a root with `Q̄` because
`r ^ (p ^ k) ∈ {0, 1}` gives `2 * r ^ (p ^ k) - 1 ∈ {-1, 1}`.
-/

open Polynomial
open CasasAlvero

namespace OpenProofs.CasasAlvero

universe u

private lemma eval_hasseDeriv_comp_affine_double {R : Type*} [CommRing R]
    (P : R[X]) (c a x : R) (n : ℕ) :
    (hasseDeriv n (P.comp (C c * X + C a))).eval x =
      c ^ n * (hasseDeriv n P).eval (c * x + a) := by
  rw [← taylor_coeff, taylor_apply, comp_assoc]
  have hlin : (C c * X + C a).comp (X + C x) = (X + C (c * x + a)).comp (C c * X) := by
    simp only [add_comp, mul_comp, C_comp, X_comp, mul_add, C_add, C_mul]
    ring
  rw [hlin, ← comp_assoc, ← taylor_apply, comp_C_mul_X_coeff, taylor_coeff, mul_comm]

private lemma exists_valuationSubring_prime_nonunit_double {L : Type*} [Field L] [CharZero L]
    {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring L, (p : IsLocalRing.ResidueField V) = 0 := by
  let A : Subring L := (Int.castRingHom L).range
  let pA : A := ⟨(p : L), (p : ℤ), by simp⟩
  let I : Ideal A := Ideal.span {pA}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop.symm ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨z, hz⟩ := a.2
    have hval : (1 : L) = (p : L) * (z : L) := by
      have h := congr_arg Subtype.val ha
      simpa [pA, ← hz] using h
    have hint : (1 : ℤ) = (p : ℤ) * z := by
      apply Int.cast_injective (α := L)
      simpa using hval
    have hdvd : (p : ℤ) ∣ (1 : ℕ) := ⟨z, by simpa using hint⟩
    have hdvd_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
    exact hp.not_dvd_one hdvd_nat
  obtain ⟨V, _, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, ?_⟩
  have hp_nonunit : (p : L) ∈ V.nonunits := hsub ⟨pA, Ideal.subset_span rfl, rfl⟩
  have hp_lt : V.valuation ((p : V) : L) < 1 := by
    simpa [V.mem_nonunits_iff] using hp_nonunit
  have hp_max : (p : V) ∈ IsLocalRing.maximalIdeal V :=
    (V.valuation_lt_one_iff (p : V)).mpr hp_lt
  rw [← map_natCast (IsLocalRing.residue V) p, IsLocalRing.residue_eq_zero_iff]
  exact hp_max

private lemma double_prime_power_residue_contradiction {F : Type*} [Field F]
    {p k : ℕ} (hp : p.Prime) (hchar : (p : F) = 0)
    {Q : F[X]} (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = 2 * p ^ k)
    (hQ0 : Q.eval 0 = 0) (hQ1 : Q.eval 1 = 0)
    (hQ_deriv : ∀ i < 2 * p ^ k, ∃ r : F, Q.eval r = 0 ∧ (Q.hasseDeriv i).eval r = 0) :
    False := by
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
  have : Fact p.Prime := ⟨hp⟩
  set N := p ^ k with hN_def
  have hN : 0 < N := pow_pos hp.pos k
  have hpoly2 : (X + 1 : F[X]) ^ (2 * N) = X ^ (2 * N) + C 2 * X ^ N + 1 := by
    calc
      (X + 1 : F[X]) ^ (2 * N) = ((X + 1 : F[X]) ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
      _ = (X ^ N + 1) ^ 2 := by rw [hN_def, add_pow_char_pow (R := F[X]) (p := p), one_pow]
      _ = (X ^ N) ^ 2 + C 2 * X ^ N + 1 := by simp only [map_ofNat]; ring
      _ = X ^ (2 * N) + C 2 * X ^ N + 1 := by rw [← pow_mul, mul_comm]
  have hchoose_2N : ∀ i, ((2 * N).choose i : F) =
      (if i = 2 * N then 1 else 0) + (if i = N then 2 else 0) + (if i = 0 then 1 else 0) := by
    intro i
    rw [← Polynomial.coeff_X_add_one_pow F (2 * N) i, hpoly2]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_one]
  have hchoose_2N_zero : ∀ i, 0 < i → i < 2 * N → i ≠ N → ((2 * N).choose i : F) = 0 := by
    intro i hi0 hi2N hiN
    rw [hchoose_2N i, if_neg hi2N.ne, if_neg hiN, if_neg hi0.ne']
    ring
  have hchoose_2N_mid : ((2 * N).choose N : F) = 2 := by
    rw [hchoose_2N N, if_neg (by omega), if_pos rfl, if_neg hN.ne']
    ring
  have hchoose_N_zero : ∀ i, 0 < i → i < N → (N.choose i : F) = 0 := by
    intro i hi0 hiN
    obtain ⟨q, hq⟩ := hp.dvd_choose_pow (n := k) (k := i) hi0.ne' hiN.ne
    rw [hN_def, hq, Nat.cast_mul, hchar, zero_mul]
  have hcoeff_hi : ∀ m : ℕ, 1 ≤ m → m < N → Q.coeff (2 * N - m) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hmN
      set i := 2 * N - m
      have hi_gt : N < i := by omega
      have hi_lt : i < 2 * N := by omega
      have hderiv_const : Q.hasseDeriv i = C (Q.coeff i) := by
        ext t
        rw [hasseDeriv_coeff, coeff_C]
        by_cases ht : t = 0
        · subst ht
          simp
        · rw [if_neg ht]
          rcases lt_trichotomy (t + i) (2 * N) with hlt | heq | hgt
          · have h0 := ih (2 * N - (t + i)) (by omega) (by omega) (by omega)
            have hsub : 2 * N - (2 * N - (t + i)) = t + i := by omega
            rw [hsub] at h0
            rw [h0, mul_zero]
          · rw [heq, hchoose_2N_zero i (by omega) hi_lt (by omega), zero_mul]
          · rw [coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt), mul_zero]
      obtain ⟨r, _, hr⟩ := hQ_deriv i hi_lt
      rw [hderiv_const, eval_C] at hr
      exact hr
  have hcoeff_lo : ∀ m : ℕ, 1 ≤ m → m < N → Q.coeff (N - m) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hmN
      set i := N - m
      have hi_pos : 0 < i := by omega
      have hi_lt : i < N := by omega
      have hderiv_const : Q.hasseDeriv i = C (Q.coeff i) := by
        ext t
        rw [hasseDeriv_coeff, coeff_C]
        by_cases ht : t = 0
        · subst ht
          simp
        · rw [if_neg ht]
          rcases lt_trichotomy (t + i) N with hltN | heqN | hgtN
          · have h0 := ih (N - (t + i)) (by omega) (by omega) (by omega)
            have hsub : N - (N - (t + i)) = t + i := by omega
            rw [hsub] at h0
            rw [h0, mul_zero]
          · rw [heqN, hchoose_N_zero i hi_pos hi_lt, zero_mul]
          · rcases lt_trichotomy (t + i) (2 * N) with hlt2N | heq2N | hgt2N
            · have h0 := hcoeff_hi (2 * N - (t + i)) (by omega) (by omega)
              have hsub : 2 * N - (2 * N - (t + i)) = t + i := by omega
              rw [hsub] at h0
              rw [h0, mul_zero]
            · rw [heq2N, hchoose_2N_zero i hi_pos (by omega) hi_lt.ne, zero_mul]
            · rw [coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt2N), mul_zero]
      obtain ⟨r, _, hr⟩ := hQ_deriv i (by omega)
      rw [hderiv_const, eval_C] at hr
      exact hr
  set c := Q.coeff N
  have hQ_eq_c : Q = X ^ (2 * N) + C c * X ^ N := by
    ext n
    rw [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
    rcases lt_trichotomy n N with hltN | rfl | hgtN
    · rw [if_neg (by omega), if_neg hltN.ne, add_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [coeff_zero_eq_eval_zero, hQ0]
      · have h0 := hcoeff_lo (N - n) (by omega) (by omega)
        have hsub : N - (N - n) = n := by omega
        rwa [hsub] at h0
    · rw [if_neg (by omega), if_pos rfl, zero_add]
    · rcases lt_trichotomy n (2 * N) with hlt2N | rfl | hgt2N
      · rw [if_neg hlt2N.ne, if_neg hgtN.ne', add_zero]
        have h0 := hcoeff_hi (2 * N - n) (by omega) (by omega)
        have hsub : 2 * N - (2 * N - n) = n := by omega
        rwa [hsub] at h0
      · rw [if_pos rfl, if_neg (by omega), add_zero, ← hQ_deg, coeff_natDegree,
          hQ_monic.leadingCoeff]
      · rw [if_neg hgt2N.ne', if_neg (by omega), add_zero,
          coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt2N)]
  have hc : c = -1 := by
    have h1 : Q.eval 1 = 1 + c := by
      rw [hQ_eq_c]
      simp
    have h0 : 1 + c = 0 := h1.symm.trans hQ1
    exact eq_neg_of_add_eq_zero_right h0
  have hQ_eq : Q = X ^ (2 * N) - X ^ N := by
    rw [hQ_eq_c, hc, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  have hderiv_N : Q.hasseDeriv N = C 2 * X ^ N - 1 := by
    ext t
    rw [hasseDeriv_coeff, coeff_sub, coeff_C_mul_X_pow, coeff_one]
    by_cases ht0 : t = 0
    · subst ht0
      rw [zero_add, Nat.choose_self, Nat.cast_one, one_mul, show Q.coeff N = -1 from hc,
        if_neg hN.ne, if_pos rfl, zero_sub]
    · by_cases htN : t = N
      · subst htN
        have h2N : N + N = 2 * N := by omega
        rw [h2N, hchoose_2N_mid, ← hQ_deg, coeff_natDegree, hQ_monic.leadingCoeff, mul_one,
          if_pos rfl, if_neg hN.ne', sub_zero]
      · have hq0 : Q.coeff (t + N) = 0 := by
          rw [hQ_eq, coeff_sub, coeff_X_pow, coeff_X_pow, if_neg (by omega), if_neg (by omega),
            sub_zero]
        rw [hq0, mul_zero, if_neg htN, if_neg ht0, sub_zero]
  obtain ⟨r, hr0, hrN⟩ := hQ_deriv N (by omega)
  rw [hQ_eq, eval_sub, eval_pow, eval_pow, eval_X] at hr0
  rw [hderiv_N, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hrN
  have hpow2 : r ^ (2 * N) = (r ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hpow2] at hr0
  have hfac : r ^ N * (r ^ N - 1) = 0 := by
    linear_combination hr0
  rcases mul_eq_zero.mp hfac with hr_zero | hr_one
  · rw [hr_zero, mul_zero, zero_sub] at hrN
    exact neg_ne_zero.mpr one_ne_zero hrN
  · have hr1 : r ^ N = 1 := sub_eq_zero.mp hr_one
    rw [hr1] at hrN
    have h10 : (1 : F) = 0 := by linear_combination hrN
    exact one_ne_zero h10

private lemma casas_alvero_double_prime_power_algClosed {L : Type*} [Field L] [CharZero L]
    [IsAlgClosed L] (P : L[X]) (hP : P.Monic) (p k : ℕ) (hp : p.Prime)
    (hd : P.natDegree = 2 * p ^ k) (hca : HasCasasAlveroPropᵣ P) :
    ∃ α : L, P = (X - C α) ^ P.natDegree := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = 2 * p ^ k := by
    rw [← hsplit.natDegree_eq_card_roots, hd]
  have hroots_ne : P.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    have hpos : 0 < 2 * p ^ k := mul_pos two_pos (pow_pos hp.pos k)
    exact hpos.ne' hcard.symm
  obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  by_cases hall : ∀ r ∈ P.roots, r = α₀
  · refine ⟨α₀, ?_⟩
    have hrep : P.roots = Multiset.replicate P.roots.card α₀ :=
      Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    conv_lhs =>
      rw [hsplit.eq_prod_roots_of_monic hP, hrep, Multiset.map_replicate,
        Multiset.prod_replicate]
    rw [hsplit.natDegree_eq_card_roots]
  · exfalso
    push Not at hall
    obtain ⟨β₀, hβ₀, hβ₀_ne⟩ := hall
    obtain ⟨V, hpF⟩ := exists_valuationSubring_prime_nonunit_double (L := L) hp
    classical
    let S : Finset (L × L) := P.roots.toFinset ×ˢ P.roots.toFinset
    have hS_ne : S.Nonempty :=
      ⟨(α₀, β₀), Finset.mem_product.mpr
        ⟨Multiset.mem_toFinset.mpr hα₀, Multiset.mem_toFinset.mpr hβ₀⟩⟩
    obtain ⟨⟨α, β⟩, hαβ_mem, hαβ_max⟩ :=
      S.exists_max_image (fun x : L × L => V.valuation (x.2 - x.1)) hS_ne
    have hα : α ∈ P.roots := Multiset.mem_toFinset.mp (Finset.mem_product.mp hαβ_mem).1
    have hβ : β ∈ P.roots := Multiset.mem_toFinset.mp (Finset.mem_product.mp hαβ_mem).2
    set c : L := β - α
    have hc : c ≠ 0 := by
      intro hc0
      have hle : V.valuation (β₀ - α₀) ≤ V.valuation c :=
        hαβ_max (α₀, β₀) (Finset.mem_product.mpr
          ⟨Multiset.mem_toFinset.mpr hα₀, Multiset.mem_toFinset.mpr hβ₀⟩)
      rw [hc0, map_zero, le_zero_iff, Valuation.zero_iff] at hle
      exact hβ₀_ne (sub_eq_zero.mp hle)
    have hmemV : ∀ r ∈ P.roots, (r - α) / c ∈ V := by
      intro r hr
      have hle : V.valuation (r - α) ≤ V.valuation c :=
        hαβ_max (α, r) (Finset.mem_product.mpr
          ⟨Multiset.mem_toFinset.mpr hα, Multiset.mem_toFinset.mpr hr⟩)
      obtain ⟨a, ha⟩ := (V.valuation_le_iff (r - α) c).mp hle
      have heq : (r - α) / c = (a : L) := by
        rw [div_eq_iff hc, ha]
      rw [heq]
      exact a.2
    let Q_V : V[X] :=
      (P.roots.attach.map fun r => X - C (⟨(r.1 - α) / c, hmemV r.1 r.2⟩ : V)).prod
    have hQV_monic : Q_V.Monic :=
      monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    set Q : L[X] := C (c⁻¹ ^ P.natDegree) * P.comp (C c * X + C α) with hQ_def
    have hQV_map : Q_V.map V.subtype = Q := by
      have h1 : Q_V.map V.subtype = (P.roots.map fun r => X - C ((r - α) / c)).prod := by
        dsimp only [Q_V]
        rw [Polynomial.map_multiset_prod, Multiset.map_map]
        have hfun : (Polynomial.map V.subtype ∘ fun r : { r // r ∈ P.roots } =>
            X - C (⟨(r.1 - α) / c, hmemV r.1 r.2⟩ : V)) =
            (fun r : { r // r ∈ P.roots } => X - C ((r.1 - α) / c)) := by
          ext r
          simp
        rw [hfun]
        conv_rhs => rw [← Multiset.attach_map_val P.roots]
        rw [Multiset.map_map]
        rfl
      have h2 : P.comp (C c * X + C α) =
          C (c ^ P.natDegree) * (P.roots.map fun r => X - C ((r - α) / c)).prod := by
        conv_lhs => rw [hsplit.eq_prod_roots_of_monic hP]
        rw [Polynomial.multiset_prod_comp, Multiset.map_map]
        have hfac : ∀ r : L,
            (X - C r).comp (C c * X + C α) = C c * (X - C ((r - α) / c)) := by
          intro r
          simp only [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hc, C_sub]
          ring
        simp_rw [Function.comp_apply, hfac]
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow,
          ← hsplit.natDegree_eq_card_roots]
      rw [h1, hQ_def, h2, ← mul_assoc, ← C_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, C_1,
        one_mul]
    have hQV_deg : Q_V.natDegree = 2 * p ^ k := by
      have hdeg1 : (Q_V.map V.subtype).natDegree = Q_V.natDegree :=
        hQV_monic.natDegree_map V.subtype
      rw [← hdeg1, hQV_map, hQ_def]
      have hne_c : c⁻¹ ^ P.natDegree ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
      rw [natDegree_C_mul hne_c, natDegree_comp, natDegree_linear hc, mul_one, hd]
    have hPα : P.eval α = 0 := (mem_roots hP.ne_zero).mp hα
    have hPβ : P.eval β = 0 := (mem_roots hP.ne_zero).mp hβ
    have hQV0 : Q_V.eval 0 = 0 := by
      apply V.subtype_injective
      rw [map_zero, ← eval_map_apply, map_zero, hQV_map, hQ_def, eval_mul, eval_C, eval_comp,
        eval_add, eval_mul, eval_C, eval_X, eval_C, mul_zero, zero_add, hPα, mul_zero]
    have hQV1 : Q_V.eval 1 = 0 := by
      apply V.subtype_injective
      rw [map_zero, ← eval_map_apply, map_one, hQV_map, hQ_def, eval_mul, eval_C, eval_comp,
        eval_add, eval_mul, eval_C, eval_X, eval_C, mul_one,
        show c + α = β by dsimp only [c]; ring, hPβ, mul_zero]
    have hQV_deriv : ∀ i < 2 * p ^ k, ∃ v : V, Q_V.eval v = 0 ∧ (Q_V.hasseDeriv i).eval v = 0 := by
      intro i hi
      have hi' : i ∈ Finset.range P.natDegree := Finset.mem_range.mpr (hd.symm ▸ hi)
      obtain ⟨γ, hγ_root, hγ_deriv⟩ := hca i hi'
      have hγ_mem : γ ∈ P.roots := (mem_roots hP.ne_zero).mpr hγ_root
      refine ⟨⟨(γ - α) / c, hmemV γ hγ_mem⟩, ?_, ?_⟩
      · apply V.subtype_injective
        rw [map_zero, ← eval_map_apply, hQV_map, hQ_def, eval_mul, eval_C, eval_comp,
          eval_add, eval_mul, eval_C, eval_X, eval_C]
        simp only [ValuationSubring.coe_subtype, mul_div_cancel₀ _ hc, sub_add_cancel,
          IsRoot.def.mp hγ_root, mul_zero]
      · apply V.subtype_injective
        rw [map_zero, ← eval_map_apply, ← hasseDeriv_map, hQV_map, hQ_def, ← smul_eq_C_mul,
          LinearMap.map_smul, eval_smul, eval_hasseDeriv_comp_affine_double]
        simp only [ValuationSubring.coe_subtype, mul_div_cancel₀ _ hc, sub_add_cancel,
          IsRoot.def.mp hγ_deriv, mul_zero, smul_zero]
    let π := IsLocalRing.residue V
    refine double_prime_power_residue_contradiction hp hpF (hQV_monic.map π)
      (by rw [hQV_monic.natDegree_map π, hQV_deg]) ?_ ?_ ?_
    · rw [← map_zero π, eval_map_apply, hQV0, map_zero]
    · rw [← map_one π, eval_map_apply, hQV1, map_zero]
    · intro i hi
      obtain ⟨v, hv0, hvi⟩ := hQV_deriv i hi
      refine ⟨π v, ?_, ?_⟩
      · rw [eval_map_apply, hv0, map_zero]
      · rw [hasseDeriv_map, eval_map_apply, hvi, map_zero]

theorem casas_alvero.double_prime_power {K : Type u} [Field K] [CharZero K] (P : K[X])
    (hP : Monic P) (p k : ℕ) (hp : p.Prime) (hd : P.natDegree = 2 * p ^ k)
    (hP' : HasCasasAlveroProp P) : ∃ α : K, P = (X - C α) ^ P.natDegree := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hPL_monic : (P.map (algebraMap K L)).Monic := hP.map (algebraMap K L)
  have hPL_deg : (P.map (algebraMap K L)).natDegree = 2 * p ^ k := by
    rw [natDegree_map, hd]
  have hPL_ca : HasCasasAlveroPropᵣ (P.map (algebraMap K L)) :=
    hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hP')
  obtain ⟨α, eq⟩ :=
    casas_alvero_double_prime_power_algClosed (P.map (algebraMap K L)) hPL_monic p k hp hPL_deg
      hPL_ca
  have h0 : P.natDegree ≠ 0 := by
    rw [hd]
    exact (mul_pos two_pos (pow_pos hp.pos k)).ne'
  let α' := -P.nextCoeff / P.natDegree
  have hα' : algebraMap K L α' = α := by
    simp_rw [α', div_eq_inv_mul, map_mul, map_neg, ← nextCoeff_map (algebraMap K L).injective,
      congr_arg nextCoeff eq, (monic_X_sub_C α).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul,
      mul_neg _ α, neg_neg, ← mul_assoc, natDegree_map, map_inv₀, map_natCast]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0), one_mul]
  refine ⟨α', ?_⟩
  apply map_injective _ (algebraMap K L).injective
  simpa [hα'] using eq

end OpenProofs.CasasAlvero
