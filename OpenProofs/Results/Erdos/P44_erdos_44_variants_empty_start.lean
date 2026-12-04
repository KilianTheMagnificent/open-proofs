import FormalConjectures.ErdosProblems.«44»
import OpenProofs.Lib.PrimeNumberTheorem

/-!
# `Erdos44.erdos_44.variants.empty_start`

Upstream: `Erdos44.erdos_44.variants.empty_start` (category research solved), `FormalConjectures/ErdosProblems/44.lean` line 106.
Proof idea: General Bose–Chowla construction over `GaloisField p r` (`p` prime, `r ≥ 2`, reused
by `Erdos241`): pick a generator `u` of `(GaloisField p r)ˣ` (`θ = u.val`, `orderOf u = p^r - 1`,
`deg(minpoly (ZMod p) θ) = r`), and for each `c : ZMod p` choose `a c ∈ {1, ..., p^r - 1}` with
`θ ^ (a c) = θ + c`. The image `A` has size `p` and unique `r`-fold multiset sums, because equal
sums yield two monic degree-`r` polynomials `∏ (X + c_i)` agreeing at `θ`, whose difference has
degree `< r = deg(minpoly θ)` and hence vanishes identically. Combining `r = 2` with primes in
`[(1 - δ) √M, √M]` deduced from `OpenProofs.Lib.PrimeNumberTheorem.tendsto_psi_div_self` and
`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log` produces a Sidon subset of `{1, ..., M}` of size
at least `(1 - ε) √M` for all sufficiently large `M`.
-/

open Function Set Finset
open Erdos44

namespace OpenProofs.Erdos44

/-- Bose–Chowla (1962): for any prime `p` and `r ≥ 2`, there exists `A ⊆ {1, ..., p^r - 1}`
of cardinality `p` whose `r`-element multisets all have distinct sums. -/
theorem boseChowla_exists {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ r - 1) ∧ A.card = p ∧
      ∀ m₁ m₂ : Multiset ℕ, m₁.card = r → m₂.card = r →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hr0 : r ≠ 0 := by omega
  have : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcardK : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p r hr0
  let eu : (GaloisField p r)ˣ ≃ {x : GaloisField p r // x ≠ 0} :=
    { toFun := fun x => ⟨x.val, x.ne_zero⟩
      invFun := fun x => Units.mk0 x.1 x.2
      left_inv := fun x => Units.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  have hcardU : Fintype.card (GaloisField p r)ˣ = p ^ r - 1 := by
    rw [Fintype.card_congr eu, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardK]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField p r)ˣ)
  have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun x _ => hu x
  have heq_sub : Subgroup.zpowers u ≃ (GaloisField p r)ˣ :=
    (Equiv.setCongr (congrArg SetLike.coe htop)).trans Subgroup.topEquiv.toEquiv
  have hord : orderOf u = p ^ r - 1 := by
    rw [← Fintype.card_zpowers, Fintype.card_congr heq_sub, hcardU]
  have hp2 : 2 ≤ p := hp.two_le
  have hq_gt : p < p ^ r := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hord_pos : 0 < p ^ r - 1 := by omega
  let θ : GaloisField p r := u.val
  have hpow_nat : ∀ y : (GaloisField p r)ˣ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ^ r - 1 ∧ u ^ k = y := by
    intro y
    obtain ⟨k, hk⟩ := hu y
    let M : ℕ := p ^ r - 1
    let rem : ℕ := (k % (M : ℤ)).toNat
    have hrem_nn : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by omega)
    have hrem_lt : rem < M := by
      have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < M)
      omega
    have hrem_eq : (rem : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg hrem_nn
    have hdvd : (orderOf u : ℤ) ∣ k - (rem : ℤ) := by
      rw [hord]
      refine ⟨k / (M : ℤ), ?_⟩
      linarith [Int.mul_ediv_add_emod k (M : ℤ)]
    have h1 : u ^ (k - (rem : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.mp hdvd
    have hur : u ^ rem = y := by
      have hmul := congrArg (· * u ^ (rem : ℤ)) h1
      rw [← zpow_add, sub_add_cancel, one_mul, zpow_natCast] at hmul
      exact hmul.symm.trans hk
    rcases Nat.eq_zero_or_pos rem with hr0' | hrpos
    · refine ⟨M, by omega, le_rfl, ?_⟩
      rw [show M = orderOf u from hord.symm, pow_orderOf_eq_one]
      rw [hr0', pow_zero] at hur; exact hur
    · exact ⟨rem, hrpos, by omega, hur⟩
  have hadd_ne : ∀ c : ZMod p, θ + algebraMap (ZMod p) (GaloisField p r) c ≠ 0 := by
    intro c hc
    have hθ_eq : θ = algebraMap (ZMod p) (GaloisField p r) (-c) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left hc
    have hθp : θ ^ p = θ := by
      rw [hθ_eq, ← map_pow, ZMod.pow_card]
    have hup : u ^ p = u := Units.ext (by simpa [θ] using hθp)
    have hup1 : u ^ (p - 1) = 1 := by
      apply mul_right_cancel (b := u)
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, hup, one_mul]
    have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hup1
    have hle : p ^ r - 1 ≤ p - 1 := hord ▸ Nat.le_of_dvd (by omega) hdvd
    omega
  have htopF : IntermediateField.adjoin (ZMod p) ({θ} : Set (GaloisField p r)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · obtain ⟨k, _, _, huk⟩ := hpow_nat (Units.mk0 x hx)
      have hxk : θ ^ k = x := congrArg Units.val huk
      rw [← hxk]
      exact pow_mem (IntermediateField.subset_adjoin (ZMod p) {θ} (Set.mem_singleton θ)) k
  have hmin_deg : (minpoly (ZMod p) θ).natDegree = r := by
    have h1 : Module.finrank (ZMod p)
        (IntermediateField.adjoin (ZMod p) ({θ} : Set (GaloisField p r))) =
        (minpoly (ZMod p) θ).natDegree :=
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ)
    have h2 : Module.finrank (ZMod p)
        (IntermediateField.adjoin (ZMod p) ({θ} : Set (GaloisField p r))) =
        Module.finrank (ZMod p) (GaloisField p r) :=
      LinearEquiv.finrank_eq
        ((IntermediateField.equivOfEq htopF).trans IntermediateField.topEquiv).toLinearEquiv
    rw [← h1, h2, GaloisField.finrank p hr0]
  have ha_ex : ∀ c : ZMod p, ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ^ r - 1 ∧
      θ ^ k = θ + algebraMap (ZMod p) (GaloisField p r) c := fun c => by
    obtain ⟨k, h1, h2, huk⟩ := hpow_nat (Units.mk0 _ (hadd_ne c))
    exact ⟨k, h1, h2, congrArg Units.val huk⟩
  let a : ZMod p → ℕ := fun c => (ha_ex c).choose
  have ha_lo : ∀ c, 1 ≤ a c := fun c => (ha_ex c).choose_spec.1
  have ha_hi : ∀ c, a c ≤ p ^ r - 1 := fun c => (ha_ex c).choose_spec.2.1
  have ha_pow : ∀ c, θ ^ a c = θ + algebraMap (ZMod p) (GaloisField p r) c :=
    fun c => (ha_ex c).choose_spec.2.2
  have ha_inj : Function.Injective a := by
    intro c₁ c₂ heq
    have h1 := (ha_pow c₁).symm.trans ((congrArg (θ ^ ·) heq).trans (ha_pow c₂))
    exact (algebraMap (ZMod p) (GaloisField p r)).injective (add_left_cancel h1)
  let A : Finset ℕ := (Finset.univ : Finset (ZMod p)).image a
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨ha_lo c, ha_hi c⟩
  · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, ZMod.card p]
  · intro m₁ m₂ hm₁ hm₂ hsub₁ hsub₂ hsum
    let inv : ℕ → ZMod p := fun x => if h : ∃ c : ZMod p, a c = x then h.choose else 0
    have hinv_a : ∀ x ∈ A, a (inv x) = x := fun x hx => by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      have hex : ∃ c' : ZMod p, a c' = a c := ⟨c, rfl⟩
      simp only [inv, dif_pos hex]
      exact hex.choose_spec
    have hmap_id : ∀ m : Multiset ℕ, (∀ x ∈ m, x ∈ A) → (m.map inv).map a = m := fun m hm => by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun x hx => hinv_a x (hm x hx)).trans (Multiset.map_id m)
    let polyOf : Multiset (ZMod p) → Polynomial (ZMod p) :=
      fun s => (s.map fun c => Polynomial.X - Polynomial.C (-c)).prod
    have hmon : ∀ s : Multiset (ZMod p), (polyOf s).Monic := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp [polyOf]
      | cons c t ih =>
        simp only [polyOf, Multiset.map_cons, Multiset.prod_cons]
        exact (Polynomial.monic_X_sub_C (-c)).mul ih
    have hdeg : ∀ s : Multiset (ZMod p), (polyOf s).natDegree = s.card := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp [polyOf]
      | cons c t ih =>
        simp only [polyOf, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        rw [(Polynomial.monic_X_sub_C (-c)).natDegree_mul (hmon t),
          Polynomial.natDegree_X_sub_C, ih]; omega
    have haeval : ∀ s : Multiset (ZMod p), Polynomial.aeval θ (polyOf s) = θ ^ (s.map a).sum :=
      fun s => by
        induction s using Multiset.induction_on with
        | empty => simp [polyOf]
        | cons c t ih =>
          rw [show polyOf (c ::ₘ t) = (Polynomial.X - Polynomial.C (-c)) * polyOf t by
                simp [polyOf],
            map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_neg, sub_neg_eq_add,
            ← ha_pow c, ih, Multiset.map_cons, Multiset.sum_cons, pow_add]
    have hroots : ∀ s : Multiset (ZMod p), (polyOf s).roots = s.map Neg.neg := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp [polyOf]
      | cons c t ih =>
        rw [show polyOf (c ::ₘ t) = (Polynomial.X - Polynomial.C (-c)) * polyOf t by
              simp [polyOf],
          Polynomial.roots_mul
            (mul_ne_zero (Polynomial.monic_X_sub_C (-c)).ne_zero (hmon t).ne_zero),
          Polynomial.roots_X_sub_C, ih, Multiset.map_cons]
        rfl
    set s₁ := m₁.map inv
    set s₂ := m₂.map inv
    have hs₁_card : s₁.card = r := by simp [s₁, hm₁]
    have hs₂_card : s₂.card = r := by simp [s₂, hm₂]
    have hP_eq : polyOf s₁ = polyOf s₂ := by
      by_contra hne
      have hsub_ne : polyOf s₁ - polyOf s₂ ≠ 0 := sub_ne_zero.mpr hne
      have hroot : Polynomial.aeval θ (polyOf s₁ - polyOf s₂) = 0 := by
        rw [map_sub, haeval s₁, haeval s₂, hmap_id m₁ hsub₁, hmap_id m₂ hsub₂, hsum, sub_self]
      have hdvd : minpoly (ZMod p) θ ∣ polyOf s₁ - polyOf s₂ := minpoly.dvd _ _ hroot
      have hge : r ≤ (polyOf s₁ - polyOf s₂).natDegree := by
        rw [← hmin_deg]; exact Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      have hle : (polyOf s₁ - polyOf s₂).natDegree ≤ r :=
        (Polynomial.natDegree_sub_le _ _).trans (by rw [hdeg s₁, hdeg s₂, hs₁_card, hs₂_card, max_self])
      have heq_deg : (polyOf s₁ - polyOf s₂).natDegree = r := le_antisymm hle hge
      have hlc0 : (polyOf s₁ - polyOf s₂).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq_deg, Polynomial.coeff_sub]
        have hc1 : (polyOf s₁).coeff r = 1 := by
          rw [← hs₁_card, ← hdeg s₁]; exact (hmon s₁).leadingCoeff
        have hc2 : (polyOf s₂).coeff r = 1 := by
          rw [← hs₂_card, ← hdeg s₂]; exact (hmon s₂).leadingCoeff
        rw [hc1, hc2, sub_self]
      exact Polynomial.leadingCoeff_ne_zero.mpr hsub_ne hlc0
    have hrt_eq : s₁.map Neg.neg = s₂.map Neg.neg := by
      rw [← hroots s₁, ← hroots s₂, hP_eq]
    have hs_eq : s₁ = s₂ := by
      have := congrArg (Multiset.map (Neg.neg : ZMod p → ZMod p)) hrt_eq
      simp only [Multiset.map_map, Function.comp_def, neg_neg, Multiset.map_id'] at this
      exact this
    rw [← hmap_id m₁ hsub₁, ← hmap_id m₂ hsub₂, show m₁.map inv = s₁ from rfl,
      show m₂.map inv = s₂ from rfl, hs_eq]

/-- Short-interval primes `p ∈ [(1 - δ) x, x]` for all sufficiently large `x`, from PNT. -/
theorem exists_prime_in_ratio {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (1 - δ) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let η : ℝ := δ / 4
  have hη : 0 < η := by positivity
  obtain ⟨M₁, hM₁⟩ :=
    Metric.tendsto_atTop.mp OpenProofs.Lib.PrimeNumberTheorem.tendsto_psi_div_self (η / 2)
      (by positivity)
  let M₂ : ℝ := max (max M₁ 2) ((16 / η) ^ 4)
  have htheta : ∀ x : ℝ, M₂ ≤ x →
      (1 - η) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1 + η) * x := by
    intro x hx
    have hx1 : M₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx3 : (16 / η) ^ 4 ≤ x := le_trans (le_max_right _ _) hx
    have hpsi_dist := hM₁ x hx1
    rw [Real.dist_eq, abs_lt] at hpsi_dist
    have hpsi_lo : (1 - η / 2) * x ≤ Chebyshev.psi x :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < x)).mp (by linarith [hpsi_dist.1])
    have hpsi_hi : Chebyshev.psi x ≤ (1 + η / 2) * x :=
      (div_le_iff₀ (by linarith : (0 : ℝ) < x)).mp (by linarith [hpsi_dist.2])
    have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : (1 : ℝ) ≤ x)
    let y : ℝ := Real.sqrt (Real.sqrt x)
    have hy_pos : 0 < y := by positivity
    have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    have hy4 : y ^ 4 = x := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (Real.sqrt x) ^ 2 := by rw [hy2]
        _ = x := Real.sq_sqrt (by linarith)
    have h16_nn : 0 ≤ 16 / η := by positivity
    have hysq_ge : (16 / η) ^ 2 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (16 / η) ^ 2)]
      exact Real.sqrt_le_sqrt (by linarith [show ((16 / η) ^ 2) ^ 2 = (16 / η) ^ 4 by ring])
    have hy_ge : 16 / η ≤ y := by
      rw [← Real.sqrt_sq h16_nn]; exact Real.sqrt_le_sqrt hysq_ge
    have hlog_le : Real.log x ≤ 4 * y := by
      rw [← hy4, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hy_pos
      push_cast; linarith
    have herr : 2 * Real.sqrt x * Real.log x ≤ (η / 2) * x := by
      have h1 : 2 * Real.sqrt x * Real.log x ≤ 8 * y ^ 3 := by
        rw [← hy2]; nlinarith [Real.sqrt_nonneg x, sq_nonneg y]
      have h2 : 8 ≤ (η / 2) * y := by
        have := mul_le_mul_of_nonneg_left hy_ge (by positivity : 0 ≤ η / 2)
        have heq : (η / 2) * (16 / η) = 8 := by field_simp [hη.ne']; ring
        linarith
      have h3 : 8 * y ^ 3 ≤ (η / 2) * y ^ 4 := by
        have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ y ^ 3)
        linarith [show ((η / 2) * y) * y ^ 3 = (η / 2) * y ^ 4 by ring]
      rw [hy4] at h3; linarith
    rw [abs_le] at habs
    constructor <;> linarith
  have h1δ : 0 < 1 - δ := by linarith
  refine Filter.eventually_atTop.mpr ⟨max M₂ (M₂ / (1 - δ)), fun x hx => ?_⟩
  have hx_ge : M₂ ≤ x := le_trans (le_max_left _ _) hx
  have hdx_ge : M₂ ≤ (1 - δ) * x := by
    have := (div_le_iff₀ h1δ).mp (le_trans (le_max_right _ _) hx)
    linarith
  have hx_pos : 0 < x := by
    have : (2 : ℝ) ≤ M₂ := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hlo := (htheta x hx_ge).1
  have hhi := (htheta ((1 - δ) * x) hdx_ge).2
  have hlt : Chebyshev.theta ((1 - δ) * x) < Chebyshev.theta x := by
    have hcoeff : (1 + η) * (1 - δ) < 1 - η := by
      dsimp only [η]; nlinarith
    nlinarith
  have hne : ∃ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
      p ∉ (Finset.Ioc 0 ⌊(1 - δ) * x⌋₊).filter Nat.Prime := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊(1 - δ) * x⌋₊).filter Nat.Prime := fun p hp => hall p hp
    have hle_sum : Chebyshev.theta x ≤ Chebyshev.theta ((1 - δ) * x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
    linarith
  obtain ⟨p, hp1, hp2⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
  have hgt_fl : ⌊(1 - δ) * x⌋₊ < p := by
    by_contra hle; push Not at hle; exact hp2 ⟨⟨hp1.1.1, hle⟩, hp1.2⟩
  refine ⟨p, hp1.2, (Nat.lt_of_floor_lt hgt_fl).le, (Nat.le_floor_iff hx_pos.le).mp hp1.1.2⟩

theorem erdos_44.variants.empty_start : ∀ᵉ (ε > (0 : ℝ)), ∀ᶠ (M : ℕ) in Filter.atTop,
    ∃ᵉ (A ⊆ Finset.Icc 1 M), IsSidon (A : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ A.card := by
  intro ε hε
  let δ : ℝ := min ε (1 / 2)
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (exists_prime_in_ratio hδ0 hδ1)
  let N₀ : ℕ := ⌈max X 0⌉₊ ^ 2
  refine Filter.eventually_atTop.mpr ⟨N₀, fun M hM => ?_⟩
  have hsqrt_ge : X ≤ Real.sqrt (M : ℝ) := by
    have h1 : (⌈max X 0⌉₊ : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : (⌈max X 0⌉₊ : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt h1
    exact le_trans (le_max_left _ _) ((Nat.le_ceil _).trans h2)
  obtain ⟨p, hp, hp_lo, hp_hi⟩ := hX (Real.sqrt (M : ℝ)) hsqrt_ge
  have hp2_le : p ^ 2 ≤ M := by
    have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (M : ℝ)) ^ 2 := by
            nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        _ = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    exact_mod_cast h1
  obtain ⟨A, hAsub, hAcard, hAuniq⟩ := boseChowla_exists hp (r := 2) le_rfl
  refine ⟨A, hAsub.trans (Finset.Icc_subset_Icc_right (by omega)), ?_, ?_⟩
  · intro a ha b hb c hc d hd hsum
    have hmeq : (a ::ₘ ({c} : Multiset ℕ)) = b ::ₘ {d} := by
      refine hAuniq (a ::ₘ {c}) (b ::ₘ {d}) (by simp) (by simp) ?_ ?_ ?_
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact Finset.mem_coe.mp ha
        · rcases Multiset.mem_singleton.mp hx with rfl; exact Finset.mem_coe.mp hc
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact Finset.mem_coe.mp hb
        · rcases Multiset.mem_singleton.mp hx with rfl; exact Finset.mem_coe.mp hd
      · simpa using hsum
    have ha_in : a ∈ (b ::ₘ ({d} : Multiset ℕ)) := hmeq ▸ Multiset.mem_cons_self a {c}
    rcases Multiset.mem_cons.mp ha_in with rfl | ha_d
    · left; exact ⟨rfl, by omega⟩
    · rcases Multiset.mem_singleton.mp ha_d with rfl
      right; exact ⟨rfl, by omega⟩
  · rw [hAcard]
    have hδε : δ ≤ ε := min_le_left _ _
    nlinarith [Real.sqrt_nonneg (M : ℝ)]

end OpenProofs.Erdos44
