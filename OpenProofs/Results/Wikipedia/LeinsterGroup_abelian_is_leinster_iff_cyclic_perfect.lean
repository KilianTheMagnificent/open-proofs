import FormalConjectures.Wikipedia.LeinsterGroup

/-!
# `LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect`

Upstream: `LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect` (category research solved), `FormalConjectures/Wikipedia/LeinsterGroup.lean` line 86.
Proof idea: In a finite abelian group `G` of order `n`, every subgroup is normal. If `G` is cyclic,
it is isomorphic to `Multiplicative (ZMod n)`, which has a unique subgroup of each order `d ∣ n`,
so the sum of subgroup orders equals `∑ d ∈ n.divisors, d`, which equals `2n` iff `n` is perfect.
Conversely, if `G` is not cyclic, an element `g` of order equal to the exponent `e < n` leaves a
nontrivial quotient `G / ⟨g⟩` divisible by a prime `p ∣ e`; Cauchy's theorem produces an element
`z ∉ ⟨g⟩` with `z ^ p = 1`, so `φ(x) = x ^ p` has `|ker φ| > p`. The quotient `Q = G / range φ`
has order `|ker φ| > p` and exponent dividing `p`, making `Additive Q` a `ZMod p`-vector space of
dimension `≥ 2`. Projecting onto two basis coordinates yields a surjective homomorphism
`ψ : G →* Multiplicative (ZMod p × ZMod p)` with kernel `K` of order `n / p^2`. Pulling back
`⊥`, `⊤`, and the `p + 1` one-dimensional subspaces of `ZMod p × ZMod p` produces `p + 3` distinct
subgroups of `G` whose orders already sum to `(2p^2 + p + 1) |K| > 2n`, so `G` is not Leinster.
-/

open LeinsterGroup

namespace OpenProofs.LeinsterGroup

private lemma lga_zmod_sub_of_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    ∃! H : Subgroup (Multiplicative (ZMod n)), Nat.card H = d := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  obtain ⟨q, hq⟩ := hd
  have hq_pos : 0 < q := by nlinarith
  let g : Multiplicative (ZMod n) := Multiplicative.ofAdd (q : ZMod n)
  have hord : orderOf g = d := by
    have hadd : addOrderOf (q : ZMod n) = d := by
      rw [ZMod.addOrderOf_coe q (NeZero.ne n)]
      have hg : n.gcd q = q := Nat.gcd_eq_right ⟨d, by rw [hq, mul_comm]⟩
      rw [hg, hq, Nat.mul_div_cancel _ hq_pos]
    rw [orderOf_eq_iff hd_pos]
    refine ⟨?_, fun m hm hlt => ?_⟩
    · apply Multiplicative.toAdd.injective
      have h0 : d • (q : ZMod n) = 0 := by rw [← hadd, addOrderOf_nsmul_eq_zero]
      simpa [g] using h0
    · intro hpow
      have h0 : m • (q : ZMod n) = 0 := by
        have h1 := congrArg Multiplicative.toAdd hpow
        simpa [g] using h1
      have hdvd : addOrderOf (q : ZMod n) ∣ m := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [hadd] at hdvd
      have := Nat.le_of_dvd hlt hdvd
      omega
  refine ⟨Subgroup.zpowers g, ?_, ?_⟩
  · dsimp only
    rw [Nat.card_zpowers, hord]
  · intro H hH
    have hsub : H ≤ Subgroup.zpowers g := by
      intro x hx
      have hxd : x ^ d = 1 := by
        let : Fintype H := Fintype.ofFinite H
        have h := pow_card_eq_one (x := (⟨x, hx⟩ : H))
        have hc : Fintype.card H = d := by rw [← Nat.card_eq_fintype_card]; exact hH
        rw [hc] at h
        simpa using congrArg Subtype.val h
      have hx_add : d • (Multiplicative.toAdd x) = 0 := by
        have h1 := congrArg Multiplicative.toAdd hxd
        simpa using h1
      have hdiv : q ∣ (Multiplicative.toAdd x).val := by
        have h1 : ((d * (Multiplicative.toAdd x).val : ℕ) : ZMod n) = 0 := by
          simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hx_add
        obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (d * (Multiplicative.toAdd x).val) n).mp h1
        refine ⟨m, ?_⟩
        have hm' : d * (Multiplicative.toAdd x).val = d * (q * m) := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left hd_pos hm'
      obtain ⟨m, hm⟩ := hdiv
      refine ⟨(m : ℤ), ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [g, zpow_natCast, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      have : ((m * q : ℕ) : ZMod n) = Multiplicative.toAdd x := by
        rw [mul_comm, ← hm, ZMod.natCast_zmod_val]
      simpa [mul_comm] using this
    exact Subgroup.eq_of_le_of_card_ge hsub (by rw [Nat.card_zpowers, hord, hH])

private lemma lga_sum_zmod_subgroups (n : ℕ) [NeZero n] :
    ∑ H : Subgroup (Multiplicative (ZMod n)), Nat.card H = ∑ d ∈ n.divisors, d := by
  classical
  have hcard_dvd : ∀ H : Subgroup (Multiplicative (ZMod n)), Nat.card H ∈ n.divisors := by
    intro H
    rw [Nat.mem_divisors]
    refine ⟨?_, NeZero.ne n⟩
    have h := Subgroup.card_subgroup_dvd_card H
    have hn : Nat.card (Multiplicative (ZMod n)) = n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
    rwa [hn] at h
  let f : Subgroup (Multiplicative (ZMod n)) → {d // d ∈ n.divisors} := fun H =>
    ⟨Nat.card H, hcard_dvd H⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro H₁ H₂ h
      have hc : Nat.card H₁ = Nat.card H₂ := congrArg Subtype.val h
      have hd : Nat.card H₂ ∣ n := Nat.dvd_of_mem_divisors (hcard_dvd H₂)
      obtain ⟨K, _, huniq⟩ := lga_zmod_sub_of_dvd hd
      exact (huniq H₁ hc).trans (huniq H₂ rfl).symm
    · rintro ⟨d, hd⟩
      obtain ⟨H, hH, _⟩ := lga_zmod_sub_of_dvd (Nat.dvd_of_mem_divisors hd)
      exact ⟨H, Subtype.ext hH⟩
  let e : Subgroup (Multiplicative (ZMod n)) ≃ {d // d ∈ n.divisors} :=
    Equiv.ofBijective f hf_bij
  rw [← Finset.sum_coe_sort n.divisors (fun d => d), ← Equiv.sum_comp e]
  rfl

private lemma lga_cyclic_isLeinster_iff (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] :
    IsLeinster G ↔ Nat.Perfect (Fintype.card G) := by
  classical
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hgn : g ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, ← pow_add]
        conv_rhs => rw [← pow_mod_orderOf, hord] }
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    have hn_int : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
    let r : ℤ := k % (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k hn_int.ne'
    have hrlt : r < (n : ℤ) := Int.emod_lt_of_pos k hn_int
    refine ⟨Multiplicative.ofAdd (r.toNat : ZMod n), ?_⟩
    change g ^ ((r.toNat : ZMod n).val) = y
    have hval : (r.toNat : ZMod n).val = r.toNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    have hk_eq : k = (n : ℤ) * (k / (n : ℤ)) + r := (Int.mul_ediv_add_emod k (n : ℤ)).symm
    have h1 : g ^ k = g ^ r := by
      rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, hgn, one_zpow, one_mul]
    have h2 : g ^ (r.toNat : ℤ) = g ^ r := by rw [Int.toNat_of_nonneg hr0]
    rw [← zpow_natCast, h2, ← h1, hk]
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, ?_⟩
    rw [Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
  let eG : Multiplicative (ZMod n) ≃* G := MulEquiv.ofBijective φ hφ_bij
  let eNorm : {H : Subgroup G // H.Normal} ≃ Subgroup G :=
    { toFun := Subtype.val
      invFun := fun H => ⟨H, Subgroup.normal_of_isMulCommutative H⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eSub : Subgroup (Multiplicative (ZMod n)) ≃ Subgroup G :=
    { toFun := fun H => H.map eG.toMonoidHom
      invFun := fun H => H.comap eG.toMonoidHom
      left_inv := fun H => by
        ext x
        simp [Subgroup.mem_map, eG.injective.eq_iff]
      right_inv := fun H => by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy; exact ⟨eG.symm y, by simpa using hy, eG.apply_symm_apply y⟩ }
  unfold IsLeinster
  rw [← Equiv.sum_comp eNorm.symm, ← Equiv.sum_comp eSub]
  have hterm : ∀ H : Subgroup (Multiplicative (ZMod n)),
      Nat.card (eNorm.symm (eSub H)).1 = Nat.card H := by
    intro H
    change Nat.card (H.map eG.toMonoidHom) = Nat.card H
    exact Nat.card_congr (Subgroup.equivMapOfInjective H eG.toMonoidHom eG.injective).toEquiv.symm
  simp_rw [hterm, lga_sum_zmod_subgroups]
  have hdiv_split : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rw [hdiv_split, Nat.perfect_iff_sum_properDivisors hn_pos]
  omega

private lemma lga_exists_surj_zmod_prod {G : Type*} [CommGroup G] [Fintype G]
    (hnc : ¬ IsCyclic G) :
    ∃ (p : ℕ), p.Prime ∧ ∃ ψ : G →* Multiplicative (ZMod p × ZMod p), Function.Surjective ψ := by
  classical
  have hexp_exists : Monoid.ExponentExists G :=
    ⟨Fintype.card G, Fintype.card_pos, fun x => pow_card_eq_one⟩
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent hexp_exists
  set e := Monoid.exponent G
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have he_dvd_n : e ∣ n := by
    rw [← hg]
    exact orderOf_dvd_card
  have he_pos : 0 < e := by
    rw [← hg]
    exact orderOf_pos g
  have he_lt_n : e < n := by
    have hle : e ≤ n := Nat.le_of_dvd hn_pos he_dvd_n
    by_contra hge
    have heq : e = n := by omega
    apply hnc
    refine ⟨⟨g, fun x => ?_⟩⟩
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg, heq, Nat.card_eq_fintype_card]
    have hx : x ∈ Subgroup.zpowers g := by rw [htop]; trivial
    exact Subgroup.mem_zpowers_iff.mp hx
  have hquot_gt1 : 1 < n / e := by
    obtain ⟨q, hq⟩ := he_dvd_n
    have : n / e = q := by rw [hq, Nat.mul_div_cancel_left _ he_pos]
    rw [this]
    by_contra hq1
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> nlinarith
  obtain ⟨p, hp_prime, hp_dvd_q⟩ := Nat.exists_prime_and_dvd (by omega : n / e ≠ 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd_n : p ∣ n := hp_dvd_q.trans (Nat.div_dvd_of_dvd he_dvd_n)
  have hp_dvd_e : p ∣ e := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hp_dvd_n
    rw [← hx]
    exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)
  let Hg : Subgroup G := Subgroup.zpowers g
  have hHg_card : Nat.card Hg = e := by rw [Nat.card_zpowers, hg]
  have hQcard : Fintype.card (G ⧸ Hg) = n / e := by
    have hmul := Subgroup.card_mul_index Hg
    rw [hHg_card, Nat.card_eq_fintype_card] at hmul
    have hidx : Hg.index = Fintype.card (G ⧸ Hg) := by
      rw [Subgroup.index, Nat.card_eq_fintype_card]
    rw [hidx] at hmul
    exact Nat.eq_of_mul_eq_mul_left he_pos (by rw [hmul, Nat.mul_div_cancel' he_dvd_n])
  have hp_dvd_Q : p ∣ Fintype.card (G ⧸ Hg) := by rwa [hQcard]
  obtain ⟨qbar, hqbar⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Q
  obtain ⟨y, hy_mk⟩ := QuotientGroup.mk_surjective qbar
  have hy_not : y ∉ Hg := by
    intro hy
    have hq1 : qbar = 1 := by
      rw [← hy_mk]
      exact (QuotientGroup.eq_one_iff y).mpr hy
    rw [hq1, orderOf_one] at hqbar
    exact hp_prime.ne_one hqbar.symm
  have hyp_mem : y ^ p ∈ Hg := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hy_mk, ← hqbar, pow_orderOf_eq_one]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyp_mem
  obtain ⟨m, hm⟩ := hp_dvd_e
  have hm_pos : 0 < m := by nlinarith [hp_prime.pos]
  have hye : y ^ e = 1 := Monoid.pow_exponent_eq_one y
  have hgk : g ^ (k * (m : ℤ)) = 1 := by
    rw [zpow_mul, hk, zpow_natCast, ← pow_mul, ← hm, hye]
  have hp_dvd_k : (p : ℤ) ∣ k := by
    have he_dvd_km : (e : ℤ) ∣ k * (m : ℤ) := by
      rw [← hg]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hgk
    rw [hm, Nat.cast_mul] at he_dvd_km
    obtain ⟨t, ht⟩ := he_dvd_km
    refine ⟨t, ?_⟩
    have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hmul : k * (m : ℤ) = ((p : ℤ) * t) * (m : ℤ) := by linarith
    exact mul_right_cancel₀ hmZ hmul
  obtain ⟨t, rfl⟩ := hp_dvd_k
  let z : G := y * g ^ (-t)
  have hz_not : z ∉ Hg := by
    intro hz
    apply hy_not
    have hgt : g ^ t ∈ Hg := ⟨t, rfl⟩
    have heq : y = z * g ^ t := by
      dsimp only [z]
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [heq]
    exact Hg.mul_mem hz hgt
  have hzp : z ^ p = 1 := by
    dsimp only [z]
    rw [mul_pow, ← hk, ← zpow_natCast (g ^ (-t)) p, ← zpow_mul]
    rw [← zpow_add]
    have hzero : (p : ℤ) * t + (-t) * (p : ℤ) = 0 := by ring
    rw [hzero, zpow_zero]
  let φ : G →* G := powMonoidHom p
  have ha_mem : g ^ m ∈ φ.ker := by
    change (g ^ m) ^ p = 1
    rw [← pow_mul, mul_comm m p, ← hm, ← hg, pow_orderOf_eq_one]
  have hz_mem : z ∈ φ.ker := hzp
  have ha_ord : orderOf (g ^ m) = p := by
    have hgcd : (p * m).gcd m = m := Nat.gcd_eq_right ⟨p, by ring⟩
    rw [orderOf_pow' g hm_pos.ne', hg, hm, hgcd, Nat.mul_div_cancel _ hm_pos]
  have hsub_lt : Subgroup.zpowers (g ^ m) < φ.ker := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [Subgroup.zpowers_le]; exact ha_mem
    · intro heq
      have hz_in : z ∈ Subgroup.zpowers (g ^ m) := by rwa [heq]
      have hgm_in : Subgroup.zpowers (g ^ m) ≤ Hg := by
        rw [Subgroup.zpowers_le]
        exact ⟨(m : ℤ), by simp⟩
      exact hz_not (hgm_in hz_in)
  have hker_gt_p : p < Nat.card φ.ker := by
    have h1 : (Subgroup.zpowers (g ^ m) : Set G).toFinset ⊂ (φ.ker : Set G).toFinset := by
      rw [Set.toFinset_ssubset_toFinset]
      exact hsub_lt
    have hlt := Finset.card_lt_card h1
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hlt
    change Nat.card ↥(Subgroup.zpowers (g ^ m)) < Nat.card ↥φ.ker at hlt
    rwa [Nat.card_zpowers, ha_ord] at hlt
  let Q := Additive (G ⧸ φ.range)
  have hQ_card_eq : Nat.card Q = Nat.card φ.ker := by
    have hG : Nat.card G = n := Nat.card_eq_fintype_card
    have h1 : Nat.card φ.ker * Nat.card φ.range = n := by
      have hmul := Subgroup.card_mul_index φ.ker
      have heq := QuotientGroup.quotientKerEquivRange φ
      rw [Subgroup.index, Nat.card_congr heq.toEquiv, hG] at hmul
      exact hmul
    have h2 : Nat.card φ.range * Nat.card Q = n := by
      have hmul := Subgroup.card_mul_index φ.range
      have hq : Nat.card Q = φ.range.index := by
        rw [Subgroup.index]
        exact Nat.card_congr Additive.toMul
      rw [← hq, hG] at hmul
      exact hmul
    have hr_pos : 0 < Nat.card φ.range := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hr_pos (by linarith)
  have hQ_gt_p : p < Nat.card Q := by rwa [hQ_card_eq]
  have hQ_tors : ∀ v : Q, p • v = 0 := by
    intro v
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    have hpow : (Additive.toMul v) ^ p = 1 := by
      rw [← hx, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨x, rfl⟩
    have hadd := congrArg Additive.ofMul hpow
    simpa [ofMul_pow] using hadd
  have hsmul_mod : ∀ (k : ℕ) (v : Q), (k % p) • v = k • v := by
    intro k v
    have hdiv := Nat.div_add_mod k p
    conv_rhs => rw [← hdiv]
    rw [add_nsmul, mul_nsmul, hQ_tors, smul_zero, zero_add]
  let modQ : Module (ZMod p) Q :=
    { smul := fun c v => c.val • v
      one_smul := fun v => by
        change (1 : ZMod p).val • v = v
        rw [ZMod.val_one, one_smul]
      mul_smul := fun c d v => by
        change (c * d).val • v = c.val • (d.val • v)
        rw [ZMod.val_mul, hsmul_mod, mul_comm c.val d.val, mul_nsmul]
      smul_zero := fun c => by
        change c.val • (0 : Q) = 0
        exact smul_zero c.val
      smul_add := fun c v w => by
        change c.val • (v + w) = c.val • v + c.val • w
        exact smul_add c.val v w
      add_smul := fun c d v => by
        change (c + d).val • v = c.val • v + d.val • v
        rw [ZMod.val_add, hsmul_mod, add_nsmul]
      zero_smul := fun v => by
        change (0 : ZMod p).val • v = 0
        rw [ZMod.val_zero, zero_smul] }
  let : Module (ZMod p) Q := modQ
  let b := Module.finBasis (ZMod p) Q
  set d := Module.finrank (ZMod p) Q
  have hQ_pow : Nat.card Q = p ^ d := by
    have heq := Nat.card_congr b.equivFun.toEquiv
    rw [heq, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with hd0 | hd1
    · rw [hQ_pow, hd0, pow_zero] at hQ_gt_p
      have := hp_prime.two_le
      omega
    · rw [hQ_pow, hd1, pow_one] at hQ_gt_p
      omega
  let proj : Q →ₗ[ZMod p] ZMod p × ZMod p :=
    { toFun := fun v => (b.repr v ⟨0, by omega⟩, b.repr v ⟨1, by omega⟩)
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨c₁, c₂⟩
    refine ⟨c₁ • b ⟨0, by omega⟩ + c₂ • b ⟨1, by omega⟩, ?_⟩
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    ext
    · simp [proj, b.repr_self, h01]
    · simp [proj, b.repr_self, Ne.symm h01]
  let ψ : G →* Multiplicative (ZMod p × ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (proj (Additive.ofMul (QuotientGroup.mk x)))
      map_one' := by
        change Multiplicative.ofAdd (proj (Additive.ofMul (1 : G ⧸ φ.range))) = 1
        simp
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (proj (Additive.ofMul (QuotientGroup.mk (x * y)))) =
          Multiplicative.ofAdd (proj (Additive.ofMul (QuotientGroup.mk x))) *
          Multiplicative.ofAdd (proj (Additive.ofMul (QuotientGroup.mk y)))
        rw [QuotientGroup.mk_mul, ofMul_mul, map_add, ofAdd_add] }
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨v, hv⟩ := hproj_surj (Multiplicative.toAdd y)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    refine ⟨x, ?_⟩
    change Multiplicative.ofAdd (proj (Additive.ofMul (QuotientGroup.mk x))) = y
    rw [hx]
    have hv' : proj v = Multiplicative.toAdd y := hv
    simp [hv']
  exact ⟨p, hp_prime, ψ, hψ_surj⟩

private lemma lga_not_leinster_of_surj_zmod_prod {G : Type*} [CommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (ψ : G →* Multiplicative (ZMod p × ZMod p))
    (hψ : Function.Surjective ψ) : ¬ IsLeinster G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro hL
  unfold IsLeinster at hL
  let T := Multiplicative (ZMod p × ZMod p)
  have hcardT : Nat.card T = p ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩,
      Fintype.card_prod, ZMod.card, sq]
  let K : Subgroup G := ψ.ker
  have hcardG : Fintype.card G = Nat.card K * p ^ 2 := by
    have hmul := Subgroup.card_mul_index K
    have heq := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
    have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    rw [Subgroup.index, Nat.card_congr heq.toEquiv, hcardT, hG] at hmul
    exact hmul.symm
  have hcomap_card : ∀ H' : Subgroup T, Nat.card (H'.comap ψ) = Nat.card K * Nat.card H' := by
    intro H'
    let res : H'.comap ψ →* H' :=
      { toFun := fun x => ⟨ψ x.1, x.2⟩
        map_one' := Subtype.ext ψ.map_one
        map_mul' := fun x y => Subtype.ext (ψ.map_mul x.1 y.1) }
    have hres_surj : Function.Surjective res := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hψ y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker_eq : Nat.card res.ker = Nat.card K := by
      refine Nat.card_congr
        { toFun := fun z => ⟨z.1.1, by
            have h1 := congrArg Subtype.val z.2
            change ψ z.1.1 = 1
            simpa [res] using h1⟩
          invFun := fun z => ⟨⟨z.1, by
            change ψ z.1 ∈ H'
            rw [z.2]
            exact H'.one_mem⟩, Subtype.ext z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hmul := Subgroup.card_mul_index res.ker
    have heq := QuotientGroup.quotientKerEquivOfSurjective res hres_surj
    rw [Subgroup.index, Nat.card_congr heq.toEquiv, hker_eq] at hmul
    exact hmul.symm
  have hcomap_inj : Function.Injective (fun H' : Subgroup T => H'.comap ψ) := by
    intro H₁ H₂ heq
    ext y
    obtain ⟨x, rfl⟩ := hψ y
    exact SetLike.ext_iff.mp heq x
  let L_inf : Subgroup T :=
    { carrier := {w | (Multiplicative.toAdd w).1 = 0}
      one_mem' := rfl
      mul_mem' := fun {u v} hu hv => by
        change (Multiplicative.toAdd u).1 = 0 at hu
        change (Multiplicative.toAdd v).1 = 0 at hv
        change (Multiplicative.toAdd u + Multiplicative.toAdd v).1 = 0
        simp [hu, hv]
      inv_mem' := fun {u} hu => by
        change (Multiplicative.toAdd u).1 = 0 at hu
        change (-(Multiplicative.toAdd u)).1 = 0
        simp [hu] }
  let L_slope : ZMod p → Subgroup T := fun a =>
    { carrier := {w | (Multiplicative.toAdd w).2 = a * (Multiplicative.toAdd w).1}
      one_mem' := by change (0 : ZMod p) = a * 0; ring
      mul_mem' := fun {u v} hu hv => by
        change (Multiplicative.toAdd u).2 = a * (Multiplicative.toAdd u).1 at hu
        change (Multiplicative.toAdd v).2 = a * (Multiplicative.toAdd v).1 at hv
        change (Multiplicative.toAdd u + Multiplicative.toAdd v).2 =
          a * (Multiplicative.toAdd u + Multiplicative.toAdd v).1
        simp [hu, hv, mul_add]
      inv_mem' := fun {u} hu => by
        change (Multiplicative.toAdd u).2 = a * (Multiplicative.toAdd u).1 at hu
        change (-(Multiplicative.toAdd u)).2 = a * (-(Multiplicative.toAdd u)).1
        simp [hu] }
  have hL_inf_card : Nat.card L_inf = p := by
    have heq : ↥L_inf ≃ ZMod p :=
      { toFun := fun w => (Multiplicative.toAdd w.1).2
        invFun := fun t => ⟨Multiplicative.ofAdd (0, t), rfl⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          apply Multiplicative.toAdd.injective
          exact Prod.ext hw.symm rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ZMod.card]
  have hL_slope_card : ∀ a : ZMod p, Nat.card (L_slope a) = p := by
    intro a
    have heq : ↥(L_slope a) ≃ ZMod p :=
      { toFun := fun w => (Multiplicative.toAdd w.1).1
        invFun := fun t => ⟨Multiplicative.ofAdd (t, a * t), rfl⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          apply Multiplicative.toAdd.injective
          exact Prod.ext rfl hw.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ZMod.card]
  let idxSub : Option (Option (Option (ZMod p))) → Subgroup T
    | none => ⊥
    | some none => ⊤
    | some (some none) => L_inf
    | some (some (some a)) => L_slope a
  have hbot : Nat.card (idxSub none) = 1 := by
    change Nat.card (⊥ : Subgroup T) = 1; simp
  have htop : Nat.card (idxSub (some none)) = p ^ 2 := by
    change Nat.card (⊤ : Subgroup T) = p ^ 2
    rw [Subgroup.card_top, hcardT]
  have hinf : Nat.card (idxSub (some (some none))) = p := hL_inf_card
  have hslope : ∀ a : ZMod p, Nat.card (idxSub (some (some (some a)))) = p := hL_slope_card
  have hidx_inj : Function.Injective idxSub := by
    intro x y hxy
    have hp2 : 2 ≤ p := hp.two_le
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y' =>
        exfalso
        have hc := congrArg (fun H : Subgroup T => Nat.card H) hxy
        cases y' with
        | none => rw [hbot, htop] at hc; nlinarith
        | some y'' =>
          cases y'' with
          | none => rw [hbot, hinf] at hc; omega
          | some a => rw [hbot, hslope] at hc; omega
    | some x' =>
      cases y with
      | none =>
        exfalso
        have hc := congrArg (fun H : Subgroup T => Nat.card H) hxy
        cases x' with
        | none => rw [htop, hbot] at hc; nlinarith
        | some x'' =>
          cases x'' with
          | none => rw [hinf, hbot] at hc; omega
          | some a => rw [hslope, hbot] at hc; omega
      | some y' =>
        congr 1
        cases x' with
        | none =>
          cases y' with
          | none => rfl
          | some y'' =>
            exfalso
            have hc := congrArg (fun H : Subgroup T => Nat.card H) hxy
            cases y'' with
            | none => rw [htop, hinf] at hc; nlinarith
            | some a => rw [htop, hslope] at hc; nlinarith
        | some x'' =>
          cases y' with
          | none =>
            exfalso
            have hc := congrArg (fun H : Subgroup T => Nat.card H) hxy
            cases x'' with
            | none => rw [hinf, htop] at hc; nlinarith
            | some a => rw [hslope, htop] at hc; nlinarith
          | some y'' =>
            congr 1
            cases x'' with
            | none =>
              cases y'' with
              | none => rfl
              | some b =>
                exfalso
                have hmem : Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) ∈ L_inf := rfl
                change Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) ∈ idxSub (some (some none)) at hmem
                rw [hxy] at hmem
                change (1 : ZMod p) = b * 0 at hmem
                simp at hmem
            | some a =>
              cases y'' with
              | none =>
                exfalso
                have hmem : Multiplicative.ofAdd ((1 : ZMod p), a) ∈ L_slope a := by
                  change a = a * 1; ring
                change Multiplicative.ofAdd ((1 : ZMod p), a) ∈ idxSub (some (some (some a))) at hmem
                rw [hxy] at hmem
                change (1 : ZMod p) = 0 at hmem
                exact one_ne_zero hmem
              | some b =>
                congr 1
                have hmem : Multiplicative.ofAdd ((1 : ZMod p), a) ∈ L_slope a := by
                  change a = a * 1; ring
                change Multiplicative.ofAdd ((1 : ZMod p), a) ∈ idxSub (some (some (some a))) at hmem
                rw [hxy] at hmem
                change a = b * 1 at hmem
                simpa using hmem
  let emb : Option (Option (Option (ZMod p))) → {H : Subgroup G // H.Normal} := fun i =>
    ⟨(idxSub i).comap ψ, Subgroup.normal_of_isMulCommutative _⟩
  have hemb_inj : Function.Injective emb := fun i j h =>
    hidx_inj (hcomap_inj (congrArg Subtype.val h))
  let S : Finset {H : Subgroup G // H.Normal} := Finset.univ.image emb
  have hle : ∑ H ∈ S, Nat.card H.1 ≤ ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsumS : ∑ H ∈ S, Nat.card H.1 = Nat.card K * (2 * p ^ 2 + p + 1) := by
    rw [Finset.sum_image (fun i _ j _ h => hemb_inj h)]
    have hcard_emb : ∀ i, Nat.card (emb i).1 = Nat.card K * Nat.card (idxSub i) := fun i =>
      hcomap_card (idxSub i)
    simp_rw [hcard_emb, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
    have hslopes : ∑ a : ZMod p, Nat.card (idxSub (some (some (some a)))) = p ^ 2 := by
      simp_rw [hslope]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, sq]
    rw [hbot, htop, hinf, hslopes]
    ring
  rw [hsumS, hL, hcardG] at hle
  have hK_pos : 0 < Nat.card K := Nat.card_pos
  have hp_pos : 0 < p := hp.pos
  nlinarith

theorem abelian_is_leinster_iff_cyclic_perfect (G : Type*) [CommGroup G] [Fintype G] :
    IsLeinster G ↔ IsCyclic G ∧ Nat.Perfect (Fintype.card G) := by
  constructor
  · intro hL
    have hcyc : IsCyclic G := by
      by_contra hnc
      obtain ⟨p, hp, ψ, hψ⟩ := lga_exists_surj_zmod_prod hnc
      exact lga_not_leinster_of_surj_zmod_prod hp ψ hψ hL
    exact ⟨hcyc, (lga_cyclic_isLeinster_iff G).mp hL⟩
  · rintro ⟨hcyc, hperf⟩
    exact (lga_cyclic_isLeinster_iff G).mpr hperf

end OpenProofs.LeinsterGroup
