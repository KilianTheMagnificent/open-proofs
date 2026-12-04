import FormalConjectures.Wikipedia.LeinsterGroup

/-!
# `LeinsterGroup.dihedral_is_leinster_iff_odd_perfect`

Upstream: `LeinsterGroup.dihedral_is_leinster_iff_odd_perfect` (category research solved), `FormalConjectures/Wikipedia/LeinsterGroup.lean` line 114.
Proof idea: The dihedral group `DihedralGroup n` has order `2n`. When `n` is even, the four
distinct normal subgroups `⊥` (order `1`), `⊤` (order `2n`), `E₀ = {r (2k), sr (2k)}` (order `n`),
and `E₁ = {r (2k), sr (2k + 1)}` (order `n`) already have orders summing to `4n + 1 > 4n`, so
`DihedralGroup n` is not Leinster. When `n` is odd, any normal subgroup containing a reflection
`sr j` also contains `r 1 * sr j * (r 1)⁻¹ = sr (j - 2)` and hence `r 2`, which generates all
rotations since `gcd(2, n) = 1`, forcing the subgroup to be `⊤`; every other normal subgroup lies
in the cyclic rotation subgroup and corresponds uniquely to a divisor `d ∣ n` of order `d`. Thus
the sum of normal subgroup orders is `2n + ∑ d ∈ n.divisors, d`, which equals `4n` iff `n` is
perfect.
-/

open LeinsterGroup

namespace OpenProofs.LeinsterGroup

private def lgdRotHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun x := DihedralGroup.r (Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma lgdRotHom_inj (n : ℕ) : Function.Injective (lgdRotHom n) := by
  intro x y h
  have h1 : Multiplicative.toAdd x = Multiplicative.toAdd y := DihedralGroup.r.inj h
  exact Multiplicative.toAdd.injective h1

private def lgdRotSub (n : ℕ) : Subgroup (DihedralGroup n) := (lgdRotHom n).range

private lemma lgd_mem_rotSub {n : ℕ} {x : DihedralGroup n} :
    x ∈ lgdRotSub n ↔ ∃ i : ZMod n, x = DihedralGroup.r i := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Multiplicative.toAdd a, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Multiplicative.ofAdd i, rfl⟩

private lemma lgd_rot_subgroup_normal {n : ℕ} (H : Subgroup (DihedralGroup n))
    (hH : H ≤ lgdRotSub n) : H.Normal := by
  constructor
  intro x hx g
  obtain ⟨i, rfl⟩ := lgd_mem_rotSub.mp (hH hx)
  cases g with
  | r j =>
    have hconj : DihedralGroup.r j * DihedralGroup.r i * (DihedralGroup.r j)⁻¹ =
        DihedralGroup.r i := by
      simp [DihedralGroup.r_mul_r, add_comm]
    rwa [hconj]
  | sr j =>
    have hconj : DihedralGroup.sr j * DihedralGroup.r i * (DihedralGroup.sr j)⁻¹ =
        (DihedralGroup.r i)⁻¹ := by
      simp [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    rw [hconj]
    exact H.inv_mem hx

private lemma lgd_odd_not_le_rot_eq_top {n : ℕ} [NeZero n] (hodd : Odd n)
    (H : Subgroup (DihedralGroup n)) [hN : H.Normal] (hnot : ¬ H ≤ lgdRotSub n) :
    H = ⊤ := by
  obtain ⟨x, hxH, hxnot⟩ := SetLike.not_le_iff_exists.mp hnot
  cases x with
  | r i => exact absurd (lgd_mem_rotSub.mpr ⟨i, rfl⟩) hxnot
  | sr j =>
    have hconj : DihedralGroup.r (1 : ZMod n) * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ ∈ H :=
      hN.conj_mem _ hxH _
    have hconj_eq : DihedralGroup.r (1 : ZMod n) * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ =
        DihedralGroup.sr (j - 2) := by
      simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      ring
    rw [hconj_eq] at hconj
    have hr2 : DihedralGroup.r (2 : ZMod n) ∈ H := by
      have hmul : (DihedralGroup.sr (j - 2)) * (DihedralGroup.sr j) ∈ H := H.mul_mem hconj hxH
      have hmul_eq : DihedralGroup.sr (j - 2) * DihedralGroup.sr j = DihedralGroup.r (2 : ZMod n) := by
        simp [DihedralGroup.sr_mul_sr]
      rwa [hmul_eq] at hmul
    obtain ⟨k, hk⟩ := hodd
    have hr1 : DihedralGroup.r (1 : ZMod n) ∈ H := by
      have hpow : (DihedralGroup.r (2 : ZMod n)) ^ (k + 1) ∈ H := H.pow_mem hr2 (k + 1)
      have hpow_eq : (DihedralGroup.r (2 : ZMod n)) ^ (k + 1) = DihedralGroup.r (1 : ZMod n) := by
        rw [DihedralGroup.r_pow]
        congr 1
        have h2k : ((2 * k + 1 : ℕ) : ZMod n) = 0 := by
          rw [← hk, ZMod.natCast_self]
        push_cast at h2k ⊢
        linear_combination h2k
      rwa [hpow_eq] at hpow
    have hallr : ∀ i : ZMod n, DihedralGroup.r i ∈ H := by
      intro i
      have hpow : (DihedralGroup.r (1 : ZMod n)) ^ i.val ∈ H := H.pow_mem hr1 i.val
      rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val] at hpow
      exact hpow
    rw [eq_top_iff]
    intro g _
    cases g with
    | r i => exact hallr i
    | sr i =>
      have hmul : DihedralGroup.sr j * DihedralGroup.r (i - j) ∈ H := H.mul_mem hxH (hallr (i - j))
      have hmul_eq : DihedralGroup.sr j * DihedralGroup.r (i - j) = DihedralGroup.sr i := by
        simp [DihedralGroup.sr_mul_r]
      rwa [hmul_eq] at hmul

private lemma lgd_even_not_leinster {n : ℕ} [NeZero n] (heven : Even n) :
    ¬ IsLeinster (DihedralGroup n) := by
  classical
  intro hL
  unfold IsLeinster at hL
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨k, hk⟩ := heven
  have h2dvd : 2 ∣ n := ⟨k, by omega⟩
  have hmod2 : ∀ a : ZMod n, ((a + a).val % 2) = 0 := by
    intro a
    have hval : (a + a).val = (a.val + a.val) % n := ZMod.val_add a a
    rw [hval]
    have h1 : 2 ∣ (a.val + a.val) % n := by
      rw [Nat.dvd_mod_iff h2dvd]
      exact ⟨a.val, by omega⟩
    exact Nat.mod_eq_zero_of_dvd h1
  let f₀ : DihedralGroup n →* Multiplicative (ZMod 2) :=
    { toFun := fun x => match x with
        | DihedralGroup.r i => Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) i)
        | DihedralGroup.sr i => Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) i)
      map_one' := by
        change Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) (0 : ZMod n)) = 1
        simp
      map_mul' := fun x y => by
        cases x with
        | r i =>
          cases y with
          | r j =>
            simp only [DihedralGroup.r_mul_r, map_add, ofAdd_add]
          | sr j =>
            simp only [DihedralGroup.r_mul_sr, map_sub, ← ofAdd_add]
            congr 1
            have : ∀ a b : ZMod 2, b - a = a + b := by decide
            exact this _ _
        | sr i =>
          cases y with
          | r j =>
            simp only [DihedralGroup.sr_mul_r, map_add, ofAdd_add]
          | sr j =>
            simp only [DihedralGroup.sr_mul_sr, map_sub, ← ofAdd_add]
            congr 1
            have h2z : ∀ a b : ZMod 2, b - a = a + b := by decide
            exact h2z _ _ }
  let f₁ : DihedralGroup n →* Multiplicative (ZMod 2) :=
    { toFun := fun x => match x with
        | DihedralGroup.r i => Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) i)
        | DihedralGroup.sr i => Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) i + 1)
      map_one' := by
        change Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) (0 : ZMod n)) = 1
        simp
      map_mul' := fun x y => by
        cases x with
        | r i =>
          cases y with
          | r j =>
            simp only [DihedralGroup.r_mul_r, map_add, ofAdd_add]
          | sr j =>
            simp only [DihedralGroup.r_mul_sr, map_sub, ← ofAdd_add]
            congr 1
            have h2z : ∀ a b : ZMod 2, b - a + 1 = a + (b + 1) := by decide
            exact h2z _ _
        | sr i =>
          cases y with
          | r j =>
            simp only [DihedralGroup.sr_mul_r, map_add, ← ofAdd_add]
            congr 1
            ring
          | sr j =>
            simp only [DihedralGroup.sr_mul_sr, map_sub, ← ofAdd_add]
            congr 1
            have h2z : ∀ a b : ZMod 2, b - a = (a + 1) + (b + 1) := by decide
            exact h2z _ _ }
  let E₀ : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨f₀.ker, f₀.normal_ker⟩
  let E₁ : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨f₁.ker, f₁.normal_ker⟩
  let B : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨⊥, Subgroup.normal_bot⟩
  let T : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨⊤, Subgroup.normal_top⟩
  have hf₀_surj : Function.Surjective f₀ := by
    intro y
    have hz : ∀ z : ZMod 2, ∃ g : DihedralGroup n, f₀ g = Multiplicative.ofAdd z := by
      intro z
      fin_cases z
      · exact ⟨DihedralGroup.r 0, by
          change Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) 0) = Multiplicative.ofAdd 0
          rw [map_zero]⟩
      · exact ⟨DihedralGroup.r 1, by
          change Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) 1) = Multiplicative.ofAdd 1
          rw [map_one]⟩
    exact hz (Multiplicative.toAdd y)
  have hf₁_surj : Function.Surjective f₁ := by
    intro y
    have hz : ∀ z : ZMod 2, ∃ g : DihedralGroup n, f₁ g = Multiplicative.ofAdd z := by
      intro z
      fin_cases z
      · exact ⟨DihedralGroup.r 0, by
          change Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) 0) = Multiplicative.ofAdd 0
          rw [map_zero]⟩
      · exact ⟨DihedralGroup.r 1, by
          change Multiplicative.ofAdd (ZMod.castHom h2dvd (ZMod 2) 1) = Multiplicative.ofAdd 1
          rw [map_one]⟩
    exact hz (Multiplicative.toAdd y)
  have hcardD : Nat.card (DihedralGroup n) = 2 * n := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hcardE₀ : Nat.card E₀.1 = n := by
    have hmul := Subgroup.card_mul_index f₀.ker
    have hidx : f₀.ker.index = 2 := by
      have heq := QuotientGroup.quotientKerEquivOfSurjective f₀ hf₀_surj
      rw [Subgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
    rw [hcardD, hidx] at hmul
    change Nat.card f₀.ker = n
    omega
  have hcardE₁ : Nat.card E₁.1 = n := by
    have hmul := Subgroup.card_mul_index f₁.ker
    have hidx : f₁.ker.index = 2 := by
      have heq := QuotientGroup.quotientKerEquivOfSurjective f₁ hf₁_surj
      rw [Subgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
    rw [hcardD, hidx] at hmul
    change Nat.card f₁.ker = n
    omega
  have hcardB : Nat.card B.1 = 1 := by simp [B]
  have hcardT : Nat.card T.1 = 2 * n := by
    change Nat.card (⊤ : Subgroup (DihedralGroup n)) = 2 * n
    rw [Subgroup.card_top, hcardD]
  have hne_E₀_E₁ : E₀ ≠ E₁ := by
    intro h
    have hmem : DihedralGroup.sr (0 : ZMod n) ∈ E₀.1 := by
      change f₀ (DihedralGroup.sr 0) = 1
      simp [f₀]
    rw [h] at hmem
    change f₁ (DihedralGroup.sr 0) = 1 at hmem
    simp [f₁] at hmem
  have hne_B_E₀ : B ≠ E₀ := by
    intro h
    have hc := congrArg (fun K : {H : Subgroup (DihedralGroup n) // H.Normal} => Nat.card K.1) h
    rw [hcardB, hcardE₀] at hc
    omega
  have hne_B_E₁ : B ≠ E₁ := by
    intro h
    have hc := congrArg (fun K : {H : Subgroup (DihedralGroup n) // H.Normal} => Nat.card K.1) h
    rw [hcardB, hcardE₁] at hc
    omega
  have hne_B_T : B ≠ T := by
    intro h
    have hc := congrArg (fun K : {H : Subgroup (DihedralGroup n) // H.Normal} => Nat.card K.1) h
    rw [hcardB, hcardT] at hc
    omega
  have hne_E₀_T : E₀ ≠ T := by
    intro h
    have hc := congrArg (fun K : {H : Subgroup (DihedralGroup n) // H.Normal} => Nat.card K.1) h
    rw [hcardE₀, hcardT] at hc
    omega
  have hne_E₁_T : E₁ ≠ T := by
    intro h
    have hc := congrArg (fun K : {H : Subgroup (DihedralGroup n) // H.Normal} => Nat.card K.1) h
    rw [hcardE₁, hcardT] at hc
    omega
  let S : Finset {H : Subgroup (DihedralGroup n) // H.Normal} := {B, E₀, E₁, T}
  have hle : ∑ H ∈ S, Nat.card H.1 ≤ ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H.1 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsumS : ∑ H ∈ S, Nat.card H.1 = 4 * n + 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hne_B_E₀, hne_B_E₁, hne_B_T]),
      Finset.sum_insert (by simp [hne_E₀_E₁, hne_E₀_T]),
      Finset.sum_insert (by simp [hne_E₁_T]),
      Finset.sum_singleton, hcardB, hcardE₀, hcardE₁, hcardT]
    omega
  rw [hL, DihedralGroup.card] at hle
  omega

private lemma lgd_zmod_sub_of_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) :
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

private lemma lgd_sum_zmod_subgroups (n : ℕ) [NeZero n] :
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
      obtain ⟨K, _, huniq⟩ := lgd_zmod_sub_of_dvd hd
      exact (huniq H₁ hc).trans (huniq H₂ rfl).symm
    · rintro ⟨d, hd⟩
      obtain ⟨H, hH, _⟩ := lgd_zmod_sub_of_dvd (Nat.dvd_of_mem_divisors hd)
      exact ⟨H, Subtype.ext hH⟩
  let e : Subgroup (Multiplicative (ZMod n)) ≃ {d // d ∈ n.divisors} :=
    Equiv.ofBijective f hf_bij
  rw [← Finset.sum_coe_sort n.divisors (fun d => d), ← Equiv.sum_comp e]
  rfl

theorem dihedral_is_leinster_iff_odd_perfect (n : ℕ) [NeZero n] :
    IsLeinster (DihedralGroup n) ↔ Nat.Perfect n ∧ Odd n := by
  classical
  rcases Nat.even_or_odd n with heven | hodd
  · constructor
    · intro hL
      exact absurd hL (lgd_even_not_leinster heven)
    · rintro ⟨_, hodd'⟩
      exact absurd hodd' (Nat.not_odd_iff_even.mpr heven)
  · suffices h : IsLeinster (DihedralGroup n) ↔ Nat.Perfect n by
      exact ⟨fun hL => ⟨h.mp hL, hodd⟩, fun hp => h.mpr hp.1⟩
    unfold IsLeinster
    rw [DihedralGroup.card]
    let eFun : Option (Subgroup (Multiplicative (ZMod n))) →
        {H : Subgroup (DihedralGroup n) // H.Normal}
      | none => ⟨⊤, Subgroup.normal_top⟩
      | some K => ⟨K.map (lgdRotHom n),
          lgd_rot_subgroup_normal _ (Subgroup.map_le_range _ _)⟩
    have heInj : Function.Injective eFun := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some K =>
          exfalso
          have htop : (⊤ : Subgroup (DihedralGroup n)) = K.map (lgdRotHom n) :=
            congrArg Subtype.val hxy
          have hsr : DihedralGroup.sr (0 : ZMod n) ∈ K.map (lgdRotHom n) := by
            rw [← htop]; trivial
          obtain ⟨a, _, ha⟩ := hsr
          change DihedralGroup.r _ = DihedralGroup.sr 0 at ha
          cases ha
      | some K₁ =>
        cases y with
        | none =>
          exfalso
          have htop : K₁.map (lgdRotHom n) = ⊤ := congrArg Subtype.val hxy
          have hsr : DihedralGroup.sr (0 : ZMod n) ∈ K₁.map (lgdRotHom n) := by
            rw [htop]; trivial
          obtain ⟨a, _, ha⟩ := hsr
          change DihedralGroup.r _ = DihedralGroup.sr 0 at ha
          cases ha
        | some K₂ =>
          congr 1
          have hmap : K₁.map (lgdRotHom n) = K₂.map (lgdRotHom n) := congrArg Subtype.val hxy
          exact Subgroup.map_injective (lgdRotHom_inj n) hmap
    have heSurj : Function.Surjective eFun := by
      rintro ⟨H, hN⟩
      by_cases hle : H ≤ lgdRotSub n
      · refine ⟨some (H.comap (lgdRotHom n)), Subtype.ext ?_⟩
        dsimp only [eFun]
        ext g
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hg
          obtain ⟨i, rfl⟩ := lgd_mem_rotSub.mp (hle hg)
          exact ⟨Multiplicative.ofAdd i, hg, rfl⟩
      · refine ⟨none, Subtype.ext ?_⟩
        exact (lgd_odd_not_le_rot_eq_top hodd H hle).symm
    let e : Option (Subgroup (Multiplicative (ZMod n))) ≃
        {H : Subgroup (DihedralGroup n) // H.Normal} :=
      Equiv.ofBijective eFun ⟨heInj, heSurj⟩
    rw [← Equiv.sum_comp e, Fintype.sum_option]
    have hnone : Nat.card (e none).1 = 2 * n := by
      change Nat.card (⊤ : Subgroup (DihedralGroup n)) = 2 * n
      rw [Subgroup.card_top, Nat.card_eq_fintype_card, DihedralGroup.card]
    have hsome : ∀ K : Subgroup (Multiplicative (ZMod n)), Nat.card (e (some K)).1 = Nat.card K := by
      intro K
      change Nat.card (K.map (lgdRotHom n)) = Nat.card K
      exact Nat.card_congr (Subgroup.equivMapOfInjective K (lgdRotHom n) (lgdRotHom_inj n)).toEquiv.symm
    simp_rw [hnone, hsome, lgd_sum_zmod_subgroups]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hdiv_split : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n := by
      rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rw [hdiv_split, Nat.perfect_iff_sum_properDivisors hn_pos]
    omega

end OpenProofs.LeinsterGroup
