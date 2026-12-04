import FormalConjectures.Wikipedia.InverseGalois

/-!
# `InverseGalois.inverse_galois_problem.variants.abelian`

Upstream: `InverseGalois.inverse_galois_problem.variants.abelian` (category research solved), `FormalConjectures/Wikipedia/InverseGalois.lean` line 70.
Proof idea: Let `m = |G|` and choose `m` strictly increasing primes `p i ≡ 1 (mod m)` using
`Nat.exists_prime_gt_modEq_one` (elementary cyclotomic prime divisors). Set `N = ∏ i, p i`.
For each `i`, `(ZMod (p i))ˣ` is cyclic of order `p i - 1` divisible by `m`, so there is a group
homomorphism `φ i : (ZMod (p i))ˣ →* G` hitting the `i`-th element of `G`. Since `G` is abelian,
taking the pointwise product `f ↦ ∏ i, φ i (f i)` yields a surjection `∏ i, (ZMod (p i))ˣ ↠ G`.
Composing with `Gal(ℚ(ζ_N)/ℚ) ≃* (ZMod N)ˣ` (`IsCyclotomicExtension.autEquivPow` and
`Polynomial.cyclotomic.irreducible_rat`) and the Chinese remainder theorem (`ZMod.prodEquivPi`)
gives a surjective homomorphism `ψ : Gal(ℚ(ζ_N)/ℚ) →* G`. The fixed field `L = fixedField ψ.ker`
is Galois over `ℚ` with Galois group isomorphic to `Gal(ℚ(ζ_N)/ℚ) ⧸ ψ.ker ≃* G`.
-/

open InverseGalois

namespace OpenProofs.InverseGalois

section Aux

private lemma ig_exists_strictMono_primes (m : ℕ) (hm : m ≠ 0) :
    ∀ k : ℕ, ∃ p : Fin k → ℕ,
      StrictMono p ∧ (∀ i, (p i).Prime) ∧ (∀ i, p i ≡ 1 [MOD m])
  | 0 => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1 => by
      obtain ⟨p, hmono, hprime, hmod⟩ := ig_exists_strictMono_primes m hm k
      let B : ℕ := if hk : 0 < k then p ⟨k - 1, by omega⟩ else 0
      obtain ⟨q, hqp, hBq, hqmod⟩ := Nat.exists_prime_gt_modEq_one B hm
      let p' : Fin (k + 1) → ℕ := fun i => if h : i.val < k then p ⟨i.val, h⟩ else q
      refine ⟨p', ?_, ?_, ?_⟩
      · intro i j hij
        by_cases hj : j.val < k
        · have hi : i.val < k := Nat.lt_trans hij hj
          simp only [p', dif_pos hi, dif_pos hj]
          exact hmono (show (⟨i.val, hi⟩ : Fin k) < ⟨j.val, hj⟩ from hij)
        · have hi : i.val < k := by omega
          have hk : 0 < k := by omega
          simp only [p', dif_pos hi, dif_neg hj]
          have hle : p ⟨i.val, hi⟩ ≤ B := by
            simp only [B, dif_pos hk]
            exact hmono.monotone (show (⟨i.val, hi⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ by
              change i.val ≤ k - 1; omega)
          exact lt_of_le_of_lt hle hBq
      · intro i
        by_cases hi : i.val < k
        · simp only [p', dif_pos hi]; exact hprime _
        · simp only [p', dif_neg hi]; exact hqp
      · intro i
        by_cases hi : i.val < k
        · simp only [p', dif_pos hi]; exact hmod _
        · simp only [p', dif_neg hi]; exact hqmod

private lemma ig_exists_hom_hitting {G : Type*} [Group G] {p m : ℕ}
    (hp : p.Prime) (g : G) (hgm : g ^ m = 1) (hmod : p ≡ 1 [MOD m]) :
    ∃ (φ : (ZMod p)ˣ →* G) (u : (ZMod p)ˣ), φ u = g := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let eu : (ZMod p)ˣ ≃ {x : ZMod p // x ≠ 0} :=
    { toFun := fun x => ⟨x.val, x.ne_zero⟩
      invFun := fun x => Units.mk0 x.1 x.2
      left_inv := fun x => Units.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_congr eu, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card p]
  have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun x _ => hu x
  have heq_sub : Subgroup.zpowers u ≃ (ZMod p)ˣ :=
    (Equiv.setCongr (congrArg SetLike.coe htop)).trans Subgroup.topEquiv.toEquiv
  have hord : orderOf u = p - 1 := by
    rw [← Fintype.card_zpowers, Fintype.card_congr heq_sub, hcard_u]
  have hmdvd : m ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
  have hg_ord : g ^ orderOf u = 1 := by
    rcases hmdvd with ⟨r, hr⟩
    rw [hord, hr, pow_mul, hgm, one_pow]
  let exp : (ZMod p)ˣ → ℤ := fun x => (hu x).choose
  have hexp : ∀ x : (ZMod p)ˣ, u ^ exp x = x := fun x => (hu x).choose_spec
  have hzpow_eq : ∀ a b : ℤ, u ^ a = u ^ b → g ^ a = g ^ b := by
    intro a b hab
    have h1 : u ^ (a - b) = 1 := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg, hab, mul_inv_cancel]
    have hdvd : (orderOf u : ℤ) ∣ a - b := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rcases hdvd with ⟨r, hr⟩
    have hg1 : g ^ (a - b) = 1 := by
      rw [hr, zpow_mul, zpow_natCast, hg_ord, one_zpow]
    have hmul := congrArg (· * g ^ b) hg1
    simpa [← zpow_add] using hmul
  let φ : (ZMod p)ˣ →* G :=
    { toFun := fun x => g ^ exp x
      map_one' := by
        rw [← zpow_zero g]
        exact hzpow_eq _ 0 (by rw [hexp 1, zpow_zero])
      map_mul' := fun x y => by
        rw [← zpow_add]
        exact hzpow_eq _ _ (by rw [zpow_add, hexp, hexp, hexp]) }
  refine ⟨φ, u, ?_⟩
  change g ^ exp u = g
  exact (hzpow_eq (exp u) 1 (by rw [hexp u, zpow_one])).trans (zpow_one g)

end Aux

theorem inverse_galois_problem.variants.abelian
    {G : Type*} [Fintype G] [CommGroup G] :
    IsRealizable ℚ G := by
  classical
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  let e : Fin m ≃ G := (Fintype.equivFin G).symm
  obtain ⟨p, hp_mono, hp_prime, hp_mod⟩ := ig_exists_strictMono_primes m hm_pos.ne' m
  have hcop : Pairwise (Function.onFun Nat.Coprime p) := fun i j hij =>
    (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr (hp_mono.injective.ne hij)
  let N : ℕ := ∏ i : Fin m, p i
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (hp_prime i).pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  let crt : ZMod N ≃+* ((i : Fin m) → ZMod (p i)) := ZMod.prodEquivPi p hcop
  let π : (ZMod N)ˣ →* ((i : Fin m) → (ZMod (p i))ˣ) :=
    { toFun := fun x i =>
        Units.map ((Pi.evalRingHom (fun j => ZMod (p j)) i).comp crt.toRingHom).toMonoidHom x
      map_one' := by funext i; simp
      map_mul' := fun x y => by funext i; simp }
  have hπ_surj : Function.Surjective π := by
    intro f
    let u : ((i : Fin m) → ZMod (p i))ˣ :=
      { val := fun i => (f i).val
        inv := fun i => (f i).inv
        val_inv := funext fun i => (f i).val_inv
        inv_val := funext fun i => (f i).inv_val }
    refine ⟨Units.map crt.symm.toRingHom.toMonoidHom u, ?_⟩
    funext i
    apply Units.ext
    change (crt (crt.symm (fun j => (f j).val))) i = (f i).val
    rw [crt.apply_symm_apply]
  have hhex : ∀ i : Fin m, ∃ (φ : (ZMod (p i))ˣ →* G) (u : (ZMod (p i))ˣ), φ u = e i := fun i =>
    ig_exists_hom_hitting (hp_prime i) (e i) (pow_card_eq_one (x := e i)) (hp_mod i)
  let φ : (i : Fin m) → (ZMod (p i))ˣ →* G := fun i => (hhex i).choose
  let u : (i : Fin m) → (ZMod (p i))ˣ := fun i => (hhex i).choose_spec.choose
  have hφu : ∀ i : Fin m, φ i (u i) = e i := fun i => (hhex i).choose_spec.choose_spec
  let Φ : ((i : Fin m) → (ZMod (p i))ˣ) →* G :=
    { toFun := fun f => ∏ i : Fin m, φ i (f i)
      map_one' := by simp
      map_mul' := fun f g => by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  have hΦ_surj : Function.Surjective Φ := by
    intro g
    let i : Fin m := e.symm g
    let f : (j : Fin m) → (ZMod (p j))ˣ := fun j =>
      if h : j = i then h.symm ▸ u i else 1
    refine ⟨f, ?_⟩
    show ∏ j : Fin m, φ j (f j) = g
    rw [Finset.prod_eq_single i]
    · simp only [f, ↓reduceDIte, hφu i, i, Equiv.apply_symm_apply]
    · intro j _ hji
      simp only [f, dif_neg hji, map_one]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr hN_pos.ne'⟩
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
    have h0 := CyclotomicField.isCyclotomicExtension N ℚ
    refine ⟨fun ha ha' => h0.1 ha ha', fun x => ?_⟩
    refine Algebra.adjoin_induction (hx := h0.2 x)
      (fun _ hb => Algebra.subset_adjoin hb)
      (fun q => by
        rw [eq_ratCast, ← eq_ratCast (algebraMap ℚ (CyclotomicField N ℚ))]
        exact Subalgebra.algebraMap_mem _ q)
      (fun _ _ _ _ h1 h2 => Subalgebra.add_mem _ h1 h2)
      (fun _ _ _ _ h1 h2 => Subalgebra.mul_mem _ h1 h2)
  have : IsGalois ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  have : FiniteDimensional ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.finite_of_singleton N ℚ (CyclotomicField N ℚ)
  let eGal : (CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) ≃* (ZMod N)ˣ :=
    IsCyclotomicExtension.autEquivPow (CyclotomicField N ℚ)
      (Polynomial.cyclotomic.irreducible_rat hN_pos)
  let ψ : (CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) →* G :=
    (Φ.comp π).comp eGal.toMonoidHom
  have hψ_surj : Function.Surjective ψ := (hΦ_surj.comp hπ_surj).comp eGal.surjective
  let H : Subgroup (CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) := ψ.ker
  let L : IntermediateField ℚ (CyclotomicField N ℚ) := IntermediateField.fixedField H
  have hgalL : IsGalois ℚ L := IsGalois.of_fixedField_normal_subgroup H
  let iso1 : ((CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) ⧸ H) ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
  let iso2 : ((CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) ⧸ H) ≃* (L ≃ₐ[ℚ] L) :=
    IsGalois.normalAutEquivQuotient H
  exact ⟨⟨L, inferInstance, inferInstance, hgalL, iso1.symm.trans iso2⟩⟩

end OpenProofs.InverseGalois
