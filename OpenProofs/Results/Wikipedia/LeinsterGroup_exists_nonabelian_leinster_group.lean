import FormalConjectures.Wikipedia.LeinsterGroup

/-!
# `LeinsterGroup.exists_nonabelian_leinster_group`

Upstream: `LeinsterGroup.exists_nonabelian_leinster_group` (category research solved), `FormalConjectures/Wikipedia/LeinsterGroup.lean` line 98.
Proof idea: Take the non-abelian group `G = Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)` of order
`30`. Because `gcd(6, 5) = 1`, for every `(x, y) ∈ H` we have `(x, 1) = (x, y)^25 ∈ H` and
`(1, y) = (x, y)^6 ∈ H`, so every normal subgroup of `G` is uniquely a product `H₁.prod H₂` of a
normal subgroup of `S₃` and a subgroup of `C₅`. The normal subgroups of `S₃` are `{⊥, A₃, ⊤}`
(orders `1, 3, 6`) and the subgroups of `C₅` are `{⊥, ⊤}` (orders `1, 5`), giving six normal
subgroups whose orders sum to `(1 + 3 + 6) * (1 + 5) = 60 = 2 * 30`.
-/

open LeinsterGroup

namespace OpenProofs.LeinsterGroup

private abbrev lgnS3 := Equiv.Perm (Fin 3)
private abbrev lgnC5 := Multiplicative (ZMod 5)
private abbrev lgnG := lgnS3 × lgnC5

private lemma lgnS3_pow_six (x : lgnS3) : x ^ 6 = 1 := by
  have hcard : Fintype.card lgnS3 = 6 := by decide
  have h := pow_card_eq_one (x := x)
  rwa [hcard] at h

private lemma lgnC5_pow_five (y : lgnC5) : y ^ 5 = 1 := by
  have hcard : Fintype.card lgnC5 = 5 := by
    rw [Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
  have h := pow_card_eq_one (x := y)
  rwa [hcard] at h

private lemma lgnG_subgroup_prod (H : Subgroup lgnG) :
    H = (H.comap (MonoidHom.inl lgnS3 lgnC5)).prod (H.comap (MonoidHom.inr lgnS3 lgnC5)) := by
  ext ⟨x, y⟩
  constructor
  · intro hxy
    have h25 : (x, y) ^ 25 ∈ H := H.pow_mem hxy 25
    have hx : (x, (1 : lgnC5)) ∈ H := by
      have h1 : (x, y) ^ 25 = (x, (1 : lgnC5)) := by
        apply Prod.ext
        · change x ^ 25 = x
          calc
            x ^ 25 = x ^ (6 * 4 + 1) := rfl
            _ = (x ^ 6) ^ 4 * x := by rw [pow_add, pow_mul, pow_one]
            _ = x := by rw [lgnS3_pow_six, one_pow, one_mul]
        · change y ^ 25 = 1
          calc
            y ^ 25 = y ^ (5 * 5) := rfl
            _ = (y ^ 5) ^ 5 := by rw [pow_mul]
            _ = 1 := by simp [lgnC5_pow_five]
      rwa [← h1]
    have h6 : (x, y) ^ 6 ∈ H := H.pow_mem hxy 6
    have hy : ((1 : lgnS3), y) ∈ H := by
      have h1 : (x, y) ^ 6 = ((1 : lgnS3), y) := by
        apply Prod.ext
        · exact lgnS3_pow_six x
        · change y ^ 6 = y
          calc
            y ^ 6 = y ^ (5 + 1) := rfl
            _ = y ^ 5 * y := by rw [pow_add, pow_one]
            _ = y := by rw [lgnC5_pow_five, one_mul]
      rwa [← h1]
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    have hmul : (x, (1 : lgnC5)) * ((1 : lgnS3), y) = (x, y) := by apply Prod.ext <;> simp
    rw [← hmul]
    exact H.mul_mem hx hy

private lemma lgnA3_card : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [Nat.card_eq_fintype_card]
  have h : Fintype.card (alternatingGroup (Fin 3)) =
      Fintype.card {σ : lgnS3 // Equiv.Perm.sign σ = 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Equiv.Perm.mem_alternatingGroup)
  rw [h, Fintype.card_subtype]
  decide

private lemma lgnS3_odd_cases (σ : lgnS3) (hσA : σ ∉ alternatingGroup (Fin 3)) :
    σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  rw [Equiv.Perm.mem_alternatingGroup] at hσA
  revert σ hσA
  decide

private lemma lgnS3_all_cases (τ : lgnS3) :
    τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 2 ∨
      τ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ τ = Equiv.swap 0 2 * Equiv.swap 0 1 := by
  revert τ
  decide

private lemma lgnS3_normal_classify (H : Subgroup lgnS3) [hN : H.Normal] :
    H = ⊥ ∨ H = alternatingGroup (Fin 3) ∨ H = ⊤ := by
  by_cases hsub : H ≤ alternatingGroup (Fin 3)
  · have hdvd : Nat.card H ∣ Nat.card (alternatingGroup (Fin 3)) :=
      Subgroup.card_dvd_of_le hsub
    have hA3_card : Nat.card (alternatingGroup (Fin 3)) = 3 := lgnA3_card
    rw [hA3_card] at hdvd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
    · left
      exact (Subgroup.card_eq_one).mp h1
    · right; left
      exact Subgroup.eq_of_le_of_card_ge hsub (by rw [h3, hA3_card])
  · right; right
    have hex : ∃ σ ∈ H, σ ∉ alternatingGroup (Fin 3) := SetLike.not_le_iff_exists.mp hsub
    obtain ⟨σ, hσH, hσA⟩ := hex
    have hswap01 : Equiv.swap (0 : Fin 3) 1 ∈ H := by
      rcases lgnS3_odd_cases σ hσA with rfl | rfl | rfl
      · exact hσH
      · have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 2 * (Equiv.swap 1 2)⁻¹ =
            Equiv.swap 0 1 := by decide
        rw [← hconj]
        exact hN.conj_mem _ hσH _
      · have hconj : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 * (Equiv.swap 0 2)⁻¹ =
            Equiv.swap 0 1 := by decide
        rw [← hconj]
        exact hN.conj_mem _ hσH _
    have hswap02 : Equiv.swap (0 : Fin 3) 2 ∈ H := by
      have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ =
          Equiv.swap 0 2 := by decide
      rw [← hconj]
      exact hN.conj_mem _ hswap01 _
    have hswap12 : Equiv.swap (1 : Fin 3) 2 ∈ H := by
      have hconj : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ =
          Equiv.swap 1 2 := by decide
      rw [← hconj]
      exact hN.conj_mem _ hswap01 _
    have hcyc1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 ∈ H := H.mul_mem hswap01 hswap02
    have hcyc2 : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 ∈ H := H.mul_mem hswap02 hswap01
    rw [eq_top_iff]
    intro τ _
    rcases lgnS3_all_cases τ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hswap01
    · exact hswap02
    · exact hswap12
    · exact hcyc1
    · exact hcyc2

private lemma lgnC5_classify (H : Subgroup lgnC5) : H = ⊥ ∨ H = ⊤ := by
  have hdvd : Nat.card H ∣ Nat.card lgnC5 := Subgroup.card_subgroup_dvd_card H
  have h5 : Nat.card lgnC5 = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
  rw [h5] at hdvd
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd with h1 | h5'
  · left
    exact Subgroup.card_eq_one.mp h1
  · right
    exact Subgroup.eq_top_of_card_eq H (by rw [h5', h5])

private def lgnS3Sub : Fin 3 → Subgroup lgnS3
  | 0 => ⊥
  | 1 => alternatingGroup (Fin 3)
  | 2 => ⊤

private def lgnC5Sub : Fin 2 → Subgroup lgnC5
  | 0 => ⊥
  | 1 => ⊤

private lemma lgnS3Sub_normal (i : Fin 3) : (lgnS3Sub i).Normal := by
  fin_cases i
  · exact Subgroup.normal_bot
  · change (alternatingGroup (Fin 3)).Normal
    infer_instance
  · exact Subgroup.normal_top

private lemma lgnS3Sub_card (i : Fin 3) :
    Nat.card (lgnS3Sub i) = match i with | 0 => 1 | 1 => 3 | 2 => 6 := by
  fin_cases i
  · simp [lgnS3Sub]
  · exact lgnA3_card
  · change Nat.card (⊤ : Subgroup lgnS3) = 6
    rw [Subgroup.card_top, Nat.card_eq_fintype_card]
    decide

private lemma lgnC5Sub_card (j : Fin 2) :
    Nat.card (lgnC5Sub j) = match j with | 0 => 1 | 1 => 5 := by
  fin_cases j
  · simp [lgnC5Sub]
  · change Nat.card (⊤ : Subgroup lgnC5) = 5
    rw [Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]

theorem exists_nonabelian_leinster_group :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G),
      IsLeinster G ∧ ¬ ∀ (a b : G), a * b = b * a := by
  classical
  refine ⟨lgnG, inferInstance, inferInstance, ?_, ?_⟩
  · unfold IsLeinster
    have hcardG : Fintype.card lgnG = 30 := by
      rw [Fintype.card_prod]
      have h1 : Fintype.card lgnS3 = 6 := by decide
      have h2 : Fintype.card lgnC5 = 5 := by
        rw [Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
      rw [h1, h2]
    rw [hcardG]
    let eFun : Fin 3 × Fin 2 → {H : Subgroup lgnG // H.Normal} := fun p =>
      ⟨(lgnS3Sub p.1).prod (lgnC5Sub p.2), by
        have := lgnS3Sub_normal p.1
        have : (lgnC5Sub p.2).Normal := Subgroup.normal_of_isMulCommutative _
        exact Subgroup.prod_normal _ _⟩
    have heInj : Function.Injective eFun := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have hsub : (lgnS3Sub i₁).prod (lgnC5Sub j₁) = (lgnS3Sub i₂).prod (lgnC5Sub j₂) :=
        congrArg Subtype.val h
      have h1 : lgnS3Sub i₁ = lgnS3Sub i₂ := by
        ext x
        have := SetLike.ext_iff.mp hsub (x, 1)
        simpa [Subgroup.mem_prod] using this
      have h2 : lgnC5Sub j₁ = lgnC5Sub j₂ := by
        ext y
        have := SetLike.ext_iff.mp hsub (1, y)
        simpa [Subgroup.mem_prod] using this
      have hi : i₁ = i₂ := by
        have hc := congrArg (fun K : Subgroup lgnS3 => Nat.card K) h1
        rw [lgnS3Sub_card i₁, lgnS3Sub_card i₂] at hc
        fin_cases i₁ <;> fin_cases i₂ <;> simp_all
      have hj : j₁ = j₂ := by
        have hc := congrArg (fun K : Subgroup lgnC5 => Nat.card K) h2
        rw [lgnC5Sub_card j₁, lgnC5Sub_card j₂] at hc
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all
      exact Prod.ext hi hj
    have heSurj : Function.Surjective eFun := by
      rintro ⟨H, hN⟩
      let H₁ := H.comap (MonoidHom.inl lgnS3 lgnC5)
      let H₂ := H.comap (MonoidHom.inr lgnS3 lgnC5)
      have hH : H = H₁.prod H₂ := lgnG_subgroup_prod H
      have hN₁ : H₁.Normal := Subgroup.Normal.comap hN _
      have hi : ∃ i : Fin 3, lgnS3Sub i = H₁ := by
        rcases lgnS3_normal_classify H₁ with h | h | h
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
        · exact ⟨2, h.symm⟩
      have hj : ∃ j : Fin 2, lgnC5Sub j = H₂ := by
        rcases lgnC5_classify H₂ with h | h
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
      obtain ⟨i, hi⟩ := hi
      obtain ⟨j, hj⟩ := hj
      refine ⟨(i, j), Subtype.ext ?_⟩
      dsimp only [eFun]
      rw [hi, hj, ← hH]
    let e : Fin 3 × Fin 2 ≃ {H : Subgroup lgnG // H.Normal} :=
      Equiv.ofBijective eFun ⟨heInj, heSurj⟩
    rw [← Equiv.sum_comp e]
    have hterm : ∀ p : Fin 3 × Fin 2,
        Nat.card (e p).1 = Nat.card (lgnS3Sub p.1) * Nat.card (lgnC5Sub p.2) := by
      intro p
      change Nat.card ((lgnS3Sub p.1).prod (lgnC5Sub p.2)) = _
      have heq : ↥((lgnS3Sub p.1).prod (lgnC5Sub p.2)) ≃ ↥(lgnS3Sub p.1) × ↥(lgnC5Sub p.2) :=
        { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
          invFun := fun z => ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq, Nat.card_prod]
    simp_rw [hterm, lgnS3Sub_card, lgnC5Sub_card]
    decide
  · intro hcomm
    have h := hcomm (Equiv.swap 0 1, 1) (Equiv.swap 1 2, 1)
    have h1 := congrArg Prod.fst h
    revert h1
    decide

end OpenProofs.LeinsterGroup
