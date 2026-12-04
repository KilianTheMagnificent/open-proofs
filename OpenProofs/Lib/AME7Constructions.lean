import FormalConjectures.OpenQuantumProblems.«35»

/-!
# Reusable `AME(7, d)` Constructions and Tensor Product Closure

Provides three verified building blocks for the complete seven-party AME classification
(`OpenQuantumProblem35.ame_7_exists_iff`):
1. Tensor-product closure `ame7c_existsAME_mul`: `ExistsAME n d₁ → ExistsAME n d₂ → ExistsAME n (d₁ * d₂)`.
2. `ame7c_exists_four : ExistsAME 7 4` via a circulant `GF(4)` graph state on `7` ququarts
   with first row `(0, 1, ω, ω², ω², ω, 1)` and exact amplitudes `(±1) / 128`.
3. `ame7c_exists_eight : ExistsAME 7 8` via the `[7, 3, 5]_8` Vandermonde MDS code over `GF(8)`.
Also exposes `ame7c_det3`, `ame7c_cramer3`, `ame7c_sum_fin7_of_three`, and `ame7c_splitConfig`.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.Lib

/- ### Generic `3 × 3` determinant, Cramer elimination, and `Fin 7` helpers -/

def ame7c_det3 {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

theorem ame7c_cramer3 {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 v0 v1 v2 : R)
    (h0 : a00 * v0 + a01 * v1 + a02 * v2 = 0)
    (h1 : a10 * v0 + a11 * v1 + a12 * v2 = 0)
    (h2 : a20 * v0 + a21 * v1 + a22 * v2 = 0) :
    ame7c_det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 * v0 = 0 ∧
    ame7c_det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 * v1 = 0 ∧
    ame7c_det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 * v2 = 0 := by
  dsimp only [ame7c_det3]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (a11 * a22 - a12 * a21) * h0 +
      (a02 * a21 - a01 * a22) * h1 + (a01 * a12 - a02 * a11) * h2
  · linear_combination (a12 * a20 - a10 * a22) * h0 +
      (a00 * a22 - a02 * a20) * h1 + (a02 * a10 - a00 * a12) * h2
  · linear_combination (a10 * a21 - a11 * a20) * h0 +
      (a01 * a20 - a00 * a21) * h1 + (a00 * a11 - a01 * a10) * h2

lemma ame7c_sum_fin7_of_three {M : Type*} [AddCommMonoid M]
    (s0 s1 s2 : Fin 7) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (f : Fin 7 → M) (hzero : ∀ i : Fin 7, i ≠ s0 → i ≠ s1 → i ≠ s2 → f i = 0) :
    ∑ i : Fin 7, f i = f s0 + f s1 + f s2 := by
  have hsub :
      ∑ i ∈ ({s0, s1, s2} : Finset (Fin 7)), f i = ∑ i : Fin 7, f i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hzero i hi.1 hi.2.1 hi.2.2
  rw [← hsub, Finset.sum_insert (by simp [h01, h02]),
    Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
  ac_rfl

def ame7c_shift7 (t i : Fin 7) : Fin 7 :=
  ⟨(i.1 + t.1) % 7, Nat.mod_lt _ (by decide)⟩

def ame7c_unShift7 (t i : Fin 7) : Fin 7 :=
  ⟨(i.1 + 7 - t.1) % 7, Nat.mod_lt _ (by decide)⟩

lemma ame7c_shift7_unShift7 (t i : Fin 7) : ame7c_shift7 t (ame7c_unShift7 t i) = i := by
  revert t i; decide

lemma ame7c_unShift7_self (t : Fin 7) : ame7c_unShift7 t t = 0 := by
  revert t; decide

lemma ame7c_shift7_inj (t : Fin 7) {i j : Fin 7} (h : ame7c_shift7 t i = ame7c_shift7 t j) :
    i = j := by
  revert t i j h; decide

lemma ame7c_unShift7_inj (t : Fin 7) {i j : Fin 7} (h : ame7c_unShift7 t i = ame7c_unShift7 t j) :
    i = j := by
  revert t i j h; decide

/- ### Part 1: Tensor product closure `ExistsAME n d₁ → ExistsAME n d₂ → ExistsAME n (d₁ * d₂)` -/

def ame7c_splitConfig (k d₁ d₂ : ℕ) :
    Config k (d₁ * d₂) ≃ Config k d₁ × Config k d₂ where
  toFun w :=
    (fun i => ((finProdFinEquiv (m := d₁) (n := d₂)).symm (w i)).1,
     fun i => ((finProdFinEquiv (m := d₁) (n := d₂)).symm (w i)).2)
  invFun p i := finProdFinEquiv (m := d₁) (n := d₂) (p.1 i, p.2 i)
  left_inv w := by
    funext i
    exact (finProdFinEquiv (m := d₁) (n := d₂)).apply_symm_apply (w i)
  right_inv p := by
    apply Prod.ext <;> funext i <;>
      simp [(finProdFinEquiv (m := d₁) (n := d₂)).symm_apply_apply]

lemma ame7c_splitConfig_permute_combine {n m d₁ d₂ : ℕ} (hm : m ≤ n)
    (π : Equiv.Perm (Fin n)) (x : Config m (d₁ * d₂)) (z : Config (n - m) (d₁ * d₂)) :
    ame7c_splitConfig n d₁ d₂
        (permuteConfig π (combineFirst (n := n) (d := d₁ * d₂) m hm x z)) =
      (permuteConfig π (combineFirst (n := n) (d := d₁) m hm
          (ame7c_splitConfig m d₁ d₂ x).1 (ame7c_splitConfig (n - m) d₁ d₂ z).1),
       permuteConfig π (combineFirst (n := n) (d := d₂) m hm
          (ame7c_splitConfig m d₁ d₂ x).2 (ame7c_splitConfig (n - m) d₁ d₂ z).2)) := by
  apply Prod.ext <;> funext i <;>
    (dsimp only [ame7c_splitConfig, Equiv.coe_fn_mk, permuteConfig, combineFirst];
     by_cases h : (π i).1 < m <;> simp [h])

private noncomputable def ame7c_tensorState {n d₁ d₂ : ℕ}
    (ψ₁ : StateVector n d₁) (ψ₂ : StateVector n d₂) : StateVector n (d₁ * d₂) :=
  mkStateVector fun w =>
    ψ₁ (ame7c_splitConfig n d₁ d₂ w).1 * ψ₂ (ame7c_splitConfig n d₁ d₂ w).2

theorem ame7c_existsAME_mul {n d₁ d₂ : ℕ}
    (h1 : ExistsAME n d₁) (h2 : ExistsAME n d₂) :
    ExistsAME n (d₁ * d₂) := by
  rcases h1 with ⟨ψ₁, hψ₁⟩
  rcases h2 with ⟨ψ₂, hψ₂⟩
  refine ⟨ame7c_tensorState ψ₁ ψ₂, ?_, ?_⟩
  · have hn1 : ‖ψ₁‖ ^ 2 = 1 := (isNormalized_iff_norm_sq_eq_one ψ₁).1 hψ₁.1
    have hn2 : ‖ψ₂‖ ^ 2 = 1 := (isNormalized_iff_norm_sq_eq_one ψ₂).1 hψ₂.1
    have heq1 : ‖ψ₁‖ ^ 2 = ∑ x : Config n d₁, ‖ψ₁ x‖ ^ 2 := by
      simpa using (EuclideanSpace.norm_sq_eq ψ₁)
    have heq2 : ‖ψ₂‖ ^ 2 = ∑ y : Config n d₂, ‖ψ₂ y‖ ^ 2 := by
      simpa using (EuclideanSpace.norm_sq_eq ψ₂)
    have hnorm : ‖ame7c_tensorState ψ₁ ψ₂‖ ^ 2 = 1 := by
      calc
        ‖ame7c_tensorState ψ₁ ψ₂‖ ^ 2
            = ∑ w : Config n (d₁ * d₂), ‖ame7c_tensorState ψ₁ ψ₂ w‖ ^ 2 := by
              simpa using (EuclideanSpace.norm_sq_eq (ame7c_tensorState ψ₁ ψ₂))
        _ = ∑ p : Config n d₁ × Config n d₂,
              ‖ame7c_tensorState ψ₁ ψ₂ ((ame7c_splitConfig n d₁ d₂).symm p)‖ ^ 2 := by
              exact ((ame7c_splitConfig n d₁ d₂).symm.sum_comp _).symm
        _ = ∑ p : Config n d₁ × Config n d₂, ‖ψ₁ p.1‖ ^ 2 * ‖ψ₂ p.2‖ ^ 2 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [ame7c_tensorState, mkStateVector_apply, Equiv.apply_symm_apply,
                norm_mul, mul_pow]
        _ = (∑ x : Config n d₁, ‖ψ₁ x‖ ^ 2) * (∑ y : Config n d₂, ‖ψ₂ y‖ ^ 2) := by
              rw [Fintype.sum_prod_type]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 := by rw [← heq1, ← heq2]
        _ = 1 := by rw [hn1, hn2, mul_one]
    exact (isNormalized_iff_norm_sq_eq_one _).2 hnorm
  · intro π
    set m := n / 2
    have hm : m ≤ n := Nat.div_le_self n 2
    have hred1 := hψ₁.2 π
    have hred2 := hψ₂.2 π
    ext x y
    set x₁ := (ame7c_splitConfig m d₁ d₂ x).1
    set x₂ := (ame7c_splitConfig m d₁ d₂ x).2
    set y₁ := (ame7c_splitConfig m d₁ d₂ y).1
    set y₂ := (ame7c_splitConfig m d₁ d₂ y).2
    have hprod :
        reducedDensityFirst (n := n) (d := d₁ * d₂) m hm
            (permuteState π (ame7c_tensorState ψ₁ ψ₂)) x y =
          reducedDensityFirst (n := n) (d := d₁) m hm (permuteState π ψ₁) x₁ y₁ *
            reducedDensityFirst (n := n) (d := d₂) m hm (permuteState π ψ₂) x₂ y₂ := by
      unfold reducedDensityFirst
      rw [← (ame7c_splitConfig (n - m) d₁ d₂).symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ z₁ : Config (n - m) d₁, ∀ z₂ : Config (n - m) d₂,
          permuteState π (ame7c_tensorState ψ₁ ψ₂)
              (combineFirst (n := n) (d := d₁ * d₂) m hm x
                ((ame7c_splitConfig (n - m) d₁ d₂).symm (z₁, z₂))) *
            star (permuteState π (ame7c_tensorState ψ₁ ψ₂)
              (combineFirst (n := n) (d := d₁ * d₂) m hm y
                ((ame7c_splitConfig (n - m) d₁ d₂).symm (z₁, z₂)))) =
            (permuteState π ψ₁ (combineFirst (n := n) (d := d₁) m hm x₁ z₁) *
              star (permuteState π ψ₁ (combineFirst (n := n) (d := d₁) m hm y₁ z₁))) *
            (permuteState π ψ₂ (combineFirst (n := n) (d := d₂) m hm x₂ z₂) *
              star (permuteState π ψ₂ (combineFirst (n := n) (d := d₂) m hm y₂ z₂))) := by
        intro z₁ z₂
        simp only [permuteState_apply, ame7c_tensorState, mkStateVector_apply,
          ame7c_splitConfig_permute_combine, Equiv.apply_symm_apply, star_mul']
        dsimp only [x₁, x₂, y₁, y₂]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod]
    have hm1 : reducedDensityFirst (n := n) (d := d₁) m hm (permuteState π ψ₁) x₁ y₁ =
        maximallyMixed m d₁ x₁ y₁ := congrFun (congrFun hred1 x₁) y₁
    have hm2 : reducedDensityFirst (n := n) (d := d₂) m hm (permuteState π ψ₂) x₂ y₂ =
        maximallyMixed m d₂ x₂ y₂ := congrFun (congrFun hred2 x₂) y₂
    rw [hm1, hm2]
    simp only [maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hcard : Fintype.card (Config m (d₁ * d₂)) =
        Fintype.card (Config m d₁) * Fintype.card (Config m d₂) := by
      rw [Fintype.card_congr (ame7c_splitConfig m d₁ d₂), Fintype.card_prod]
    have heq_iff : x = y ↔ x₁ = y₁ ∧ x₂ = y₂ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · intro ⟨ha, hb⟩
        exact (ame7c_splitConfig m d₁ d₂).injective (Prod.ext ha hb)
    by_cases hxy : x = y
    · rcases heq_iff.mp hxy with ⟨ha, hb⟩
      rw [if_pos hxy, if_pos ha, if_pos hb, hcard]
      push_cast
      rw [mul_inv]
      ring
    · rw [if_neg hxy, mul_zero]
      by_cases ha : x₁ = y₁
      · have hb : x₂ ≠ y₂ := fun h => hxy (heq_iff.mpr ⟨ha, h⟩)
        rw [if_neg hb, mul_zero, mul_zero]
      · rw [if_neg ha, mul_zero, zero_mul]

/- ### Part 2: `ExistsAME 7 4` via circulant `GF(4)` graph state -/

private def ame7c_gf4Add (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

private def ame7c_gf4Mul (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

private def ame7c_gf4TrRaw (a : Fin 4) : ZMod 2 :=
  if a.1 = 2 ∨ a.1 = 3 then 1 else 0

private structure ame7c_GF4 where
  ame7c_v4 : Fin 4

private lemma ame7c_GF4_ext {a b : ame7c_GF4} (h : a.ame7c_v4 = b.ame7c_v4) : a = b := by
  cases a; cases b; cases h; rfl

private instance ame7c_instZeroGF4 : Zero ame7c_GF4 := ⟨⟨0⟩⟩
private instance ame7c_instOneGF4 : One ame7c_GF4 := ⟨⟨1⟩⟩
private instance ame7c_instAddGF4 : Add ame7c_GF4 := ⟨fun a b => ⟨ame7c_gf4Add a.ame7c_v4 b.ame7c_v4⟩⟩
private instance ame7c_instMulGF4 : Mul ame7c_GF4 := ⟨fun a b => ⟨ame7c_gf4Mul a.ame7c_v4 b.ame7c_v4⟩⟩
private instance ame7c_instNegGF4 : Neg ame7c_GF4 := ⟨id⟩
private instance ame7c_instSubGF4 : Sub ame7c_GF4 := ⟨fun a b => a + b⟩

private instance ame7c_instCommRingGF4 : CommRing ame7c_GF4 where
  add_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF4_ext; revert a b c; decide
  zero_add a := by rcases a with ⟨a⟩; apply ame7c_GF4_ext; revert a; decide
  add_zero a := by rcases a with ⟨a⟩; apply ame7c_GF4_ext; revert a; decide
  nsmul := nsmulRec
  add_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; apply ame7c_GF4_ext; revert a b; decide
  left_distrib a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF4_ext; revert a b c; decide
  right_distrib a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF4_ext; revert a b c; decide
  zero_mul a := by rcases a with ⟨a⟩; apply ame7c_GF4_ext; revert a; decide
  mul_zero a := by rcases a with ⟨a⟩; apply ame7c_GF4_ext; revert a; decide
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF4_ext; revert a b c; decide
  one_mul a := by rcases a with ⟨a⟩; apply ame7c_GF4_ext; revert a; decide
  mul_one a := by rcases a with ⟨a⟩; apply ame7c_GF4_ext; revert a; decide
  mul_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; apply ame7c_GF4_ext; revert a b; decide
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := by rcases a with ⟨a⟩; apply ame7c_GF4_ext; revert a; decide

private lemma ame7c_gf4_add_self (a : ame7c_GF4) : a + a = 0 :=
  neg_add_cancel a

private lemma ame7c_gf4Mul_eq_zero_raw (a b : Fin 4) (h : ame7c_gf4Mul a b = 0) :
    a = 0 ∨ b = 0 := by
  revert a b h; decide

private lemma ame7c_gf4_mul_eq_zero {a b : ame7c_GF4} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  rcases ame7c_gf4Mul_eq_zero_raw a b (congrArg ame7c_GF4.ame7c_v4 h) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma ame7c_gf4_add_self_raw (a b : Fin 4) : ame7c_gf4Add (ame7c_gf4Add a b) b = a := by
  revert a b; decide

private def ame7c_gf4Tr : ame7c_GF4 →+ ZMod 2 where
  toFun a := ame7c_gf4TrRaw a.ame7c_v4
  map_zero' := by decide
  map_add' a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert a b; decide

private lemma ame7c_exists_gf4Tr_mul {c : ame7c_GF4} (hc : c ≠ 0) :
    ∃ a : Fin 4, ame7c_gf4Tr (⟨a⟩ * c) = 1 := by
  rcases c with ⟨c⟩
  have hc' : c ≠ 0 := fun h => hc (by rw [h]; rfl)
  clear hc
  have hex : ∃ a : Fin 4, ame7c_gf4TrRaw (ame7c_gf4Mul a c) = 1 := by
    revert c hc'; decide
  exact hex

private def ame7c_gamma4 (i j : Fin 7) : Fin 4 :=
  match (j.1 + 7 - i.1) % 7 with
  | 1 | 6 => 1
  | 2 | 5 => 2
  | 3 | 4 => 3
  | _ => 0

private lemma ame7c_gamma4_shift (t i j : Fin 7) :
    ame7c_gamma4 (ame7c_shift7 t i) (ame7c_shift7 t j) = ame7c_gamma4 i j := by
  revert t i j; decide

private def ame7c_gamma4G (i j : Fin 7) : ame7c_GF4 := ⟨ame7c_gamma4 i j⟩

private lemma ame7c_gamma4G_self (i : Fin 7) : ame7c_gamma4G i i = 0 := by
  apply ame7c_GF4_ext; revert i; decide

private lemma ame7c_gamma4G_symm (i j : Fin 7) : ame7c_gamma4G i j = ame7c_gamma4G j i := by
  apply ame7c_GF4_ext; revert i j; decide

private def ame7c_gf4Det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Fin 4) : Fin 4 :=
  ame7c_gf4Add
    (ame7c_gf4Add
      (ame7c_gf4Mul a00 (ame7c_gf4Add (ame7c_gf4Mul a11 a22) (ame7c_gf4Mul a12 a21)))
      (ame7c_gf4Mul a01 (ame7c_gf4Add (ame7c_gf4Mul a10 a22) (ame7c_gf4Mul a12 a20))))
    (ame7c_gf4Mul a02 (ame7c_gf4Add (ame7c_gf4Mul a10 a21) (ame7c_gf4Mul a11 a20)))

private lemma ame7c_det3_gf4 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Fin 4) :
    ame7c_det3 (⟨a00⟩ : ame7c_GF4) ⟨a01⟩ ⟨a02⟩ ⟨a10⟩ ⟨a11⟩ ⟨a12⟩ ⟨a20⟩ ⟨a21⟩ ⟨a22⟩ =
      ⟨ame7c_gf4Det3 a00 a01 a02 a10 a11 a12 a20 a21 a22⟩ := rfl

private def ame7c_wit4Ord (x y : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  match x.1, y.1 with
  | 1, 2 => (3, 4, 5) | 1, 3 => (2, 4, 5) | 1, 4 => (2, 3, 5)
  | 1, 5 => (3, 4, 6) | 1, 6 => (2, 3, 4) | 2, 3 => (5, 6, 1)
  | 2, 4 => (1, 3, 5) | 2, 5 => (6, 1, 3) | 2, 6 => (1, 3, 4)
  | 3, 4 => (5, 6, 1) | 3, 5 => (4, 6, 1) | 3, 6 => (1, 2, 4)
  | 4, 5 => (6, 1, 2) | 4, 6 => (2, 3, 5) | _, _ => (1, 2, 3)

private def ame7c_wit4 (a b : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  if a.1 < b.1 then ame7c_wit4Ord a b else ame7c_wit4Ord b a

private lemma ame7c_gamma4_inv0 (a b : Fin 7) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (ame7c_wit4 a b).1 ≠ 0 ∧ (ame7c_wit4 a b).1 ≠ a ∧ (ame7c_wit4 a b).1 ≠ b ∧
    (ame7c_wit4 a b).2.1 ≠ 0 ∧ (ame7c_wit4 a b).2.1 ≠ a ∧ (ame7c_wit4 a b).2.1 ≠ b ∧
    (ame7c_wit4 a b).2.2 ≠ 0 ∧ (ame7c_wit4 a b).2.2 ≠ a ∧ (ame7c_wit4 a b).2.2 ≠ b ∧
    ame7c_gf4Det3
      (ame7c_gamma4 (ame7c_wit4 a b).1 0) (ame7c_gamma4 (ame7c_wit4 a b).1 a) (ame7c_gamma4 (ame7c_wit4 a b).1 b)
      (ame7c_gamma4 (ame7c_wit4 a b).2.1 0) (ame7c_gamma4 (ame7c_wit4 a b).2.1 a) (ame7c_gamma4 (ame7c_wit4 a b).2.1 b)
      (ame7c_gamma4 (ame7c_wit4 a b).2.2 0) (ame7c_gamma4 (ame7c_wit4 a b).2.2 a) (ame7c_gamma4 (ame7c_wit4 a b).2.2 b) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert a b ha hb hab; decide)

private lemma ame7c_gamma4_invertible (s0 s1 s2 : Fin 7)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    ∃ r0 r1 r2 : Fin 7,
      (r0 ≠ s0 ∧ r0 ≠ s1 ∧ r0 ≠ s2) ∧
      (r1 ≠ s0 ∧ r1 ≠ s1 ∧ r1 ≠ s2) ∧
      (r2 ≠ s0 ∧ r2 ≠ s1 ∧ r2 ≠ s2) ∧
      ame7c_gf4Det3
        (ame7c_gamma4 r0 s0) (ame7c_gamma4 r0 s1) (ame7c_gamma4 r0 s2)
        (ame7c_gamma4 r1 s0) (ame7c_gamma4 r1 s1) (ame7c_gamma4 r1 s2)
        (ame7c_gamma4 r2 s0) (ame7c_gamma4 r2 s1) (ame7c_gamma4 r2 s2) ≠ 0 := by
  let a := ame7c_unShift7 s0 s1
  let b := ame7c_unShift7 s0 s2
  have ha : a ≠ 0 := fun h => h01 (ame7c_unShift7_inj s0 (ame7c_unShift7_self s0 |>.trans h.symm))
  have hb : b ≠ 0 := fun h => h02 (ame7c_unShift7_inj s0 (ame7c_unShift7_self s0 |>.trans h.symm))
  have hab : a ≠ b := fun h => h12 (ame7c_unShift7_inj s0 h)
  have h := ame7c_gamma4_inv0 a b ha hb hab
  let q0 := (ame7c_wit4 a b).1
  let q1 := (ame7c_wit4 a b).2.1
  let q2 := (ame7c_wit4 a b).2.2
  have hs0 : ame7c_shift7 s0 0 = s0 := by rw [← ame7c_unShift7_self s0, ame7c_shift7_unShift7]
  have hs1 : ame7c_shift7 s0 a = s1 := ame7c_shift7_unShift7 s0 s1
  have hs2 : ame7c_shift7 s0 b = s2 := ame7c_shift7_unShift7 s0 s2
  refine ⟨ame7c_shift7 s0 q0, ame7c_shift7 s0 q1, ame7c_shift7 s0 q2, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun e => h.1 (ame7c_shift7_inj s0 (e.trans hs0.symm)),
      fun e => h.2.1 (ame7c_shift7_inj s0 (e.trans hs1.symm)),
      fun e => h.2.2.1 (ame7c_shift7_inj s0 (e.trans hs2.symm))⟩
  · refine ⟨fun e => h.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs0.symm)),
      fun e => h.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs1.symm)),
      fun e => h.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs2.symm))⟩
  · refine ⟨fun e => h.2.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs0.symm)),
      fun e => h.2.2.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs1.symm)),
      fun e => h.2.2.2.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs2.symm))⟩
  · have hg0 : ∀ q, ame7c_gamma4 (ame7c_shift7 s0 q) s0 = ame7c_gamma4 q 0 := fun q => by
      conv_lhs => arg 2; rw [← hs0]
      exact ame7c_gamma4_shift s0 q 0
    have hg1 : ∀ q, ame7c_gamma4 (ame7c_shift7 s0 q) s1 = ame7c_gamma4 q a := fun q => by
      rw [← hs1]; exact ame7c_gamma4_shift s0 q a
    have hg2 : ∀ q, ame7c_gamma4 (ame7c_shift7 s0 q) s2 = ame7c_gamma4 q b := fun q => by
      rw [← hs2]; exact ame7c_gamma4_shift s0 q b
    rw [hg0, hg1, hg2, hg0, hg1, hg2, hg0, hg1, hg2]
    exact h.2.2.2.2.2.2.2.2.2

private lemma ame7c_exists_nonzero_form4 (π : Equiv.Perm (Fin 7))
    (d : Fin 7 → ame7c_GF4) (hd_supp : ∀ i, ¬ (π i).1 < 3 → d i = 0)
    (hd_ne : ∃ i, d i ≠ 0) :
    ∃ k : Fin 7, ¬ (π k).1 < 3 ∧ ∑ m : Fin 7, ame7c_gamma4G k m * d m ≠ 0 := by
  let s0 : Fin 7 := π.symm 0
  let s1 : Fin 7 := π.symm 1
  let s2 : Fin 7 := π.symm 2
  have h01 : s0 ≠ s1 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have h02 : s0 ≠ s2 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have h12 : s1 ≠ s2 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have hmem : ∀ i : Fin 7, i ≠ s0 → i ≠ s1 → i ≠ s2 → ¬ (π i).1 < 3 := by
    intro i hi0 hi1 hi2 hlt
    have h0 : (π i).1 ≠ 0 := fun h => hi0 (π.injective (by simp [s0]; exact Fin.ext h))
    have h1 : (π i).1 ≠ 1 := fun h => hi1 (π.injective (by simp [s1]; exact Fin.ext h))
    have h2 : (π i).1 ≠ 2 := fun h => hi2 (π.injective (by simp [s2]; exact Fin.ext h))
    omega
  have hsum : ∀ k : Fin 7, ∑ m : Fin 7, ame7c_gamma4G k m * d m =
      ame7c_gamma4G k s0 * d s0 + ame7c_gamma4G k s1 * d s1 + ame7c_gamma4G k s2 * d s2 := by
    intro k
    refine ame7c_sum_fin7_of_three s0 s1 s2 h01 h02 h12 _ fun i hi0 hi1 hi2 => ?_
    rw [hd_supp i (hmem i hi0 hi1 hi2), mul_zero]
  obtain ⟨r0, r1, r2, hr0', hr1', hr2', hdet⟩ := ame7c_gamma4_invertible s0 s1 s2 h01 h02 h12
  have hr0 : ¬ (π r0).1 < 3 := hmem r0 hr0'.1 hr0'.2.1 hr0'.2.2
  have hr1 : ¬ (π r1).1 < 3 := hmem r1 hr1'.1 hr1'.2.1 hr1'.2.2
  have hr2 : ¬ (π r2).1 < 3 := hmem r2 hr2'.1 hr2'.2.1 hr2'.2.2
  by_contra hall
  have hzero_all : ∀ k : Fin 7, ¬ (π k).1 < 3 → ∑ m : Fin 7, ame7c_gamma4G k m * d m = 0 :=
    fun k hk => by_contra fun hne => hall ⟨k, hk, hne⟩
  have h0 : ame7c_gamma4G r0 s0 * d s0 + ame7c_gamma4G r0 s1 * d s1 + ame7c_gamma4G r0 s2 * d s2 = 0 := by
    rw [← hsum r0]; exact hzero_all r0 hr0
  have h1 : ame7c_gamma4G r1 s0 * d s0 + ame7c_gamma4G r1 s1 * d s1 + ame7c_gamma4G r1 s2 * d s2 = 0 := by
    rw [← hsum r1]; exact hzero_all r1 hr1
  have h2 : ame7c_gamma4G r2 s0 * d s0 + ame7c_gamma4G r2 s1 * d s1 + ame7c_gamma4G r2 s2 * d s2 = 0 := by
    rw [← hsum r2]; exact hzero_all r2 hr2
  have hcr := ame7c_cramer3
    (ame7c_gamma4G r0 s0) (ame7c_gamma4G r0 s1) (ame7c_gamma4G r0 s2)
    (ame7c_gamma4G r1 s0) (ame7c_gamma4G r1 s1) (ame7c_gamma4G r1 s2)
    (ame7c_gamma4G r2 s0) (ame7c_gamma4G r2 s1) (ame7c_gamma4G r2 s2)
    (d s0) (d s1) (d s2) h0 h1 h2
  have hdet_ne : ame7c_det3
      (ame7c_gamma4G r0 s0) (ame7c_gamma4G r0 s1) (ame7c_gamma4G r0 s2)
      (ame7c_gamma4G r1 s0) (ame7c_gamma4G r1 s1) (ame7c_gamma4G r1 s2)
      (ame7c_gamma4G r2 s0) (ame7c_gamma4G r2 s1) (ame7c_gamma4G r2 s2) ≠ 0 := by
    intro hzero
    exact hdet (congrArg ame7c_GF4.ame7c_v4 ((ame7c_det3_gf4 _ _ _ _ _ _ _ _ _).symm.trans hzero))
  have hv0 : d s0 = 0 := (ame7c_gf4_mul_eq_zero hcr.1).resolve_left hdet_ne
  have hv1 : d s1 = 0 := (ame7c_gf4_mul_eq_zero hcr.2.1).resolve_left hdet_ne
  have hv2 : d s2 = 0 := (ame7c_gf4_mul_eq_zero hcr.2.2).resolve_left hdet_ne
  rcases hd_ne with ⟨i, hi⟩
  by_cases hi0 : i = s0
  · exact hi (hi0 ▸ hv0)
  · by_cases hi1 : i = s1
    · exact hi (hi1 ▸ hv1)
    · by_cases hi2 : i = s2
      · exact hi (hi2 ▸ hv2)
      · exact hi (hd_supp i (hmem i hi0 hi1 hi2))

private def ame7c_quad4 (w : Config 7 4) : ame7c_GF4 :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
    ame7c_gamma4G i j * ⟨w i⟩ * ⟨w j⟩

private def ame7c_sign (p : ZMod 2) : ℂ :=
  if p = 0 then 1 else -1

private lemma ame7c_sign_add (p q : ZMod 2) : ame7c_sign (p + q) = ame7c_sign p * ame7c_sign q := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hp : p = 0 ∨ p = 1 := by revert p; decide
  have hq : q = 0 ∨ q = 1 := by revert q; decide
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [ame7c_sign, h10, h11]

private lemma ame7c_norm_sign (p : ZMod 2) : ‖ame7c_sign p‖ = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hp : p = 0 ∨ p = 1 := by revert p; decide
  rcases hp with rfl | rfl <;> simp [ame7c_sign, h10]

private lemma ame7c_star_sign (p : ZMod 2) : star (ame7c_sign p) = ame7c_sign p := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hp : p = 0 ∨ p = 1 := by revert p; decide
  rcases hp with rfl | rfl <;> simp [ame7c_sign, h10]

private lemma ame7c_sign_mul_self (p : ZMod 2) : ame7c_sign p * ame7c_sign p = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hp : p = 0 ∨ p = 1 := by revert p; decide
  rcases hp with rfl | rfl <;> simp [ame7c_sign, h10]

private def ame7c_shiftAt4 (k : Fin 7) (a : Fin 4) (w : Config 7 4) : Config 7 4 :=
  Function.update w k (ame7c_gf4Add (w k) a)

private lemma ame7c_quad4_shiftAt (k : Fin 7) (a : Fin 4) (w : Config 7 4) :
    ame7c_quad4 (ame7c_shiftAt4 k a w) =
      ame7c_quad4 w + (⟨a⟩ : ame7c_GF4) * ∑ m : Fin 7, ame7c_gamma4G k m * ⟨w m⟩ := by
  have hdiff :
      ame7c_quad4 (ame7c_shiftAt4 k a w) - ame7c_quad4 w =
        ∑ m : Fin 7, (⟨a⟩ : ame7c_GF4) * (ame7c_gamma4G k m * ⟨w m⟩) := by
    let lin : Fin 7 → ame7c_GF4 := fun m => (⟨a⟩ : ame7c_GF4) * (ame7c_gamma4G k m * ⟨w m⟩)
    have hterm : ∀ i j : Fin 7, i < j →
        ame7c_gamma4G i j * ⟨ame7c_shiftAt4 k a w i⟩ * ⟨ame7c_shiftAt4 k a w j⟩ -
          ame7c_gamma4G i j * ⟨w i⟩ * ⟨w j⟩ =
          if i = k then lin j else if j = k then lin i else 0 := by
      intro i j hij
      by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := ne_of_gt hij
        have hval : (⟨ame7c_shiftAt4 i a w i⟩ : ame7c_GF4) = ⟨w i⟩ + ⟨a⟩ := by
          simp [ame7c_shiftAt4]; rfl
        have hvalj : ame7c_shiftAt4 i a w j = w j := Function.update_of_ne hjk _ _
        rw [hval, hvalj, if_pos rfl]
        dsimp only [lin]; ring
      · by_cases hjk : j = k
        · subst hjk
          have hval : (⟨ame7c_shiftAt4 j a w j⟩ : ame7c_GF4) = ⟨w j⟩ + ⟨a⟩ := by
            simp [ame7c_shiftAt4]; rfl
          have hvali : ame7c_shiftAt4 j a w i = w i := Function.update_of_ne hik _ _
          rw [hval, hvali, if_neg hik, if_pos rfl, ame7c_gamma4G_symm i j]
          dsimp only [lin]; ring
        · simp [ame7c_shiftAt4, hik, hjk]
    have hcomb :
        ame7c_quad4 (ame7c_shiftAt4 k a w) - ame7c_quad4 w =
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            (if i = k then lin j else if j = k then lin i else 0) := by
      unfold ame7c_quad4
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => hterm i j (Finset.mem_filter.mp hj).2
    rw [hcomb]
    have hsplit :
        (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          (if i = k then lin j else if j = k then lin i else 0)) =
          (∑ m : Fin 7, if k < m then lin m else 0) +
            (∑ m : Fin 7, if m < k then lin m else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [Finset.sum_filter]
      · calc
          (∑ i ∈ Finset.univ.erase k,
              ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
                if i = k then lin j else if j = k then lin i else 0)
              = ∑ i ∈ Finset.univ.erase k,
                  ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
                    if j = k then lin i else 0 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hik : i ≠ k := Finset.ne_of_mem_erase hi
                exact Finset.sum_congr rfl fun j _ => by simp [hik]
          _ = ∑ i ∈ Finset.univ.erase k, if i < k then lin i else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_ite_eq']
                by_cases hik : i < k <;> simp [hik]
          _ = ∑ i : Fin 7, if i < k then lin i else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have hnot : ¬ k < m := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ↓reduceIte, zero_add, add_zero, lin]
    · simp only [lt_irrefl, ↓reduceIte, add_zero, lin, ame7c_gamma4G_self, zero_mul, mul_zero]
    · have hnot : ¬ m < k := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ↓reduceIte, zero_add, add_zero, lin]
  rw [Finset.mul_sum]
  linear_combination hdiff

private def ame7c_shiftConfig4_4 (j : Fin 4) (a : Fin 4) : Equiv.Perm (Config 4 4) where
  toFun z := Function.update z j (ame7c_gf4Add (z j) a)
  invFun z := Function.update z j (ame7c_gf4Add (z j) a)
  left_inv z := by
    funext i; by_cases hi : i = j
    · subst hi; simp [ame7c_gf4_add_self_raw]
    · simp [hi]
  right_inv z := by
    funext i; by_cases hi : i = j
    · subst hi; simp [ame7c_gf4_add_self_raw]
    · simp [hi]

private lemma ame7c_permute_combine_shift4 (π : Equiv.Perm (Fin 7)) (x : Config 3 4)
    (z : Config 4 4) (k : Fin 7) (hk : ¬ (π k).1 < 3) (a : Fin 4) :
    let j : Fin 4 := ⟨(π k).1 - 3, by omega⟩
    permuteConfig π (combineFirst (n := 7) (d := 4) 3 (by decide) x (ame7c_shiftConfig4_4 j a z)) =
      ame7c_shiftAt4 k a (permuteConfig π (combineFirst (n := 7) (d := 4) 3 (by decide) x z)) := by
  intro j
  funext i
  by_cases hik : i = k
  · subst hik
    simp [permuteConfig, combineFirst, ame7c_shiftAt4, ame7c_shiftConfig4_4, hk, j]
  · have hpi_ne : π i ≠ π k := fun h => hik (π.injective h)
    by_cases hlt : (π i).1 < 3
    · simp [permuteConfig, combineFirst, ame7c_shiftAt4, hik, hlt]
    · have hj_ne : (⟨(π i).1 - 3, by omega⟩ : Fin 4) ≠ j := by
        intro hEq
        have hval : (π i).1 - 3 = (π k).1 - 3 := congrArg Fin.val hEq
        exact hpi_ne (Fin.ext (by omega))
      simp [permuteConfig, combineFirst, ame7c_shiftAt4, ame7c_shiftConfig4_4, hik, hlt, hj_ne]

private noncomputable def ame7c_state4 : StateVector 7 4 :=
  mkStateVector fun w => ame7c_sign (ame7c_gf4Tr (ame7c_quad4 w)) * (1 / 128 : ℂ)

theorem ame7c_exists_four : ExistsAME 7 4 := by
  refine ⟨ame7c_state4, ?_, ?_⟩
  · have hnorm_sq : ‖ame7c_state4‖ ^ 2 = 1 := by
      calc
        ‖ame7c_state4‖ ^ 2 = ∑ w : Config 7 4, ‖ame7c_state4 w‖ ^ 2 := by
          simpa using (EuclideanSpace.norm_sq_eq ame7c_state4)
        _ = ∑ _w : Config 7 4, ((1 / 128 : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [ame7c_state4, mkStateVector_apply, norm_mul, ame7c_norm_sign, one_mul]
          norm_num
        _ = (Fintype.card (Config 7 4) : ℝ) * ((1 / 128 : ℝ) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by rw [card_config]; norm_num
    exact (isNormalized_iff_norm_sq_eq_one ame7c_state4).2 hnorm_sq
  · intro π
    ext x y
    unfold reducedDensityFirst
    simp only [permuteState_apply, ame7c_state4, mkStateVector_apply,
      maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hpull :
        (∑ z : Config 4 4,
          ame7c_sign (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z)))) *
            (1 / 128 : ℂ) *
            star (ame7c_sign (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) y z)))) *
              (1 / 128 : ℂ))) =
        ((1 / 16384 : ℂ)) *
          ∑ z : Config 4 4,
            ame7c_sign (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z))) +
              ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) y z)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_mul', ame7c_star_sign, ame7c_sign_add]
      have h128 : star (1 / 128 : ℂ) = (1 / 128 : ℂ) := by norm_num
      rw [h128]; ring
    rw [hpull]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, mul_one, card_config]
      have hdiag :
          (∑ z : Config 4 4,
            ame7c_sign (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z))) +
              ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z))))) =
          (Fintype.card (Config 4 4) : ℂ) := by
        calc
          _ = ∑ _z : Config 4 4, (1 : ℂ) := by
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [ame7c_sign_add, ame7c_sign_mul_self]
          _ = (Fintype.card (Config 4 4) : ℂ) := by simp [Finset.sum_const]
      rw [hdiag, card_config]
      norm_num
    · rw [if_neg hxy, mul_zero]
      have hne_i : ∃ i : Fin 3, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hne_i with ⟨i₀, hi₀⟩
      let d : Fin 7 → ame7c_GF4 := fun m =>
        if h : (π m).1 < 3 then ⟨x ⟨(π m).1, h⟩⟩ + ⟨y ⟨(π m).1, h⟩⟩ else 0
      have hd_supp : ∀ m, ¬ (π m).1 < 3 → d m = 0 := fun m hm => by simp [d, hm]
      have hd_ne : ∃ m, d m ≠ 0 := by
        let m₀ : Fin 7 := π.symm ⟨i₀.1, by omega⟩
        refine ⟨m₀, ?_⟩
        have hlt : (π m₀).1 < 3 := by simp [m₀, i₀.isLt]
        have hidx : (⟨(π m₀).1, hlt⟩ : Fin 3) = i₀ := Fin.ext (by simp [m₀])
        simp only [d, dif_pos hlt, hidx]
        intro hzero
        have heq : (⟨x i₀⟩ : ame7c_GF4) = ⟨y i₀⟩ := by
          have := congrArg (· + (⟨y i₀⟩ : ame7c_GF4)) hzero
          simpa [add_assoc, ame7c_gf4_add_self] using this
        exact hi₀ (congrArg ame7c_GF4.ame7c_v4 heq)
      obtain ⟨k, hk, hform⟩ := ame7c_exists_nonzero_form4 π d hd_supp hd_ne
      obtain ⟨a, ha⟩ := ame7c_exists_gf4Tr_mul hform
      let j : Fin 4 := ⟨(π k).1 - 3, by omega⟩
      set S := ∑ z : Config 4 4,
        ame7c_sign (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z))) +
          ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) y z))))
      have hS_neg : S = -S := by
        calc
          S = ∑ z : Config 4 4,
              ame7c_sign (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x
                  (ame7c_shiftConfig4_4 j a z)))) +
                ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) y
                  (ame7c_shiftConfig4_4 j a z))))) := by
                exact (Equiv.sum_comp (ame7c_shiftConfig4_4 j a) _).symm
          _ = ∑ z : Config 4 4,
              (-ame7c_sign (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z))) +
                ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) y z))))) := by
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [ame7c_permute_combine_shift4 π x z k hk a,
                  ame7c_permute_combine_shift4 π y z k hk a,
                  ame7c_quad4_shiftAt, ame7c_quad4_shiftAt]
                have hdiff_sum :
                    (⟨a⟩ : ame7c_GF4) *
                      (∑ m : Fin 7, ame7c_gamma4G k m * ⟨permuteConfig π (combineFirst 3 (by decide) x z) m⟩) +
                    (⟨a⟩ : ame7c_GF4) *
                      (∑ m : Fin 7, ame7c_gamma4G k m * ⟨permuteConfig π (combineFirst 3 (by decide) y z) m⟩) =
                    (⟨a⟩ : ame7c_GF4) * ∑ m : Fin 7, ame7c_gamma4G k m * d m := by
                  rw [← mul_add, ← Finset.sum_add_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [← mul_add]
                  congr 1
                  by_cases hm : (π m).1 < 3
                  · simp [d, permuteConfig, combineFirst, hm]
                  · simp only [d, dif_neg hm, permuteConfig, combineFirst, dif_neg hm]
                    exact ame7c_gf4_add_self _
                have htr_eq :
                    ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z)) +
                      (⟨a⟩ : ame7c_GF4) * ∑ m : Fin 7, ame7c_gamma4G k m *
                        ⟨permuteConfig π (combineFirst 3 (by decide) x z) m⟩) +
                    ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) y z)) +
                      (⟨a⟩ : ame7c_GF4) * ∑ m : Fin 7, ame7c_gamma4G k m *
                        ⟨permuteConfig π (combineFirst 3 (by decide) y z) m⟩) =
                    (ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) x z))) +
                      ame7c_gf4Tr (ame7c_quad4 (permuteConfig π (combineFirst 3 (by decide) y z)))) + 1 := by
                  rw [map_add, map_add, ← ha, ← hdiff_sum, map_add]
                  ring
                rw [htr_eq, ame7c_sign_add]
                have hs1 : ame7c_sign 1 = -1 := by
                  simp [ame7c_sign, show (1 : ZMod 2) ≠ 0 by decide]
                rw [hs1]; ring
          _ = -S := by rw [Finset.sum_neg_distrib]
      have hS0 : S = 0 := by
        have h2S : (2 : ℂ) * S = 0 := by linear_combination hS_neg
        exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)
      rw [hS0, mul_zero]

/- ### Part 3: `ExistsAME 7 8` via the `[7, 3, 5]_8` Vandermonde MDS code over `GF(8)` -/

private def ame7c_gf8Exp (k : Fin 7) : Fin 8 :=
  match k.1 with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 6 | 5 => 7 | _ => 5

private def ame7c_gf8Log (x : Fin 8) : Fin 7 :=
  match x.1 with
  | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 2 | 5 => 6 | 6 => 4 | 7 => 5 | _ => 0

private def ame7c_gf8Add (a b : Fin 8) : Fin 8 :=
  ⟨(a.1 ^^^ b.1) % 8, Nat.mod_lt _ (by decide)⟩

private def ame7c_gf8Mul (a b : Fin 8) : Fin 8 :=
  if a.1 = 0 ∨ b.1 = 0 then 0
  else ame7c_gf8Exp ⟨((ame7c_gf8Log a).1 + (ame7c_gf8Log b).1) % 7, Nat.mod_lt _ (by decide)⟩

private structure ame7c_GF8 where
  ame7c_v8 : Fin 8

private lemma ame7c_GF8_ext {a b : ame7c_GF8} (h : a.ame7c_v8 = b.ame7c_v8) : a = b := by
  cases a; cases b; cases h; rfl

private instance ame7c_instZeroGF8 : Zero ame7c_GF8 := ⟨⟨0⟩⟩
private instance ame7c_instOneGF8 : One ame7c_GF8 := ⟨⟨1⟩⟩
private instance ame7c_instAddGF8 : Add ame7c_GF8 := ⟨fun a b => ⟨ame7c_gf8Add a.ame7c_v8 b.ame7c_v8⟩⟩
private instance ame7c_instMulGF8 : Mul ame7c_GF8 := ⟨fun a b => ⟨ame7c_gf8Mul a.ame7c_v8 b.ame7c_v8⟩⟩
private instance ame7c_instNegGF8 : Neg ame7c_GF8 := ⟨id⟩
private instance ame7c_instSubGF8 : Sub ame7c_GF8 := ⟨fun a b => a + b⟩

private instance ame7c_instCommRingGF8 : CommRing ame7c_GF8 where
  add_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF8_ext; revert a b c; decide
  zero_add a := by rcases a with ⟨a⟩; apply ame7c_GF8_ext; revert a; decide
  add_zero a := by rcases a with ⟨a⟩; apply ame7c_GF8_ext; revert a; decide
  nsmul := nsmulRec
  add_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; apply ame7c_GF8_ext; revert a b; decide
  left_distrib a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF8_ext; revert a b c; decide
  right_distrib a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF8_ext; revert a b c; decide
  zero_mul a := by rcases a with ⟨a⟩; apply ame7c_GF8_ext; revert a; decide
  mul_zero a := by rcases a with ⟨a⟩; apply ame7c_GF8_ext; revert a; decide
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    apply ame7c_GF8_ext; revert a b c; decide
  one_mul a := by rcases a with ⟨a⟩; apply ame7c_GF8_ext; revert a; decide
  mul_one a := by rcases a with ⟨a⟩; apply ame7c_GF8_ext; revert a; decide
  mul_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; apply ame7c_GF8_ext; revert a b; decide
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := by rcases a with ⟨a⟩; apply ame7c_GF8_ext; revert a; decide

private lemma ame7c_gf8Mul_eq_zero_raw (a b : Fin 8) (h : ame7c_gf8Mul a b = 0) :
    a = 0 ∨ b = 0 := by
  revert a b h; decide

private lemma ame7c_gf8_mul_eq_zero {a b : ame7c_GF8} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  rcases ame7c_gf8Mul_eq_zero_raw a b (congrArg ame7c_GF8.ame7c_v8 h) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private def ame7c_xi8 (j : Fin 7) : ame7c_GF8 := ⟨⟨j.1, by have := j.isLt; omega⟩⟩

private lemma ame7c_xi8_inj {i j : Fin 7} (h : ame7c_xi8 i = ame7c_xi8 j) : i = j := by
  have hv : (ame7c_xi8 i).ame7c_v8.1 = (ame7c_xi8 j).ame7c_v8.1 :=
    congrArg (fun x : ame7c_GF8 => x.ame7c_v8.1) h
  exact Fin.ext hv

private def ame7c_enc8 (β : Config 3 8) (j : Fin 7) : Fin 8 :=
  ((⟨β 0⟩ : ame7c_GF8) + ⟨β 1⟩ * ame7c_xi8 j + ⟨β 2⟩ * (ame7c_xi8 j * ame7c_xi8 j)).ame7c_v8

private lemma ame7c_enc8_inj_on_three {s0 s1 s2 : Fin 7}
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) {β β' : Config 3 8}
    (he0 : ame7c_enc8 β s0 = ame7c_enc8 β' s0)
    (he1 : ame7c_enc8 β s1 = ame7c_enc8 β' s1)
    (he2 : ame7c_enc8 β s2 = ame7c_enc8 β' s2) : β = β' := by
  let x0 := ame7c_xi8 s0; let x1 := ame7c_xi8 s1; let x2 := ame7c_xi8 s2
  let v0 : ame7c_GF8 := ⟨β 0⟩ - ⟨β' 0⟩
  let v1 : ame7c_GF8 := ⟨β 1⟩ - ⟨β' 1⟩
  let v2 : ame7c_GF8 := ⟨β 2⟩ - ⟨β' 2⟩
  have heq_row : ∀ s : Fin 7, ame7c_enc8 β s = ame7c_enc8 β' s →
      (1 : ame7c_GF8) * v0 + ame7c_xi8 s * v1 + (ame7c_xi8 s * ame7c_xi8 s) * v2 = 0 := by
    intro s hs
    have hg : ((⟨β 0⟩ : ame7c_GF8) + ⟨β 1⟩ * ame7c_xi8 s + ⟨β 2⟩ * (ame7c_xi8 s * ame7c_xi8 s)) =
        (⟨β' 0⟩ + ⟨β' 1⟩ * ame7c_xi8 s + ⟨β' 2⟩ * (ame7c_xi8 s * ame7c_xi8 s)) :=
      ame7c_GF8_ext hs
    dsimp only [v0, v1, v2]
    linear_combination hg
  have hcr := ame7c_cramer3
    (1 : ame7c_GF8) x0 (x0 * x0)
    1 x1 (x1 * x1)
    1 x2 (x2 * x2)
    v0 v1 v2 (heq_row s0 he0) (heq_row s1 he1) (heq_row s2 he2)
  have hdet_fac :
      ame7c_det3 (1 : ame7c_GF8) x0 (x0 * x0) 1 x1 (x1 * x1) 1 x2 (x2 * x2) =
        (x1 - x0) * (x2 - x0) * (x2 - x1) := by
    dsimp only [ame7c_det3]; ring
  have hne10 : x1 - x0 ≠ 0 := fun h => h01 (ame7c_xi8_inj (sub_eq_zero.mp h).symm)
  have hne20 : x2 - x0 ≠ 0 := fun h => h02 (ame7c_xi8_inj (sub_eq_zero.mp h).symm)
  have hne21 : x2 - x1 ≠ 0 := fun h => h12 (ame7c_xi8_inj (sub_eq_zero.mp h).symm)
  have hdet_ne : ame7c_det3 (1 : ame7c_GF8) x0 (x0 * x0) 1 x1 (x1 * x1) 1 x2 (x2 * x2) ≠ 0 := by
    rw [hdet_fac]
    intro h0
    rcases ame7c_gf8_mul_eq_zero h0 with h12' | h21'
    · rcases ame7c_gf8_mul_eq_zero h12' with h10' | h20'
      · exact hne10 h10'
      · exact hne20 h20'
    · exact hne21 h21'
  have hv0 : v0 = 0 := (ame7c_gf8_mul_eq_zero hcr.1).resolve_left hdet_ne
  have hv1 : v1 = 0 := (ame7c_gf8_mul_eq_zero hcr.2.1).resolve_left hdet_ne
  have hv2 : v2 = 0 := (ame7c_gf8_mul_eq_zero hcr.2.2).resolve_left hdet_ne
  funext k
  fin_cases k
  · exact congrArg ame7c_GF8.ame7c_v8 (sub_eq_zero.mp hv0)
  · exact congrArg ame7c_GF8.ame7c_v8 (sub_eq_zero.mp hv1)
  · exact congrArg ame7c_GF8.ame7c_v8 (sub_eq_zero.mp hv2)

private lemma ame7c_enc8_injective : Function.Injective ame7c_enc8 := by
  intro β β' h
  exact ame7c_enc8_inj_on_three (s0 := 0) (s1 := 1) (s2 := 2)
    (by decide) (by decide) (by decide)
    (congrFun h 0) (congrFun h 1) (congrFun h 2)

open scoped Classical in
private noncomputable def ame7c_state8 : StateVector 7 8 :=
  mkStateVector fun w =>
    if ∃ β : Config 3 8, ame7c_enc8 β = w then (((Real.sqrt 512)⁻¹ : ℝ) : ℂ) else 0

open scoped Classical in
theorem ame7c_exists_eight : ExistsAME 7 8 := by
  have hsq512 : ((Real.sqrt 512)⁻¹ : ℝ) ^ 2 = (512 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨ame7c_state8, ?_, ?_⟩
  · have hnorm_sq : ‖ame7c_state8‖ ^ 2 = 1 := by
      have hfil : Finset.univ.filter (fun w : Config 7 8 => ∃ β : Config 3 8, ame7c_enc8 β = w) =
          Finset.univ.image ame7c_enc8 := by
        ext w; simp
      calc
        ‖ame7c_state8‖ ^ 2 = ∑ w : Config 7 8, ‖ame7c_state8 w‖ ^ 2 := by
          simpa using (EuclideanSpace.norm_sq_eq ame7c_state8)
        _ = ∑ w : Config 7 8,
              if ∃ β : Config 3 8, ame7c_enc8 β = w then (512 : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : ∃ β : Config 3 8, ame7c_enc8 β = w
            · simp only [ame7c_state8, mkStateVector_apply, if_pos hw, Complex.norm_real,
                Real.norm_eq_abs, sq_abs, hsq512]
            · simp [ame7c_state8, hw]
        _ = ∑ _w ∈ Finset.univ.filter (fun w : Config 7 8 => ∃ β : Config 3 8, ame7c_enc8 β = w),
              (512 : ℝ)⁻¹ := by
            rw [Finset.sum_filter]
        _ = ((Finset.univ.image ame7c_enc8).card : ℝ) * (512 : ℝ)⁻¹ := by
            rw [hfil, Finset.sum_const, nsmul_eq_mul]
        _ = (Fintype.card (Config 3 8) : ℝ) * (512 : ℝ)⁻¹ := by
            rw [Finset.card_image_of_injective _ ame7c_enc8_injective, Finset.card_univ]
        _ = 1 := by rw [card_config]; norm_num
    exact (isNormalized_iff_norm_sq_eq_one ame7c_state8).2 hnorm_sq
  · intro π
    let projL : Config 3 8 → Config 3 8 := fun β i => ame7c_enc8 β (π.symm ⟨i.1, by omega⟩)
    let projR : Config 3 8 → Config 4 8 := fun β j => ame7c_enc8 β (π.symm ⟨3 + j.1, by omega⟩)
    have hprojL_inj : Function.Injective projL := by
      intro β β' h
      exact ame7c_enc8_inj_on_three
        (s0 := π.symm 0) (s1 := π.symm 1) (s2 := π.symm 2)
        (fun heq => by have := π.symm.injective heq; exact absurd this (by decide))
        (fun heq => by have := π.symm.injective heq; exact absurd this (by decide))
        (fun heq => by have := π.symm.injective heq; exact absurd this (by decide))
        (congrFun h 0) (congrFun h 1) (congrFun h 2)
    have hprojL_bij : Function.Bijective projL := Finite.injective_iff_bijective.mp hprojL_inj
    have hprojR_inj : Function.Injective projR := by
      intro β β' h
      exact ame7c_enc8_inj_on_three
        (s0 := π.symm 3) (s1 := π.symm 4) (s2 := π.symm 5)
        (fun heq => by have := π.symm.injective heq; exact absurd this (by decide))
        (fun heq => by have := π.symm.injective heq; exact absurd this (by decide))
        (fun heq => by have := π.symm.injective heq; exact absurd this (by decide))
        (congrFun h 0) (congrFun h 1) (congrFun h 2)
    have henc_iff : ∀ (β : Config 3 8) (x : Config 3 8) (z : Config 4 8),
        ame7c_enc8 β = permuteConfig π (combineFirst (n := 7) (d := 8) 3 (by decide) x z) ↔
          projL β = x ∧ projR β = z := by
      intro β x z
      constructor
      · intro h
        constructor
        · funext i
          have hi := congrFun h (π.symm ⟨i.1, by omega⟩)
          have hlt : (π (π.symm ⟨i.1, by omega⟩)).1 < 3 := by simp [i.isLt]
          simpa [projL, permuteConfig, combineFirst, hlt] using hi
        · funext j
          have hj := congrFun h (π.symm ⟨3 + j.1, by omega⟩)
          have hge : ¬ (π (π.symm ⟨3 + j.1, by omega⟩)).1 < 3 := by simp
          have hidx : (⟨(π (π.symm ⟨3 + j.1, by omega⟩)).1 - 3, by omega⟩ : Fin 4) = j :=
            Fin.ext (by simp)
          simpa [projR, permuteConfig, combineFirst, hge, hidx] using hj
      · rintro ⟨hL, hR⟩
        funext i
        by_cases hlt : (π i).1 < 3
        · have hi := congrFun hL ⟨(π i).1, hlt⟩
          have harg : π.symm ⟨(π i).1, by omega⟩ = i := by
            have : (⟨(π i).1, by omega⟩ : Fin 7) = π i := Fin.ext rfl
            rw [this, Equiv.symm_apply_apply]
          simpa [projL, permuteConfig, combineFirst, hlt, harg] using hi
        · have hi := congrFun hR ⟨(π i).1 - 3, by omega⟩
          have harg : π.symm ⟨3 + ((π i).1 - 3), by omega⟩ = i := by
            have : (⟨3 + ((π i).1 - 3), by omega⟩ : Fin 7) = π i := Fin.ext (by dsimp only; omega)
            rw [this, Equiv.symm_apply_apply]
          simpa [projR, permuteConfig, combineFirst, hlt, harg] using hi
    ext x y
    obtain ⟨βx, hβx⟩ := hprojL_bij.2 x
    obtain ⟨βy, hβy⟩ := hprojL_bij.2 y
    have hex_iff : ∀ (u : Config 3 8) (βu : Config 3 8), projL βu = u →
        ∀ z : Config 4 8,
          (∃ β : Config 3 8, ame7c_enc8 β =
            permuteConfig π (combineFirst (n := 7) (d := 8) 3 (by decide) u z)) ↔
          z = projR βu := by
      intro u βu hβu z
      constructor
      · rintro ⟨β, hβ⟩
        rcases (henc_iff β u z).mp hβ with ⟨hL, hR⟩
        have hβeq : β = βu := hprojL_inj (hL.trans hβu.symm)
        exact (hβeq ▸ hR).symm
      · rintro rfl
        exact ⟨βu, (henc_iff βu u (projR βu)).mpr ⟨hβu, rfl⟩⟩
    unfold reducedDensityFirst
    simp only [permuteState_apply, ame7c_state8, mkStateVector_apply,
      maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hmul512 : (((Real.sqrt 512)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 512)⁻¹ : ℝ) : ℂ) = (512 : ℂ)⁻¹ := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hsq512]
      norm_num
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, mul_one, card_config]
      have hsum :
          (∑ z : Config 4 8,
            (if ∃ β : Config 3 8, ame7c_enc8 β =
                permuteConfig π (combineFirst (n := 7) (d := 8) 3 (by decide) x z)
              then (((Real.sqrt 512)⁻¹ : ℝ) : ℂ) else 0) *
            star (if ∃ β : Config 3 8, ame7c_enc8 β =
                permuteConfig π (combineFirst (n := 7) (d := 8) 3 (by decide) x z)
              then (((Real.sqrt 512)⁻¹ : ℝ) : ℂ) else 0)) =
          ∑ z : Config 4 8, if z = projR βx then (512 : ℂ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z = projR βx
        · have hex := (hex_iff x βx hβx z).mpr hz
          rw [if_pos hex, if_pos hz, hmul512]
        · have hnex : ¬ ∃ β : Config 3 8, ame7c_enc8 β =
              permuteConfig π (combineFirst (n := 7) (d := 8) 3 (by decide) x z) :=
            fun h => hz ((hex_iff x βx hβx z).mp h)
          rw [if_neg hnex, if_neg hz, zero_mul]
      rw [hsum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      norm_num
    · rw [if_neg hxy, mul_zero]
      have hβne : βx ≠ βy := fun h => hxy (hβx.symm.trans (h ▸ hβy))
      have hRne : projR βx ≠ projR βy := fun h => hβne (hprojR_inj h)
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : z = projR βx
      · have hzy : z ≠ projR βy := hzx ▸ hRne
        have hney : ¬ ∃ β : Config 3 8, ame7c_enc8 β =
            permuteConfig π (combineFirst (n := 7) (d := 8) 3 (by decide) y z) :=
          fun h => hzy ((hex_iff y βy hβy z).mp h)
        rw [if_neg hney, star_zero, mul_zero]
      · have hnex : ¬ ∃ β : Config 3 8, ame7c_enc8 β =
            permuteConfig π (combineFirst (n := 7) (d := 8) 3 (by decide) x z) :=
          fun h => hzx ((hex_iff x βx hβx z).mp h)
        rw [if_neg hnex, zero_mul]

end OpenProofs.Lib
