import FormalConjectures.ErdosProblems.«1134»

/-!
# `Erdos1134.erdos_1134.variants.sublinear`

Upstream: `Erdos1134.erdos_1134.variants.sublinear` (category research solved), `FormalConjectures/ErdosProblems/1134.lean` line 77.
Proof idea: Following Crampin–Hilton (1972), the operations `f(x) = 2x + 1`, `g(x) = 3x + 1`, and
`h(x) = 6x + 1` satisfy the coincidence `h(f(x)) = f(f(g(x)))`. Consequently every element of `A`
can be written as `f^[k](b) = 2^k * (b + 1) - 1` where `b` belongs to the subset `InB` generated
from `1` by `h` and `g ∘ f^[k]`. Bounding the finite Dirichlet-type sum `∑ b ∈ B_X, b ^ (-19/20)`
by the contraction `6^(-19/20) + 3^(-19/20) / (1 - 2^(-19/20)) ≤ 94/100 < 1` gives
`∑ b ∈ B_X, b ^ (-19/20) ≤ 100/6`, hence `∑ x ∈ A_X, x ^ (-19/20) ≤ 35`, which yields
`|A ∩ [0, X]| ≤ 35 * X ^ (19/20)` for all `X : ℕ`.
-/

open Erdos1134

namespace OpenProofs.Erdos1134

private inductive InB : ℕ → Prop
  | one : InB 1
  | h {b : ℕ} : InB b → InB (6 * b + 1)
  | gf (k : ℕ) {b : ℕ} : InB b → InB (3 * (2 ^ k * (b + 1) - 1) + 1)

private lemma InB_pos {b : ℕ} (hb : InB b) : 1 ≤ b := by
  cases hb <;> omega

private def S : Set ℕ :=
  {x : ℕ | ∃ k b : ℕ, InB b ∧ x = 2 ^ k * (b + 1) - 1}

private lemma A_subset_S : Erdos1134.A ⊆ S := by
  apply Set.sInter_subset_of_mem
  refine ⟨⟨0, 1, InB.one, by norm_num⟩, ?_⟩
  rintro x ⟨k, b, hb, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨k + 1, b, hb, ?_⟩
    set m : ℕ := 2 ^ k * (b + 1)
    have hm : 1 ≤ m := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos b)
    have hpow : 2 ^ (k + 1) * (b + 1) = 2 * m := by
      dsimp only [m]
      rw [pow_succ]
      ring
    omega
  · refine ⟨0, 3 * (2 ^ k * (b + 1) - 1) + 1, InB.gf k hb, ?_⟩
    simp
  · cases k with
    | zero =>
      refine ⟨0, 6 * b + 1, InB.h hb, ?_⟩
      simp
    | succ k' =>
      refine ⟨2, 3 * (2 ^ k' * (b + 1) - 1) + 1, InB.gf k' hb, ?_⟩
      set m : ℕ := 2 ^ k' * (b + 1)
      have hm : 1 ≤ m := Nat.mul_pos (Nat.two_pow_pos k') (Nat.succ_pos b)
      have hpow : 2 ^ (k' + 1) * (b + 1) = 2 * m := by
        dsimp only [m]
        rw [pow_succ]
        ring
      rw [hpow]
      omega

private lemma mul_two_pow_le_step (k b : ℕ) :
    2 ^ k * b ≤ 2 ^ k * (b + 1) - 1 := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmul : 2 ^ k * (b + 1) = 2 ^ k * b + 2 ^ k := by ring
  omega

private lemma A_pos {x : ℕ} (hx : x ∈ Erdos1134.A) : 1 ≤ x := by
  rcases A_subset_S hx with ⟨k, b, hb, rfl⟩
  have hb1 : 1 ≤ b := InB_pos hb
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : 1 ≤ 2 ^ k * b := Nat.mul_pos h2k hb1
  have h2 : 2 ^ k * b ≤ 2 ^ k * (b + 1) - 1 := mul_two_pow_le_step k b
  omega

private lemma rpow_neg_le_div_hundred {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (h : (100 : ℝ) ^ 20 ≤ a ^ 19 * p ^ 20) :
    a ^ (-(19 / 20 : ℝ)) ≤ p / 100 := by
  rw [Real.rpow_neg ha.le]
  have hpos : 0 < a ^ (19 / 20 : ℝ) := Real.rpow_pos_of_pos ha _
  rw [inv_le_iff_one_le_mul₀' hpos]
  have hpow : (1 : ℝ) ^ 20 ≤ (a ^ (19 / 20 : ℝ) * (p / 100)) ^ 20 := by
    rw [one_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    have h19 : (19 / 20 : ℝ) * (20 : ℕ) = (19 : ℕ) := by norm_num
    rw [h19, Real.rpow_natCast, div_pow, mul_div_assoc', one_le_div (by positivity)]
    exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

private lemma two_rpow_bound : (2 : ℝ) ^ (-(19 / 20 : ℝ)) ≤ 52 / 100 :=
  rpow_neg_le_div_hundred (by norm_num) (by norm_num) (by norm_num)

private lemma three_rpow_bound : (3 : ℝ) ^ (-(19 / 20 : ℝ)) ≤ 36 / 100 :=
  rpow_neg_le_div_hundred (by norm_num) (by norm_num) (by norm_num)

private lemma six_rpow_bound : (6 : ℝ) ^ (-(19 / 20 : ℝ)) ≤ 19 / 100 :=
  rpow_neg_le_div_hundred (by norm_num) (by norm_num) (by norm_num)

private lemma geom_sum_52_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (52 / 100 : ℝ) ^ k ≤ 100 / 48 := by
  have h := geom_sum_mul (52 / 100 : ℝ) n
  have hnn : 0 ≤ (52 / 100 : ℝ) ^ n := by positivity
  linarith

private lemma two_pow_rpow_comm (k : ℕ) (r : ℝ) :
    ((2 : ℝ) ^ k) ^ r = ((2 : ℝ) ^ r) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma term_h_bound {b : ℕ} (hb : 1 ≤ b) :
    ((6 * b + 1 : ℕ) : ℝ) ^ (-(19 / 20 : ℝ)) ≤
      (19 / 100 : ℝ) * (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hle : ((6 * b : ℕ) : ℝ) ≤ ((6 * b + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 6 * b ≤ 6 * b + 1 by omega)
  have hpos : (0 : ℝ) < ((6 * b : ℕ) : ℝ) := by
    push_cast
    positivity
  calc
    ((6 * b + 1 : ℕ) : ℝ) ^ (-(19 / 20 : ℝ))
      ≤ ((6 * b : ℕ) : ℝ) ^ (-(19 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
    _ = ((6 : ℝ) * (b : ℝ)) ^ (-(19 / 20 : ℝ)) := by push_cast; rfl
    _ = (6 : ℝ) ^ (-(19 / 20 : ℝ)) * (b : ℝ) ^ (-(19 / 20 : ℝ)) :=
        Real.mul_rpow (by norm_num) hbpos.le
    _ ≤ (19 / 100 : ℝ) * (b : ℝ) ^ (-(19 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right six_rpow_bound (Real.rpow_nonneg hbpos.le _)

private lemma term_step_bound (k : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ((2 ^ k * (b + 1) - 1 : ℕ) : ℝ) ^ (-(19 / 20 : ℝ)) ≤
      (52 / 100 : ℝ) ^ k * (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hle : ((2 ^ k * b : ℕ) : ℝ) ≤ ((2 ^ k * (b + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast mul_two_pow_le_step k b
  have hpos : (0 : ℝ) < ((2 ^ k * b : ℕ) : ℝ) := by
    push_cast
    positivity
  calc
    ((2 ^ k * (b + 1) - 1 : ℕ) : ℝ) ^ (-(19 / 20 : ℝ))
      ≤ ((2 ^ k * b : ℕ) : ℝ) ^ (-(19 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
    _ = ((2 : ℝ) ^ k * (b : ℝ)) ^ (-(19 / 20 : ℝ)) := by push_cast; rfl
    _ = ((2 : ℝ) ^ k) ^ (-(19 / 20 : ℝ)) * (b : ℝ) ^ (-(19 / 20 : ℝ)) :=
        Real.mul_rpow (by positivity) hbpos.le
    _ = ((2 : ℝ) ^ (-(19 / 20 : ℝ))) ^ k * (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
        rw [two_pow_rpow_comm]
    _ ≤ (52 / 100 : ℝ) ^ k * (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hbpos.le _)
        exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) two_rpow_bound k

private lemma term_gf_bound (k : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ((3 * (2 ^ k * (b + 1) - 1) + 1 : ℕ) : ℝ) ^ (-(19 / 20 : ℝ)) ≤
      (36 / 100 : ℝ) * (52 / 100 : ℝ) ^ k * (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hnat : 3 * (2 ^ k * b) ≤ 3 * (2 ^ k * (b + 1) - 1) + 1 := by
    have hstep := mul_two_pow_le_step k b
    omega
  have hle : ((3 * (2 ^ k * b) : ℕ) : ℝ) ≤ ((3 * (2 ^ k * (b + 1) - 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < ((3 * (2 ^ k * b) : ℕ) : ℝ) := by
    push_cast
    positivity
  calc
    ((3 * (2 ^ k * (b + 1) - 1) + 1 : ℕ) : ℝ) ^ (-(19 / 20 : ℝ))
      ≤ ((3 * (2 ^ k * b) : ℕ) : ℝ) ^ (-(19 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
    _ = ((3 : ℝ) * ((2 : ℝ) ^ k * (b : ℝ))) ^ (-(19 / 20 : ℝ)) := by push_cast; rfl
    _ = (3 : ℝ) ^ (-(19 / 20 : ℝ)) * ((2 : ℝ) ^ k * (b : ℝ)) ^ (-(19 / 20 : ℝ)) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ = (3 : ℝ) ^ (-(19 / 20 : ℝ)) *
          (((2 : ℝ) ^ k) ^ (-(19 / 20 : ℝ)) * (b : ℝ) ^ (-(19 / 20 : ℝ))) := by
        rw [Real.mul_rpow (by positivity) hbpos.le]
    _ = (3 : ℝ) ^ (-(19 / 20 : ℝ)) * ((2 : ℝ) ^ (-(19 / 20 : ℝ))) ^ k *
          (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
        rw [two_pow_rpow_comm, mul_assoc]
    _ ≤ (36 / 100 : ℝ) * (52 / 100 : ℝ) ^ k * (b : ℝ) ^ (-(19 / 20 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hbpos.le _)
        exact mul_le_mul three_rpow_bound
          (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) two_rpow_bound k)
          (by positivity) (by norm_num)

private lemma inj_step (k : ℕ) : Function.Injective (fun b : ℕ => 2 ^ k * (b + 1) - 1) := by
  intro b₁ b₂ h
  dsimp only at h
  have h1 : 1 ≤ 2 ^ k * (b₁ + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos b₁)
  have h2 : 1 ≤ 2 ^ k * (b₂ + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos b₂)
  have heq : 2 ^ k * (b₁ + 1) = 2 ^ k * (b₂ + 1) := by omega
  have hsucc : b₁ + 1 = b₂ + 1 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) heq
  omega

private lemma inj_gf (k : ℕ) :
    Function.Injective (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1) := by
  intro b₁ b₂ h
  dsimp only at h
  exact inj_step k (show 2 ^ k * (b₁ + 1) - 1 = 2 ^ k * (b₂ + 1) - 1 by omega)

private lemma finset_sum_union_le {s₁ s₂ : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma finset_sum_biUnion_le {s : Finset ℕ} {t : ℕ → Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le hf).trans (add_le_add le_rfl ih)

private lemma sum_B_bound [DecidablePred InB] (X : ℕ) :
    ∑ b ∈ (Finset.Icc 1 X).filter InB, (b : ℝ) ^ (-(19 / 20 : ℝ)) ≤ 100 / 6 := by
  set B_X : Finset ℕ := (Finset.Icc 1 X).filter InB
  let wt : ℕ → ℝ := fun x => (x : ℝ) ^ (-(19 / 20 : ℝ))
  set W : ℝ := ∑ b ∈ B_X, wt b
  have hWnn : 0 ≤ W := Finset.sum_nonneg (fun b _ => Real.rpow_nonneg (Nat.cast_nonneg b) _)
  have hfnn : ∀ x : ℕ, 0 ≤ wt x := fun x => Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hsub : B_X ⊆ ({1} : Finset ℕ) ∪ B_X.image (fun b : ℕ => 6 * b + 1) ∪
      (Finset.range (X + 1)).biUnion
        (fun k => B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1)) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbIcc, hbB⟩
    have hbX : b ≤ X := (Finset.mem_Icc.mp hbIcc).2
    cases hbB with
    | one =>
      simp
    | h hb' =>
      rename_i b'
      have hb'1 : 1 ≤ b' := InB_pos hb'
      have hb'mem : b' ∈ B_X := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb'1, by omega⟩, hb'⟩
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨b', hb'mem, rfl⟩
    | gf k hb' =>
      rename_i b'
      have hb'1 : 1 ≤ b' := InB_pos hb'
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hstep : 2 ^ k * b' ≤ 2 ^ k * (b' + 1) - 1 := mul_two_pow_le_step k b'
      have hb'le : b' ≤ 2 ^ k * b' := Nat.le_mul_of_pos_left b' h2k
      have h2kle : 2 ^ k ≤ 2 ^ k * b' := Nat.le_mul_of_pos_right (2 ^ k) hb'1
      have hklt : k < 2 ^ k := Nat.lt_two_pow_self
      have hb'mem : b' ∈ B_X := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb'1, by omega⟩, hb'⟩
      have hkmem : k ∈ Finset.range (X + 1) := Finset.mem_range.mpr (by omega)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hkmem, ?_⟩)
      exact Finset.mem_image.mpr ⟨b', hb'mem, rfl⟩
  have h1 : W ≤ ∑ x ∈ ({1} : Finset ℕ) ∪ B_X.image (fun b : ℕ => 6 * b + 1) ∪
      (Finset.range (X + 1)).biUnion
        (fun k => B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1)), wt x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hfnn x)
  have h2 : ∑ x ∈ ({1} : Finset ℕ) ∪ B_X.image (fun b : ℕ => 6 * b + 1) ∪
      (Finset.range (X + 1)).biUnion
        (fun k => B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1)), wt x ≤
      (1 : ℝ) +
      ∑ x ∈ B_X.image (fun b : ℕ => 6 * b + 1), wt x +
      ∑ k ∈ Finset.range (X + 1),
        ∑ x ∈ B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1), wt x := by
    have hu1 := finset_sum_union_le (s₁ := ({1} : Finset ℕ) ∪ B_X.image (fun b : ℕ => 6 * b + 1))
      (s₂ := (Finset.range (X + 1)).biUnion
        (fun k => B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1))) hfnn
    have hu2 := finset_sum_union_le (s₁ := ({1} : Finset ℕ))
      (s₂ := B_X.image (fun b : ℕ => 6 * b + 1)) hfnn
    have hbi := finset_sum_biUnion_le (s := Finset.range (X + 1))
      (t := fun k => B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1)) hfnn
    have hsing : ∑ x ∈ ({1} : Finset ℕ), wt x = 1 := by simp [wt]
    linarith
  have hh : ∑ x ∈ B_X.image (fun b : ℕ => 6 * b + 1), wt x ≤ (19 / 100 : ℝ) * W := by
    rw [Finset.sum_image (fun b₁ _ b₂ _ heq => by omega)]
    calc
      ∑ b ∈ B_X, wt (6 * b + 1)
        ≤ ∑ b ∈ B_X, (19 / 100 : ℝ) * wt b := by
          apply Finset.sum_le_sum
          intro b hb
          exact term_h_bound (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      _ = (19 / 100 : ℝ) * W := by rw [← Finset.mul_sum]
  have hgf : ∑ k ∈ Finset.range (X + 1),
      ∑ x ∈ B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1), wt x ≤
      (75 / 100 : ℝ) * W := by
    calc
      ∑ k ∈ Finset.range (X + 1),
          ∑ x ∈ B_X.image (fun b : ℕ => 3 * (2 ^ k * (b + 1) - 1) + 1), wt x
        = ∑ k ∈ Finset.range (X + 1),
            ∑ b ∈ B_X, wt (3 * (2 ^ k * (b + 1) - 1) + 1) := by
          apply Finset.sum_congr rfl
          intro k _
          exact Finset.sum_image (fun b₁ _ b₂ _ heq => inj_gf k heq)
      _ ≤ ∑ k ∈ Finset.range (X + 1),
            ∑ b ∈ B_X, (36 / 100 : ℝ) * (52 / 100 : ℝ) ^ k * wt b := by
          apply Finset.sum_le_sum
          intro k _
          apply Finset.sum_le_sum
          intro b hb
          exact term_gf_bound k (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      _ = (36 / 100 : ℝ) * (∑ k ∈ Finset.range (X + 1), (52 / 100 : ℝ) ^ k) * W := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          rfl
      _ ≤ (36 / 100 : ℝ) * (100 / 48 : ℝ) * W := by
          apply mul_le_mul_of_nonneg_right _ hWnn
          exact mul_le_mul_of_nonneg_left (geom_sum_52_le (X + 1)) (by norm_num)
      _ = (75 / 100 : ℝ) * W := by ring
  linarith

private lemma sum_A_bound [DecidablePred (· ∈ Erdos1134.A)] (X : ℕ) :
    ∑ x ∈ (Finset.Icc 1 X).filter (· ∈ Erdos1134.A), (x : ℝ) ^ (-(19 / 20 : ℝ)) ≤ 35 := by
  let : DecidablePred InB := Classical.decPred InB
  set A_X : Finset ℕ := (Finset.Icc 1 X).filter (· ∈ Erdos1134.A)
  set B_X : Finset ℕ := (Finset.Icc 1 X).filter InB
  let wt : ℕ → ℝ := fun x => (x : ℝ) ^ (-(19 / 20 : ℝ))
  have hW : ∑ b ∈ B_X, wt b ≤ 100 / 6 := sum_B_bound X
  have hWnn : 0 ≤ ∑ b ∈ B_X, wt b :=
    Finset.sum_nonneg (fun b _ => Real.rpow_nonneg (Nat.cast_nonneg b) _)
  have hfnn : ∀ x : ℕ, 0 ≤ wt x := fun x => Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hsub : A_X ⊆ (Finset.range (X + 1)).biUnion
      (fun k => B_X.image (fun b : ℕ => 2 ^ k * (b + 1) - 1)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxA⟩
    have hxX : x ≤ X := (Finset.mem_Icc.mp hxIcc).2
    rcases A_subset_S hxA with ⟨k, b, hb, rfl⟩
    have hb1 : 1 ≤ b := InB_pos hb
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hstep : 2 ^ k * b ≤ 2 ^ k * (b + 1) - 1 := mul_two_pow_le_step k b
    have hble : b ≤ 2 ^ k * b := Nat.le_mul_of_pos_left b h2k
    have h2kle : 2 ^ k ≤ 2 ^ k * b := Nat.le_mul_of_pos_right (2 ^ k) hb1
    have hklt : k < 2 ^ k := Nat.lt_two_pow_self
    have hbmem : b ∈ B_X := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, by omega⟩, hb⟩
    have hkmem : k ∈ Finset.range (X + 1) := Finset.mem_range.mpr (by omega)
    exact Finset.mem_biUnion.mpr ⟨k, hkmem, Finset.mem_image.mpr ⟨b, hbmem, rfl⟩⟩
  calc
    ∑ x ∈ A_X, wt x
      ≤ ∑ x ∈ (Finset.range (X + 1)).biUnion
          (fun k => B_X.image (fun b : ℕ => 2 ^ k * (b + 1) - 1)), wt x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hfnn x)
    _ ≤ ∑ k ∈ Finset.range (X + 1),
          ∑ x ∈ B_X.image (fun b : ℕ => 2 ^ k * (b + 1) - 1), wt x :=
        finset_sum_biUnion_le hfnn
    _ = ∑ k ∈ Finset.range (X + 1),
          ∑ b ∈ B_X, wt (2 ^ k * (b + 1) - 1) := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_image (fun b₁ _ b₂ _ heq => inj_step k heq)
    _ ≤ ∑ k ∈ Finset.range (X + 1),
          ∑ b ∈ B_X, (52 / 100 : ℝ) ^ k * wt b := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro b hb
        exact term_step_bound k (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    _ = (∑ k ∈ Finset.range (X + 1), (52 / 100 : ℝ) ^ k) * (∑ b ∈ B_X, wt b) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (100 / 48 : ℝ) * (100 / 6 : ℝ) :=
        mul_le_mul (geom_sum_52_le (X + 1)) hW hWnn (by norm_num)
    _ ≤ 35 := by norm_num

theorem erdos_1134.variants.sublinear :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ((A ∩ Set.Iic X).ncard : ℝ) ≤ C * (X : ℝ) ^ (19 / 20 : ℝ) := by
  let : DecidablePred (· ∈ Erdos1134.A) := Classical.decPred _
  refine ⟨35, by norm_num, ?_⟩
  intro X
  rcases Nat.eq_zero_or_pos X with rfl | hXpos
  · have hempty : Erdos1134.A ∩ Set.Iic 0 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxA
      have hx1 : 1 ≤ x := A_pos hxA
      omega
    rw [hempty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  · set A_X : Finset ℕ := (Finset.Icc 1 X).filter (· ∈ Erdos1134.A)
    have hset : Erdos1134.A ∩ Set.Iic X = (A_X : Set ℕ) := by
      ext x
      simp only [A_X, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun ⟨hxA, hxX⟩ => ⟨⟨A_pos hxA, hxX⟩, hxA⟩, fun ⟨⟨_, hxX⟩, hxA⟩ => ⟨hxA, hxX⟩⟩
    rw [hset, Set.ncard_coe_finset]
    have hXreal : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
    have hsum_le : (A_X.card : ℝ) * (X : ℝ) ^ (-(19 / 20 : ℝ)) ≤ 35 := by
      calc
        (A_X.card : ℝ) * (X : ℝ) ^ (-(19 / 20 : ℝ))
          = ∑ _x ∈ A_X, (X : ℝ) ^ (-(19 / 20 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A_X, (x : ℝ) ^ (-(19 / 20 : ℝ)) := by
            apply Finset.sum_le_sum
            intro x hx
            have hxIcc := (Finset.mem_filter.mp hx).1
            have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hxIcc).1
            have hxle : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hxIcc).2
            exact Real.rpow_le_rpow_of_nonpos hxpos hxle (by norm_num)
        _ ≤ 35 := sum_A_bound X
    have hXrpow : (0 : ℝ) < (X : ℝ) ^ (19 / 20 : ℝ) := Real.rpow_pos_of_pos hXreal _
    have hmul := mul_le_mul_of_nonneg_right hsum_le hXrpow.le
    have hcancel : (X : ℝ) ^ (-(19 / 20 : ℝ)) * (X : ℝ) ^ (19 / 20 : ℝ) = 1 := by
      rw [Real.rpow_neg hXreal.le, inv_mul_cancel₀ hXrpow.ne']
    rw [mul_assoc, hcancel, mul_one] at hmul
    exact hmul

end OpenProofs.Erdos1134
