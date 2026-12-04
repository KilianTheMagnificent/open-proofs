import FormalConjectures.ErdosProblems.«657»

/-!
# `Erdos657.erdos_657.variants.dim_one_upper`

Upstream: `Erdos657.erdos_657.variants.dim_one_upper` (category research solved), `FormalConjectures/ErdosProblems/657.lean` line 107.
Proof idea: Behrend's (1946) construction of large 3-AP-free integer sets. Partition the grid
`{0, ..., d - 1}^m` into at most `m d^2 + 1` Euclidean spheres `∑ x_i^2 = r`; by pigeonhole some
sphere `Sph` satisfies `d^m ≤ (m d^2 + 1) |Sph|`. Encode `x ∈ Sph` in base `b = 2d - 1` into
`{0, ..., b^m - 1}`. Since digit sums satisfy `x_i + z_i < b` and `2 y_i < b`, any 3-AP
`enc x + enc z = 2 enc y` holds coordinatewise, whence `∑ (x_i - z_i)^2 = 2r + 2r - 4r = 0`
gives `x = z = y`. Taking `m = ⌊√(log n)⌋` and `d = ⌈exp(log n / (m - 3))⌉` for `log n ≥ 36`
yields `|Sph| ≥ n` and `b^m ≤ n · 2^{20 √(log n)}`. Any `n`-element subset embedded in `ℝ` is
isosceles-free (no 3-AP on the line) with at most `b^m` distinct distances.
-/

open Filter
open scoped EuclideanGeometry
open Erdos657

namespace OpenProofs.Erdos657

section Aux

private lemma e657_base_lt {m b : ℕ} (_hb : 1 ≤ b) (f : Fin m → ℕ) (hf : ∀ i, f i < b) :
    ∑ i : Fin m, f i * b ^ i.val < b ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin k, f i.succ * b ^ i.succ.val =
        b * ∑ i : Fin k, f i.succ * b ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change f i.succ * b ^ (i.val + 1) = b * (f i.succ * b ^ i.val)
      rw [pow_succ]; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one, pow_succ]
    have h0 : f 0 < b := hf 0
    have hih : ∑ i : Fin k, f i.succ * b ^ i.val < b ^ k := ih (fun i => f i.succ) (fun i => hf _)
    nlinarith

private lemma e657_base_inj {m b : ℕ} (hb : 1 ≤ b) {f g : Fin m → ℕ}
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (heq : ∑ i : Fin m, f i * b ^ i.val = ∑ i : Fin m, g i * b ^ i.val) : f = g := by
  induction m with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    have hsplit : ∀ h : Fin (k + 1) → ℕ,
        ∑ i : Fin k, h i.succ * b ^ i.succ.val = b * ∑ i : Fin k, h i.succ * b ^ i.val := fun h => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change h i.succ * b ^ (i.val + 1) = b * (h i.succ * b ^ i.val)
      rw [pow_succ]; ring
    rw [hsplit f, hsplit g, Fin.val_zero, pow_zero, mul_one, mul_one] at heq
    have h0 : f 0 = g 0 := by
      have hm := congrArg (· % b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hm
      exact hm
    have htail_eq : ∑ i : Fin k, f i.succ * b ^ i.val = ∑ i : Fin k, g i.succ * b ^ i.val := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
      omega
    have hsucc := ih (fun i => hf i.succ) (fun i => hg i.succ) htail_eq
    funext i
    refine Fin.cases h0 (fun j => congrFun hsucc j) i

private lemma e657_behrend_exists {m d : ℕ} (hd : 1 ≤ d) :
    ∃ S : Finset ℕ, S ⊆ Finset.range ((2 * d - 1) ^ m) ∧
      d ^ m ≤ (m * d ^ 2 + 1) * S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2 * y → x = y := by
  let B : Finset (Fin m → Fin d) := Finset.univ
  have hBcard : B.card = d ^ m := by
    simp [B, Fintype.card_fin]
  let normSq : (Fin m → Fin d) → ℕ := fun x => ∑ i : Fin m, (x i).val ^ 2
  have hns_lt : ∀ x : Fin m → Fin d, normSq x < m * d ^ 2 + 1 := fun x => by
    have hle : normSq x ≤ ∑ _i : Fin m, d ^ 2 :=
      Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (x i).isLt.le 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hpig : ∃ r ∈ Finset.range (m * d ^ 2 + 1),
      d ^ m ≤ (m * d ^ 2 + 1) * (B.filter fun x => normSq x = r).card := by
    have hsum : ∑ r ∈ Finset.range (m * d ^ 2 + 1),
        (B.filter fun x => normSq x = r).card = d ^ m := by
      rw [← hBcard, ← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨normSq x, hns_lt x, hx, rfl⟩⟩
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty
      (⟨0, Finset.mem_range.mpr (by omega)⟩ : (Finset.range (m * d ^ 2 + 1)).Nonempty) hall
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨r, _, hr_card⟩ := hpig
  let Sph : Finset (Fin m → Fin d) := B.filter fun x => normSq x = r
  let b : ℕ := 2 * d - 1
  have hb1 : 1 ≤ b := by omega
  let enc : (Fin m → Fin d) → ℕ := fun x => ∑ i : Fin m, (x i).val * b ^ i.val
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    have hfun := e657_base_inj hb1 (f := fun i => (x i).val) (g := fun i => (y i).val)
      (fun i => by have := (x i).isLt; omega) (fun i => by have := (y i).isLt; omega) hxy
    funext i; exact Fin.ext (congrFun hfun i)
  refine ⟨Sph.image enc, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (e657_base_lt hb1 (fun i => (x i).val)
      fun i => by have := (x i).isLt; omega)
  · rw [Finset.card_image_of_injective _ henc_inj]; exact hr_card
  · intro u hu v hv w hw hap
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hx_r : normSq x = r := (Finset.mem_filter.mp hx).2
    have hy_r : normSq y = r := (Finset.mem_filter.mp hy).2
    have hz_r : normSq z = r := (Finset.mem_filter.mp hz).2
    have hsum_eq : ∑ i : Fin m, ((x i).val + (z i).val) * b ^ i.val =
        ∑ i : Fin m, (2 * (y i).val) * b ^ i.val := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      exact hap
    have hcoord := e657_base_inj hb1
      (f := fun i => (x i).val + (z i).val) (g := fun i => 2 * (y i).val)
      (fun i => by have := (x i).isLt; have := (z i).isLt; omega)
      (fun i => by have := (y i).isLt; omega) hsum_eq
    have hdiff_sum : ∑ i : Fin m, ((x i).val - (z i).val : ℤ) ^ 2 = 0 := by
      have hid : ∀ i : Fin m, ((x i).val - (z i).val : ℤ) ^ 2 =
          2 * ((x i).val : ℤ) ^ 2 + 2 * ((z i).val : ℤ) ^ 2 - 4 * ((y i).val : ℤ) ^ 2 := fun i => by
        have hc : ((x i).val : ℤ) + ((z i).val : ℤ) = 2 * ((y i).val : ℤ) := by
          exact_mod_cast congrFun hcoord i
        linear_combination -(2 * ((y i).val : ℤ) + ((x i).val : ℤ) + ((z i).val : ℤ)) * hc
      simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hxZ : ∑ i : Fin m, ((x i).val : ℤ) ^ 2 = (r : ℤ) := by exact_mod_cast hx_r
      have hyZ : ∑ i : Fin m, ((y i).val : ℤ) ^ 2 = (r : ℤ) := by exact_mod_cast hy_r
      have hzZ : ∑ i : Fin m, ((z i).val : ℤ) ^ 2 = (r : ℤ) := by exact_mod_cast hz_r
      rw [hxZ, hyZ, hzZ]; ring
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hdiff_sum
    have hxy : x = y := by
      funext i
      have hsq0 : ((x i).val - (z i).val : ℤ) ^ 2 = 0 := hall0 i (Finset.mem_univ i)
      have hxz : (x i).val = (z i).val := by
        have := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0); exact_mod_cast this
      have hc := congrFun hcoord i
      exact Fin.ext (by omega)
    rw [hxy]

end Aux

theorem erdos_657.variants.dim_one_upper :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset ℝ, A.card = n ∧ (A : Set ℝ).IsIsoscelesFree ∧
        (distinctDistances A : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * √(Real.log n)) := by
  classical
  refine ⟨20, by norm_num, eventually_atTop.mpr ⟨⌈Real.exp 36⌉₊, fun n hn => ?_⟩⟩
  have hne36 : Real.exp 36 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 36) hne36
  let L : ℝ := Real.log (n : ℝ)
  have hL36 : 36 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 36) hne36
    rwa [Real.log_exp] at this
  have hsqrt_ge6 : 6 ≤ √L := by
    rw [show (6 : ℝ) = √36 by norm_num]; exact Real.sqrt_le_sqrt hL36
  let m : ℕ := ⌊√L⌋₊
  have hm_ge6 : 6 ≤ m := Nat.le_floor (by exact_mod_cast hsqrt_ge6)
  have hm_le : (m : ℝ) ≤ √L := Nat.floor_le (Real.sqrt_nonneg L)
  have hm_gt : √L - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (√L)]
  have hm3_ge : √L / 3 ≤ (m : ℝ) - 3 := by linarith
  have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by linarith
  let α : ℝ := L / ((m : ℝ) - 3)
  have hα_ge_m : (m : ℝ) ≤ α := by
    rw [le_div_iff₀ hm3_pos]
    have hsq : √L * √L = L := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hexp_ge_2m : 2 * (m : ℝ) ≤ Real.exp α := by
    have h1 : (m : ℝ) / 2 + 1 ≤ Real.exp ((m : ℝ) / 2) := Real.add_one_le_exp _
    have h2 : Real.exp (m : ℝ) = (Real.exp ((m : ℝ) / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge6
    have h3 : 2 * (m : ℝ) ≤ Real.exp (m : ℝ) := by
      rw [h2]; nlinarith
    exact h3.trans (Real.exp_le_exp.mpr hα_ge_m)
  let d : ℕ := ⌈Real.exp α⌉₊
  have hd_ge_exp : Real.exp α ≤ (d : ℝ) := Nat.le_ceil _
  have hd_ge_2m : 2 * m ≤ d := by
    have : ((2 * m : ℕ) : ℝ) ≤ (d : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hd1 : 1 ≤ d := by omega
  have hexp_ge1 : 1 ≤ Real.exp α := by
    have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge6
    linarith
  have hd_le_2exp : (d : ℝ) ≤ 2 * Real.exp α := by
    have := Nat.ceil_lt_add_one (Real.exp_pos α).le; linarith
  obtain ⟨S, hSsub, hScard_lb, h3ap⟩ := e657_behrend_exists (m := m) hd1
  have hdm_ge : (m * d ^ 2 + 1) * n ≤ d ^ m := by
    have h1 : m * d ^ 2 + 1 ≤ d ^ 3 := by nlinarith
    have h2 : n ≤ d ^ (m - 3) := by
      have h2R : (n : ℝ) ≤ (d : ℝ) ^ (m - 3) := by
        have hcast : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub (by omega)
        calc (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
          _ = Real.exp (((m - 3 : ℕ) : ℝ) * α) := by
              congr 1; rw [hcast]; dsimp only [α]; field_simp [hm3_pos.ne']
          _ = (Real.exp α) ^ (m - 3) := Real.exp_nat_mul α (m - 3)
          _ ≤ (d : ℝ) ^ (m - 3) := pow_le_pow_left₀ (Real.exp_pos α).le hd_ge_exp _
      exact_mod_cast h2R
    calc (m * d ^ 2 + 1) * n ≤ d ^ 3 * d ^ (m - 3) := Nat.mul_le_mul h1 h2
      _ = d ^ (3 + (m - 3)) := (pow_add d 3 (m - 3)).symm
      _ = d ^ m := by rw [show 3 + (m - 3) = m by omega]
  have hn_le_S : n ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left (le_trans hdm_ge hScard_lb) (by omega : 0 < m * d ^ 2 + 1)
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hn_le_S
  let A : Finset ℝ := S'.image (Nat.cast : ℕ → ℝ)
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, hS'card]
  · have hno : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ c →
        dist (a : ℝ) (b : ℝ) ≠ dist (b : ℝ) (c : ℝ) := by
      intro a ha b hb c hc hac hdist
      rw [Real.dist_eq, Real.dist_eq, abs_eq_abs] at hdist
      rcases hdist with h | h
      · have hap : a + c = 2 * b := by exact_mod_cast (by linarith : (a : ℝ) + c = 2 * b)
        have hab := h3ap a ha b hb c hc hap
        omega
      · exact hac (by exact_mod_cast (by linarith : (a : ℝ) = c))
    intro x hx y hy z hz hxy hyz hxz hiso
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have hab : a ≠ b := fun h => hxy (congrArg Nat.cast h)
    have hbc : b ≠ c := fun h => hyz (congrArg Nat.cast h)
    have hac : a ≠ c := fun h => hxz (congrArg Nat.cast h)
    rcases hiso with h1 | h2 | h3
    · exact hno a (hS'S ha) b (hS'S hb) c (hS'S hc) hac h1
    · exact hno b (hS'S hb) c (hS'S hc) a (hS'S ha) hab.symm h2
    · exact hno c (hS'S hc) a (hS'S ha) b (hS'S hb) hbc.symm h3
  · let M : ℕ := (2 * d - 1) ^ m
    have hdist_le : distinctDistances A ≤ M := by
      have hsub : distanceSet A ⊆ (Finset.range M).image (Nat.cast : ℕ → ℝ) := by
        intro r hr
        unfold distanceSet at hr
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        have haM : a < M := Finset.mem_range.mp (hSsub (hS'S ha))
        have hbM : b < M := Finset.mem_range.mp (hSsub (hS'S hb))
        refine Finset.mem_image.mpr ⟨max a b - min a b, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Real.dist_eq]
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab, min_eq_left hab, Nat.cast_sub hab,
            abs_of_nonpos (by have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab; linarith)]; ring
        · rw [max_eq_left hba, min_eq_right hba, Nat.cast_sub hba,
            abs_of_nonneg (by have : (b : ℝ) ≤ a := Nat.cast_le.mpr hba; linarith)]
      calc distinctDistances A = (distanceSet A).card := rfl
        _ ≤ ((Finset.range M).image (Nat.cast : ℕ → ℝ)).card := Finset.card_le_card hsub
        _ ≤ (Finset.range M).card := Finset.card_image_le
        _ = M := Finset.card_range M
    have hMR : (M : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (20 * √L) := by
      have hb_le : ((2 * d - 1 : ℕ) : ℝ) ≤ 4 * Real.exp α := by
        have : ((2 * d - 1 : ℕ) : ℝ) ≤ (2 * d : ℕ) := by exact_mod_cast Nat.sub_le (2 * d) 1
        push_cast at this; linarith
      have h1 : (M : ℝ) ≤ (4 : ℝ) ^ m * Real.exp ((m : ℝ) * α) := by
        calc (M : ℝ) = ((2 * d - 1 : ℕ) : ℝ) ^ m := by push_cast [M]; rfl
          _ ≤ (4 * Real.exp α) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le m
          _ = (4 : ℝ) ^ m * (Real.exp α) ^ m := mul_pow _ _ _
          _ = (4 : ℝ) ^ m * Real.exp ((m : ℝ) * α) := by rw [← Real.exp_nat_mul]
      have h2 : (m : ℝ) * α ≤ L + 9 * √L := by
        have hid : (m : ℝ) * α = L + 3 * L / ((m : ℝ) - 3) := by
          dsimp only [α]; field_simp [hm3_pos.ne']; ring
        have htail : 3 * L / ((m : ℝ) - 3) ≤ 9 * √L := by
          rw [div_le_iff₀ hm3_pos]
          have hsq : √L * √L = L := Real.mul_self_sqrt (by linarith)
          nlinarith
        linarith
      have h3 : (4 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * √L) := by
        calc (4 : ℝ) ^ m = ((2 : ℝ) ^ (2 : ℕ)) ^ m := by norm_num
          _ = (2 : ℝ) ^ (2 * m) := (pow_mul 2 2 m).symm
          _ = (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) := (Real.rpow_natCast 2 (2 * m)).symm
          _ ≤ (2 : ℝ) ^ (2 * √L) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      have h4 : Real.exp (9 * √L) ≤ (2 : ℝ) ^ (18 * √L) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [Real.sqrt_nonneg L]
      calc (M : ℝ) ≤ (4 : ℝ) ^ m * Real.exp ((m : ℝ) * α) := h1
        _ ≤ (4 : ℝ) ^ m * Real.exp (L + 9 * √L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
        _ = (n : ℝ) * ((4 : ℝ) ^ m * Real.exp (9 * √L)) := by
            rw [Real.exp_add, Real.exp_log hn_pos]; ring
        _ ≤ (n : ℝ) * ((2 : ℝ) ^ (2 * √L) * (2 : ℝ) ^ (18 * √L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)) hn_pos.le
        _ = (n : ℝ) * (2 : ℝ) ^ (20 * √L) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
    exact le_trans (by exact_mod_cast hdist_le) hMR

end OpenProofs.Erdos657
