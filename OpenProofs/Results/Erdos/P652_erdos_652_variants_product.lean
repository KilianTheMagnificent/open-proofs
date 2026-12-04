import FormalConjectures.ErdosProblems.«652»
import OpenProofs.Results.Erdos.P652_erdos_652_variants_first

/-!
# `Erdos652.erdos_652.variants.product`

Upstream: `Erdos652.erdos_652.variants.product` (category research solved), `FormalConjectures/ErdosProblems/652.lean` line 83.
Proof idea: Take `c = 1 / 4`. Given two distinct points `p ≠ q` in `points : Finset ℝ²`, any point
`x ∈ ℝ²` is determined up to at most two choices by `(dist x p, dist x q)`: shifting by `p` and
setting `(a, b) = (q 0 - p 0, q 1 - p 1)` (`a² + b² > 0`), the squared distances fix `u² + v²` and
`a u + b v`, hence by Lagrange's identity `(a u + b v)² + (-b u + a v)² = (a² + b²)(u² + v²)` they
fix `(-b u + a v)²`, leaving at most two values for `-b u + a v` and hence at most two points.
Mapping `S = (points.erase p).erase q` into `Dp ×ˢ Dq` via `x ↦ (dist x p, dist x q)` has fibers of
size at most `2`, so `points.card ≤ S.card + 2 ≤ 2 * R(p) * R(q) + 2 ≤ 4 * R(p) * R(q)` since
`R(p), R(q) ≥ 1`.
-/

open Filter
open scoped EuclideanGeometry
open Erdos652

namespace OpenProofs.Erdos652

private lemma erdos652_three_eq_dist_impossible {p q x₁ x₂ x₃ : ℝ²} (hpq : p ≠ q)
    (hp12 : dist x₁ p = dist x₂ p) (hp13 : dist x₁ p = dist x₃ p)
    (hq12 : dist x₁ q = dist x₂ q) (hq13 : dist x₁ q = dist x₃ q) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  let a : ℝ := q 0 - p 0
  let b : ℝ := q 1 - p 1
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    apply hpq
    ext i
    fin_cases i
    · dsimp only [a] at ha; change p 0 = q 0; linarith
    · dsimp only [b] at hb; change p 1 = q 1; linarith
  let u₁ : ℝ := x₁ 0 - p 0
  let v₁ : ℝ := x₁ 1 - p 1
  let u₂ : ℝ := x₂ 0 - p 0
  let v₂ : ℝ := x₂ 1 - p 1
  let u₃ : ℝ := x₃ 0 - p 0
  let v₃ : ℝ := x₃ 1 - p 1
  have hr12 : u₁ ^ 2 + v₁ ^ 2 = u₂ ^ 2 + v₂ ^ 2 := by
    have h := congrArg (· ^ 2) hp12
    rw [erdos652_dist_sq, erdos652_dist_sq] at h
    exact h
  have hr13 : u₁ ^ 2 + v₁ ^ 2 = u₃ ^ 2 + v₃ ^ 2 := by
    have h := congrArg (· ^ 2) hp13
    rw [erdos652_dist_sq, erdos652_dist_sq] at h
    exact h
  have hd12 : a * u₁ + b * v₁ = a * u₂ + b * v₂ := by
    have h := congrArg (· ^ 2) hq12
    rw [erdos652_dist_sq, erdos652_dist_sq] at h
    have h1 : (x₁ 0 - q 0) ^ 2 + (x₁ 1 - q 1) ^ 2 =
        (u₁ ^ 2 + v₁ ^ 2) - 2 * (a * u₁ + b * v₁) + (a ^ 2 + b ^ 2) := by
      dsimp only [a, b, u₁, v₁]; ring
    have h2 : (x₂ 0 - q 0) ^ 2 + (x₂ 1 - q 1) ^ 2 =
        (u₂ ^ 2 + v₂ ^ 2) - 2 * (a * u₂ + b * v₂) + (a ^ 2 + b ^ 2) := by
      dsimp only [a, b, u₂, v₂]; ring
    linarith
  have hd13 : a * u₁ + b * v₁ = a * u₃ + b * v₃ := by
    have h := congrArg (· ^ 2) hq13
    rw [erdos652_dist_sq, erdos652_dist_sq] at h
    have h1 : (x₁ 0 - q 0) ^ 2 + (x₁ 1 - q 1) ^ 2 =
        (u₁ ^ 2 + v₁ ^ 2) - 2 * (a * u₁ + b * v₁) + (a ^ 2 + b ^ 2) := by
      dsimp only [a, b, u₁, v₁]; ring
    have h3 : (x₃ 0 - q 0) ^ 2 + (x₃ 1 - q 1) ^ 2 =
        (u₃ ^ 2 + v₃ ^ 2) - 2 * (a * u₃ + b * v₃) + (a ^ 2 + b ^ 2) := by
      dsimp only [a, b, u₃, v₃]; ring
    linarith
  let w₁ : ℝ := -b * u₁ + a * v₁
  let w₂ : ℝ := -b * u₂ + a * v₂
  let w₃ : ℝ := -b * u₃ + a * v₃
  have hlag1 : (a * u₁ + b * v₁) ^ 2 + w₁ ^ 2 = (a ^ 2 + b ^ 2) * (u₁ ^ 2 + v₁ ^ 2) := by
    dsimp only [w₁]; ring
  have hlag2 : (a * u₂ + b * v₂) ^ 2 + w₂ ^ 2 = (a ^ 2 + b ^ 2) * (u₂ ^ 2 + v₂ ^ 2) := by
    dsimp only [w₂]; ring
  have hlag3 : (a * u₃ + b * v₃) ^ 2 + w₃ ^ 2 = (a ^ 2 + b ^ 2) * (u₃ ^ 2 + v₃ ^ 2) := by
    dsimp only [w₃]; ring
  have hw12 : w₁ ^ 2 = w₂ ^ 2 := by rw [← hr12, ← hd12] at hlag2; linarith
  have hw13 : w₁ ^ 2 = w₃ ^ 2 := by rw [← hr13, ← hd13] at hlag3; linarith
  have heq_of_dot_perp : ∀ {y z : ℝ²},
      a * (y 0 - p 0) + b * (y 1 - p 1) = a * (z 0 - p 0) + b * (z 1 - p 1) →
      -b * (y 0 - p 0) + a * (y 1 - p 1) = -b * (z 0 - p 0) + a * (z 1 - p 1) →
      y = z := by
    intro y z hdot hperp
    have hu : (a ^ 2 + b ^ 2) * (y 0 - z 0) = 0 := by
      have hid : (a ^ 2 + b ^ 2) * (y 0 - z 0) =
          a * ((a * (y 0 - p 0) + b * (y 1 - p 1)) - (a * (z 0 - p 0) + b * (z 1 - p 1))) -
          b * ((-b * (y 0 - p 0) + a * (y 1 - p 1)) - (-b * (z 0 - p 0) + a * (z 1 - p 1))) := by
        ring
      rw [hid, hdot, hperp]; ring
    have hv : (a ^ 2 + b ^ 2) * (y 1 - z 1) = 0 := by
      have hid : (a ^ 2 + b ^ 2) * (y 1 - z 1) =
          b * ((a * (y 0 - p 0) + b * (y 1 - p 1)) - (a * (z 0 - p 0) + b * (z 1 - p 1))) +
          a * ((-b * (y 0 - p 0) + a * (y 1 - p 1)) - (-b * (z 0 - p 0) + a * (z 1 - p 1))) := by
        ring
      rw [hid, hdot, hperp]; ring
    have hy0 : y 0 = z 0 := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hab)
    have hy1 : y 1 = z 1 := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hab)
    ext i
    fin_cases i
    · exact hy0
    · exact hy1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw12 with h12 | h12
  · exact Or.inl (heq_of_dot_perp hd12 h12)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw13 with h13 | h13
    · exact Or.inr (Or.inl (heq_of_dot_perp hd13 h13))
    · exact Or.inr (Or.inr (heq_of_dot_perp (hd12.symm.trans hd13) (show w₂ = w₃ by linarith)))

private lemma erdos652_dist_prod_ge
    (points : Finset ℝ²) {p q : ℝ²} (hp : p ∈ points) (hq : q ∈ points) (hpq : p ≠ q)
    (Dp Dq : Finset ℝ)
    (hDp : ∀ x ∈ points, x ≠ p → dist x p ∈ Dp)
    (hDq : ∀ x ∈ points, x ≠ q → dist x q ∈ Dq) :
    (1 / 4 : ℝ) * points.card ≤ (Dp.card : ℝ) * Dq.card := by
  classical
  have hDp_pos : 1 ≤ Dp.card := Finset.card_pos.mpr ⟨dist q p, hDp q hq hpq.symm⟩
  have hDq_pos : 1 ≤ Dq.card := Finset.card_pos.mpr ⟨dist p q, hDq p hp hpq⟩
  have hprod_ge1 : 1 ≤ Dp.card * Dq.card := by nlinarith
  let S : Finset ℝ² := (points.erase p).erase q
  have hq_mem : q ∈ points.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hS_card : points.card ≤ S.card + 2 := by
    have h1 : (points.erase p).card = points.card - 1 := Finset.card_erase_of_mem hp
    have h2 : S.card = (points.erase p).card - 1 := Finset.card_erase_of_mem hq_mem
    omega
  let f : ℝ² → ℝ × ℝ := fun x => (dist x p, dist x q)
  have hmaps : ∀ x ∈ S, f x ∈ Dp ×ˢ Dq := by
    intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx1.2
    exact Finset.mem_product.mpr ⟨hDp x hx2.2 hx2.1, hDq x hx2.2 hx1.1⟩
  have hfiber : ∀ b : ℝ × ℝ, (S.filter fun x => f x = b).card ≤ 2 := by
    intro b
    set F : Finset ℝ² := S.filter fun x => f x = b
    by_contra hlt
    push_neg at hlt
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have h1 : 0 < (F.erase x₁).card := by rw [Finset.card_erase_of_mem hx₁]; omega
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp h1
    have h2 : 0 < ((F.erase x₁).erase x₂).card := by
      rw [Finset.card_erase_of_mem hx₂, Finset.card_erase_of_mem hx₁]
      omega
    obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp h2
    have hx₂' := Finset.mem_erase.mp hx₂
    have hx₃' := Finset.mem_erase.mp hx₃
    have hx₃'' := Finset.mem_erase.mp hx₃'.2
    have hf1 : f x₁ = b := (Finset.mem_filter.mp hx₁).2
    have hf2 : f x₂ = b := (Finset.mem_filter.mp hx₂'.2).2
    have hf3 : f x₃ = b := (Finset.mem_filter.mp hx₃''.2).2
    have htri := erdos652_three_eq_dist_impossible hpq
      ((congrArg Prod.fst hf1).trans (congrArg Prod.fst hf2).symm)
      ((congrArg Prod.fst hf1).trans (congrArg Prod.fst hf3).symm)
      ((congrArg Prod.snd hf1).trans (congrArg Prod.snd hf2).symm)
      ((congrArg Prod.snd hf1).trans (congrArg Prod.snd hf3).symm)
    rcases htri with h12 | h13 | h23
    · exact hx₂'.1 h12.symm
    · exact hx₃''.1 h13.symm
    · exact hx₃'.1 h23.symm
  have hS_sub : S ⊆ (Dp ×ˢ Dq).biUnion (fun b => S.filter fun x => f x = b) := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨f x, hmaps x hx, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hS_le : S.card ≤ 2 * (Dp.card * Dq.card) := by
    calc S.card
        ≤ ((Dp ×ˢ Dq).biUnion (fun b => S.filter fun x => f x = b)).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ b ∈ Dp ×ˢ Dq, (S.filter fun x => f x = b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Dp ×ˢ Dq, 2 := Finset.sum_le_sum fun b _ => hfiber b
      _ = (Dp ×ˢ Dq).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (Dp.card * Dq.card) := by rw [Finset.card_product]; ring
  have hnat : points.card ≤ 4 * (Dp.card * Dq.card) := by omega
  have hR : (points.card : ℝ) ≤ ((4 * (Dp.card * Dq.card) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hR
  linarith

theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  refine ⟨1 / 4, by norm_num, fun points p hp q hq hpq => ?_⟩
  unfold distinctDistancesFrom
  exact erdos652_dist_prod_ge points hp hq hpq _ _
    (fun x hx hxp => by simp only [Finset.mem_image, Finset.mem_erase]; exact ⟨x, ⟨hxp, hx⟩, rfl⟩)
    (fun x hx hxq => by simp only [Finset.mem_image, Finset.mem_erase]; exact ⟨x, ⟨hxq, hx⟩, rfl⟩)

end OpenProofs.Erdos652
