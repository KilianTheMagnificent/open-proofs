import FormalConjectures.ErdosProblems.«477»

/-!
# `Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero`

Upstream: `Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero` (category research solved), `FormalConjectures/ErdosProblems/477.lean` line 72.
Proof idea: Suppose `A ⊆ ℤ` is a unique-sum complement for `f(k) = a k^2 + b k + c`, where
`a ≠ 0` and `b = a d`. Then `f(k) = a (k^2 + d k) + c`. Regardless of the parity of `d`,
every multiple `4 a q` is a difference `f(x) - f(y)`: for `d = 2 t` we take `x = q + 1 - t`,
`y = q - 1 - t`, and for `d = 2 t + 1` we take `x = 2 q - t`, `y = 2 q - 1 - t`.
Since two distinct elements of `A` cannot differ by `f(x) - f(y)`, the reduction map
`ℤ → ZMod (4 * a.natAbs)` is injective on `A`, so `A` is finite (and nonempty since `0`
has a representation). Completing the square gives `4 f(k) = a (2 k + d)^2 - a d^2 + 4 c`,
so `A + Set.range f.eval` is bounded below if `0 < a` (missing `min A - a d^2 + c - 1`) and
bounded above if `a < 0` (missing `max A + (-a) d^2 + c + 1`), a contradiction.
-/

open Polynomial Set
open Erdos477

namespace OpenProofs.Erdos477

theorem erdos_477.variants.degree_two_dvd_condition_b_ne_zero {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  intro f A
  by_contra h
  obtain ⟨d, hd⟩ := hab
  have hfeval : ∀ k : ℤ, f.eval k = a * (k ^ 2 + d * k) + c := by
    intro k
    have hk : f.eval k = a * k ^ 2 + b * k + c := by
      simp only [f, eval_add, eval_smul, eval_pow, eval_X, eval_C, smul_eq_mul]
    rw [hk, hd]
    ring
  have huniq : ∀ z : ℤ, ∃! p ∈ A ×ˢ Set.range f.eval, z = p.1 + p.2 := by
    intro z
    by_contra hz
    exact h ⟨z, hz⟩
  have hmul4 : ∀ q : ℤ, ∃ x y : ℤ, f.eval x - f.eval y = 4 * a * q := by
    intro q
    let t : ℤ := d / 2
    have hpar : d = 2 * t ∨ d = 2 * t + 1 := by
      dsimp only [t]
      omega
    rcases hpar with hd2 | hd2
    · refine ⟨q + 1 - t, q - 1 - t, ?_⟩
      rw [hfeval, hfeval, hd2]
      ring
    · refine ⟨2 * q - t, 2 * q - 1 - t, ?_⟩
      rw [hfeval, hfeval, hd2]
      ring
  let N : ℕ := 4 * a.natAbs
  have : NeZero N := ⟨by
    have hna : a.natAbs ≠ 0 := mt Int.natAbs_eq_zero.mp ha
    dsimp only [N]
    omega⟩
  have hcast_inj : Set.InjOn (fun x : ℤ => (x : ZMod N)) A := by
    intro a₁ ha₁ a₂ ha₂ hcast
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a₂ a₁ N).mp hcast.symm
    have hN_eq : (N : ℤ) = 4 * (a.natAbs : ℤ) := by
      dsimp only [N]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hq : ∃ q : ℤ, a₁ - a₂ = 4 * a * q := by
      by_cases ha_nn : 0 ≤ a
      · refine ⟨k, ?_⟩
        have hna : (a.natAbs : ℤ) = a := by
          rw [Int.natCast_natAbs, abs_of_nonneg ha_nn]
        rw [hk, hN_eq, hna]
      · refine ⟨-k, ?_⟩
        have hna : (a.natAbs : ℤ) = -a := by
          rw [Int.natCast_natAbs, abs_of_neg (by omega)]
        rw [hk, hN_eq, hna]
        ring
    obtain ⟨q, hq⟩ := hq
    obtain ⟨x, y, hxy⟩ := hmul4 q
    have hz1 : (a₁, f.eval y) ∈ A ×ˢ Set.range f.eval ∧
        a₁ + f.eval y = (a₁, f.eval y).1 + (a₁, f.eval y).2 :=
      ⟨⟨ha₁, ⟨y, rfl⟩⟩, rfl⟩
    have hz2 : (a₂, f.eval x) ∈ A ×ˢ Set.range f.eval ∧
        a₁ + f.eval y = (a₂, f.eval x).1 + (a₂, f.eval x).2 := by
      refine ⟨⟨ha₂, ⟨x, rfl⟩⟩, ?_⟩
      dsimp only
      linarith
    have heq := (huniq (a₁ + f.eval y)).unique hz1 hz2
    exact congrArg Prod.fst heq
  have hfin : A.Finite :=
    Set.Finite.of_finite_image (Set.toFinite ((fun x : ℤ => (x : ZMod N)) '' A)) hcast_inj
  have hAne : hfin.toFinset.Nonempty := by
    obtain ⟨p₀, hp₀, _⟩ := huniq 0
    exact ⟨p₀.1, hfin.mem_toFinset.mpr hp₀.1.1⟩
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · let M : ℤ := hfin.toFinset.max' hAne
    obtain ⟨p, ⟨⟨hp1, k, hk⟩, hsum⟩, _⟩ := huniq (M + (-a) * d ^ 2 + c + 1)
    have hp1_le : p.1 ≤ M := Finset.le_max' hfin.toFinset p.1 (hfin.mem_toFinset.mpr hp1)
    have hp2_eq : p.2 = a * (k ^ 2 + d * k) + c := hk.symm.trans (hfeval k)
    have h1 : 0 ≤ (-a) * (2 * k + d) ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg (2 * k + d))
    have h2 : 0 ≤ (-a) * d ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg d)
    have h4 : 4 * p.2 = -((-a) * (2 * k + d) ^ 2) + (-a) * d ^ 2 + 4 * c := by
      rw [hp2_eq]
      ring
    linarith
  · let M : ℤ := hfin.toFinset.min' hAne
    obtain ⟨p, ⟨⟨hp1, k, hk⟩, hsum⟩, _⟩ := huniq (M - a * d ^ 2 + c - 1)
    have hp1_ge : M ≤ p.1 := Finset.min'_le hfin.toFinset p.1 (hfin.mem_toFinset.mpr hp1)
    have hp2_eq : p.2 = a * (k ^ 2 + d * k) + c := hk.symm.trans (hfeval k)
    have h1 : 0 ≤ a * (2 * k + d) ^ 2 :=
      mul_nonneg (le_of_lt ha_pos) (sq_nonneg (2 * k + d))
    have h2 : 0 ≤ a * d ^ 2 :=
      mul_nonneg (le_of_lt ha_pos) (sq_nonneg d)
    have h4 : 4 * p.2 = a * (2 * k + d) ^ 2 - a * d ^ 2 + 4 * c := by
      rw [hp2_eq]
      ring
    linarith

end OpenProofs.Erdos477
