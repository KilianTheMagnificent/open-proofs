import FormalConjectures.ErdosProblems.«723»
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# `Erdos723.erdos_723.variants.prime_power_is_projplane_order`

Upstream: `Erdos723.erdos_723.variants.prime_power_is_projplane_order` (category research solved),
`FormalConjectures/ErdosProblems/723.lean` line 45.
Proof idea: Given a prime power `n = p ^ k`, take the finite field `K = GaloisField p k` of
cardinality `p ^ k = n` and the Desarguesian projective plane `ℙ K (Fin 3 → K)` provided by
`Configuration.ofField`. Points on the line `l₀ = [0 : 0 : 1]` are those `[x : y : 0]`, which
stand in bijection with `Option K` via `none ↦ [1 : 0 : 0]` and `some a ↦ [a : 1 : 0]`. Hence
`pointCount (ℙ K (Fin 3 → K)) l₀ = |K| + 1 = n + 1`, so `ProjectivePlane.pointCount_eq` yields
`pp.order = n`.
-/

open Configuration
open scoped LinearAlgebra.Projectivization Matrix
open Erdos723

namespace OpenProofs.Erdos723

private lemma p723_projplane_order (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (inferInstance : ProjectivePlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))).order =
      Fintype.card K := by
  have hsurj_mk : Function.Surjective
      (Projectivization.mk' K : { v : Fin 3 → K // v ≠ 0 } → ℙ K (Fin 3 → K)) := by
    intro x
    induction x with | h v hv => exact ⟨⟨v, hv⟩, rfl⟩
  haveI : Finite (ℙ K (Fin 3 → K)) := Finite.of_surjective _ hsurj_mk
  have hl₀_ne : (![0, 0, 1] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congr_fun h 2)
  let l₀ : ℙ K (Fin 3 → K) := Projectivization.mk K ![0, 0, 1] hl₀_ne
  have hnone_ne : (![1, 0, 0] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
  have hsome_ne : ∀ a : K, (![a, 1, 0] : Fin 3 → K) ≠ 0 := fun a h =>
    one_ne_zero (congr_fun h 1)
  let φ : Option K → { q : ℙ K (Fin 3 → K) // q ∈ l₀ } := fun x =>
    Option.elim x
      ⟨Projectivization.mk K ![1, 0, 0] hnone_ne, by
        rw [Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
        simp [dotProduct, Fin.sum_univ_three]⟩
      (fun a => ⟨Projectivization.mk K ![a, 1, 0] (hsome_ne a), by
        rw [Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
        simp [dotProduct, Fin.sum_univ_three]⟩)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hval : (φ x).1 = (φ y).1 := congr_arg Subtype.val hxy
    rcases x with _ | a <;> rcases y with _ | b
    · rfl
    · dsimp [φ] at hval
      rw [Projectivization.mk_eq_mk_iff'] at hval
      obtain ⟨c, hc⟩ := hval
      have h1 : c = 0 := by simpa using congr_fun hc 1
      have h0 : c * b = 1 := by simpa using congr_fun hc 0
      simp [h1] at h0
    · dsimp [φ] at hval
      rw [Projectivization.mk_eq_mk_iff'] at hval
      obtain ⟨c, hc⟩ := hval
      have h1 := congr_fun hc 1
      simp at h1
    · dsimp [φ] at hval
      rw [Projectivization.mk_eq_mk_iff'] at hval
      obtain ⟨c, hc⟩ := hval
      have h1 : c = 1 := by simpa using congr_fun hc 1
      have h0 : c * b = a := by simpa using congr_fun hc 0
      rw [h1, one_mul] at h0
      exact congr_arg some h0.symm
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    induction q with | h v hv =>
    have hv2 : v 2 = 0 := by
      rw [Configuration.ofField.mem_iff, Projectivization.orthogonal_mk] at hq
      simpa [dotProduct, Fin.sum_univ_three] using hq
    by_cases hv1 : v 1 = 0
    · refine ⟨none, Subtype.ext ?_⟩
      dsimp [φ]
      rw [Projectivization.mk_eq_mk_iff']
      have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i
        · exact h0
        · exact hv1
        · exact hv2
      refine ⟨(v 0)⁻¹, ?_⟩
      ext i
      fin_cases i
      · simp [inv_mul_cancel₀ hv0]
      · simp [hv1]
      · simp [hv2]
    · refine ⟨some (v 0 / v 1), Subtype.ext ?_⟩
      dsimp [φ]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(v 1)⁻¹, ?_⟩
      ext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [inv_mul_cancel₀ hv1]
      · simp [hv2]
  have hcard_l0 : Nat.card { q : ℙ K (Fin 3 → K) // q ∈ l₀ } = Fintype.card K + 1 := by
    rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩),
      Nat.card_eq_fintype_card, Fintype.card_option]
  have hpc := Configuration.ProjectivePlane.pointCount_eq (ℙ K (Fin 3 → K)) l₀
  dsimp only [Configuration.pointCount] at hpc
  rw [hcard_l0] at hpc
  omega

theorem erdos_723.variants.prime_power_is_projplane_order :
    ∀ n, IsPrimePow n → ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (pp : ProjectivePlane P L), pp.order = n := by
  intro n hn
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hn
  haveI : Fact p.Prime := ⟨hp⟩
  classical
  letI : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hsurj_mk : Function.Surjective
      (Projectivization.mk' (GaloisField p k) :
        { v : Fin 3 → GaloisField p k // v ≠ 0 } →
        ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) := by
    intro x
    induction x with | h v hv => exact ⟨⟨v, hv⟩, rfl⟩
  haveI : Finite (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) :=
    Finite.of_surjective _ hsurj_mk
  letI : Fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) := Fintype.ofFinite _
  refine ⟨ℙ (GaloisField p k) (Fin 3 → GaloisField p k),
    ℙ (GaloisField p k) (Fin 3 → GaloisField p k),
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [p723_projplane_order (GaloisField p k), ← Nat.card_eq_fintype_card,
    GaloisField.card p k hk.ne', hpk]

end OpenProofs.Erdos723
