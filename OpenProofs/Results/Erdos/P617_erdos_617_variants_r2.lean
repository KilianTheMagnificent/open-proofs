import FormalConjectures.ErdosProblems.«617»

/-!
# `Erdos617.erdos_617.variants.r2`

Upstream: `Erdos617.erdos_617.variants.r2` (category research solved), `FormalConjectures/ErdosProblems/617.lean` line 76.
Proof idea: Every prime `p` witnesses the property (and `Nat.infinite_setOf_prime` gives infinitely
many). Take `V = ZMod p × ZMod p` (`|V| = p²`) and color `s(u, v)` by its affine-plane slope:
vertical pairs (`u.1 = v.1`) receive color `p - 1`, and non-vertical pairs receive
`((v.2 - u.2) * (v.1 - u.1)⁻¹).val : Fin p` (symmetric since negating both numerator and denominator
cancels). Given any `(p + 1)`-subset `S ⊆ V` and any color `k : Fin p`: if `k.val = p - 1`,
pigeonhole on `x ↦ x.1` finds distinct `u, v ∈ S` on a vertical line (color `p - 1`); otherwise,
pigeonhole on `x ↦ x.2 - (k.val : ZMod p) * x.1` finds distinct `u, v ∈ S` on a line of slope
`k.val`, which must be non-vertical and hence receives color `k`.
-/

open Erdos617

namespace OpenProofs.Erdos617

private def e617_slope (p : ℕ) [hp : Fact p.Prime] (u v : ZMod p × ZMod p) : Fin p :=
  if u.1 = v.1 then ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
  else ⟨((v.2 - u.2) * (v.1 - u.1)⁻¹).val, ZMod.val_lt _⟩

private lemma e617_slope_symm (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) :
    e617_slope p u v = e617_slope p v u := by
  dsimp only [e617_slope]
  by_cases h : u.1 = v.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]
    apply Fin.ext
    dsimp only
    congr 1
    rw [← neg_sub v.2 u.2, ← neg_sub v.1 u.1, inv_neg, neg_mul_neg]

private lemma e617_prime_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = p ^ 2 ∧
      ∃ (coloring : Sym2 V → Fin p),
        ∀ (S : Finset V), S.card = p + 1 →
          ∀ (k : Fin p), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k := by
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, ?_,
    Sym2.lift ⟨e617_slope p, e617_slope_symm p⟩, ?_⟩
  · rw [Fintype.card_prod, ZMod.card, sq]
  · intro S hS k
    have hcard_lt : (Finset.univ : Finset (ZMod p)).card < S.card := by
      rw [Finset.card_univ, ZMod.card, hS]; omega
    by_cases hk : k.val = p - 1
    · obtain ⟨u, hu, v, hv, huv, hfst⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (f := Prod.fst)
          fun _ _ => Finset.mem_univ _
      refine ⟨u, hu, v, hv, huv, ?_⟩
      change e617_slope p u v = k
      dsimp only [e617_slope]
      rw [if_pos hfst]
      exact Fin.ext hk.symm
    · let m : ZMod p := (k.val : ZMod p)
      obtain ⟨u, hu, v, hv, huv, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
          (f := fun x : ZMod p × ZMod p => x.2 - m * x.1)
          fun _ _ => Finset.mem_univ _
      have huv1 : u.1 ≠ v.1 := by
        intro h1
        have h2 : u.2 = v.2 := by
          rw [h1] at heq
          linear_combination heq
        exact huv (Prod.ext h1 h2)
      have hslope : (v.2 - u.2) * (v.1 - u.1)⁻¹ = m := by
        have hdiff : v.2 - u.2 = m * (v.1 - u.1) := by linear_combination -heq
        rw [hdiff, mul_inv_cancel_right₀ (sub_ne_zero.mpr huv1.symm)]
      refine ⟨u, hu, v, hv, huv, ?_⟩
      change e617_slope p u v = k
      dsimp only [e617_slope]
      rw [if_neg huv1]
      apply Fin.ext
      dsimp only
      rw [hslope]
      exact ZMod.val_natCast_of_lt k.isLt

theorem erdos_617.variants.r2 :
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k}.Infinite :=
  Nat.infinite_setOfPred_prime.mono fun p hp => @e617_prime_witness p ⟨hp⟩

end OpenProofs.Erdos617
