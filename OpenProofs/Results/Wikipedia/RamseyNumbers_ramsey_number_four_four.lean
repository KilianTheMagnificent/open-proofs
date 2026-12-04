import FormalConjectures.Wikipedia.RamseyNumbers
import OpenProofs.Lib.SmallRamsey

/-!
# `RamseyNumbers.ramsey_number_four_four`

Upstream: `RamseyNumbers.ramsey_number_four_four` (category research solved), `FormalConjectures/Wikipedia/RamseyNumbers.lean` line 164.
Proof idea: The upper bound `IsGraphRamsey 18 4 4` follows from the Ramsey recurrence
(`OpenProofs.Lib.isGraphRamsey_4_4`): `R(3, 3) ≤ 6`, the parity refinement gives `R(3, 4) ≤ 9`
and `R(4, 3) ≤ 9`, and the recurrence gives `R(4, 4) ≤ 9 + 9 = 18`. For the lower bound, the
Paley graph on `Fin 17` connects distinct vertices whose difference is a nonzero quadratic residue
modulo 17 (`{1, 2, 4, 8, 9, 13, 15, 16}`). Shifting any hypothetical 4-clique by subtracting one
of its vertices reduces to checking that the 8-element neighborhood of `0` contains no triangle,
verified directly by kernel `decide`. Multiplying differences by the quadratic non-residue `3`
maps non-edges to edges, so the same check proves the complement also has no 4-clique. Combining
the upper bound and the 17-vertex witness gives `R(4, 4) = 18`.
-/

open RamseyNumbers

namespace OpenProofs.RamseyNumbers

namespace R44

/-- Characteristic predicate for nonzero quadratic residues modulo 17. -/
def isQR17 (d : Fin 17) : Bool :=
  d = 1 || d = 2 || d = 4 || d = 8 || d = 9 || d = 13 || d = 15 || d = 16

/-- The Paley graph on 17 vertices: two vertices are adjacent iff their difference modulo 17
is a nonzero square. -/
def paley17Graph : SimpleGraph (Fin 17) where
  Adj i j := isQR17 (j - i) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The neighborhood of `0` in `paley17Graph` contains no triangle. -/
theorem paley17_no_zero_four_clique :
    ∀ x : Fin 17, isQR17 x = true →
      ∀ y : Fin 17, isQR17 y = true → isQR17 (y - x) = true →
        ∀ z : Fin 17, isQR17 z = true → isQR17 (z - x) = true →
          isQR17 (z - y) ≠ true := by
  decide

/-- Multiplying any nonzero non-residue modulo 17 by `3` produces a nonzero residue. -/
theorem isQR17_mul_three_of_ne_zero :
    ∀ d : Fin 17, d ≠ 0 → isQR17 d ≠ true → isQR17 (3 * d) = true := by
  decide

private theorem fin17_sub_cancel (a b c : Fin 17) : (c - a) - (b - a) = c - b := by
  apply Fin.ext
  simp [Fin.sub_def]
  omega

private theorem fin17_mul_three_sub_cancel (a b c : Fin 17) :
    3 * (c - a) - 3 * (b - a) = 3 * (c - b) := by
  apply Fin.ext
  simp [Fin.sub_def, Fin.mul_def]
  omega

private theorem fin17_sub_ne_zero {a b : Fin 17} (hab : a ≠ b) : b - a ≠ 0 := by
  intro h
  apply hab
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [Fin.sub_def] at hv
  omega

/-- The Paley graph on 17 vertices has no 4-clique. -/
theorem paley17Graph_cliqueFree : paley17Graph.CliqueFree 4 := by
  intro t ht
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 ht.card_eq
  have hcl := ht.isClique
  have h1 : isQR17 (b - a) = true := hcl (by simp) (by simp) hab
  have h2 : isQR17 (c - a) = true := hcl (by simp) (by simp) hac
  have h3 : isQR17 (d - a) = true := hcl (by simp) (by simp) had
  have h4 : isQR17 ((c - a) - (b - a)) = true := by
    rw [fin17_sub_cancel]
    exact hcl (by simp) (by simp) hbc
  have h5 : isQR17 ((d - a) - (b - a)) = true := by
    rw [fin17_sub_cancel]
    exact hcl (by simp) (by simp) hbd
  have h6 : isQR17 ((d - a) - (c - a)) = true := by
    rw [fin17_sub_cancel]
    exact hcl (by simp) (by simp) hcd
  exact paley17_no_zero_four_clique (b - a) h1 (c - a) h2 h4 (d - a) h3 h5 h6

/-- The complement of the Paley graph on 17 vertices has no 4-clique. -/
theorem paley17Graph_compl_cliqueFree : (paley17Graph)ᶜ.CliqueFree 4 := by
  intro t ht
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 ht.card_eq
  have hcl := ht.isClique
  have h1 : isQR17 (3 * (b - a)) = true :=
    isQR17_mul_three_of_ne_zero _ (fin17_sub_ne_zero hab) (hcl (by simp) (by simp) hab).2
  have h2 : isQR17 (3 * (c - a)) = true :=
    isQR17_mul_three_of_ne_zero _ (fin17_sub_ne_zero hac) (hcl (by simp) (by simp) hac).2
  have h3 : isQR17 (3 * (d - a)) = true :=
    isQR17_mul_three_of_ne_zero _ (fin17_sub_ne_zero had) (hcl (by simp) (by simp) had).2
  have h4 : isQR17 (3 * (c - a) - 3 * (b - a)) = true := by
    rw [fin17_mul_three_sub_cancel]
    exact isQR17_mul_three_of_ne_zero _ (fin17_sub_ne_zero hbc) (hcl (by simp) (by simp) hbc).2
  have h5 : isQR17 (3 * (d - a) - 3 * (b - a)) = true := by
    rw [fin17_mul_three_sub_cancel]
    exact isQR17_mul_three_of_ne_zero _ (fin17_sub_ne_zero hbd) (hcl (by simp) (by simp) hbd).2
  have h6 : isQR17 (3 * (d - a) - 3 * (c - a)) = true := by
    rw [fin17_mul_three_sub_cancel]
    exact isQR17_mul_three_of_ne_zero _ (fin17_sub_ne_zero hcd) (hcl (by simp) (by simp) hcd).2
  exact paley17_no_zero_four_clique
    (3 * (b - a)) h1 (3 * (c - a)) h2 h4 (3 * (d - a)) h3 h5 h6

end R44

open R44 in
theorem ramsey_number_four_four : SimpleGraph.classicalRamsey 4 4 = 18 :=
  OpenProofs.Lib.classicalRamsey_eq_of_bounds (by omega)
    OpenProofs.Lib.isGraphRamsey_4_4
    ⟨paley17Graph, paley17Graph_cliqueFree, paley17Graph_compl_cliqueFree⟩

end OpenProofs.RamseyNumbers
