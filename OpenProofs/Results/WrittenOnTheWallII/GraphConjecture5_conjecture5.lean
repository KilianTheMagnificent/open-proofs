import FormalConjectures.WrittenOnTheWallII.GraphConjecture5
import OpenProofs.Lib.SpanningTreeLeaves

/-!
# `WrittenOnTheWallII.GraphConjecture5.conjecture5`

Upstream: `WrittenOnTheWallII.GraphConjecture5.conjecture5` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture5.lean` line 45.
Proof idea: Since `G` is finite, connected, and nontrivial, `G.radius` is finite and nonzero, so
`r_nat = G.radius.toNat ≥ 1`. The set of centers is nonempty (`exists_eccent_eq_radius`), and for
every center `c`, a BFS tree rooted at `c` (`OpenProofs.Lib.sphere_card_le_Ls`) makes every vertex
at distance `r_nat` from `c` a leaf, giving `sphere_size c ≤ Ls G`. Taking the supremum over
centers completes the proof.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture5

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture5

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

open scoped Classical in
theorem conjecture5 (G : SimpleGraph V) (h_conn : G.Connected) :
    letI centers := { v : V | G.eccent v = G.radius }
    letI r_nat := G.radius.toNat
    letI sphere_verts (v : V) : Set V := { w | G.dist v w = r_nat }
    letI sphere_size (v : V) : ℝ := ↑(Finset.univ.filter (fun w => w ∈ sphere_verts v)).card
    letI max_sphere_size := sSup (sphere_size '' centers)
    max_sphere_size ≤ Ls G := by
  have hne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h_conn
  have hne_zero : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
  have hr_pos : 1 ≤ G.radius.toNat := by
    have hnz : G.radius.toNat ≠ 0 := by
      intro h0
      rcases ENat.toNat_eq_zero.mp h0 with h | h
      · exact hne_zero h
      · exact hne_top h
    omega
  obtain ⟨c₀, hc₀⟩ := G.exists_eccent_eq_radius
  refine csSup_le ⟨_, c₀, hc₀, rfl⟩ ?_
  rintro _ ⟨c, -, rfl⟩
  exact OpenProofs.Lib.sphere_card_le_Ls G h_conn c hr_pos

end OpenProofs.WrittenOnTheWallII.GraphConjecture5
