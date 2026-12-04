import FormalConjectures.Wikipedia.ReconstructionConjecture
import OpenProofs.Lib.TreeReconstructionCore
import OpenProofs.Lib.TreeReconstructionBicentral
import OpenProofs.Lib.TreeReconstructionCentral

/-!
# `ReconstructionConjecture.reconstruction_conjecture.variants.tree`

Upstream: `ReconstructionConjecture.reconstruction_conjecture.variants.tree` (category research solved), `FormalConjectures/Wikipedia/ReconstructionConjecture.lean` line 104.
Proof idea: We prove Kelly's 1957 tree reconstruction theorem following Kelly and Bondy–Hemminger. Using Kelly's lemma on vertex-deleted cards, we first deduce that `H` is also a tree, that `G` and `H` have the same degree sequence and leaf count, and (when they have at least three leaves) the same diameter `d ≤ |V| - 2`. Trees with at most two leaves are paths, and diameter-2 trees are stars, both uniquely determined by vertex count. For `d ≥ 3` and at least three leaves, Jordan's center theorem yields either a unique center (`d = 2r`, `r ≥ 2`) or a unique bicentral edge (`d = 2r - 1`, `r ≥ 2`). In the bicentral case (`OpenProofs.Lib.TreeReconstructionBicentral`) we reconstruct the two limbs by leaf-card matching, distinguishing trees with a path limb of size `r` via branch erasure and small-branch / double-broom analysis. In the central case (`OpenProofs.Lib.TreeReconstructionCentral`) we reconstruct the multiset of radial and non-radial rooted branches via Kelly's lemma on 2-branch and 3-branch central joins and peripheral leaf counts, separating the special degree-2 center case with a size-`r` radial branch using a unique minimum limb-distance-sum card and double-broom analysis.
-/

open ReconstructionConjecture SimpleGraph OpenProofs.Lib.TreeRecon
open scoped Classical

namespace OpenProofs.ReconstructionConjecture

variable {V W : Type*}

theorem reconstruction_conjecture.variants.tree {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hc : G.Connected) (ha : G.IsAcyclic) (h : Hypomorphic G H) : Nonempty (G ≃g H) := by
  classical
  have hG : G.IsTree := ⟨hc, ha⟩
  have hH : H.IsTree := isTree_of_hypomorphic hV hG h
  have hcard : Fintype.card V = Fintype.card W := h.card_eq
  have hleaves_eq := card_leaves_eq_of_hypomorphic hV h
  by_cases hle2 : (Finset.univ.filter fun v : V => G.degree v = 1).card ≤ 2
  · have hle2H : (Finset.univ.filter fun w : W => H.degree w = 1).card ≤ 2 := by omega
    obtain ⟨eG⟩ := tree_iso_pathGraph_of_card_leaves_le_two hG (by omega) hle2
    obtain ⟨eH⟩ := tree_iso_pathGraph_of_card_leaves_le_two hH (by omega) hle2H
    exact ⟨eG.symm.trans ((comapEquivIso (OpenProofs.Lib.TreeRecon.pathGraph (Fintype.card V)) (finCongr hcard.symm)).symm.trans eH)⟩
  · have hleaves3 : 3 ≤ (Finset.univ.filter fun v : V => G.degree v = 1).card := by omega
    have hD_eq : G.diam = H.diam := diam_eq_of_hypomorphic_trees hV hG hH hleaves3 h
    have hD_ge2 : 2 ≤ G.diam := tree_two_le_diam hG hV
    have hD_le : G.diam + 2 ≤ Fintype.card V := tree_diam_le_card_sub_two_of_three_leaves hG hleaves3
    by_cases hD2 : G.diam = 2
    · exact nonempty_iso_of_diam_eq_two hcard hG hH hD2 (hD_eq.symm.trans hD2)
    · by_cases heven : G.diam % 2 = 0
      · let r := G.diam / 2
        have hr : 2 ≤ r := by omega
        have hdG : G.diam = 2 * r := by omega
        have hdH : H.diam = 2 * r := by omega
        have hnotPath : 2 * r + 1 < Fintype.card V := by omega
        exact nonempty_iso_of_central_hypomorphic hG hH hr hdG hdH hnotPath h
      · let r := G.diam / 2 + 1
        have hr : 2 ≤ r := by omega
        have hdG : G.diam = 2 * r - 1 := by omega
        have hdH : H.diam = 2 * r - 1 := by omega
        have hnotPath : 2 * r < Fintype.card V := by omega
        exact nonempty_iso_of_bicentral_hypomorphic hG hH hr hdG hdH hnotPath h

end OpenProofs.ReconstructionConjecture
