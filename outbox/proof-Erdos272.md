# Erdős 272 — the maximum size of a family with arithmetic-progression intersections

Write `M(N)` for the largest number of subsets of `{1, …, N}` one can choose so that the intersection of any two distinct members is a nonempty arithmetic progression. The strong theorem is `M(N) = N²/2 + O(N)`. This determines the coefficient of the quadratic term and bounds the error by a constant times `N`.

## Attribution

Tibor Szabó posed the linear-error question in 1999. Jensen Kohlmeyer and Liam Kruer are credited with its first proof in 2026. The public approval for the strong statement was recorded on September 11, 2026. [Szabó’s publication record](https://page.mi.fu-berlin.de/szabo/extremal.html) · [Conjectures.io result](https://conjectures.io/problems/erdos272-erdos-272-variants-szabo-strong)

This is a clean-room Lean 4 formalization of the supplied, independently developed argument. It uses the repaired mathematical blueprint, its six exact trees and its supplied Lean seeds. No external Lean proof code was inspected. The counts and weights in the main proof use natural numbers and rational arithmetic. `Real.pi`, `Real.sqrt` and `Real.log` do not occur in that argument. Real numbers express the upstream asymptotic, continuous box coverage and the final inequality. The separate intermediate corollary uses `Real.log` because its statement contains a logarithm.

## The finite estimate

The triples through a fixed vertex give `M(N) ≥ (N−1).choose 2`. For all `N ≥ 10^124`, the formalized upper bound for every admissible family `F` is `|F| ≤ N²/2 + 4000005000000·N`. These bounds imply the strong statement. Neither the threshold nor the coefficient of the linear error is optimized.

The proof first counts progression members by their step and endpoints. For other members, private triples and pair incidences bound how many can occur. When many members share one vertex, the argument measures the pairs missed by members away from that vertex. Reflection reduces the remaining cases to three possible behaviors of step-two progressions. Families without a step-one interval are handled by direct counting bounds and finite rational subdivisions. For the other three cases the family determines a point inside a certified root box.

Each leaf bounds the size of the actual family, including the finite counting error. The comparison keeps the actual step-one count until the corresponding terms in the area and missed-pair estimates have been combined. Replacing that count with the box upper bound then incurs only the proved difference. The accounting error in the normalized estimate is at most `111/1000000`. Even the largest certified score, strictly below `499/1000`, stays below `1/2` after adding this error.

| Branch | Step-one interval | Checked leaves | Strict score threshold |
| --- | --- | ---: | ---: |
| 8A | Absent | 5 | 498/1000 |
| 8A | Present | 4,442 | 498/1000 |
| 8C | Absent | 4 | 498/1000 |
| 8C | Present | 1,513 | 498/1000 |
| 8B | Absent | 63 | 498/1000 |
| 8B | Present | 15,093 | 499/1000 |

The six trees contain 21,120 leaves. Lean checks each closed inequality using natural-number arithmetic and proves that the boxes cover every feasible point, including boundaries. The `szabo` corollary follows from the strong result by comparing growth rates. The `isBigO_sq` claim has a smaller independent proof that avoids the interval trees. The library also proves both weaker statements directly from the exact type of the strong theorem.

## Verification

All three upstream claims (`Erdos272.erdos_272.variants.szabo_strong`, `Erdos272.erdos_272.variants.szabo`, and `Erdos272.erdos_272.variants.isBigO_sq`) pass all five checker layers with syntactic statement identity and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Both kernel replays cover 8 candidate modules for `szabo_strong`, 9 for `szabo`, and 2 for `isBigO_sq`.
