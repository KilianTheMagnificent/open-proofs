# Disproof of the Köthe Conjecture (All Five Formulations in `FormalConjectures/Wikipedia/Koethe.lean`)

## Summary

We have machine-checked Lean 4 disproofs of all five `@[category research open]` formulations of Gottfried Köthe's 1930 conjecture in `FormalConjectures/Wikipedia/Koethe.lean`:

1. **`Koethe.KotherConjecture.variants.two_by_two_matrix`** (`OpenProofs.KoetheNeg.two_by_two_matrix_false`): a nil two-sided ideal $I$ whose $2 \times 2$ matrix ideal $M_2(I)$ is not nil.
2. **`Koethe.KotherConjecture.variants.general_matrix`** (`OpenProofs.KoetheNeg.general_matrix_false`): the $M_n(I)$ generalization.
3. **`Koethe.KotheConjecture`** (`OpenProofs.KoetheNeg.KotheConjecture_false`): the original 1930 formulation asserting that the sum of two nil left ideals is nil.
4. **`Koethe.KotherConjecture.variants.le_KotherRadical`** (`OpenProofs.KoetheNeg.le_KotherRadical_false`): asserting that every nil left ideal is contained in the Köthe nil radical.
5. **`Koethe.KotherConjecture.variants.matrixOver_KotherRadical`** (`OpenProofs.KoetheNeg.matrixOver_KotherRadical_false`): asserting that $M_n(\mathrm{Nil}^*(R))$ is contained in $\mathrm{Nil}^*(M_n(R))$.

## Attribution

Köthe's 1930 conjecture was disproved in September 2026 by:
- Boris Adamczewski, Thomas Böhmler, and René Marczinzik (*A counterexample to Köthe's conjecture*, `arXiv:2609.07996`), and
- Be'eri Greenfeld, Alex King, and Leandro Vendramin (`arXiv:2609.15080`), who streamlined the counterexample to a two-variable graded quotient algebra over a countable field.

Our Lean 4 formalization (`OpenProofs/Lib/Koethe*.lean` + `OpenProofs/Results/Wikipedia/Koethe_false.lean`, 13 modules, 2,051 lines) is a **100% clean-room** implementation written independently from the mathematical construction against Mathlib and the pinned `formal-conjectures` definitions, without consulting any external Köthe Lean code.

## Proof Architecture

- **Universe-polymorphic transfer (`OpenProofs/Lib/KoetheTransfer.lean`, `KoetheWitness.lean`):** Uses `ULift` to lift a single small `Type 0` witness (a ring $R$ with a nil two-sided ideal $I$ and a non-nilpotent $2 \times 2$ matrix over $I$) to arbitrary universes `u, v`, refuting all five pinned formulations at once (including the Krempa/Amitsur reduction from $M_2(I)$ non-nil to two nil left ideals whose sum is not nil).
- **Companion-matrix obstruction (`OpenProofs/Lib/KoetheCompanion.lean`, `KoetheAlgebra.lean`, `KoetheBarrier.lean`):** Constructs the quotient of the free associative algebra $\mathbb{Q}\langle x, y \rangle$ by a homogeneous ideal of polynomials vanishing along a chosen sequence of $2 \times 2$ companion-matrix points, guaranteeing that the canonical $2 \times 2$ matrix with entries in the augmentation ideal has no nilpotent power (`KoetheBarrier.lean`).
- **Multilinear Segre–hyperplane window schedule (`OpenProofs/Lib/KoethePoint.lean`, `KoetheCommonZero.lean`, `KoetheMultilinear.lean`, `KoetheSegre.lean`, `KoetheHyperplane.lean`, `KoetheWindow.lean`, `KoetheSchedule.lean`):** Schedules every element of the countable augmentation ideal into finite evaluation windows and uses multilinear Segre–hyperplane non-vanishing to build a single point sequence forcing every element of the augmentation ideal to be nilpotent while preserving the non-nilpotence barrier on $M_2(I)$.

## Files

- Variant statements: `OpenProofs/Statements/KoetheNeg.lean`
- Clean-room library: `OpenProofs/Lib/Koethe{Algebra,Barrier,CommonZero,Companion,Hyperplane,Multilinear,Point,Schedule,Segre,Transfer,Window,Witness}.lean`
- Result theorems: `OpenProofs/Results/Wikipedia/Koethe_false.lean`
