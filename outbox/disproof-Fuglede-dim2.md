# Machine-Checked Disproof of Fuglede's Conjecture in Dimension 2 (and All Dimensions $n \ge 3$)

**Targets (`FormalConjectures/Wikipedia/Fuglede.lean`):**
- `Fuglede.FugledeConjecture.variants.dim_2` (`@[category research open]`, positive polarity `FugledeConjectureFor 2`) — disproved via negated variant `OpenProofs.Fuglede.FugledeConjecture.variants.dim_2_false : ¬ Fuglede.FugledeConjectureFor 2` (`OpenProofs/Statements/FugledeDim2Neg.lean`, `OpenProofs/Results/Wikipedia/Fuglede_FugledeConjecture_variants_dim_2_false.lean`).
- `Fuglede.FugledeConjecture.variants.dim_3_or_higher` (`∀ n ≥ 3, ¬ FugledeConjectureFor n`) — proved directly in `OpenProofs/Results/Wikipedia/Fuglede_FugledeConjecture_variants_dim_3_or_higher.lean`.

**Credit & Attribution:**
The finite counterexample is **Tao Zhang's** explicit $60$-point spectral non-tile in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ from *Both directions of Fuglede's conjecture fail in dimension two*, [arXiv:2607.15632v1](https://arxiv.org/abs/2607.15632) (July 2026), Section 4. The upstream file explicitly notes this preprint is not yet published and carries the open placeholder; our Lean 4 formalization provides an end-to-end machine-checked verification of Zhang's spectral-but-non-tiling counterexample in $\mathbb{R}^2$ and all higher dimensions $\mathbb{R}^n$ ($n \ge 3$), with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Proof Architecture (`OpenProofs/Lib/ZhangFuglede/`)

1. **Finite witness in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`Witness.lean`):**
   - Verified orthogonality of all $60$ character rows on Zhang's $60$-point set $A$ via exact arithmetic in $\mathbb{Z}[\zeta_{60}]$ (power-basis remainder table modulo $\Phi_{60}$).
   - Verified non-tiling of $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ by $A$ via an elementary $\bmod\ 4$ weight certificate: normalizing one translation center to $0$ excludes all $576$ shifts with first coordinate $\not\equiv 0 \pmod 5$ (each lies in $A - A$), while each remaining admissible translate has weight $0 \pmod 4$ and the full group has weight $2 \pmod 4$.
2. **Aligned-cell lattice non-tiling (`Lift.lean`, `Boundary.lean`):**
   - Lifting $A$ with $K = 49$ copies along $\operatorname{diag}(60, 12) \cdot \{0,\dots,48\}^2$ gives $F \subset \mathbb{Z}^2$ of size $|F| = 60 \cdot 49^2 = 144{,}060$.
   - Every translated copy of $F$ partially meets at most $4K$ aligned cells. On a test window of $M \times M$ cells ($M = 10{,}000$), the strict inequality $4 \cdot 720 (M + 2K)^2 < 60 K M^2$ forces a completely unspoiled cell, inducing a tiling of $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ and contradicting the finite non-tiling certificate.
3. **Euclidean slice & higher-dimensional padding (`Slice.lean`):**
   - A measurable translation tiling of the union of half-open integer unit cubes $\Omega = F + [0,1)^2$ (or its $n$-dimensional padding $\Omega \times [0,1)^{n-2}$) restricts along a generic integer grid to an integer-lattice tiling of $\mathbb{Z}^n$, which further restricts to the embedded $\mathbb{Z}^2$ subgroup, yielding a contradiction.
4. **Geometric-sum amplification & $L^2(\Omega)$ spectrality (`Spectrum.lean`, `CubeFourier.lean`, `Characters.lean`, `Cubes.lean`, `Transfer.lean`):**
   - The $144{,}060$ frequencies $\lambda(b, s) = ((b_1 + s_1/49)/60, (b_2 + s_2/49)/12)$ form an orthogonal basis on $F$ and are pairwise distinct modulo $\mathbb{Z}^2$.
   - Combining these with all integer shifts $\mathbb{Z}^n$ via cell splitting and multi-dimensional unit-cube Fourier uniqueness (`UnitAddTorus.mFourierBasis`) proves `isSpectral` for the bounded, measurable, positive-volume union of unit cubes in every dimension $n \ge 2$.
