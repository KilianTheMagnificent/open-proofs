# Disproof of `Arxiv.«2507.17780».tx_graffiti_conjecture_3`

- **Upstream statement:** `Arxiv.«2507.17780».tx_graffiti_conjecture_3` in `FormalConjectures/Arxiv/2507.17780/3.lean` (currently tagged `@[category research open, AMS 5]`).
- **Claimed inequality (false):** For every finite $r$-regular simple graph $G$ ($r \ge 1$), $i(G) \le \mu^*(G)$, where $i(G)$ is the independent domination number and $\mu^*(G)$ is the saturation number (minimum size of a maximal matching).
- **Attribution:** This formalization verifies the 50-vertex cubic counterexample `R6 + R6` published by Andrew Butz (`andrewbutz22-cosmic/cubic-domination-counterexamples`).
- **Formalization files:**
  - Variant statement: `OpenProofs/Statements/TxGraffiti3Neg.lean` (`OpenProofs.Statements.TxGraffiti3Neg.tx_graffiti_conjecture_3_false`)
  - Verified proof: `OpenProofs/Results/Arxiv/P2507_17780_tx_graffiti_conjecture_3_false.lean` (`OpenProofs.Arxiv.«2507.17780».tx_graffiti_conjecture_3_false`)

## Counterexample Summary

Take two disjoint copies of the 25-vertex graph $H$ on $\{0, \dots, 24\}$, joined by a single bridge between the two degree-2 vertices $24$ and $24'$. Inside $H$:
- Vertices $0, \dots, 13$ carry the 7 matching edges $(0,1), (2,3), \dots, (12,13)$.
- Vertices $14, \dots, 23$ form an independent set with respective neighbor triples:
  $(0,2,24), (1,4,24), (1,2,6), (0,4,8), (3,6,10), (3,9,11), (5,8,12), (5,11,13), (7,9,12), (7,10,13)$.

Then:
1. $G$ is 3-regular on 50 vertices (`Bool × Fin 25`).
2. The 14 edges $(2k, 2k+1)$ across both halves together with the bridge $(24, 24')$ form a maximal matching of size $15$ (every remaining vertex is in the independent set $\{14,\dots,23\} \cup \{14',\dots,23'\}$), so $\mu^*(G) \le 15$ (in fact $\mu^*(G) = 15$ since each matching edge covers at most $5$ of the $75$ edges).
3. Every interior vertex $\{0,\dots,23\}$ in a half can only be dominated from inside that half, and a kernel-verified depth-7 hitting-set search (`decide +kernel`) certifies that no 7 vertices in $H$ dominate all 24 interior vertices. Thus even the ordinary domination number satisfies $\gamma(G) \ge 8 + 8 = 16$, and $\{1,3,5,7,8,11,13,14\}$ in each half forms an independent dominating set of size $16$, so $i(G) = 16 > 15 = \mu^*(G)$.

## Suggested Upstream Update

Update `FormalConjectures/Arxiv/2507.17780/3.lean` to negate `tx_graffiti_conjecture_3` (or add `tx_graffiti_conjecture_3_false`) and change its category from `research open` to `research solved`, crediting Andrew Butz's `R6 + R6` cubic counterexample.
