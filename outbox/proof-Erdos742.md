# Proof of Erdős Problem #742 (Murty–Simon Conjecture)

## Summary

We have machine-checked a direct, self-contained Lean 4 proof of the upstream `@[category research open]` statement `Erdos742.erdos_742` (`FormalConjectures/ErdosProblems/742.lean`):

> Every finite diameter-$2$-critical simple graph $G$ on $n$ vertices has at most $\lfloor n^2 / 4 \rfloor$ edges.

## Attribution

The Murty–Simon conjecture was resolved for all $n \ge 3$ in October 2026 by Sanjana Das and Jacob Fox (*A proof of the Murty–Simon conjecture on diameter-2-critical graphs*, `arXiv:2610.39032`), building on the maximal-matching edge bound $|E(G) \setminus M| \le |\overline{E}(G)|$ discovered by GPT-5.6 Sol (August 2026).

Our single-file Lean 4 formalization (`OpenProofs/Results/Erdos/P742_erdos_742.lean`, 1,226 lines) is an independent clean-room elementary formalization written directly against Mathlib and the pinned `formal-conjectures` definitions.

## Proof Overview

Given a diameter-$2$-critical graph $G = (V, E)$ and a maximal matching $M \subseteq E$:
1. Partition the non-edges $F = \overline{E}(G)$ into critical non-edges $F_c$ (unique common neighbor) and non-critical non-edges $F_{nc} = F \setminus F_c$, and let $E' = E \setminus M$.
2. Form the auxiliary bipartite graph $I$ between $E'$ and $F_c$ joining each $e \in E'$ to every $f \in F_c$ whose unique 2-path uses $e$. Every $f \in F_c$ has degree $\le 2$ in $I$, so every connected component $K = A_K \sqcup B_K$ satisfies $|A_K| \le |B_K| + 1$, with equality only when $K$ is a tree in which every $f \in B_K$ has degree $2$.
3. Charge each excess component ($|A_K| = |B_K| + 1$) to weighted switch-exits into $F_{nc}$ (weight $1$ if both endpoints of $g \in F_{nc}$ are $M$-matched, weight $2$ otherwise). Every $g \in F_{nc}$ absorbs total switch weight $\le 2$, while every excess component emits total switch weight $\ge 2$ (using the isolated-edge case, the matched-midpoint case, and an 8-cycle contradiction in the unmatched-midpoint case).
4. Consequently $|\text{Excess}| \le |F_{nc}|$, yielding $|E \setminus M| \le |F|$ and therefore $4|E| = 2(|E| + |F|) + 2|M| - 2(|F| - |E'|) \le n(n-1) + n = n^2$, i.e., $|E| \le \lfloor n^2/4 \rfloor$.

## File

- Result theorem: `OpenProofs/Results/Erdos/P742_erdos_742.lean` (`OpenProofs.Erdos742.erdos_742`)
