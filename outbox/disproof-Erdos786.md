# Disproof of Erdős Problem #786 (Parts i & ii — 2-in-1 Clean-Room Lean 4 Formalization)

## Summary

We have machine-checked Lean 4 disproofs of both `@[category research open]` statements in `FormalConjectures/ErdosProblems/786.lean`:

1. **`Erdos786.erdos_786.parts.i`** (`OpenProofs.Erdos786.erdos_786_parts_i_false`): asking whether for every $\varepsilon \in (0, 1]$ there exists $A \subseteq \mathbb{N} \setminus \{0\}$ of natural density $> 1 - \varepsilon$ satisfying `Set.IsMulCardSet` ($a_1 \cdots a_r = b_1 \cdots b_s$ for distinct $a_i, b_j \in A \implies r = s$).
2. **`Erdos786.erdos_786.parts.ii`** (`OpenProofs.Erdos786.erdos_786_parts_ii_false`): asking whether there exist finite `IsMulCardSet` subsets $A_N \subseteq \{1, \dots, N+1\}$ of size $\ge (1 - o(1)) N$.

## Attribution

Both parts of Erdős Problem #786 were answered negatively in September 2026 by Shisheng Li (*A negative answer to Erdős Problem #786*, `arXiv:2609.37471`).

Our Lean 4 formalization (`OpenProofs/Lib/MulCardUpperBound.lean` + both result files) is an independent, clean-room elementary formalization written directly against Mathlib and the pinned `formal-conjectures` definitions.

## Proof Overview

We prove a uniform upper density gap (`OpenProofs.Lib.MulCardUpperBound.exists_density_gap`): for every $N \ge 4^{100}$ and every finite `IsMulCardSet` subset $A \subseteq \{1, \dots, N\}$,
$$|A| \le (1 - 2^{-90}) N.$$

The argument proceeds in four self-contained steps:
1. **Linear ratio-pair lifting (`not_reachesIn_of_isMulCardSet`):** If an element $a \in A$ ($a \ge 2$) factors as a product of $t$ ratios $u_i / v_i$ each realized by at least $2t$ pairs in $A \times A$, then greedy disjoint pair selection yields a multiplicative cardinality collision contradicting `IsMulCardSet`.
2. **Global Cauchy–Schwarz divisor bound (`sum_inv_bad_divisors_le`):** Applied once to bad primes and once to bad semiprimes across all base-4 dyadic blocks up to $N^{9/10}$, bounding the reciprocal sum of divisors with $> \frac{1}{64}$ missing multiples in $A$.
3. **Dyadic Chebyshev bounds (`sum_inv_primeBlock_le`, `sum_inv_primeBlock_ge`):** Derived directly from Mathlib's `Chebyshev.theta_ge` and `Chebyshev.theta_le_log4_mul_x`, giving $\frac{1}{16 m} \le \sum_{p \in (4^m, 4^{m+1}]} \frac{1}{p} \le \frac{4}{m}$ for all $m \ge 10$.
4. **Strong-induction bootstrap:** Shows that almost all base-4 dyadic prime blocks up to $M = \lfloor 9 \log_4 N / 10 \rfloor$ are "alive" (good-prime-rich and reachable in $\le 2m + 1$ steps). A union bound then produces an integer $a \in A \cap [2, N]$ whose prime factors all lie in alive good blocks, making $a$ reachable in $\le 4L + 1 < K / 2$ steps — contradicting `IsMulCardSet`.

## Files

- Variant statements: `OpenProofs/Statements/Erdos786Neg.lean`
- Clean-room library: `OpenProofs/Lib/MulCardUpperBound.lean`
- Result theorems:
  - `OpenProofs/Results/Erdos/P786_erdos_786_parts_i_false.lean` (`OpenProofs.Erdos786.erdos_786_parts_i_false`)
  - `OpenProofs/Results/Erdos/P786_erdos_786_parts_ii_false.lean` (`OpenProofs.Erdos786.erdos_786_parts_ii_false`)
