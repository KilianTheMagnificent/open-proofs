# Machine-Checked Proofs of Four Theorems in `FormalConjectures/Other/VCDimConvex.lean` (Including Two Open Conjectures)

## Summary

We provide completely self-contained, elementary, machine-checked Lean 4 proofs (verified against standard axioms `propext`, `Classical.choice`, `Quot.sound` only) for four theorems in `FormalConjectures/Other/VCDimConvex.lean`, including **two open research conjectures**:

1. **`VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3`** (`category research open`, line 70):
   Every convex set $C \subseteq \mathbb{R}^3$ satisfies $\mathrm{VC}_2(C) \le 2$.
   Combined with Kitamura's counterexample showing $\mathrm{VC}_2(C) \le 1$ fails (`hasAddVCNDimAtMost_two_one_of_convex_r3`), this **determines the exact sharp bound**: the maximum additive $\mathrm{VC}_2$ dimension of a convex set in $\mathbb{R}^3$ is **2**.
2. **`VCDimConvex.exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one`** (`category research open`, line 91):
   There exists $c \ge 2$ (we take $c = 3$) such that every convex set $C \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$) satisfies $\mathrm{VC}_n(C) \le c^n$.
   In fact, our shared core library (`OpenProofs.Lib.VCDimConvexCore.vcd_uniform`) proves the **much stronger uniform constant bound**
   $$\mathrm{VC}_n(C) \le 11 \quad \text{for every } n \ge 3 \text{ and every convex } C \subseteq \mathbb{R}^{n+1},$$
   improving the previously formalized double-exponential bound $2^{8(n+2)^n} - 1$ to an absolute constant independent of dimension.
3. **`VCDimConvex.hasAddVCDimAtMost_three_of_convex_r2`** (`category research solved`, line 42):
   Every convex set $C \subseteq \mathbb{R}^2$ satisfies $\mathrm{VC}_1(C) \le 3$.
4. **`VCDimConvex.exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one`** (`category research solved`, line 82):
   Immediate corollary of the uniform bound above.

## Proof Overview

All four proofs share a single 680-line core module (`OpenProofs/Lib/VCDimConvexCore.lean`) built solely from finite-dimensional Hahn–Banach separation and Mathlib's Sauer–Shelah lemma:

- **Corner separation & zero-entry linear independence.** If a convex set $C$ shatters a finite sum grid $\sum_{k=1}^n x_k(i_k)$, strictly separating any omitted sum point from the finite convex hull of the included sum points supplies linear functionals separating any grid corner from its single-coordinate neighbors (`vcd_grid_vertex`), as well as separating any translation difference $y(S) - y(T)$ whenever $p \in T \setminus S$ (`vcd_direction`). Consequently, any zero-row-sum linear relation $\sum_{k,j} w_{k,j} x_k(j) = 0$ whose row signs are simultaneously alignable at some grid corner $p$ must vanish identically (`vcd_grid_zero`).
- **Exact bound $\mathrm{VC}_2(C) \le 2$ in $\mathbb{R}^3$ (`vcd_3d`).** On a $3 \times 3$ sum grid in $\mathbb{R}^3$, any zero-row-sum dependence with at least one zero entry has one row with a pair of opposite signs and the other row with at most one sign outlier, so it is alignable and therefore zero. Hence one triangle together with one edge of the other triangle form a basis of $\mathbb{R}^3$, giving a unique all-nonzero zero-row-sum dependence $w$. Taking $S(w) = \{p \mid \neg \forall k,\, w_{k, p(k)} < 0\}$ and sliding a representation of $y(S(w)) - y(S(-w))$ along $w$ produces a zero entry whose aligned sign structure contradicts `vcd_direction`.
- **Uniform constant bound $\mathrm{VC}_n(C) \le 11$ in $\mathbb{R}^{n+1}$ (`vcd_uniform`).** For $n \ge 3$, partition $\mathrm{Fin}\,12$ into $4$ disjoint triples per row to obtain $4^n$ disjoint $3^n$ boxes. Inside each box, the triangle in row $0$ plus one edge in each remaining row form a basis of $\mathbb{R}^{n+1}$ (`vcd_box_forms`), yielding $6 n \cdot 4^n$ signed coordinate linear functionals. By Sauer–Shelah (`vcd_sauer`), the family of all weak sign patterns $\{d \mid 0 \le F_d(v)\}$ realized by vectors $v \in \mathbb{R}^{n+1}$ has size at most $\sum_{j=0}^{n+1} \binom{6 n \cdot 4^n}{j}$. On each box, any sign pattern determines a single forbidden mod-$3$ sum color shift for $(S_g, T_g)$ where $S_g = \{q \mid \sum_k \mathrm{digit}(q)_k \ne g(\mathrm{box}(q))\}$ and $T_g$ shifts $g$ by $+1$. Since
  $$\left(\sum_{j=0}^{n+1} \binom{6 n \cdot 4^n}{j}\right) 2^{4^n} < 3^{4^n} \quad \text{for all } n \ge 3,$$
  a counting argument (`vcd_hit`) chooses a box coloring $g : (\mathrm{Fin}\,n \to \mathrm{Fin}\,4) \to \mathrm{Fin}\,3$ ruling out every realized sign pattern for $y(S_g) - y(T_g)$, a contradiction.

## Files

- Core library: `OpenProofs/Lib/VCDimConvexCore.lean`
- Result files:
  - `OpenProofs/Results/Other/VCDimConvex_hasAddVCDimAtMost_three_of_convex_r2.lean`
  - `OpenProofs/Results/Other/VCDimConvex_hasAddVCNDimAtMost_two_two_of_convex_r3.lean`
  - `OpenProofs/Results/Other/VCDimConvex_exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one.lean`
  - `OpenProofs/Results/Other/VCDimConvex_exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_a.lean`
