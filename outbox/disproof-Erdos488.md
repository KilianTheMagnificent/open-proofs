# Machine-Checked Elementary Disproof of Erdős Problem 488 (`Erdos488.erdos_488`)

- **Upstream statement (pinned):** `Erdos488.erdos_488` in `FormalConjectures/ErdosProblems/488.lean` (line 38, tagged `@[category research open, question, AMS 5 11]`).
- **Variant statement:** `OpenProofs.Statements.Erdos488Neg.erdos_488_false` (`OpenProofs/Statements/Erdos488Neg.lean`), defined as `¬ (type_of% Erdos488.erdos_488)`.
- **Proof file:** `OpenProofs/Results/Erdos/P488_erdos_488_false.lean` (single standalone module, zero auxiliary `Lib` files, zero computation tables).
- **Verification:** Passed all five `open-proofs` checker layers (`statement_identity = syntactic`, axioms `[propext, Classical.choice, Quot.sound]`, independent `leanchecker` replay clean).
- **Attribution & Novelty:** Erdős Problem #488 was first disproved on September 5, 2026 by **Declan Gessel** using a finite `251`-smooth construction. The proof verified here is an **independent, completely elementary, zero-table asymptotic disproof** using only the 30 primes $P = \{p \le 113 : p \text{ prime}\}$ (next prime $127 = 2^7 - 1$), 2-power peeling, exact periodicity mod $\prod_{p \in P} p$, and a 15-line binomial-telescoping simplex bound—requiring no `MeasureTheory`, no integrals, no infinite series, no Prime Number Theorem, and no precomputed witness tables.

## Proof Overview

Fix $P = \{p < 127 : p \text{ prime}\}$ ($30$ primes, largest $113$), $P_{\mathrm{prod}} = \prod_{p \in P} p$, and $T \ge 3$ sufficiently large. Set $n = 127 T - 1$ and $A = \{s \in [T, n] : s \text{ is } P\text{-smooth}\}$.

1. **Exact identification $B \cap [1, n] = A$:** Every positive integer factors uniquely as $x = s u$ with $s$ $P$-smooth and $\gcd(u, P_{\mathrm{prod}}) = 1$. Strong induction on $s \ge T$ shows $x \in B \iff s \ge T$; for $x \le 127 T - 1$, $s \ge T$ forces $u < 127$, hence $u = 1$ (since every prime $< 127$ lies in $P$), giving $B \cap [1, n] = A$.
2. **Upper bound via 2-power peeling:** Factoring each $a \in A$ as $a = 2^j t$ with $t$ odd and $P$-smooth, $2^7 = 128 > 127$ forces at most $7$ choices of $j$ per odd part $t \in S_{\mathrm{odd}}(127 T)$, yielding $|A| \le 7 |S_{\mathrm{odd}}(127 T)|$.
3. **Finite lower bound on $|B \cap [1, m]| / m$:** For each $t \in S_{\mathrm{odd}}(T - 1)$, let $j_0(t)$ be minimal with $2^{j_0(t)} t \ge T$, so $T \le 2^{j_0(t)} t < 2T$. Letting $S_{\mathrm{fin}} = \{2^{j_0(t)+k} t : t \in S_{\mathrm{odd}}(T-1),\; 0 \le k < 6\}$ and $m = (127 T + 1) P_{\mathrm{prod}} \prod_{s \in S_{\mathrm{fin}}} s > n$, disjointness of smooth/rough fibers gives
   $$\frac{|B \cap [1, m]|}{m} \ge \frac{63}{64} \frac{\varphi(P_{\mathrm{prod}})}{P_{\mathrm{prod}}} \frac{|S_{\mathrm{odd}}(T - 1)|}{T}.$$
4. **Zero-integral binomial-telescoping simplex bound:** Induction on $d = |P \setminus \{2\}| = 29$ gives $C_d L^d \le |S_{\mathrm{odd}}(e^L)| \le C_d (L + W)^d$, so $|S_{\mathrm{odd}}(T-1)| / |S_{\mathrm{odd}}(127T)| \to 1$ as $T \to \infty$. Since exact arithmetic proves $\frac{63}{64} \cdot 127 \cdot \prod_{p \le 113}(1 - 1/p) > 14 = 2 \cdot 7$, choosing $T$ sufficiently large gives $|B \cap [1, m]| / m \ge 2 |B \cap [1, n]| / n$, refuting `Erdos488.erdos_488`.
