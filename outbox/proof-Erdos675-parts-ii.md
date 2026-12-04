# Machine-Checked Proof of Erdős Problem 675, Part (ii) (`Erdos675.erdos_675.parts.ii`)

- **Upstream statement (pinned):** `Erdos675.erdos_675.parts.ii` in `FormalConjectures/ErdosProblems/675.lean` (line 106, tagged `@[category research open, question, AMS 11]`).
- **Proof file:** `OpenProofs/Results/Erdos/P675_erdos_675_parts_ii.lean` (single standalone module, zero auxiliary `Lib` files, 807 lines).
- **Verification:** Passed all five `open-proofs` checker layers (`statement_identity = syntactic`, strict binder-name equality, axioms `[propext, Classical.choice, Quot.sound]`, kernel replay clean).
- **Novelty:** Original self-contained elementary proof of the existential statement formalized in `FormalConjectures/ErdosProblems/675.lean` (posed by Paul Erdős in *Some unconventional problems in number theory*, Math. Mag. 1979, pp. 67–70; open on `erdosproblems.com/675`).

## Statement

There exists a set of primes $P \subseteq \{p \in \mathbb{N} : p \text{ prime}\}$ such that:
1. Both $P$ and $Q = \{p \text{ prime}\} \setminus P$ contain $\gg x / \log x$ primes $\le x$, i.e.
   $$(x / \log x) = O(|P \cap [1, x]|) \quad \text{and} \quad (x / \log x) = O(|Q \cap [1, x]|),$$
2. The set $\mathrm{composedOf}(P) = \{m \ge 1 : \forall p \text{ prime},\; p \mid m \implies p \in P\}$ has the translation property: for every $n \in \mathbb{N}$ there exists $t_n \ge 1$ such that for all $1 \le a \le n$,
   $$a \in \mathrm{composedOf}(P) \iff a + t_n \in \mathrm{composedOf}(P).$$

## Proof Overview

The construction is completely elementary (using only `Mathlib.NumberTheory.Bertrand` and finite counting — no Prime Number Theorem, no `MeasureTheory`, and no complex analysis):

1. **Pure-$\mathbb{N}$ dyadic Chebyshev lower bound:** For every $j \ge 20$, writing $B_j = [2^j, 2^{j+1}) \cap \mathrm{Primes}$ and splitting the prime factorization of $\binom{2 \cdot 2^j}{2^j}$ into $p \le \sqrt{2^{j+1}}$, $\sqrt{2^{j+1}} < p \le \frac{2}{3} \cdot 2^{j+1}$, and $B_j$ yields
   $$2^j < 4 j |B_j| \qquad \text{and} \qquad 2j \le |B_j|.$$
2. **Independent stage tower:** Define $e_0 = 20$, $f_n = 2 e_n + 10$, and $e_{n+1} = 2 \cdot 2^{e_n} + f_n + 2$, partitioning all dyadic scales $j \ge 20$ into disjoint stage intervals $[e_n, e_{n+1})$. Set $D_n = \mathrm{primorial}(2^{e_n})$.
3. **Stage-$n$ shift via first-moment averaging:** Call $p \in B_j$ *hit* by $(n, k)$ if $p \mid a + k D_n$ for some $a \in [1, n]$.
   - For $j \in [e_n, f_n)$, every $p \in B_j$ satisfies $p > 2^{e_n}$ so $p \nmid D_n$. Averaging the hit fraction $\Phi(k) = \sum_{j \in [e_n, f_n)} |\{p \in B_j : \mathrm{hit}(n, k, p)\}| / |B_j|$ over $k \in [1, 2^{f_n}]$ gives $\sum_k \Phi(k) < 2^{f_n} / 4$, so there exists $k_n^* \in [1, 2^{f_n}]$ hitting strictly fewer than $|B_j|/4$ primes in every block $B_j$ ($e_n \le j < f_n$).
   - For $j \in [f_n, e_{n+1})$, every $a + k_n^* D_n < 2^{e_{n+1}}$ has at most $3 \cdot 2^{e_n} / f_n$ prime divisors $\ge 2^{f_n}$, so summing over $a \in [1, n]$ hits at most $3 n \cdot 2^{e_n} / f_n < |B_j| / 4$ primes in $B_j$ by the dyadic Chebyshev bound.
4. **Balanced prime partition and translation property:** For each $j \ge 20$ (lying in a unique stage $n = \mathrm{stageOf}(j)$), select $Q_j \subseteq B_j \setminus \{p : \mathrm{hit}(n, k_n^*, p)\}$ of exact cardinality $\lfloor |B_j| / 2 \rfloor$, and define $P = \{p \text{ prime} : \forall j \ge 20,\; p \notin Q_j\}$. Both $P$ and $Q$ contain at least $\lfloor |B_j| / 2 \rfloor$ primes in every $B_j$ ($j \ge 20$), giving the required $\gg x / \log x$ lower bounds. For any $n$ and $t_n = k_n^* D_n \ge 1$, every $1 \le a \le n$ satisfies $a < 2^{e_n}$, so prime divisors $p < 2^{e_n}$ divide $a$ iff they divide $a + t_n$ (since $p \mid D_n$), while any prime $p \ge 2^{e_n}$ dividing $a + t_n < 2^{e_{n+1}}$ lies in some $B_j$ with $\mathrm{stageOf}(j) = n$ and is hit by $(n, k_n^*)$, hence avoids $Q_j$ and belongs to $P$.
