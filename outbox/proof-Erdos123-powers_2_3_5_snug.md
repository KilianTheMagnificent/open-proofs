# Machine-Checked Proof of `Erdos123.erdos_123.variants.powers_2_3_5_snug`

- **Upstream target:** `FormalConjectures/ErdosProblems/123.lean` (line 119) — `Erdos123.erdos_123.variants.powers_2_3_5_snug` (`@[category research open, question, AMS 11]` in pinned upstream commit `96343eeb`)
- **Statement:**
  $$\forall \varepsilon > 0,\quad \forall^\infty n \in \mathbb{N},\quad \exists A \subseteq \{2^i 3^j 5^k : i,j,k \ge 0\} \text{ finite},\quad \mathrm{IsSnug}(\varepsilon, A) \land \sum_{x \in A} x = n,$$
  where $\mathrm{IsSnug}(\varepsilon, A)$ means $A$ is nonempty and $\forall a \in A,\; a < (1 + \varepsilon) \min A$.
- **Honest Attribution Note:** Although this variant is still tagged `@[category research open]` in the pinned `formal-conjectures` snapshot, an earlier public Lean 4 theorem (`antoshashakov/Principia-Math-Solutions/erdos123/Erdos123Complete.lean`, noted in `formal-conjectures` issue `#6732`) already implies this `(2, 3, 5)` case for general pairwise coprime triples. Our work here is an **independent, self-contained elementary proof and Lean 4 formalization** of the `(2, 3, 5)` snug conjecture (using a completely self-contained two-stage Fourier + base-5 peeling architecture without invoking external results).

## Proof Overview (16 Modular Lean 4 Files, Zero `sorry`, Standard Axioms Only)

1. **Multiplicative Zigzag Paths (`Erdos123Paths.lean`, `Erdos123Supply.lean`):**
   Using simultaneous Diophantine approximation on coprime primes `(p, q) ∈ {(2, 3), (2, 5), (3, 5)}`, constructs long dense multiplicative paths of 5-smooth numbers inside narrow intervals `[Z, (1 + δ)² Z)` with controlled prime valuations.
2. **Base-5 Bottom-Up Peeling (`Erdos123Peeling.lean`, `Erdos123Windows.lean`, `Erdos123InitialInterval.lean`):**
   Reduces the global statement for all sufficiently large `n` to a single dense **Key Lemma** covering one long contiguous interval `[U, U + c Y]` by distinct 5-smooth summands in `[Y, (1 + ε) Y)`, using 4-unit mod-5 peeling (certified by kernel `decide`) and overlapping scaled windows `5^j [Y₀, (1 + ε) Y₀)`.
3. **Discrete Fourier Counting on `ℤ / Mℤ` (`Erdos123Fourier.lean`, `Erdos123Counting.lean`, `Erdos123Arcs.lean`):**
   Expresses the subset-sum representation count in `[U, U + c Y]` as a discrete Fourier sum with positive main-term `k = 0` (`= 1`) and nonnegative small-frequency terms `|α| ≤ Δ`, showing `|Region 2| + |Region 3| < 1` via `|cos(πt)| ≤ 1 - 2‖t‖² ≤ exp(-2‖t‖²)`.
4. **Smooth-Grid Rigidity & Layer Run-Length Bound (`Erdos123Rigidity.lean`, `Erdos123Rows.lean`, `Erdos123Layers.lean`, `Erdos123Denominators.lean`, `Erdos123Inverse.lean`, `Erdos123Budget.lean`, `Erdos123Reduction.lean`):**
   Forces any minor-arc frequency with small `∑ ‖α x‖²` onto a rational `r₀ / s₀` with 5-smooth denominator `s₀ ≤ S₁`: a pigeonhole "clean cross" on the 2D exponent grid bounds `s₀ ≤ 2 Y^{1 - δ₀}`, and an elementary run-length divisibility bound (`t < m log_q p`) on layers `p^m ∣ s₀` kills `s₀ > S₁`.
5. **Final Theorem (`OpenProofs/Results/Erdos/P123_erdos_123_variants_powers_2_3_5_snug.lean`):**
   Assembles the `Filter.Eventually` thresholds and proves `OpenProofs.Erdos123.erdos_123.variants.powers_2_3_5_snug` at the exact pinned type (`statement_identity = syntactic`).

## Verification

Passed all five layers of `./op check Erdos123.erdos_123.variants.powers_2_3_5_snug` (`integrity`, `lint`, `build`, `opcheck` with `statement_identity = syntactic`, independent `leanchecker` replay across all 16 modules), using only `[propext, Classical.choice, Quot.sound]`.
