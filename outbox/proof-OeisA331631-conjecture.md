# Proof of `OeisA331631.conjecture`

- **Upstream target:** `OeisA331631.conjecture` (`FormalConjectures/OEIS/331631.lean`, tagged `@[category research open, AMS 11]`)
- **OEIS reference:** [A331631](https://oeis.org/A331631)
- **Attribution / Literature note:** While upstream `FormalConjectures/OEIS/331631.lean` tags this conjecture `research open`, a recent manuscript by Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer (*"A Greedy Tripling Sequence Is a Permutation of the Positive Integers"*, Nov 2026) independently proved it using the same Euler's-theorem mechanism. Our Lean 4 proof formalizes this elementary proof directly with zero external axioms.
- **Machine-checked Lean 4 proof:** `OpenProofs.OeisA331631.conjecture` (`OpenProofs/Results/OEIS/P331631_conjecture.lean`).

## Proof Summary

1. **Finite block termination (Euler's theorem for base 10):** By induction on $k \ge 0$, $3^{4 \cdot 10^k} \equiv 1 \pmod{10^{k+1}}$ (base $3^4 = 81 = 1 + 10 \cdot 8$; step $(1 + 10 b)^{10} \equiv 1 \pmod{100 b}$). For any positive seed $s$ with $d \ge 1$ decimal digits, setting $e = 4 \cdot 10^{d-1} > 0$ gives $s \cdot 3^e = s + 10^d (s m)$, so `Nat.digits 10 s` appears as the least-significant prefix (hence contiguous infix) of `Nat.digits 10 (s * 3^e)`. Thus every block terminates at a minimal positive exponent `stopOf s`.
2. **Total sequence construction:** Iterating block appends via `Nat.iterate` builds prefix-coherent finite histories `hist b`, defining a total sequence `a : ℕ → ℕ` satisfying `OeisA331631.FollowsRule a`.
3. **Surjectivity onto $\mathbb{N}_{>0}$:** Block seeds are strictly increasing (`seed b ∈ hist (b+1)` and `seed (b+1) ∉ hist (b+1)`), so `b + 1 ≤ seed b`. At block $b = k$, any positive $k < \text{seed}(k)$ must already lie in `hist k`.
4. **Injectivity:** By induction on $b$, `hist b` has no duplicates: within one block $j \mapsto s \cdot 3^j$ is injective, and if $s' \cdot 3^{j'} = s \cdot 3^j$ with an earlier block $b' < b$ ($s' < s$), then $j' \le j$ forces $s' = s \cdot 3^{j-j'} \ge s$ (contradiction), while $j < j'$ forces $s = s' \cdot 3^{j'-j} \in \text{block}(b') \subseteq \text{hist}(b)$ (contradicting $s \notin \text{hist}(b)$).
