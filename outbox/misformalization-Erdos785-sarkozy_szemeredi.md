### Describe the misformalization

> **Upstream status:** Already reported and closed upstream in [`google-deepmind/formal-conjectures#6551`](https://github.com/google-deepmind/formal-conjectures/issues/6551). Kept as a local archive note; do not re-file.

In [`FormalConjectures/ErdosProblems/785.lean`](https://github.com/google-deepmind/formal-conjectures/blob/96343eeb5990ff13735e728cd0195eff0156a3bb/FormalConjectures/ErdosProblems/785.lean#L96-L116) (pinned at `96343ee`), `erdos_785.variants.sarkozy_szemeredi` is stated as:

```lean
theorem erdos_785.variants.sarkozy_szemeredi (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) :
    ¬ (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) =o[atTop]
      (fun x : ℕ => (counting A x : ℝ)) := by
  sorry
```

This statement **collapses trivially in ~10 lines** and never uses `h : IsExactAdditiveComplement A B` (not even `IsAdditiveComplement A B`).

#### Elementary proof (holds for any two infinite sets $A, B \subseteq \mathbb{N} \setminus \{0\}$)

Set $D(x) = A(x)B(x) - x$, where $A(x) = \text{counting } A\ x$ and $B(x) = \text{counting } B\ x$. For **any** $b \in B$:
- Since $0 \notin B$, we have $b \ge 1$ and $B(b) = B(b - 1) + 1$.
- Since $A(\cdot)$ is monotone, $A(b) \ge A(b - 1)$.

Therefore the single-step jump at $b$ satisfies
$$D(b) - D(b - 1) = A(b)(B(b - 1) + 1) - A(b - 1)B(b - 1) - 1 = (A(b) - A(b - 1))B(b - 1) + A(b) - 1 \ge A(b) - 1.$$

If $D(x) = o(A(x))$ as $x \to \infty$, then there exists $X_0$ such that $|D(x)| \le \frac{1}{4} A(x)$ for all $x \ge X_0$. Since $A$ and $B$ are infinite, pick $b \in B$ with $b \ge X_0 + 1$ and $A(b) \ge 4$. Then both $b$ and $b - 1$ are $\ge X_0$, so by monotonicity $A(b - 1) \le A(b)$:
$$A(b) - 1 \le D(b) - D(b - 1) \le |D(b)| + |D(b - 1)| \le \tfrac{1}{4} A(b) + \tfrac{1}{4} A(b - 1) \le \tfrac{1}{2} A(b),$$
forcing $A(b) \le 2$, contradicting $A(b) \ge 4$.

#### Sibling observation on `erdos_785.variants.chen_fang` (lines 112–116)

In the sibling statement immediately below:
```lean
theorem erdos_785.variants.chen_fang (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) (c : ℝ) (hc : 0 < c) :
    ¬ (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) =O[atTop]
      (fun x : ℕ => (min (counting A x) (counting B x) : ℝ) ^ c) := by
  sorry
```
the range `0 < c < 1` suffers from the **exact same trivial collapse** without using `IsExactAdditiveComplement A B`, since $D(b) - D(b - 1) \ge A(b) - 1 \ge \min(A(b), B(b)) - 1$ already dominates $O(\min(A(b), B(b))^c)$. The genuine content of Chen and Fang [ChFa15] (disproving Sárközy–Szemerédi's conjecture $A(x)B(x) - x = O(\min(A(x), B(x)))$) begins at `1 ≤ c`.

#### Docstring mismatch

Lines 74–76 claim that Sárközy and Szemerédi [SaSz94] proved `erdos_785` ($A(x)B(x) - x \to \infty$) by showing $A(x)B(x) - x = o(A(x))$ is impossible. In fact, `¬ (D =o[atTop] A)` only asserts $\limsup |D(x)| / A(x) > 0$, which neither implies $D(x) \to \infty$ nor uses the additive-complement hypothesis.

### Suggested fix

1. Re-check [SaSz94] for the exact strengthening proved by Sárközy and Szemerédi (distinct from `erdos_785` itself and from their 1994 conjecture $O(\min(A(x), B(x)))$ disproved by [ChFa15]); any nontrivial $\limsup$ statement requires a growth rate at least linear in $\min(A(x), B(x))$.
2. In `erdos_785.variants.chen_fang`, consider changing `(hc : 0 < c)` to `(hc : 1 ≤ c)` (or documenting that `0 < c < 1` is unconditional via the step-jump bound).

### Additional context

AI disclosure: AI agents inspected `FormalConjectures/ErdosProblems/785.lean` at pinned commit `96343eeb5990ff13735e728cd0195eff0156a3bb` and identified the 10-line single-step jump proof.

### Choose either option
- [ ] I plan on working on this issue
- [x] This issue is up for grabs: I would like to see this misformalization fixed by somebody else
