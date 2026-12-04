### Describe the misformalization

> **Upstream status:** Already reported upstream in [`google-deepmind/formal-conjectures#4568`](https://github.com/google-deepmind/formal-conjectures/issues/4568). Kept as a local note (the `N = 11, 12` plateau observations may still be useful as a comment on `#4568` rather than a new issue).

In [`FormalConjectures/Wikipedia/RudinsConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/96343eeb5990ff13735e728cd0195eff0156a3bb/FormalConjectures/Wikipedia/RudinsConjecture.lean#L113-L121) (pinned at `96343ee`), the uniqueness form of Rudin's conjecture is stated for all $N \ge 6$:

```lean
theorem rudins_conjecture_unique (N : ℕ) (hN : 6 ≤ N) (q a : ℕ)
    (hqa : IsNontrivial q a) (hmax : Q N q a = Qmax N) : q = 24 := by
  sorry
```

This statement is **false** at $N = 6, 7, 11, 12$ (and is already mutually inconsistent with `rudins_conjecture_strong` in the same file, lines 110–111).

González-Jiménez and Xarles (*On a conjecture of Rudin on squares in arithmetic progressions*, LMS J. Comput. Math. 17, 2014, 58–76) proved that $Q(N) = Q(N; 24, 1)$ for all $6 \le N \le 52$, with $Q(6) = Q(7) = 4$ and $Q(11) = Q(12) = 5$. At each of these values, another non-trivial progression with $q \neq 24$ attains the exact same maximum:

| $N$ | $Q(N) = Q(N; 24, 1)$ | Counterexample $(q, a)$ | `IsNontrivial q a` | Squares in $\{q n + a : 0 \le n < N\}$ | $Q(N; q, a)$ |
|---|---|---|---|---|---|
| $6$ | $4$ (`Q_six_twentyfour_one`) | $(120, 49)$ | $\gcd(120, 49) = 1$ | $n = 0, 1, 2, 4 \mapsto 7^2, 13^2, 17^2, 23^2$ | $4$ |
| $7$ | $4$ ($24 \cdot 6 + 1 = 145$ non-sq) | $(8, 1)$ (also $(120, 49)$) | $\gcd(8, 1) = 1$ | $n = 0, 1, 3, 6 \mapsto 1^2, 3^2, 5^2, 7^2$ | $4$ |
| $11$ | $5$ ($n = 0,1,2,5,7$) | $(8, 1)$ | $\gcd(8, 1) = 1$ | $n = 0, 1, 3, 6, 10 \mapsto 1^2, 3^2, 5^2, 7^2, 9^2$ | $5$ |
| $12$ | $5$ ($24 \cdot 11 + 1 = 265$ non-sq) | $(8, 1)$ | $\gcd(8, 1) = 1$ | $n = 0, 1, 3, 6, 10 \mapsto 1^2, 3^2, 5^2, 7^2, 9^2$ | $5$ |

Even without computing `Qmax N` directly, `rudins_conjecture_strong` and `rudins_conjecture_unique` cannot both hold: `rudins_conjecture_strong` at $N = 6$ gives `Qmax 6 = Q 6 24 1 = 4`, and since `Q 6 120 49 = 4` with `IsNontrivial 120 49`, `rudins_conjecture_unique` immediately derives `120 = 24`.

### Suggested fix

In González-Jiménez and Xarles (2014), uniqueness of $24n + 1$ (the *Super-Strong Rudin Conjecture*) is asserted only at the **jump indices** $N = GP_k + 1 \ge 8$ where $Q(N)$ increases ($N = 8, 13, 16, 23, 27, 36, 41, 52, \dots$, where $GP_k$ is the $k$-th generalized pentagonal number), not on plateaus for all $N \ge 6$. Restrict `rudins_conjecture_unique` to jump indices `8 ≤ N` with `Qmax (N - 1) < Qmax N` (or $N = GP_k + 1 \ge 8$). Also note lines 115–116 of the docstring: even with $q = 24$, at $N = 7$ the shifted progression $24n + 25$ also attains $4$ squares ($5^2, 7^2, 11^2, 13^2$ at $n = 0, 1, 4, 6$).

### Additional context

AI disclosure: AI agents inspected `FormalConjectures/Wikipedia/RudinsConjecture.lean` at pinned commit `96343eeb5990ff13735e728cd0195eff0156a3bb` and verified the arithmetic counterexamples above.

### Choose either option
- [ ] I plan on working on this issue
- [x] This issue is up for grabs: I would like to see this misformalization fixed by somebody else
