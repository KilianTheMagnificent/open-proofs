# Disproof of `OeisA86766.conjecture2` (Farideh Firoozbakht, Jan 7 2015)

- **Upstream target:** `OeisA86766.conjecture2` (`FormalConjectures/OEIS/86766.lean`, `@[category research open, AMS 11]`)
- **OEIS reference:** [A086766](https://oeis.org/A086766)
- **Conjecture:** For $n > 0$, let $a(n)$ be the least $r \ge 1$ such that the decimal concatenation of $n$ with itself $r$ times, followed by the digit `1`, is prime (or $a(n) = 0$ if no such $r$ exists). Farideh Firoozbakht (Jan 07 2015) conjectured that if $n$ is not of the form $10^m$, then $a(n) \ne 0$.
- **Verdict:** **False** (genuinely refuted — not a formalization bug). In fact there are infinitely many non-$10^m$ counterexamples, both periodic and primitive (non-periodic).
- **Machine-checked Lean 4 disproof:** `OpenProofs.OeisA86766.conjecture2_false` (`OpenProofs/Statements/OeisA86766Neg.lean`, `OpenProofs/Results/OEIS/P86766_conjecture2_false.lean`).

## Smallest Counterexample (`n = 1010`)

The smallest counterexample is **$n = 1010$** (4 digits, not a power of $10$). Repeating `1010` $r$ times and appending `1` yields the same number as repeating `10` $2r$ times and appending `1`:
$$C(1010, r) = \frac{10^{4r+2} - 1}{99} = \frac{10^{2r+1} - 1}{9} \cdot \frac{10^{2r+1} + 1}{11},$$
which is composite for every $r \ge 1$ (e.g., $C(1010, 1) = 10101 = 111 \cdot 91$, $C(1010, 2) = 101010101 = 11111 \cdot 9091$).

## Primitive Non-Periodic Counterexamples (`n = 256000`, `n = 104040`, and an Infinite Family)

Even if one excluded periodic repetitions of $10^m$ (like $1010, 101010, 100100, \dots$), the conjecture still fails for infinitely many **primitive** $n$. Our machine-checked Lean 4 proof uses the primitive 6-digit counterexample **$n = 256000 = 10 \cdot 160^2$**:
for every $r \ge 1$,
$$C(256000, r) = 10 \cdot 256000 \sum_{i=0}^{r-1} 10^{6i} + 1 = \frac{2560000 \cdot 10^{6r} - 1560001}{999999},$$
and since $2560000 = 1600^2$ and $1560001 = 1249^2$,
$$999999 \cdot C(256000, r) = \bigl(1600 \cdot 10^{3r} - 1249\bigr)\bigl(1600 \cdot 10^{3r} + 1249\bigr).$$
Writing $1000^{2m} = 999999k + 1$ ($k \ge 1$ for $m \ge 1$):
- **Even $r = 2m$ ($m \ge 1$):** using $999999 = 351 \cdot 2849$,
  $$C(256000, 2m) = (4558400k + 1)(561600k + 1), \qquad \text{both factors } \ge 561601.$$
- **Odd $r = 2m + 1$ ($m \ge 0$):** using $999999 = 2079 \cdot 481$,
  $$C(256000, 2m+1) = (769600000k + 769)(3326400000k + 3329), \qquad \text{both factors } \ge 769$$
  (for $r = 1$, $C(256000, 1) = 2560001 = 769 \times 3329$).

Hence $C(256000, r)$ is composite for every $r \ge 1$, so $a(256000) = 0$.

More generally, for any $k \ge 1$, divisor $d \mid (10^{2k} - 1)$, and odd factorization $(10^{2k} - 1)/d = a b$ ($a < b$) such that $u = (a+b)/2$, $v = (b-a)/2$ satisfy $10 \mid d u^2$ and $10^{2k-1} < n := d u^2 / 10 < 10^{2k}$, we get $\frac{10^{2k}-1}{d} C(n, r) = (u \cdot 10^{kr} - v)(u \cdot 10^{kr} + v)$, making $C(n, r)$ composite for all $r \ge 1$. At $k = 3$ ($\ell = 6$), $d = 1$ gives primitive counterexamples $n = 104040$ ($a = 819, b = 1221$) and $n = 256000$ ($a = 351, b = 2849$).
