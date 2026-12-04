# Proof of Erdős Problem 700, Part (b) (`Erdos700.erdos_700.parts.ii`)

**Target:** `Erdos700.erdos_700.parts.ii` (`FormalConjectures/ErdosProblems/700.lean`)
**Statement:** Let $f(n) = \min_{1 < k \le n/2} \gcd(n, \binom{n}{k})$. There are infinitely many composite $n > 1$ with $f(n)^2 > n$.
**Result file:** `OpenProofs/Results/Erdos/P700_erdos_700_parts_ii.lean`

## Literature Context

Part (b) of Erdős–Szekeres Problem #700 is tagged `research open` in `FormalConjectures/ErdosProblems/700.lean` with no upstream Lean formalization. An analytical write-up on `erdosproblemaday.com` noted that the problem follows from prime triples $n = pqr$ with strictly increasing gaps combined with **Maynard's theorem** on bounded gaps between primes.

Our machine-checked proof eliminates Maynard's theorem, sieve theory, the Prime Number Theorem, and all real analysis entirely: it works 100% in `ℕ` using only Lucas's theorem, Erdős's elementary central-binomial Chebyshev bound, pigeonhole, and a short halving induction.

## Proof Summary

1. **Prime-triple lower bound (`f_ge_mul_of_prime_triple`):** Let $p < q < r$ be primes with $a = q - p$, $b = r - p$, $2a < b$, and $2b^2 < p$. For every $1 < k \le pqr/2$, we show that no two primes in $\{p, q, r\}$ can simultaneously fail to divide $\binom{pqr}{k}$:
   - Pair $\{q, r\}$ ($k = tqr$, $1 \le t < p/2$): for $t < b - 2a$, the units digit of $tq \bmod r$ exceeds that of $pq \bmod r$, so $r \mid \binom{pq}{tq}$; for $t \ge b - 2a$, the $q^1$-digit of $tr$ exceeds that of $pr$, so $q \mid \binom{pr}{tr}$.
   - Pair $\{p, r\}$ ($k = tpr$, $1 \le t \le q/2$): for $t \le a + b$, the units digit of $tp \bmod r$ exceeds that of $pq \bmod r$, so $r \mid \binom{pq}{tp}$; for $t > a + b$, the $p^1$-digit of $tr$ exceeds that of $qr$, so $p \mid \binom{qr}{tr}$.
   - Pair $\{p, q\}$ ($k = tpq$, $1 \le t \le r/2$): for $t > a + b$, the $p^1$-digit of $tq$ exceeds that of $qr$, so $p \mid \binom{qr}{tq}$; for $1 \le t < b - a$, the units digit of $tp \bmod q$ exceeds that of $pr \bmod q$; for $b - a \le t \le a + b$, the $q^1$-digit $t - 1$ of $tp$ exceeds $b - 2a - 1$, so $q \mid \binom{pr}{tp}$.
   Hence at least two of $\{p, q, r\}$ divide $\gcd(pqr, \binom{pqr}{k})$, giving $f(pqr) \ge pq > \sqrt{pqr}$.

2. **Pure-`ℕ` Chebyshev bound (`chebyshev_pow_two`):** Combining $4^m < m \binom{2m}{m}$ and $p^{v_p(\binom{2m}{m})} \le 2m$ at $m = 2^{4t-1}$ gives $2^{4t} < 4t(\pi(2^{4t}) + 1)$.

3. **Pigeonhole + halving induction (`exists_triple_increasing_gap`):** For every $t \ge 11$, $(2^{3t}, 2^{4t}]$ contains more than $(2^{3t}+1)(t+1)$ primes, so some bucket of width $2^t$ contains at least $t + 2$ primes. Inductively discarding the minimum element while checking the triple $(\min S, \min(S \setminus \{\min S\}), \max S)$ halves the diameter at each failure, forcing a triple $p < q < r$ with $2(q-p) < r-p$ and $2(r-p)^2 < 2^{2t+1} < 2^{3t} < p$.
