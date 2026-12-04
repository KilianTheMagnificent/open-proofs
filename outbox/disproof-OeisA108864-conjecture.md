# Disproof of `OeisA108864.conjecture` (OEIS A108864)

## Target
- **File:** `FormalConjectures/OEIS/108864.lean` (lines 105–107)
- **Statement:** `OeisA108864.conjecture : ∀ n > 58, Even (OeisA108864.a n)`
- **Informal question (OEIS A108864):** Is `1155` (the 59th term, `a 58 = 1155`) the last odd number whose perfect deficiency (A109883) is at most `10`?

## Result: False
The conjecture is **false**. An explicit odd counterexample is

$$N = 3 \cdot 5 \cdot 7 \cdot 11 \cdot 547 \cdot 1291 = 815{,}634{,}435.$$

### Verification
1. **Primality & sum of divisors:** Each of `3, 5, 7, 11, 547, 1291` is prime, so `N` is an odd squarefree product of six primes with
   $$\sigma(N) = 4 \cdot 6 \cdot 8 \cdot 12 \cdot 548 \cdot 1292 = 1{,}631{,}268{,}864 = 2N - 6.$$
   Hence the sum of proper divisors of `N` is $s(N) = \sigma(N) - N = 815{,}634{,}429 \le N$.
2. **Exact greedy perfect deficiency:** For any integer $n \ge 2$ with $s(n) \le n$ (deficient or perfect), the greedy subtraction in `OeisA108864.perfectDeficiency` subtracts every proper divisor of $n$ in increasing order without skipping any, leaves remainder $n - s(n) < n$ (since $1 \mid n$ and $1 < n$), and then skips $d = n$. Therefore
   $$\operatorname{perfectDeficiency}(N) = N - s(N) = 6 \le 10,$$
   so $N$ belongs to `OeisA108864.A`.
3. **Index strictly above 58:** There are at least 59 elements of `OeisA108864.A` strictly below $N$ (in particular, the 30 powers of two $2^0, \dots, 2^{29}$ and 29 distinct deficient numbers of the form $p \cdot 2^j$ with $2^{j+1} \le p + 1 \le 2^{j+1} + 10$). Thus $k = \operatorname{Nat.count}\ A\ N \ge 59 > 58$ satisfies `OeisA108864.a k = N`, which is odd.

## Machine-checked artifacts
- Statement variant: `OpenProofs/Statements/OeisA108864Neg.lean` (`OpenProofs.Statements.OeisA108864Neg.conjecture_false`)
- Proof: `OpenProofs/Results/OEIS/P108864_conjecture_false.lean` (`OpenProofs.OeisA108864.conjecture_false`)
- Suggested upstream update: replace `theorem conjecture` with its negation (or mark disproved with counterexample `815634435`).
