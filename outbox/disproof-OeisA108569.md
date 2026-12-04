# Disproof of `OeisA108569.conjecture` (Farideh Firoozbakht, 2005)

## Statement

OEIS [A108569](https://oeis.org/A108569) lists positive integers $k$ satisfying
$$\varphi(k) = \varphi(k + \varphi(k)).$$
In December 2005, Farideh Firoozbakht conjectured that except for the first term $1$, every term of A108569 is even (`FormalConjectures/OEIS/108569.lean`: `theorem conjecture : ∀ n, 0 < n → Even (a n)`).

## Counterexample

The conjecture is **false**. An explicit odd counterexample is
$$k = 5{,}095{,}354{,}107 = 3 \times 1033 \times 1{,}644{,}193.$$

Verification:
- $3$, $1033$, and $1{,}644{,}193$ are distinct odd primes, so
  $$\varphi(k) = (3 - 1)(1033 - 1)(1{,}644{,}193 - 1) = 2 \times 1032 \times 1{,}644{,}192 = 3{,}393{,}612{,}288.$$
- Adding $\varphi(k)$ gives
  $$k + \varphi(k) = 5{,}095{,}354{,}107 + 3{,}393{,}612{,}288 = 8{,}488{,}966{,}395 = 3 \times 5 \times 7 \times 13 \times 19 \times 327{,}317.$$
- $3, 5, 7, 13, 19$, and $327{,}317$ are distinct primes, so
  $$\varphi(k + \varphi(k)) = 2 \times 4 \times 6 \times 12 \times 18 \times 327{,}316 = 3{,}393{,}612{,}288 = \varphi(k).$$

Hence $k = 5{,}095{,}354{,}107 > 1$ is an odd term of A108569.

## How It Was Found

Writing $m = k + \varphi(k)$, any composite odd solution $k = c p$ with $m = M q$ ($p \nmid c$, $q \nmid M$ primes, $V = \varphi(c)$, $U = c + \varphi(c)$) satisfies the linear equation
$$(U \varphi(M) - V M)\, q = U \varphi(M) - V c.$$
Sweeping smooth odd $M$ and odd $c$ yields $(c, M) = (3099, 25935)$, giving $q = 327317$ and $p = 1644193$.

## Machine-Checked Proof

- Statement variant: `OpenProofs/Statements/OeisA108569Neg.lean`
- Proof: `OpenProofs/Results/OEIS/P108569_conjecture_false.lean`
- Primality of $1033$, $327317$, and $1644193$ is certified purely inside Lean's kernel via `lucas_primality` (using witnesses $5$, $2$, and $5$ respectively); only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.
