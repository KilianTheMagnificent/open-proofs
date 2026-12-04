# Computational Counterexample to `OeisA114216.conjecture`

> **Verification status:** Verified by two independent segmented-sieve runs in C (`work/hunt/oeis_phase23_prime_c_sweep.c` and `work/hunt/verify_hits.c`) cross-checked against all five exact prime-counting checkpoints $\pi(10^6), \pi(10^7), \pi(10^8), \pi(10^9), \pi(2 \times 10^9)$ plus deterministic Miller–Rabin primality testing on $p_{78{,}493{,}251}$. **Not yet machine-checked in Lean 4** (evaluating the recurrence sequentially through the first $78.5$ million primes exceeds practical Lean kernel verification without specialized prime-indexing infrastructure).

## Statement

OEIS [A114216](https://oeis.org/A114216) defines $a(0) = 0$ and for $n \ge 1$,
$$a(n) = \text{largest odd divisor of } \bigl(a(n-1) + p_n\bigr),$$
where $p_n$ is the $n$-th prime ($p_1 = 2, p_2 = 3, \dots$; in Lean `FormalConjectures/OEIS/114216.lean`, `Nat.nth Nat.Prime (n - 1)`).

The open conjecture (`OeisA114216.conjecture`) asks whether $a(33900) = 1$ is the last term equal to $1$:
$$\forall n > 33900,\quad a(n) \ne 1.$$

## Counterexample

The conjecture is **false**. At
$$n = 78{,}493{,}252,$$
with the $78{,}493{,}252$-nd prime $p_{78{,}493{,}252} = 1{,}579{,}691{,}809$:
- $a(78{,}493{,}250) = 691{,}475{,}577$,
- $a(78{,}493{,}251) = \mathrm{oddPart}(691{,}475{,}577 + 1{,}579{,}691{,}779) = 2{,}271{,}167{,}356 / 4 = 567{,}791{,}839$,
- $a(78{,}493{,}251) + p_{78{,}493{,}252} = 567{,}791{,}839 + 1{,}579{,}691{,}809 = 2{,}147{,}483{,}648 = 2^{31}$,
- Therefore
  $$a(78{,}493{,}252) = \frac{2^{31}}{2^{31}} = 1.$$

This is the only new occurrence of $a(n) = 1$ for $33{,}900 < n \le 121{,}443{,}371$ ($p_n \le 2.5 \times 10^9$).

## Independent Verification Checkpoints

The segmented sieve in `work/hunt/verify_hits.c` matched every exact prime count up to $2 \times 10^9$:
- $\pi(10^6) = 78{,}498$
- $\pi(10^7) = 664{,}579$
- $\pi(10^8) = 5{,}761{,}455$
- $\pi(10^9) = 50{,}847{,}534$
- $\pi(2 \times 10^9) = 98{,}222{,}287$
- $a(33{,}900) = 1$ via $123{,}729 + 400{,}559 = 524{,}288 = 2^{19}$
- Deterministic Miller–Rabin confirms $1{,}579{,}691{,}809$ is prime.
