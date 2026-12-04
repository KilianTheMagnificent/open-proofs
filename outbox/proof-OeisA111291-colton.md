# Colton’s conjecture on refactorable numbers

Proof note for the repository owner, 26 November 2026.

Let π(n) be the number of primes at most n. Let T(n) count the positive integers at most n that are divisible by their number of positive divisors. The target is π(n) ≤ 2T(n) for every natural number, including zero.

## Machine-checked result

The upstream theorem `OeisA111291.colton_conjecture` passed all five checks. Its statement matched syntactically. The repository kernel check and the independent Lean checker each replayed all nine candidate modules. The proof uses only propositional extensionality, classical choice and quotient soundness. Preflight passed all 10 source-check tests and all 9 integrity tests. The result and the exact checks are recorded in the repository ledger.

A fresh run of the complete check can be reproduced with `OP_BUILD_TIMEOUT=21600 ./op check OeisA111291.colton_conjecture` from the clone root.

This is an original elementary clean-room proof of the inequality for every natural number, based on the supplied corrected blueprint. Its final interval covers every integer from 10²² onward using the elementary prime-count bounds developed here.

## Proof

For n ≤ 500, explicit factorizations certify the divisor counts of selected integers. From 500 through 524,288, 112 overlapping intervals use the same principle. On each interval [a,b], it suffices to show π(b) ≤ 2T(a), because both counts are nondecreasing. Four prime sieves certify π(524,288) = 43,390. The lower bounds use 1,606 factored integers and a family of 611 bases that admit a new largest prime.

The next 206 intervals extend to one billion. For each right endpoint, the proof bounds the number of primes from above. At the left endpoint it counts refactorable numbers from either the 611 bases or a larger collection of 20,513 distinct bases. Integer division gives the exact argument of the last-prime count in each term. The sieve supplies the small prime counts. The 1,313 distinct larger queries have separate lower-bound certificates.

The bounds for prime counts start from inequalities for logarithms of factorials. Integer coefficient identities of periods 30 and 420 give bounds on the weighted sum of prime powers. Removing higher powers gives bounds on the weighted sum of primes. Summation by parts gives bounds on π. The calculation at 524,288 uses a 64-bin histogram and a 65-bin refinement. The real-input lower bound includes a single allowance for replacing a real argument with its integer part.

Above one billion, 44 bounded intervals and one unbounded interval starting at 10²² compare normalized counts, multiplying both sides by log(n)/n. Their lower bounds use 67,267 explicit pairs of a base and a cutoff, and 1,871 prefixes admitting two new primes. In the second family, increasing geometric bins of ratio 51/50 bound the contribution of the smaller new prime. The proof accounts for the lower-endpoint term in summation by parts, the loss from estimating each bin, and the turning point of the logarithmic error. Recovering the last prime, then the preceding one where needed, proves that the families count distinct numbers. The reciprocal weights are rounded down one base at a time. Integer interval arithmetic rounds the numerical upper and lower estimates outwards.

The 89,651 factorization witnesses used by the middle and large ranges are stored in blocks of up to 64 records. Each record contains the base, its cutoff, and up to eight prime powers. Lean decodes the integers and verifies every factorization, cutoff, reciprocal weight, and distinctness condition before using them. Packing changes the storage cost while preserving every individual arithmetic check.

## Attribution

R. E. Kennedy and C. N. Cooper studied these numbers in 1990 in *Tau Numbers, Natural Density, and Hardy and Wright’s Theorem 437*. Simon Colton independently studied them and published *Refactorable Numbers — A Machine Invention* in 1999. His addendum credits Kennedy and Cooper. [Colton’s article and addendum](https://cs.uwaterloo.ca/journals/JIS/colton/joisol.html)

Joshua Zelinsky established the pointwise inequality for n ≥ 7.42 × 10¹³ in 2002. That published result gives historical context. The finite Lean proof here uses arithmetic witnesses, and the analytic development follows the independently supplied elementary blueprint. [Zelinsky’s paper](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf)
