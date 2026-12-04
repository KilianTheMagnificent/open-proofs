# A clean-room counterexample to Smale’s mean value conjecture at constant one

Smale asked in 1981 whether every complex polynomial of degree at least two has a critical point at which the average slope from a specified point is at most the magnitude of the derivative at the starting point. The Lean theorem here proves the exact negation of the upstream constant-one statement. It gives a polynomial with $P(0)=0$ and $P'(0)=1$ for which every critical point $c$ satisfies $|P(c)|>|c|$. Thus the magnitude of the average slope from zero exceeds one at every critical point.

Tom Adamczewski first disproved the conjecture in September 2026 in an AI-assisted effort with GPT-6 Astra, formalized in Lean 4. Adamczewski and Matthew J. Colbrook subsequently published the October 2026 preprint *From boundary geometry to counterexamples in Smale’s mean value problem*. [September Lean project](https://github.com/tadamcz/mean-value-problem) · [October paper](https://arxiv.org/abs/2610.36158)

We independently constructed and formalized a rational function and a polynomial level curve from scratch in a clean-room effort. The rational function $f$ has 51 poles. An auxiliary polynomial $q$ of degree 80 defines the region $|q(z)|\leq1$. The certificate uses exact fractions with power-of-two denominators and verifies its integer inequalities using only natural-number arithmetic in the Lean kernel.

The certificate divides a bounding square into 4,219 closed squares. Of these, 655 lie outside the region, 2,814 lie inside, and the remaining 750 satisfy a strict lower bound on $|f(z)/z|$ throughout the square. A separate estimate covers points outside the bounding square. The proof uses 181 Lagrange root-inclusion checks to show that every zero of the degree-102 numerator of $f'$ is outside the region and that every zero of $q'$, of degree 79, is off the boundary.

Lean then approximates the rational function by a polynomial and adds a sufficiently high power of $q$, multiplied by $z^2$, to obtain the normalized polynomial $P$. The proof establishes that a sufficiently large exponent exists. The degree 80 belongs to $q$. The final counterexample polynomial has no specific degree asserted here.

The repository’s five-layer check passed for `MeanValueProblem.mean_value_problem_false`. The result has the exact syntactic type of the negation variant. The independent checker replayed the candidate modules, and the proof uses only `propext`, `Classical.choice`, and `Quot.sound`. Reproduce the check from this checkout with `./op check MeanValueProblem.mean_value_problem_false`.
