# Square Egyptian-fraction certificates

The numerical witnesses come from Max A. Alekseyev's supplement to
[On partitions into squares of distinct integers whose reciprocals sum to 1](https://arxiv.org/abs/1801.05928),
2019: [OEIS A297895 supplementary data](https://oeis.org/A297895/a297895.txt).

The five data modules contain 45,991 witnesses, one for every integer from
8543 through 54533. Each list is converted to a finite set and checked for
positive denominators at least two, reciprocal sum one, and the stated sum
of squares. From 9498 onward the set also excludes 21 and 39. Every chunk
is checked by direct Lean kernel reduction using `decide +kernel`.

`SquareEgyptianCertificates.lean` proves that these tests imply the
mathematical statements and that the four transformations from Alekseyev's
argument preserve the required conditions. Strong induction extends the
finite interval to every integer above 8542. These helper proofs and the
certificate generator were written for this repository; no external Lean
proof source was imported for this result.

`provenance.json` records the source-data hash and the generated module
hashes. The source data and exact rational arithmetic validation are kept
in `work/external/p283-alekseyev-2019/`; the numerical validation is only a
preparation check. The target is accepted only by the full `op done`
checker, including both independent kernel replays.
