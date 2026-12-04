# Attempt log: `Arxiv.«math.0608009».poisson_conjecture`

Append-only. Record what was tried, dead ends, and the next idea, so later sessions do not repeat them.

- 2026-10-30T03:35:54Z [agent] proved: Explicit cotangent lift of the pinned determinant-one Jacobian counterexample on three canonical pairs. Computed Jacobian cofactors, proved all position/momentum brackets by kernel-checked polynomial normalization, and proved non-surjectivity from evaluation agreement at (1,0,1,0,0,0) and (0,3,-71,0,0,0). Includes reusable pc3Counterexample for the fixed-three target. The initial large check timed out because numeral derivatives did not simplify; a proved pc3PderivOfNat helper fixed it. Final op try: zero errors, one harmless warning because CharZero is retained from the upstream statement but unnecessary for this witness.
