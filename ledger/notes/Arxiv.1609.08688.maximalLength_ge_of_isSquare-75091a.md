# Attempt log: `Arxiv.«1609.08688».maximalLength_ge_of_isSquare`

Append-only. Record what was tried, dead ends, and the next idea, so later sessions do not repeat them.

- 2026-10-30T01:47:31Z [agent] checker FAIL: FAIL  Arxiv.«1609.08688».maximalLength_ge_of_isSquare  axioms=['propext', 'Classical.choice', 'Quot.sound']  identity=syntactic  failed=['opcheck']
- 2026-10-30T01:48:59Z [agent] proved: Constructed m^3 triples for n=m^2 using lexicographic indices (i,j,k) mapped to (m*i+j+1,m*i+k+1,m*j+k+1). Proved pairwise two-coordinate increase, coordinate bounds and exact length. Supremum boundedness comes from the checked first-two-coordinates pigeonhole lemma; n=0 and n=1 handled separately. Expanded the missing upstream F alias to maximalLength; full checker confirmed syntactic statement identity. Renamed all construction helpers after candidate_decls correctly rejected the short definition name sequence as shadowing a trusted declaration. op try: zero errors, zero warnings. Full adversarial preflight passed all 48 expectations this session; trusted base unchanged.
