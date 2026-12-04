# Attempt log: `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2`

Append-only. Record what was tried, dead ends, and the next idea, so later sessions do not repeat them.

- 2026-10-30T05:08:14Z [agent] Complete work/Cube2Full.lean compiles with 0 errors/warnings in 150.4s under normal caps (two concurrent scratch tries slowed compilation). Coordinate bijection Fin8 -> (ZMod2)^3 and transported order-eight property are proved. Exhaustive adjacency/injectivity tree has 461 noncollision nodes, 680 collision exits, 69 candidates excluded by order-divisibility via explicit powers, and 12 Hamiltonian candidates. The final obstruction checks 120 pair collisions and 288 triple leaves. Avoid norm_num alone for Fin8 numeral inequalities: it left impossible equalities unsolved; use explicit decidable disequality. Current result source has a full explanatory header. Full checker has not run yet; op try of the actual result is underway. Generation scripts and data: work/cube2_build.py, cube2_emit.py, cube2_finish.py, cube2_data.json.
- 2026-10-30T05:15:03Z [agent] checker FAIL: FAIL  ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2  axioms=['propext', 'Classical.choice', 'Quot.sound']  identity=syntactic  failed=['opcheck']
- 2026-10-30T05:18:13Z [agent] proved: proved; checker PASS
