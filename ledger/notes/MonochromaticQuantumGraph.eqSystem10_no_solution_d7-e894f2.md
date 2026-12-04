# Attempt log: `MonochromaticQuantumGraph.eqSystem10_no_solution_d7`

Append-only. Record what was tried, dead ends, and the next idea, so later sessions do not repeat them.

- 2026-11-26T09:00:25Z [agent] Astra audit (work/hunt/mqg10d7_astra/audit.md): Found gap in Part I unselected outgoing Class-C count (witness.py: 12 Class-C edges, H_bad empty, all 7 mono=1, local covers OK, mixed=7; corrected E_C<=13). Proved Stage 3 for 5 disjoint B edges with no C and <=7 S per vertex (sparse_cycle.py shows naive B-product avoidance fails, resolved via alternating-cycle exclusion). Proved Stage 4 has |D_x cap L_x|>=5, >=22 both-usable diagonal edges, and a mixed half-usable PM (4/6-edge alternating cycle lemma); triangular ordering to prevent partner interference remains open.
