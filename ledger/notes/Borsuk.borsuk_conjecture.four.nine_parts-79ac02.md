# Attempt log: `Borsuk.borsuk_conjecture.four.nine_parts`

Append-only. Record what was tried, dead ends, and the next idea, so later sessions do not repeat them.

- 2026-10-30T05:37:42Z [agent] Complete scratch proof work/BorsukNineFull.lean compiles with zero errors/warnings (7.2s). New proof: finite minimum enclosing ball; center in convex hull of active points via Hilbert projection and a finite simultaneous small-shift contradiction; Caratheodory gives at most five active points; one weight at least 1/5 and a weighted squared-distance identity give radius squared <= 2/5 diameter squared. Compact intersection extends Jung to arbitrary bounded sets. A contact ball, reflection and translation give the Lassak enclosure. One cap and eight sign regions have squared diameter <= 24/25 D^2 and hence diameter <= 49/50 D. Covers are transferred by isometry and closure. Moving into Lib/BorsukNine and the exact result; full checker pending.
- 2026-10-30T05:41:56Z [agent] proved: proved; checker PASS
