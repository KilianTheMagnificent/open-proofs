# Divisor-energy proof provenance

The divisor-energy and Vose-construction libraries adapt the six modules
`Basic`, `Energy`, `Refinement`, `Construction`, `Net`, and `Shell` from
[plby/lean-proofs](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1099),
commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`.

The entry module credits Michael D. Vose for the informal argument and
OpenAI, Codex, and GPT-5.6 Sol for the formalization. It explicitly declares
Apache License 2.0; the standard license text is preserved in
`docs/licenses/plby-lean-proofs-Apache-2.0.txt`.

Changes combine the modules into `OpenProofs.Lib.DivisorEnergy` and
`OpenProofs.Lib.VoseDivisors`, use the shared project namespace, rename one
private lemma to avoid a merged-module collision, rename the net subset-sum
definition to avoid shadowing a trusted declaration, and update compatibility
and generated definitions. The upstream statistic uses `Nat.nth`; a new
proved bridge equates it with the ordered-divisor statistic, including zero.
`OpenProofs.Lib.DivisorRatioSum` adds a new quadratic ratio-excess estimate
and a telescoping-log bridge. Its two endpoint lemmas reuse the credited
refinement argument.

The factorial and least-common-multiple uniform bounds are separate targets
and are not consequences of the Vose cofinal-sequence theorem alone.

Source hashes are saved in `work/goal-1099-source-manifest.json`. A source
compile does not constitute acceptance: each exact target still requires
all checker layers and independent replays to pass.
