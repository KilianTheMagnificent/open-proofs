# Disproof of `Kourovka.«20.76».kourovka_20_76` (Pyber's Conjecture)

- **Upstream statement (pinned):** `Kourovka.«20.76».kourovka_20_76` in `FormalConjectures/Kourovka/20_76.lean` (tagged `@[category research open, question, AMS 20]` in our pinned upstream revision; note that newer upstream `formal-conjectures` has updated the statement to its negation with a placeholder proof).
- **Claimed statement (false):** If $G$ is a finite $p$-group in which every abelian normal subgroup has order $\le p^k$, then every abelian subgroup of $G$ has order $\le p^{2k}$.
- **Attribution:** Adapts the 2026 disproof of Kyrylo Muliarchyk (*Abelian subgroups of finite 2-groups*, Kourovka Notebook solution to Problems 20.75–20.76), which established an existential counterexample of order $2^{145}$ via a counting argument. Our Lean 4 formalization replaces the existential step with a completely explicit, deterministic base-14 triangular bilinear form construction.
- **Formalization files:**
  - Variant statement: `OpenProofs/Statements/Kourovka2076Neg.lean` (`OpenProofs.Statements.Kourovka2076Neg.kourovka_20_76_false`)
  - Verified proof: `OpenProofs/Results/Kourovka/P20_76_false.lean` (`OpenProofs.Kourovka.«20.76».kourovka_20_76_false`)

## Counterexample Summary

Take $p = 2$, $n = 2744 = 14^3$, $m = 675 = 3 \cdot 15^2$, and $k = 2037$:
1. Define `Base a` on $\mathbb{F}_2^n \times \mathbb{F}_2^n \times \mathbb{F}_2^m \times \mathbb{F}_2^m$ with multiplication
   $$(u_1, v_1, z_1, w_1) \cdot (u_2, v_2, z_2, w_2) = (u_1 + u_2, v_1 + v_2, z_1 + z_2 + a(u_1, v_2), w_1 + w_2 + a(v_1, u_2)),$$
   and let `Whole a` be the semidirect product $\mathrm{Base}(a) \rtimes C_2$ where the generator swaps $(u, v, z, w) \mapsto (v, u, w, z)$. Then $|G| = 2^{2n + 2m + 1} = 2^{6839}$ is a finite $2$-group.
2. The subgroup $\{v = 0\} \le \mathrm{Base}(a) \le G$ is elementary abelian of order $2^{n + 2m} = 2^{4094} > 2^{4074} = 2^{2k}$.
3. For any abelian normal subgroup $H \trianglelefteq G$, multiplying by the swapped conjugate maps `inside H` into the diagonal isotropic additive subgroup $D \subseteq \mathbb{F}_2^n$ satisfying $a(u, v) = a(v, u)$ for all $u, v \in D$, giving $|H| \le 2^{2m + 2d + 1}$ whenever $|D| \le 2^d$.
4. Using $675$ strictly upper-triangular coordinate-sum forms indexed by pairs of folded base-14 digits (`343 = 7^3` tags), any two distinct leading positions of elements in $D$ must carry distinct tags, proving $|D| \le 2^{343}$ and hence $|H| \le 2^{2(675) + 2(343) + 1} = 2^{2037} = 2^k$.
