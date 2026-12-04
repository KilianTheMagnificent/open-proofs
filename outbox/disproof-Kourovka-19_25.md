# Disproof of `Kourovka.«19.25».kourovka_19_25` (Curtin–Pourgholi)

## Upstream Target
- File: `FormalConjectures/Kourovka/19_25.lean` (lines 41–46)
- Declaration: `Kourovka.«19.25».kourovka_19_25` (currently tagged `research open`)
- Informal statement: Let $G$ and $H$ be finite groups of the same order with
  $$\sum_{g \in G} \varphi(|g|) = \sum_{h \in H} \varphi(|h|).$$
  Suppose $G$ is simple. Is $H$ necessarily simple?

## Counterexample (Order 6048, Totient Sum 23984)
The answer is **no**. Take:
- $G = \operatorname{SU}(3, 3) \cong \operatorname{PSU}(3, 3)$ over $\mathbb{F}_9 = \mathbb{F}_3[i]$ ($i^2 = -1$):
  - $|G| = 6048 = 2^5 \cdot 3^3 \cdot 7$.
  - $G$ is a finite simple group (14 conjugacy classes of sizes
    $1, 56, 63, 63, 63, 378, 504, 504, 504, 672, 756, 756, 864, 864$; the only proper non-empty
    subset sums containing $1$ that divide $6048$ equal $3024$, which is impossible because an
    index-2 normal subgroup must contain all squares $g^2$, forcing at least
    $1 + 56 + 672 + 864 + 864 + 63 + 504 + 63 = 3087 > 3024$ elements).
  - $\sum_{g \in G} \varphi(|g|) = 23984$.
- $H = C_6 \times S_4 \times \operatorname{AGL}(1, 7) = C_6 \times S_4 \times (C_7 \rtimes C_6)$:
  - $|H| = 6 \cdot 24 \cdot 42 = 6048$.
  - $H$ is not simple ($\ker(\operatorname{fst} : H \to C_6)$ is a proper nontrivial normal subgroup of order $1008$).
  - $\sum_{h \in H} \varphi(|h|) = 23984$.

## Machine-Checked Proof
Formalized as a Tier-b disproof variant `OpenProofs.Statements.Kourovka19_25Neg.kourovka_19_25_false`
(`¬ type_of% Kourovka.«19.25».kourovka_19_25`), verified in `OpenProofs/Results/Kourovka/P19_25_false.lean`
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Suggested Upstream Update
Update `Kourovka.«19.25».kourovka_19_25` from `research open` to `research solved` (answered in the negative) or state the negation directly.
