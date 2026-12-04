### Describe the issue

> **Upstream status:** Already tracked upstream in [`google-deepmind/formal-conjectures#8549`](https://github.com/google-deepmind/formal-conjectures/issues/8549) (audit of definitions whose types depend on `sorryAx`). Kept as a local note; do not open a duplicate issue.

Two upstream problem files (at pinned commit `96343ee`) place a `sorry`-backed theorem inside a **definition** or global **typeclass instance** that appears in the elaborated types of downstream open-problem statements. As a result, any external proof of those statements — even one containing zero `sorry`s itself — necessarily depends on `sorryAx` via the statement's own type and fails axiom verification (`#print axioms`).

We also note a separate unprovability issue in `FormalConjectures/ErdosProblems/501.lean`.

---

#### 1. `Erdos1055`: `def p` calls `Nat.find (exists_p r)` where `exists_p` is `sorry`

In [`FormalConjectures/ErdosProblems/1055.lean`](https://github.com/google-deepmind/formal-conjectures/blob/96343eeb5990ff13735e728cd0195eff0156a3bb/FormalConjectures/ErdosProblems/1055.lean#L53-L92):

```lean
@[category textbook, AMS 11]
theorem exists_p (r : ℕ+) : ∃ p, p.Prime ∧ IsOfClass r p := by
  sorry

noncomputable def p (r : ℕ+) : ℕ :=
  open scoped Classical in
  Nat.find (exists_p r)
```

Both `erdos_1055.variants.erdos_limit` (lines 80–82) and `erdos_1055.variants.selfridge_limit` (lines 90–92) reference `Erdos1055.p`. Because `p` passes `exists_p r` into `Nat.find`, `sorryAx` is baked into `Erdos1055.p` and into both theorem types.

**Suggested fix:** Define `p` without requiring a proof of `exists_p`, e.g. via `sInf` on `ℕ`:
```lean
noncomputable def p (r : ℕ+) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ IsOfClass r q}
```
(completely `sorry`-free and equal to `Nat.find (exists_p r)` once `exists_p r` holds), or prove `exists_p` directly in `1055.lean`.

---

#### 2. `HartshorneConjecture`: global `instance : HasFiniteCoproducts S.VectorBundles` is `sorry`

In [`FormalConjectures/Paper/HartshorneConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/96343eeb5990ff13735e728cd0195eff0156a3bb/FormalConjectures/Paper/HartshorneConjecture.lean#L58-L89):

```lean
@[category API, AMS 14]
theorem hasFiniteCoproductsVectorBundles : HasFiniteCoproducts S.VectorBundles := by
  sorry

instance : HasFiniteCoproducts S.VectorBundles :=
  hasFiniteCoproductsVectorBundles S
```

`VectorBundles.Splitting` (lines 69–72) uses `∐ components`, whose elaboration synthesizes this `sorry`-backed global `HasFiniteCoproducts` instance. Consequently, `AlgebraicGeometry.Scheme.harthshorne_conjecture` (lines 85–89; note also the spelling `harthshorne_conjecture`) carries `sorryAx` inside its type.

**Suggested fix:** Fill in the proof of `hasFiniteCoproductsVectorBundles` upstream (a clean `sorry`-free Lean 4 proof already passes in [KilianTheMagnificent/open-proofs](https://github.com/KilianTheMagnificent/open-proofs) under standard axioms only), or express `VectorBundles.Splitting` using `Limits.IsColimit` on a `Cofan` rather than a `sorry`-backed global instance.

---

#### 3. Separate note: `Erdos501.erdos_501` is unprovable in ZFC / Lean

In [`FormalConjectures/ErdosProblems/501.lean`](https://github.com/google-deepmind/formal-conjectures/blob/96343eeb5990ff13735e728cd0195eff0156a3bb/FormalConjectures/ErdosProblems/501.lean#L70-L76), `erdos_501` is stated unconditionally in the affirmative, while `erdos_501.variants.hechler_CH` (lines 96–108 of the same file) records Hechler's 1972 theorem [He72] that CH (`ℵ₁ = 𝔠`) implies `¬ erdos_501`. Because CH is consistent with ZFC and Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), the bare statement `erdos_501` is **unprovable** in Lean/ZFC (at best its negation could be proved in ZFC, or it is independent of ZFC).

### Additional context

AI disclosure: AI agents inspected `FormalConjectures/ErdosProblems/1055.lean`, `FormalConjectures/Paper/HartshorneConjecture.lean`, and `FormalConjectures/ErdosProblems/501.lean` at pinned commit `96343eeb5990ff13735e728cd0195eff0156a3bb`.

### Choose either option
- [ ] I plan on working on this issue
- [x] This issue is up for grabs: I would like to see this misformalization fixed by somebody else
