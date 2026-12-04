### Describe the misformalization

In [`FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean`](https://github.com/google-deepmind/formal-conjectures/blob/96343eeb5990ff13735e728cd0195eff0156a3bb/FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean#L35-L54) (pinned at `96343ee`), WOWII Conjecture 133 is stated as:

```lean
theorem conjecture133 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  sorry
```

In the original *Written on the Wall II* (Graffiti.pc) Conjecture 133 by E. DeLaViña, the average neighbourhood independence number $l(G) = \mathrm{avg}_v\, l(v)$ carries a **floor**:
$$\operatorname{path}(G) \ge \operatorname{rad}(G) + \lfloor \mathrm{avg}_v\, l(v) \rfloor^{cC_4(G)}.$$

In `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean` (lines 48–53), `l G` is defined as the exact real-valued average `(∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)`. Omitting `⌊·⌋` around `l G` makes the formalized statement **strictly stronger** than the original Graffiti.pc / WOWII conjecture on every $C_4$-free connected graph ($cC_4(G) = 1$) whose average neighbourhood independence number $l(G)$ is non-integer (and the docstring at lines 39–40 drops the floor brackets as well). Equality already holds on $C_5$ ($\operatorname{rad} = 2, l = 2, \operatorname{path} = 4$) and the Petersen graph ($\operatorname{rad} = 2, l = 3, \operatorname{path} = 5$), so dropping the floor removes the rounding margin right at the boundary.

### Suggested fix

Restore the floor around `l G` in both the docstring and the theorem statement:

```lean
theorem conjecture133 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  sorry
```
(Equivalently `(Nat.floor (l G) : ℝ)` since `0 ≤ l G`.)

### Additional context

AI disclosure: AI agents inspected `FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean` at pinned commit `96343eeb5990ff13735e728cd0195eff0156a3bb`.

### Choose either option
- [ ] I plan on working on this issue
- [x] This issue is up for grabs: I would like to see this misformalization fixed by somebody else
