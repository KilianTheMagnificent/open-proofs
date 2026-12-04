import FormalConjectures.OEIS.«113252»

/-!
# `OeisA113252.conjecture`

Upstream: `OeisA113252.conjecture` (category research solved), `FormalConjectures/OEIS/113252.lean` line 70.
Proof idea: Define the integer square-root sequence `rootSeq` via `Nat.rec` on pairs by
`rootSeq 0 = 2`, `rootSeq 1 = 28`, and `rootSeq (n + 2) = -4 * rootSeq (n + 1) - 36 * rootSeq n`.
Both `n ↦ rootSeq n * rootSeq n` and `n ↦ a (2 * n + 1)` satisfy the same third-order linear
recurrence `u (n + 3) = -20 * u (n + 2) + 720 * u (n + 1) + 46656 * u n` (for `rootSeq n ^ 2` by
polynomial expansion, and for `a` by taking the linear combination with coefficients `1`, `-4`, `36`
of three consecutive shifts of its fourth-order recurrence). Checking `n = 0, 1, 2` and inducting
over consecutive triples establishes `a (2 * n + 1) = rootSeq n * rootSeq n` for all `n`.
-/

open OeisA113252

namespace OpenProofs.OeisA113252

private def rootPair : ℕ → ℤ × ℤ :=
  Nat.rec (2, 28) (fun _ p => (p.2, -4 * p.2 - 36 * p.1))

private def rootSeq (n : ℕ) : ℤ :=
  (rootPair n).1

private lemma rootSeq_rec (n : ℕ) :
    rootSeq (n + 2) = -4 * rootSeq (n + 1) - 36 * rootSeq n := rfl

private lemma rootSeq_sq_rec (n : ℕ) :
    rootSeq (n + 3) * rootSeq (n + 3) =
      -20 * (rootSeq (n + 2) * rootSeq (n + 2)) +
        720 * (rootSeq (n + 1) * rootSeq (n + 1)) +
        46656 * (rootSeq n * rootSeq n) := by
  have h2 : rootSeq (n + 2) = -4 * rootSeq (n + 1) - 36 * rootSeq n := rootSeq_rec n
  have h3 : rootSeq (n + 3) = -4 * rootSeq (n + 2) - 36 * rootSeq (n + 1) := rootSeq_rec (n + 1)
  rw [h3, h2]
  ring

private lemma a_step4 (k : ℕ) :
    a (k + 4) = -4 * a (k + 3) + 144 * a (k + 1) + 1296 * a k := rfl

private lemma a_step6 (k : ℕ) :
    a (k + 6) = -20 * a (k + 4) + 720 * a (k + 2) + 46656 * a k := by
  have h0 := a_step4 k
  have h1 := a_step4 (k + 1)
  have h2 := a_step4 (k + 2)
  linarith

private lemma a_odd_eq_rootSeq_sq_triple (n : ℕ) :
    a (2 * n + 1) = rootSeq n * rootSeq n ∧
      a (2 * (n + 1) + 1) = rootSeq (n + 1) * rootSeq (n + 1) ∧
      a (2 * (n + 2) + 1) = rootSeq (n + 2) * rootSeq (n + 2) := by
  induction n with
  | zero =>
    have h1 : a 1 = 4 := rfl
    have h2 : a 2 = 92 := rfl
    have h3 : a 3 = 784 := rfl
    have h4 : a 4 = -3856 := rfl
    have h5 : a 5 = 33856 := by
      have hs := a_step4 1
      linarith
    have hb0 : rootSeq 0 = 2 := rfl
    have hb1 : rootSeq 1 = 28 := rfl
    have hb2 : rootSeq 2 = -184 := rfl
    refine ⟨?_, ?_, ?_⟩
    · change a 1 = rootSeq 0 * rootSeq 0
      rw [h1, hb0]
      norm_num
    · change a 3 = rootSeq 1 * rootSeq 1
      rw [h3, hb1]
      norm_num
    · change a 5 = rootSeq 2 * rootSeq 2
      rw [h5, hb2]
      norm_num
  | succ m ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    refine ⟨ih1, ih2, ?_⟩
    have ha : a (2 * (m + 3) + 1) =
        -20 * a (2 * (m + 2) + 1) + 720 * a (2 * (m + 1) + 1) + 46656 * a (2 * m + 1) := by
      have h := a_step6 (2 * m + 1)
      have e1 : 2 * (m + 3) + 1 = (2 * m + 1) + 6 := by omega
      have e2 : 2 * (m + 2) + 1 = (2 * m + 1) + 4 := by omega
      have e3 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [e1, e2, e3]
      exact h
    have hb := rootSeq_sq_rec m
    linarith

theorem conjecture : ∀ n : ℕ, IsSquare (a (2 * n + 1)) := by
  intro n
  exact ⟨rootSeq n, (a_odd_eq_rootSeq_sq_triple n).1⟩

end OpenProofs.OeisA113252
