import FormalConjectures.OEIS.«400194»
import FormalConjectures.OEIS.«384222»
import OpenProofs.Results.OEIS.P384222_conjecture_formula

/-!
# `OeisA400194.conjecture`

Upstream: `OeisA400194.conjecture` (category research solved), `FormalConjectures/OEIS/400194.lean` line 85.
Proof idea: `OeisA400194.denseSublists n` is definitionally equal to `OeisA384222.denseSublists n`,
so `a n = (OeisA384222.row n).foldr max 0` and `b n = (OeisA384222.oddRow n).foldr max 0`. By the
verified theorem `OpenProofs.OeisA384222.conjecture_formula`,
`OeisA384222.row n = (OeisA384222.oddRow n).map ((padicValNat 2 n + 1) * ·)`, and multiplication by
a constant distributes over `List.foldr max 0`.
-/

open OeisA400194

namespace OpenProofs.OeisA400194

private lemma o400194_foldr_max_map_mul (c : ℕ) (l : List ℕ) :
    (l.map (c * ·)).foldr max 0 = c * l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.foldr_cons, ih, mul_max]

theorem conjecture (n : ℕ) (hn : 0 < n) : a n = (padicValNat 2 n + 1) * b n := by
  have hrow : OeisA384222.row n =
      (OeisA384222.oddRow n).map ((padicValNat 2 n + 1) * ·) :=
    OpenProofs.OeisA384222.conjecture_formula n hn
  change (OeisA384222.row n).foldr max 0 =
    (padicValNat 2 n + 1) * (OeisA384222.oddRow n).foldr max 0
  rw [hrow, o400194_foldr_max_map_mul]

end OpenProofs.OeisA400194
