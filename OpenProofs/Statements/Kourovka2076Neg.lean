import FormalConjectures.Kourovka.«20_76»

/-!
# Negation of `Kourovka.«20.76».kourovka_20_76` (Pyber's conjecture)

Upstream `Kourovka.«20.76».kourovka_20_76` asks whether every finite `p`-group in which all
abelian normal subgroups have order at most `p ^ k` has all abelian subgroups of order at most
`p ^ (2 * k)`. The statement below is its negation, written via `type_of%`.
-/

namespace OpenProofs.Statements.Kourovka2076Neg

/-- Disproof statement: `Kourovka.«20.76».kourovka_20_76` is false. -/
theorem kourovka_20_76_false :
    ¬ (type_of% Kourovka.«20.76».kourovka_20_76) := by
  sorry

end OpenProofs.Statements.Kourovka2076Neg
