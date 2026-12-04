import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzScout

/-! Exact same-step consecutive merging on eight residue classes mod `32` (density `1/4`). -/

namespace OpenProofs.CollatzScout

theorem a153330_consec_merge_quarter (k r : ℕ) (hk : 1 ≤ k)
    (hr : r ∈ ({2, 4, 5, 12, 18, 20, 22, 28} : Finset ℕ)) :
    let n := 32 * k + r
    (∃ t, CollatzConjecture.collatzStep^[t] n = CollatzConjecture.collatzStep^[t] (n + 1)) ∧
    ((∃ m, CollatzConjecture.collatzStep^[m] n = 1) ↔
      (∃ m, CollatzConjecture.collatzStep^[m] (n + 1) = 1)) ∧
    ((∃ m, CollatzConjecture.collatzStep^[m] n = 1) →
      sInf {m : ℕ | CollatzConjecture.collatzStep^[m] (n + 1) = 1} =
        sInf {m : ℕ | CollatzConjecture.collatzStep^[m] n = 1}) :=
  OpenProofs.Lib.CollatzScout.cs_a153330_consec_merge_quarter k r hk hr

end OpenProofs.CollatzScout
