import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Exact natural density `1 / 2 ^ k` of each `k`-step Collatz parity vector (Terras 1976; Lagarias 1985, section 2). -/

namespace OpenProofs.CollatzParity

theorem parity_vector_density (k : ℕ) (v : Fin k → Fin 2) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    {n : ℕ | ∀ i : Fin k, T^[i.1] n % 2 = (v i).1}.HasDensity (1 / 2 ^ k) :=
  OpenProofs.Lib.CollatzParity.cp_parity_vector_density k v

end OpenProofs.CollatzParity
