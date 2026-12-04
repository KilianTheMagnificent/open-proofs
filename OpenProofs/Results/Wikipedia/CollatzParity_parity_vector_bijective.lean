import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzParity

/-! Parity-vector bijection for the accelerated Collatz map (Terras 1976, Theorem 1.2; Lagarias 1985, Theorem B). -/

namespace OpenProofs.CollatzParity

theorem parity_vector_bijective (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    Function.Bijective
      (fun (a : Fin (2 ^ k)) (i : Fin k) =>
        (⟨T^[i.1] a.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2)) :=
  OpenProofs.Lib.CollatzParity.cp_parity_vector_bijective k

end OpenProofs.CollatzParity
