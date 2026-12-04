import FormalConjectures.ErdosProblems.«198»
import OpenProofs.Results.Erdos.P198_erdos_198_variants_concrete

/-!
# `Erdos198.erdos_198`

Upstream: `Erdos198.erdos_198` (category research solved), `FormalConjectures/ErdosProblems/198.lean` line 76.
Proof idea: Immediate consequence of `OpenProofs.Erdos198.erdos_198.variants.concrete`, which gives
a Sidon set `A = {n ! + n | n}` intersecting every infinite arithmetic progression `Y`.
-/

open Function Set Nat
open Erdos198

namespace OpenProofs.Erdos198

theorem erdos_198 : ¬ (∀ A : Set ℕ, IsSidon A → (∃ Y, IsAPOfLength Y ⊤ ∧ Y ⊆ Aᶜ)) := by
  intro h
  obtain ⟨A, -, hSidon, hhit⟩ := OpenProofs.Erdos198.erdos_198.variants.concrete
  obtain ⟨Y, hY, hsub⟩ := h A hSidon
  obtain ⟨x, hxA, hxY⟩ := hhit Y hY
  exact hsub hxY hxA

end OpenProofs.Erdos198
