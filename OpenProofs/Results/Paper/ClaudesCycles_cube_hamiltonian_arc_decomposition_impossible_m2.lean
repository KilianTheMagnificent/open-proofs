import FormalConjectures.Paper.ClaudesCycles

/-! The binary cube has no decomposition into three directed Hamiltonian cycles.

A checked coordinate bijection identifies the vertices with Fin 8. Adjacency gives
three possible images of each vertex. Injectivity prunes the exhaustive case tree to
81 permutations. A Hamiltonian permutation has order eight; finite power identities
exclude 69 candidates, leaving twelve explicit directed Hamiltonian cycles.

For each choice of three remaining cycles, a checked shared-arc witness contradicts
unique ownership of every arc. Pair collisions prune most cases before the third
cycle is selected. Python generated the candidate tables and case tree; every
bijection, power identity, case split and collision is checked by Lean. -/

open ClaudesCycles Equiv
namespace OpenProofs.ClaudesCycles

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ccVertex : Fin 8 → Vertex 2 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

def ccNext (i : Fin 8) (b : Fin 3) : Fin 8 :=
  (![![1, 2, 4], ![0, 3, 5], ![3, 0, 6], ![2, 1, 7], ![5, 6, 0], ![4, 7, 1], ![7, 4, 2], ![6, 5, 3]]) i b

lemma ccVertexBijective : Function.Bijective ccVertex := by
  decide +kernel

noncomputable def ccEquiv : Fin 8 ≃ Vertex 2 := Equiv.ofBijective ccVertex ccVertexBijective

lemma ccBump (i : Fin 8) (b : Fin 3) :
    ccVertex (ccNext i b) = bumpAt b (ccVertex i) := by
  revert i b
  decide +kernel

noncomputable def ccPerm (σ : Equiv.Perm (Vertex 2)) : Equiv.Perm (Fin 8) :=
  ccEquiv.symm.permCongrHom σ

lemma ccPermNextIff (σ : Equiv.Perm (Vertex 2)) (i : Fin 8) (b : Fin 3) :
    ccPerm σ i = ccNext i b ↔ σ (ccEquiv i) = bumpAt b (ccEquiv i) := by
  change ccEquiv.symm (σ (ccEquiv i)) = ccNext i b ↔ _
  rw [Equiv.symm_apply_eq]
  change σ (ccEquiv i) = ccVertex (ccNext i b) ↔ _
  rw [ccBump]
  rfl

lemma ccPermNeighbors (σ : Equiv.Perm (Vertex 2))
    (hσ : IsDirectedHamiltonianCycle cubeAdj σ) (i : Fin 8) :
    ∃ b : Fin 3, ccPerm σ i = ccNext i b := by
  obtain ⟨b, hb⟩ := hσ.1 (ccEquiv i)
  exact ⟨b, (ccPermNextIff σ i b).mpr hb.symm⟩

lemma ccPermOrder (σ : Equiv.Perm (Vertex 2))
    (hσ : IsDirectedHamiltonianCycle cubeAdj σ) : orderOf (ccPerm σ) = 8 := by
  rw [ccPerm, MulEquiv.orderOf_eq, hσ.2.1.orderOf, hσ.2.2]
  norm_num [Vertex]


def ccCandidate0 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 2, 5, 4, 7, 6]
  invFun := ![1, 0, 3, 2, 5, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow0 : ccCandidate0 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate1 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 2, 5, 7, 4, 6]
  invFun := ![1, 0, 3, 2, 6, 4, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow1 : ccCandidate1 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate2 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 2, 6, 4, 7, 5]
  invFun := ![1, 0, 3, 2, 5, 7, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow2 : ccCandidate2 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate3 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 2, 6, 7, 4, 5]
  invFun := ![1, 0, 3, 2, 6, 7, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow3 : ccCandidate3 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate4 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 7, 5, 4, 2, 6]
  invFun := ![1, 0, 6, 2, 5, 4, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow4 : ccCandidate4 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate5 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 3, 7, 6, 4, 2, 5]
  invFun := ![1, 0, 6, 2, 5, 7, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow5 : ccCandidate5 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate6 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 6, 2, 5, 4, 7, 3]
  invFun := ![1, 0, 3, 7, 5, 4, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow6 : ccCandidate6 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate7 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 6, 2, 5, 7, 4, 3]
  invFun := ![1, 0, 3, 7, 6, 4, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow7 : ccCandidate7 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate8 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 6, 7, 5, 4, 2, 3]
  invFun := ![1, 0, 6, 7, 5, 4, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow8 : ccCandidate8 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate9 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 0, 2, 5, 4, 7, 6]
  invFun := ![2, 0, 3, 1, 5, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow9 : ccCandidate9 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate10 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 0, 2, 5, 7, 4, 6]
  invFun := ![2, 0, 3, 1, 6, 4, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow10 : ccCandidate10 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate11 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 0, 2, 6, 4, 7, 5]
  invFun := ![2, 0, 3, 1, 5, 7, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow11 : ccCandidate11 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate12 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 0, 2, 6, 7, 4, 5]
  invFun := ![2, 0, 3, 1, 6, 7, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow12 : ccCandidate12 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate13 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 0, 7, 5, 4, 2, 6]
  invFun := ![2, 0, 6, 1, 5, 4, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow13 : ccCandidate13 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate14 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 0, 7, 6, 4, 2, 5]
  invFun := ![2, 0, 6, 1, 5, 7, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate15 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 6, 2, 0, 4, 7, 5]
  invFun := ![4, 0, 3, 1, 5, 7, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate16 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 6, 2, 0, 7, 4, 5]
  invFun := ![4, 0, 3, 1, 6, 7, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow16 : ccCandidate16 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate17 : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 6, 7, 0, 4, 2, 5]
  invFun := ![4, 0, 6, 1, 5, 7, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow17 : ccCandidate17 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate18 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 3, 2, 0, 4, 7, 6]
  invFun := ![4, 0, 3, 2, 5, 1, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow18 : ccCandidate18 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate19 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 3, 2, 0, 7, 4, 6]
  invFun := ![4, 0, 3, 2, 6, 1, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow19 : ccCandidate19 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate20 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 3, 7, 0, 4, 2, 6]
  invFun := ![4, 0, 6, 2, 5, 1, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow20 : ccCandidate20 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate21 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 0, 2, 6, 4, 7, 3]
  invFun := ![2, 0, 3, 7, 5, 1, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate22 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 0, 2, 6, 7, 4, 3]
  invFun := ![2, 0, 3, 7, 6, 1, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow22 : ccCandidate22 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate23 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 0, 7, 6, 4, 2, 3]
  invFun := ![2, 0, 6, 7, 5, 1, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow23 : ccCandidate23 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate24 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 6, 2, 0, 4, 7, 3]
  invFun := ![4, 0, 3, 7, 5, 1, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow24 : ccCandidate24 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate25 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 6, 2, 0, 7, 4, 3]
  invFun := ![4, 0, 3, 7, 6, 1, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate26 : Equiv.Perm (Fin 8) where
  toFun := ![1, 5, 6, 7, 0, 4, 2, 3]
  invFun := ![4, 0, 6, 7, 5, 1, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow26 : ccCandidate26 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate27 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 3, 1, 5, 4, 7, 6]
  invFun := ![1, 3, 0, 2, 5, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow27 : ccCandidate27 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate28 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 3, 1, 5, 7, 4, 6]
  invFun := ![1, 3, 0, 2, 6, 4, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow28 : ccCandidate28 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate29 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 3, 1, 6, 4, 7, 5]
  invFun := ![1, 3, 0, 2, 5, 7, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow29 : ccCandidate29 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate30 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 3, 1, 6, 7, 4, 5]
  invFun := ![1, 3, 0, 2, 6, 7, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow30 : ccCandidate30 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate31 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 3, 7, 5, 1, 4, 6]
  invFun := ![1, 5, 0, 2, 6, 4, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate32 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 3, 7, 6, 1, 4, 5]
  invFun := ![1, 5, 0, 2, 6, 7, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow32 : ccCandidate32 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate33 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 6, 1, 5, 4, 7, 3]
  invFun := ![1, 3, 0, 7, 5, 4, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow33 : ccCandidate33 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate34 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 6, 1, 5, 7, 4, 3]
  invFun := ![1, 3, 0, 7, 6, 4, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate35 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 6, 7, 5, 1, 4, 3]
  invFun := ![1, 5, 0, 7, 6, 4, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow35 : ccCandidate35 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate36 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 0, 1, 5, 4, 7, 6]
  invFun := ![2, 3, 0, 1, 5, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow36 : ccCandidate36 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate37 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 0, 1, 5, 7, 4, 6]
  invFun := ![2, 3, 0, 1, 6, 4, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow37 : ccCandidate37 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate38 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 0, 1, 6, 4, 7, 5]
  invFun := ![2, 3, 0, 1, 5, 7, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow38 : ccCandidate38 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate39 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 0, 1, 6, 7, 4, 5]
  invFun := ![2, 3, 0, 1, 6, 7, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow39 : ccCandidate39 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate40 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 0, 7, 5, 1, 4, 6]
  invFun := ![2, 5, 0, 1, 6, 4, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow40 : ccCandidate40 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate41 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 0, 7, 6, 1, 4, 5]
  invFun := ![2, 5, 0, 1, 6, 7, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow41 : ccCandidate41 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate42 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 6, 1, 0, 4, 7, 5]
  invFun := ![4, 3, 0, 1, 5, 7, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow42 : ccCandidate42 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate43 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 6, 1, 0, 7, 4, 5]
  invFun := ![4, 3, 0, 1, 6, 7, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow43 : ccCandidate43 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate44 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 6, 7, 0, 1, 4, 5]
  invFun := ![4, 5, 0, 1, 6, 7, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow44 : ccCandidate44 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate45 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 3, 1, 0, 4, 7, 6]
  invFun := ![4, 3, 0, 2, 5, 1, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow45 : ccCandidate45 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate46 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 3, 1, 0, 7, 4, 6]
  invFun := ![4, 3, 0, 2, 6, 1, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate47 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 3, 7, 0, 1, 4, 6]
  invFun := ![4, 5, 0, 2, 6, 1, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow47 : ccCandidate47 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate48 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 0, 1, 6, 4, 7, 3]
  invFun := ![2, 3, 0, 7, 5, 1, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow48 : ccCandidate48 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate49 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 0, 1, 6, 7, 4, 3]
  invFun := ![2, 3, 0, 7, 6, 1, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow49 : ccCandidate49 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate50 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 0, 7, 6, 1, 4, 3]
  invFun := ![2, 5, 0, 7, 6, 1, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow50 : ccCandidate50 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate51 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 6, 1, 0, 4, 7, 3]
  invFun := ![4, 3, 0, 7, 5, 1, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate52 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 6, 1, 0, 7, 4, 3]
  invFun := ![4, 3, 0, 7, 6, 1, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow52 : ccCandidate52 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate53 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 6, 7, 0, 1, 4, 3]
  invFun := ![4, 5, 0, 7, 6, 1, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow53 : ccCandidate53 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate54 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 3, 2, 5, 1, 7, 6]
  invFun := ![1, 5, 3, 2, 0, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow54 : ccCandidate54 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate55 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 3, 2, 6, 1, 7, 5]
  invFun := ![1, 5, 3, 2, 0, 7, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow55 : ccCandidate55 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate56 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 3, 1, 5, 7, 2, 6]
  invFun := ![1, 3, 6, 2, 0, 4, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate57 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 3, 1, 6, 7, 2, 5]
  invFun := ![1, 3, 6, 2, 0, 7, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow57 : ccCandidate57 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate58 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 3, 7, 5, 1, 2, 6]
  invFun := ![1, 5, 6, 2, 0, 4, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow58 : ccCandidate58 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate59 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 3, 7, 6, 1, 2, 5]
  invFun := ![1, 5, 6, 2, 0, 7, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate60 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 6, 2, 5, 1, 7, 3]
  invFun := ![1, 5, 3, 7, 0, 4, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow60 : ccCandidate60 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate61 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 6, 1, 5, 7, 2, 3]
  invFun := ![1, 3, 6, 7, 0, 4, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow61 : ccCandidate61 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate62 : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 6, 7, 5, 1, 2, 3]
  invFun := ![1, 5, 6, 7, 0, 4, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow62 : ccCandidate62 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate63 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 0, 2, 5, 1, 7, 6]
  invFun := ![2, 5, 3, 1, 0, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow63 : ccCandidate63 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate64 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 0, 2, 6, 1, 7, 5]
  invFun := ![2, 5, 3, 1, 0, 7, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate65 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 0, 1, 5, 7, 2, 6]
  invFun := ![2, 3, 6, 1, 0, 4, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow65 : ccCandidate65 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate66 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 0, 1, 6, 7, 2, 5]
  invFun := ![2, 3, 6, 1, 0, 7, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow66 : ccCandidate66 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate67 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 0, 7, 5, 1, 2, 6]
  invFun := ![2, 5, 6, 1, 0, 4, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def ccCandidate68 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 0, 7, 6, 1, 2, 5]
  invFun := ![2, 5, 6, 1, 0, 7, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow68 : ccCandidate68 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate69 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 6, 2, 0, 1, 7, 5]
  invFun := ![4, 5, 3, 1, 0, 7, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow69 : ccCandidate69 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate70 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 6, 1, 0, 7, 2, 5]
  invFun := ![4, 3, 6, 1, 0, 7, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow70 : ccCandidate70 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate71 : Equiv.Perm (Fin 8) where
  toFun := ![4, 3, 6, 7, 0, 1, 2, 5]
  invFun := ![4, 5, 6, 1, 0, 7, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow71 : ccCandidate71 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate72 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 3, 2, 0, 1, 7, 6]
  invFun := ![4, 5, 3, 2, 0, 1, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow72 : ccCandidate72 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate73 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 3, 1, 0, 7, 2, 6]
  invFun := ![4, 3, 6, 2, 0, 1, 7, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow73 : ccCandidate73 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate74 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 3, 7, 0, 1, 2, 6]
  invFun := ![4, 5, 6, 2, 0, 1, 7, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow74 : ccCandidate74 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate75 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 0, 2, 6, 1, 7, 3]
  invFun := ![2, 5, 3, 7, 0, 1, 4, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow75 : ccCandidate75 ^ 6 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate76 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 0, 1, 6, 7, 2, 3]
  invFun := ![2, 3, 6, 7, 0, 1, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow76 : ccCandidate76 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate77 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 0, 7, 6, 1, 2, 3]
  invFun := ![2, 5, 6, 7, 0, 1, 4, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow77 : ccCandidate77 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate78 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 6, 2, 0, 1, 7, 3]
  invFun := ![4, 5, 3, 7, 0, 1, 2, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow78 : ccCandidate78 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate79 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 6, 1, 0, 7, 2, 3]
  invFun := ![4, 3, 6, 7, 0, 1, 2, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow79 : ccCandidate79 ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

def ccCandidate80 : Equiv.Perm (Fin 8) where
  toFun := ![4, 5, 6, 7, 0, 1, 2, 3]
  invFun := ![4, 5, 6, 7, 0, 1, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma ccCandidatePow80 : ccCandidate80 ^ 2 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

lemma ccClassify (σ : Equiv.Perm (Fin 8))
    (hn : ∀ i : Fin 8, ∃ b : Fin 3, σ i = ccNext i b) (ho : orderOf σ = 8) :
    σ = ccCandidate14 ∨
    σ = ccCandidate15 ∨
    σ = ccCandidate21 ∨
    σ = ccCandidate25 ∨
    σ = ccCandidate31 ∨
    σ = ccCandidate34 ∨
    σ = ccCandidate46 ∨
    σ = ccCandidate51 ∨
    σ = ccCandidate56 ∨
    σ = ccCandidate59 ∨
    σ = ccCandidate64 ∨
    σ = ccCandidate67 := by
  obtain ⟨b0, h0⟩ := hn 0
  fin_cases b0
  · change σ 0 = 1 at h0
    obtain ⟨b1, h1⟩ := hn 1
    fin_cases b1
    · change σ 1 = 0 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate0 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow0)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate1 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow1)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate2 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow2)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate3 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow3)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 1 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate4 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow4)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate5 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow5)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
      · change σ 2 = 0 at h2
        have hc := σ.injective (h2.trans h1.symm)
        exact False.elim ((by decide : (2 : Fin 8) ≠ 1) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate6 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow6)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate7 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow7)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 1 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate8 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow8)
                  rw [← he, ho] at hd
                  norm_num at hd
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
    · change σ 1 = 3 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        have hc := σ.injective (h2.trans h1.symm)
        exact False.elim ((by decide : (2 : Fin 8) ≠ 1) hc)
      · change σ 2 = 0 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate9 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow9)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate10 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow10)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate11 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow11)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate12 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow12)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 1 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate13 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow13)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate14 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inl he
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate15 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inl he)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate16 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow16)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate17 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow17)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
    · change σ 1 = 5 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate18 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow18)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate19 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow19)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate20 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow20)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
      · change σ 2 = 0 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate21 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inl he))
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate22 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow22)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 1 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate23 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow23)
                  rw [← he, ho] at hd
                  norm_num at hd
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate24 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow24)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate25 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inl he)))
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate26 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow26)
                  rw [← he, ho] at hd
                  norm_num at hd
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
  · change σ 0 = 2 at h0
    obtain ⟨b1, h1⟩ := hn 1
    fin_cases b1
    · change σ 1 = 0 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate27 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow27)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate28 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow28)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate29 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow29)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate30 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow30)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate31 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate32 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow32)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
      · change σ 2 = 0 at h2
        have hc := σ.injective (h2.trans h1.symm)
        exact False.elim ((by decide : (2 : Fin 8) ≠ 1) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate33 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow33)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate34 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate35 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow35)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
    · change σ 1 = 3 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        have hc := σ.injective (h2.trans h1.symm)
        exact False.elim ((by decide : (2 : Fin 8) ≠ 1) hc)
      · change σ 2 = 0 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate36 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow36)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate37 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow37)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate38 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow38)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate39 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow39)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate40 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow40)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate41 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow41)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate42 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow42)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate43 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow43)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate44 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow44)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
    · change σ 1 = 5 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate45 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow45)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate46 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate47 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow47)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
      · change σ 2 = 0 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate48 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow48)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate49 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow49)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate50 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow50)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          have hc := σ.injective (h3.trans h0.symm)
          exact False.elim ((by decide : (3 : Fin 8) ≠ 0) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate51 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate52 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow52)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate53 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow53)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
  · change σ 0 = 4 at h0
    obtain ⟨b1, h1⟩ := hn 1
    fin_cases b1
    · change σ 1 = 0 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate54 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow54)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate55 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow55)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate56 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))))
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate57 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow57)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate58 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow58)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate59 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))))
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
      · change σ 2 = 0 at h2
        have hc := σ.injective (h2.trans h1.symm)
        exact False.elim ((by decide : (2 : Fin 8) ≠ 1) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate60 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow60)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate61 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow61)
                  rw [← he, ho] at hd
                  norm_num at hd
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate62 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow62)
                  rw [← he, ho] at hd
                  norm_num at hd
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
    · change σ 1 = 3 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        have hc := σ.injective (h2.trans h1.symm)
        exact False.elim ((by decide : (2 : Fin 8) ≠ 1) hc)
      · change σ 2 = 0 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate63 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow63)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate64 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))))))
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate65 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow65)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate66 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow66)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate67 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (he)))))))))))
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate68 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow68)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate69 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow69)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate70 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow70)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have he : σ = ccCandidate71 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow71)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
    · change σ 1 = 5 at h1
      obtain ⟨b2, h2⟩ := hn 2
      fin_cases b2
      · change σ 2 = 3 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate72 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow72)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate73 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow73)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have he : σ = ccCandidate74 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow74)
                  rw [← he, ho] at hd
                  norm_num at hd
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
      · change σ 2 = 0 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate75 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow75)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate76 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow76)
                  rw [← he, ho] at hd
                  norm_num at hd
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h4.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 4) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate77 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow77)
                  rw [← he, ho] at hd
                  norm_num at hd
          · change σ 4 = 0 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
      · change σ 2 = 6 at h2
        obtain ⟨b3, h3⟩ := hn 3
        fin_cases b3
        · change σ 3 = 2 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate78 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow78)
                  rw [← he, ho] at hd
                  norm_num at hd
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
        · change σ 3 = 1 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h5.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 5) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate79 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow79)
                  rw [← he, ho] at hd
                  norm_num at hd
            · change σ 5 = 1 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
        · change σ 3 = 7 at h3
          obtain ⟨b4, h4⟩ := hn 4
          fin_cases b4
          · change σ 4 = 5 at h4
            have hc := σ.injective (h4.trans h1.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 1) hc)
          · change σ 4 = 6 at h4
            have hc := σ.injective (h4.trans h2.symm)
            exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hc)
          · change σ 4 = 0 at h4
            obtain ⟨b5, h5⟩ := hn 5
            fin_cases b5
            · change σ 5 = 4 at h5
              have hc := σ.injective (h5.trans h0.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 0) hc)
            · change σ 5 = 7 at h5
              have hc := σ.injective (h5.trans h3.symm)
              exact False.elim ((by decide : (5 : Fin 8) ≠ 3) hc)
            · change σ 5 = 1 at h5
              obtain ⟨b6, h6⟩ := hn 6
              fin_cases b6
              · change σ 6 = 7 at h6
                have hc := σ.injective (h6.trans h3.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 3) hc)
              · change σ 6 = 4 at h6
                have hc := σ.injective (h6.trans h0.symm)
                exact False.elim ((by decide : (6 : Fin 8) ≠ 0) hc)
              · change σ 6 = 2 at h6
                obtain ⟨b7, h7⟩ := hn 7
                fin_cases b7
                · change σ 7 = 6 at h7
                  have hc := σ.injective (h7.trans h2.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hc)
                · change σ 7 = 5 at h7
                  have hc := σ.injective (h7.trans h1.symm)
                  exact False.elim ((by decide : (7 : Fin 8) ≠ 1) hc)
                · change σ 7 = 3 at h7
                  have he : σ = ccCandidate80 := by
                    apply Equiv.ext
                    intro i
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd := orderOf_dvd_of_pow_eq_one (ccCandidatePow80)
                  rw [← he, ho] at hd
                  norm_num at hd


def ccHamiltonian : Fin 12 → Equiv.Perm (Fin 8) :=
  ![ccCandidate14, ccCandidate15, ccCandidate21, ccCandidate25, ccCandidate31, ccCandidate34, ccCandidate46, ccCandidate51, ccCandidate56, ccCandidate59, ccCandidate64, ccCandidate67]

lemma ccHasIndex (σ : Equiv.Perm (Fin 8))
    (hn : ∀ i : Fin 8, ∃ b : Fin 3, σ i = ccNext i b) (ho : orderOf σ = 8) :
    ∃ i : Fin 12, σ = ccHamiltonian i := by
  rcases ccClassify σ hn ho with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩
  · exact ⟨6, h⟩
  · exact ⟨7, h⟩
  · exact ⟨8, h⟩
  · exact ⟨9, h⟩
  · exact ⟨10, h⟩
  · exact ⟨11, h⟩

def ccTriplet (i j k : Fin 12) : Fin 3 → Equiv.Perm (Fin 8) :=
  ![ccHamiltonian i, ccHamiltonian j, ccHamiltonian k]

lemma ccNoCoverOfCollision (σ : Fin 3 → Equiv.Perm (Fin 8))
    (v : Fin 8) (b : Fin 3) (c d : Fin 3) (hne : c ≠ d)
    (hc : σ c v = ccNext v b) (hd : σ d v = ccNext v b) :
    ¬ ∀ v : Fin 8, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = ccNext v b := by
  intro h
  exact hne ((h v b).unique hc hd)

lemma ccNoTriple (i j k : Fin 12) :
    ¬ ∀ v : Fin 8, ∀ b : Fin 3, ∃! c : Fin 3,
      ccTriplet i j k c v = ccNext v b := by
  fin_cases i
  · fin_cases j
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 2 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 5 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 6 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 4 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 2 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 7 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 7 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 4 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 1 0 1 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 6 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 5 1 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 3 2 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 6 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 5 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 2 0 1 (by decide) rfl rfl
  · fin_cases j
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 0 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 7 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 1 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 0 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 4 0 0 1 (by decide) rfl rfl
  · fin_cases j
    · fin_cases k
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 0 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 4 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 1 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 0 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 7 0 0 1 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 5 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 1 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 5 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 6 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 5 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 1 2 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 6 2 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 6 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 6 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 5 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 3 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 7 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 4 1 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 5 2 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 5 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 6 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 6 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
  · fin_cases j
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 1 1 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 2 1 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 0 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 3 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 4 0 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 7 0 0 1 (by decide) rfl rfl
    · fin_cases k
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 2 1 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 1 2 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 3 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 4 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 7 0 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 1 1 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
      · exact ccNoCoverOfCollision _ 0 2 0 2 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl
    · exact ccNoCoverOfCollision _ 0 2 0 1 (by decide) rfl rfl

theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  rintro ⟨σ, hcyc, hcover⟩
  obtain ⟨i, hi⟩ := ccHasIndex (ccPerm (σ 0)) (ccPermNeighbors _ (hcyc 0))
    (ccPermOrder _ (hcyc 0))
  obtain ⟨j, hj⟩ := ccHasIndex (ccPerm (σ 1)) (ccPermNeighbors _ (hcyc 1))
    (ccPermOrder _ (hcyc 1))
  obtain ⟨k, hk⟩ := ccHasIndex (ccPerm (σ 2)) (ccPermNeighbors _ (hcyc 2))
    (ccPermOrder _ (hcyc 2))
  have ht : (fun c => ccPerm (σ c)) = ccTriplet i j k := by
    funext c
    fin_cases c
    · exact hi
    · exact hj
    · exact hk
  apply ccNoTriple i j k
  intro v b
  rw [← ht]
  exact (existsUnique_congr fun c => ccPermNextIff (σ c) v b).mpr
    (hcover (ccEquiv v) b)

end OpenProofs.ClaudesCycles
