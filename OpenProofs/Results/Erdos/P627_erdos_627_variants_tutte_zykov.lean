import FormalConjectures.ErdosProblems.«627»

/-!
# `Erdos627.erdos_627.variants.tutte_zykov`

Upstream: `Erdos627.erdos_627.variants.tutte_zykov` (category research solved), `FormalConjectures/ErdosProblems/627.lean` line 146.
Proof idea: Construct Mycielski's triangle-free graphs by induction on `k ≥ 2`, starting from
`K₂ = (⊤ : SimpleGraph (Fin 2))` (`ω = 2`, `χ = 2`). Given a graph `G` on `Fin n`, form its
Mycielskian `erdos627_mycielski G` on `Fin (2 * n + 1)` consisting of original vertices `0..n-1`,
shadow vertices `n..2n-1`, and an apex `2n` adjacent to every shadow vertex, with shadow `u + n`
adjacent to original `v` iff `G.Adj u v`. Because the shadow is independent, no triangle contains
the apex, and the projection `x ↦ x mod n` maps `M - {apex}` homomorphically into `G`, so
triangle-freeness is preserved and `G`'s `k`-coloring extends to a `(k + 1)`-coloring of `M`
(giving the apex color `k`). Conversely, from any `(k + 1)`-coloring `C` of `M`, recoloring each
original vertex `u` that shares the apex's color `c` to `C (u + n) ≠ c` produces a proper
`k`-coloring of `G`. Thus `cliqueNum = 2` and `chromaticNumber = k` for every `k ≥ 2`.
-/

open Filter SimpleGraph
open scoped Topology Asymptotics
open Erdos627

namespace OpenProofs.Erdos627

private def erdos627_mycielskiAdj {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : Fin (2 * n + 1)) : Prop :=
  (∃ (hx : x.val < n) (hy : y.val < n), G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) ∨
  (∃ (hx : x.val < n) (hy : n ≤ y.val ∧ y.val < 2 * n),
    G.Adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩) ∨
  (∃ (hx : n ≤ x.val ∧ x.val < 2 * n) (hy : y.val < n),
    G.Adj ⟨x.val - n, by omega⟩ ⟨y.val, hy⟩) ∨
  (x.val = 2 * n ∧ n ≤ y.val ∧ y.val < 2 * n) ∨
  (y.val = 2 * n ∧ n ≤ x.val ∧ x.val < 2 * n)

private def erdos627_mycielski {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (2 * n + 1)) where
  Adj := erdos627_mycielskiAdj G
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩ | h | h
    · exact Or.inl ⟨hy, hx, hadj.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, hadj.symm⟩))
    · exact Or.inr (Or.inl ⟨hy, hx, hadj.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, hadj⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · exact G.ne_of_adj hadj rfl
    · omega
    · omega
    · omega
    · omega⟩

private def erdos627_mycielskiProj {n : ℕ} (x : Fin (2 * n + 1)) (hx : x.val < 2 * n) : Fin n :=
  if h : x.val < n then ⟨x.val, h⟩ else ⟨x.val - n, by omega⟩

private lemma erdos627_mycielskiProj_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin (2 * n + 1)} (hx : x.val < 2 * n) (hy : y.val < 2 * n)
    (hxy : (erdos627_mycielski G).Adj x y) :
    G.Adj (erdos627_mycielskiProj x hx) (erdos627_mycielskiProj y hy) := by
  unfold erdos627_mycielskiProj
  rcases hxy with ⟨hx1, hy1, hadj⟩ | ⟨hx1, hy1, hadj⟩ | ⟨hx1, hy1, hadj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · simp only [dif_pos hx1, dif_pos hy1]; exact hadj
  · simp only [dif_pos hx1, dif_neg (show ¬ y.val < n by omega)]; exact hadj
  · simp only [dif_neg (show ¬ x.val < n by omega), dif_pos hy1]; exact hadj
  · omega
  · omega

private lemma erdos627_mycielski_adj_of_apex {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin (2 * n + 1)} (hx : x.val = 2 * n) (hxy : (erdos627_mycielski G).Adj x y) :
    n ≤ y.val ∧ y.val < 2 * n := by
  rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨⟨_, h1⟩, _⟩ | ⟨_, hy⟩ | ⟨hy, _, h1⟩ <;> omega

private lemma erdos627_mycielski_not_adj_shad {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin (2 * n + 1)} (hx : n ≤ x.val ∧ x.val < 2 * n) (hy : n ≤ y.val ∧ y.val < 2 * n) :
    ¬ (erdos627_mycielski G).Adj x y := by
  intro hxy
  rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma erdos627_mycielski_triangleFree {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    ∀ x y z : Fin (2 * n + 1),
      (erdos627_mycielski G).Adj x y → (erdos627_mycielski G).Adj y z →
        ¬ (erdos627_mycielski G).Adj x z := by
  intro x y z hxy hyz hxz
  have hx : x.val < 2 * n := by
    by_contra h
    have hx_eq : x.val = 2 * n := by omega
    exact erdos627_mycielski_not_adj_shad
      (erdos627_mycielski_adj_of_apex hx_eq hxy)
      (erdos627_mycielski_adj_of_apex hx_eq hxz) hyz
  have hy : y.val < 2 * n := by
    by_contra h
    have hy_eq : y.val = 2 * n := by omega
    exact erdos627_mycielski_not_adj_shad
      (erdos627_mycielski_adj_of_apex hy_eq hxy.symm)
      (erdos627_mycielski_adj_of_apex hy_eq hyz) hxz
  have hz : z.val < 2 * n := by
    by_contra h
    have hz_eq : z.val = 2 * n := by omega
    exact erdos627_mycielski_not_adj_shad
      (erdos627_mycielski_adj_of_apex hz_eq hxz.symm)
      (erdos627_mycielski_adj_of_apex hz_eq hyz.symm) hxy
  exact htf _ _ _
    (erdos627_mycielskiProj_adj hx hy hxy)
    (erdos627_mycielskiProj_adj hy hz hyz)
    (erdos627_mycielskiProj_adj hx hz hxz)

private lemma erdos627_mycielski_colorable {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hcol : G.Colorable k) : (erdos627_mycielski G).Colorable (k + 1) := by
  obtain ⟨C, hC⟩ := (colorable_iff_exists_bdd_nat_coloring k).mp hcol
  rw [colorable_iff_exists_bdd_nat_coloring]
  let c' : Fin (2 * n + 1) → ℕ := fun x =>
    if h : x.val < 2 * n then C (erdos627_mycielskiProj x h) else k
  refine ⟨Coloring.mk c' ?_, ?_⟩
  · intro x y hxy
    dsimp only [c']
    by_cases hx : x.val < 2 * n <;> by_cases hy : y.val < 2 * n
    · simp only [dif_pos hx, dif_pos hy]
      exact C.valid (erdos627_mycielskiProj_adj hx hy hxy)
    · simp only [dif_pos hx, dif_neg hy]
      have := hC (erdos627_mycielskiProj x hx)
      omega
    · simp only [dif_neg hx, dif_pos hy]
      have := hC (erdos627_mycielskiProj y hy)
      omega
    · have hx_eq : x.val = 2 * n := by omega
      have hy_lt := (erdos627_mycielski_adj_of_apex hx_eq hxy).2
      omega
  · intro x
    change (if h : x.val < 2 * n then C (erdos627_mycielskiProj x h) else k) < k + 1
    split_ifs with hx
    · have := hC (erdos627_mycielskiProj x hx); omega
    · omega

private lemma erdos627_mycielski_not_colorable {n m : ℕ} {G : SimpleGraph (Fin n)}
    (hncol : ¬ G.Colorable m) : ¬ (erdos627_mycielski G).Colorable (m + 1) := by
  intro hcol
  obtain ⟨C, hC⟩ := (colorable_iff_exists_bdd_nat_coloring (m + 1)).mp hcol
  let apex : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
  let col_a : ℕ := C apex
  have hshad_ne : ∀ u : Fin n, C ⟨u.val + n, by omega⟩ ≠ col_a := by
    intro u
    have hadj : (erdos627_mycielski G).Adj ⟨u.val + n, by omega⟩ apex :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
    exact C.valid hadj
  let f : Fin n → ℕ := fun u =>
    if C ⟨u.val, by omega⟩ = col_a then C ⟨u.val + n, by omega⟩ else C ⟨u.val, by omega⟩
  have hf_lt : ∀ u : Fin n, f u < m + 1 := by
    intro u
    dsimp only [f]
    split_ifs <;> exact hC _
  have hf_ne_a : ∀ u : Fin n, f u ≠ col_a := by
    intro u
    dsimp only [f]
    split_ifs with h
    · exact hshad_ne u
    · exact h
  have hf_valid : ∀ {u v : Fin n}, G.Adj u v → f u ≠ f v := by
    intro u v huv
    have hoo : (erdos627_mycielski G).Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ :=
      Or.inl ⟨u.isLt, v.isLt, huv⟩
    have hso : (erdos627_mycielski G).Adj ⟨u.val + n, by omega⟩ ⟨v.val, by omega⟩ :=
      Or.inr (Or.inr (Or.inl ⟨⟨by dsimp; omega, by dsimp; omega⟩, v.isLt, by
        dsimp only
        rw [show (⟨u.val + n - n, by omega⟩ : Fin n) = u from Fin.ext (by dsimp; omega)]
        exact huv⟩))
    have hos : (erdos627_mycielski G).Adj ⟨u.val, by omega⟩ ⟨v.val + n, by omega⟩ :=
      Or.inr (Or.inl ⟨u.isLt, ⟨by dsimp; omega, by dsimp; omega⟩, by
        dsimp only
        rw [show (⟨v.val + n - n, by omega⟩ : Fin n) = v from Fin.ext (by dsimp; omega)]
        exact huv⟩)
    dsimp only [f]
    by_cases hu : C ⟨u.val, by omega⟩ = col_a <;> by_cases hv : C ⟨v.val, by omega⟩ = col_a <;>
      simp only [hu, hv, ↓reduceIte]
    · exact absurd (hu.trans hv.symm) (C.valid hoo)
    · exact C.valid hso
    · exact C.valid hos
    · exact C.valid hoo
  let g : ℕ → ℕ := fun c => if c < col_a then c else c - 1
  apply hncol
  rw [colorable_iff_exists_bdd_nat_coloring]
  refine ⟨Coloring.mk (fun u => g (f u)) ?_, ?_⟩
  · intro u v huv
    have hne := hf_valid huv
    have hua := hf_ne_a u
    have hva := hf_ne_a v
    dsimp only [g]
    split_ifs <;> omega
  · intro u
    have hlt := hf_lt u
    have hua := hf_ne_a u
    have hca : col_a < m + 1 := hC apex
    change (if f u < col_a then f u else f u - 1) < m
    split_ifs <;> omega

private lemma erdos627_cliqueNum_eq_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hedge : ∃ u v : Fin n, G.Adj u v)
    (htf : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    G.cliqueNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    by_contra hgt
    have hcard : 2 < s.card := by rw [hs.card_eq]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have h1 : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp h1
    have h2 : 0 < ((s.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp h2
    have hb' := Finset.mem_erase.mp hb
    have hc' := Finset.mem_erase.mp hc
    have hc'' := Finset.mem_erase.mp hc'.2
    exact htf a b c
      (hs.isClique ha hb'.2 hb'.1.symm)
      (hs.isClique hb'.2 hc''.2 hc'.1.symm)
      (hs.isClique ha hc''.2 hc''.1.symm)
  · obtain ⟨u, v, huv⟩ := hedge
    have hne : u ≠ v := G.ne_of_adj huv
    let t : Finset (Fin n) := {u, v}
    have ht_card : t.card = 2 := Finset.card_pair hne
    have ht_clique : G.IsClique (t : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact huv
      · exact huv.symm
      · exact absurd rfl hxy
    rw [← ht_card]
    exact ht_clique.card_le_cliqueNum

theorem erdos_627.variants.tutte_zykov :
    ∀ k : ℕ, 2 ≤ k → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = 2 ∧ G.chromaticNumber = (k : ℕ∞) := by
  have hind : ∀ d : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∃ u v : Fin n, G.Adj u v) ∧
      (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) ∧
      G.Colorable (d + 2) ∧ ¬ G.Colorable (d + 1) := by
    intro d
    induction d with
    | zero =>
      refine ⟨2, ⊤, ⟨0, 1, by decide⟩, ?_, ?_, ?_⟩
      · intro a b c hab hbc hac
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      · simpa using (⊤ : SimpleGraph (Fin 2)).colorable_of_fintype
      · intro hcol
        obtain ⟨C, hC⟩ := (colorable_iff_exists_bdd_nat_coloring 1).mp hcol
        have h0 : C 0 < 1 := hC 0
        have h1 : C 1 < 1 := hC 1
        have hne : C 0 ≠ C 1 := C.valid (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)
        omega
    | succ d ih =>
      obtain ⟨n, G, ⟨u, v, huv⟩, htf, hcol, hncol⟩ := ih
      refine ⟨2 * n + 1, erdos627_mycielski G,
        ⟨⟨u.val, by omega⟩, ⟨v.val, by omega⟩, Or.inl ⟨u.isLt, v.isLt, huv⟩⟩,
        erdos627_mycielski_triangleFree htf,
        erdos627_mycielski_colorable hcol,
        erdos627_mycielski_not_colorable hncol⟩
  intro k hk
  obtain ⟨n, G, hedge, htf, hcol, hncol⟩ := hind (k - 2)
  refine ⟨n, G, erdos627_cliqueNum_eq_two hedge htf, ?_⟩
  have hk_eq : k = (k - 2 + 1) + 1 := by omega
  have hcol' : G.Colorable ((k - 2 + 1) + 1) := hcol
  rw [hk_eq, Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨hcol', hncol⟩

end OpenProofs.Erdos627
