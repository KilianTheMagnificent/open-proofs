import FormalConjectures.ErdosProblems.«556»

/-!
# `Erdos556.erdos_556.variants.odd_lower_bound`

Upstream: `Erdos556.erdos_556.variants.odd_lower_bound` (category research solved), `FormalConjectures/ErdosProblems/556.lean` line 90.
Proof idea: To show `4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3` via `le_csInf`, we first prove
nonemptiness using a self-contained 3-color Ramsey induction (`e556_ramsey3`) yielding a monochromatic
`K_n` (hence a copy of `cycleGraph n`). For the lower bound, take the Bondy–Erdős 3-edge-coloring
of `K_{4(n-1)}` on `Fin 4 × Fin (n - 1)`: color `0` joins vertices within the same block (4 disjoint
`K_{n-1}`'s, so any connected `cycleGraph n` maps into a single block of size `n - 1 < n`, impossible
by injectivity); color `1` joins block `0` to `1` and block `2` to `3` (bipartite via `u.1.val % 2`);
color `2` joins `{0, 1}` to `{2, 3}` (bipartite via `u.1.val / 2`). Neither bipartite class can
contain an odd cycle `cycleGraph n`. Pulling back to `Fin N` for any `N ≤ 4 * n - 4` shows no such
`N` lies in the Ramsey set.
-/

open Filter
open SimpleGraph
open Erdos556

namespace OpenProofs.Erdos556

private lemma e556_lift_clique {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {S' : Finset ↑B} (h : (G.induce (B : Set V)).IsClique (S' : Set ↑B)) :
    (S'.image Subtype.val).card = S'.card ∧ G.IsClique ((S'.image Subtype.val : Finset V) : Set V) := by
  refine ⟨Finset.card_image_of_injective _ Subtype.val_injective, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact h (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) fun hab => hxy (congrArg Subtype.val hab)

private lemma e556_extend_clique {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {B : Finset V} (hv : v ∉ B) (hadj : ∀ w ∈ B, G.Adj v w)
    {S' : Finset ↑B} (h : (G.induce (B : Set V)).IsClique (S' : Set ↑B)) :
    (insert v (S'.image Subtype.val)).card = S'.card + 1 ∧
      G.IsClique ((insert v (S'.image Subtype.val) : Finset V) : Set V) := by
  have ⟨hcard, hcl⟩ := e556_lift_clique h
  have hv_not : v ∉ S'.image Subtype.val := by
    intro hm
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
    exact hv (ha ▸ a.2)
  refine ⟨by rw [Finset.card_insert_of_notMem hv_not, hcard], ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hxy rfl).elim
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy; exact hadj b.1 b.2
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact (hadj a.1 a.2).symm
  · exact hcl (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy

private lemma e556_ramsey3 :
    ∀ (s a b c : ℕ), a + b + c = s →
      ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V],
        N ≤ Fintype.card V →
        ∀ col : Fin 3 → SimpleGraph V, (⊤ : SimpleGraph V) = ⨆ i, col i →
          (∃ S : Finset V, S.card = a ∧ (col 0).IsClique (S : Set V)) ∨
          (∃ S : Finset V, S.card = b ∧ (col 1).IsClique (S : Set V)) ∨
          (∃ S : Finset V, S.card = c ∧ (col 2).IsClique (S : Set V))
  | 0, a, b, c, hs => ⟨0, fun _ _ _ => Or.inl ⟨∅, by rw [Finset.card_empty]; omega, by simp⟩⟩
  | s + 1, 0, _, _, _ => ⟨0, fun _ _ _ => Or.inl ⟨∅, rfl, by simp⟩⟩
  | s + 1, _, 0, _, _ => ⟨0, fun _ _ _ => Or.inr (Or.inl ⟨∅, rfl, by simp⟩)⟩
  | s + 1, _, _, 0, _ => ⟨0, fun _ _ _ => Or.inr (Or.inr ⟨∅, rfl, by simp⟩)⟩
  | s + 1, a + 1, b + 1, c + 1, hs => by
    obtain ⟨N0, hN0⟩ := e556_ramsey3 s a (b + 1) (c + 1) (by omega)
    obtain ⟨N1, hN1⟩ := e556_ramsey3 s (a + 1) b (c + 1) (by omega)
    obtain ⟨N2, hN2⟩ := e556_ramsey3 s (a + 1) (b + 1) c (by omega)
    refine ⟨N0 + N1 + N2 + 1, fun {V} _ _ hcard col htop => ?_⟩
    classical
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let B : Fin 3 → Finset V := fun i => (Finset.univ.erase v).filter (fun w => (col i).Adj v w)
    have hcov : Finset.univ.erase v ⊆ B 0 ∪ B 1 ∪ B 2 := by
      intro w hw
      have hvw : (⊤ : SimpleGraph V).Adj v w := (Finset.mem_erase.mp hw).1.symm
      rw [htop, iSup_adj] at hvw
      obtain ⟨i, hi⟩ := hvw
      have hmem : w ∈ B i := Finset.mem_filter.mpr ⟨hw, hi⟩
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
      · exact Finset.mem_union_right _ hmem
    have hsum : N0 + N1 + N2 ≤ (B 0).card + (B 1).card + (B 2).card := by
      have he : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (B 0) (B 1)
      omega
    have htop_ind : ∀ i : Fin 3,
        (⊤ : SimpleGraph ↑(B i)) = ⨆ j, (col j).induce (B i : Set V) := by
      intro i
      ext x y
      rw [top_adj, iSup_adj]
      constructor
      · intro hxy
        have h' : (⊤ : SimpleGraph V).Adj x.1 y.1 := fun h => hxy (Subtype.ext h)
        rw [htop, iSup_adj] at h'
        exact h'
      · rintro ⟨j, hj⟩ rfl
        exact (col j).loopless.irrefl x.1 hj
    have hv_not : ∀ i : Fin 3, v ∉ B i := fun i hm =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
    have hadj_B : ∀ i : Fin 3, ∀ w ∈ B i, (col i).Adj v w := fun i _ hm =>
      (Finset.mem_filter.mp hm).2
    by_cases h0 : N0 ≤ (B 0).card
    · rcases hN0 (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact h0)
        (fun j => (col j).induce (B 0 : Set V)) (htop_ind 0) with
        ⟨S', hSc, hSq⟩ | ⟨S', hSc, hSq⟩ | ⟨S', hSc, hSq⟩
      · obtain ⟨hc', hq'⟩ := e556_extend_clique (hv_not 0) (hadj_B 0) hSq
        exact Or.inl ⟨insert v (S'.image Subtype.val), by omega, hq'⟩
      · obtain ⟨hc', hq'⟩ := e556_lift_clique hSq
        exact Or.inr (Or.inl ⟨S'.image Subtype.val, by omega, hq'⟩)
      · obtain ⟨hc', hq'⟩ := e556_lift_clique hSq
        exact Or.inr (Or.inr ⟨S'.image Subtype.val, by omega, hq'⟩)
    · by_cases h1 : N1 ≤ (B 1).card
      · rcases hN1 (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact h1)
          (fun j => (col j).induce (B 1 : Set V)) (htop_ind 1) with
          ⟨S', hSc, hSq⟩ | ⟨S', hSc, hSq⟩ | ⟨S', hSc, hSq⟩
        · obtain ⟨hc', hq'⟩ := e556_lift_clique hSq
          exact Or.inl ⟨S'.image Subtype.val, by omega, hq'⟩
        · obtain ⟨hc', hq'⟩ := e556_extend_clique (hv_not 1) (hadj_B 1) hSq
          exact Or.inr (Or.inl ⟨insert v (S'.image Subtype.val), by omega, hq'⟩)
        · obtain ⟨hc', hq'⟩ := e556_lift_clique hSq
          exact Or.inr (Or.inr ⟨S'.image Subtype.val, by omega, hq'⟩)
      · have h2 : N2 ≤ (B 2).card := by omega
        rcases hN2 (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact h2)
          (fun j => (col j).induce (B 2 : Set V)) (htop_ind 2) with
          ⟨S', hSc, hSq⟩ | ⟨S', hSc, hSq⟩ | ⟨S', hSc, hSq⟩
        · obtain ⟨hc', hq'⟩ := e556_lift_clique hSq
          exact Or.inl ⟨S'.image Subtype.val, by omega, hq'⟩
        · obtain ⟨hc', hq'⟩ := e556_lift_clique hSq
          exact Or.inr (Or.inl ⟨S'.image Subtype.val, by omega, hq'⟩)
        · obtain ⟨hc', hq'⟩ := e556_extend_clique (hv_not 2) (hadj_B 2) hSq
          exact Or.inr (Or.inr ⟨insert v (S'.image Subtype.val), by omega, hq'⟩)

private lemma e556_copy_of_clique {N n : ℕ} {H : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} (hSc : S.card = n) (hSq : H.IsClique (S : Set (Fin N))) :
    cycleGraph n ⊑ H := by
  let e : Fin n ≃ ↑S := (S.equivFin.trans (finCongr hSc)).symm
  refine ⟨⟨⟨fun x => (e x).1, fun {x y} hadj =>
    hSq (Finset.mem_coe.mpr (e x).2) (Finset.mem_coe.mpr (e y).2) fun heq =>
      hadj.ne (e.injective (Subtype.ext heq))⟩, Subtype.val_injective.comp e.injective⟩⟩

private lemma e556_ramsey3_nonempty (n : ℕ) :
    {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i}.Nonempty := by
  obtain ⟨N, hN⟩ := e556_ramsey3 (3 * n) n n n (by ring)
  refine ⟨N, fun c hc => ?_⟩
  rcases hN (by rw [Fintype.card_fin]) c hc.1 with ⟨S, hSc, hSq⟩ | ⟨S, hSc, hSq⟩ | ⟨S, hSc, hSq⟩
  · exact ⟨0, e556_copy_of_clique hSc hSq⟩
  · exact ⟨1, e556_copy_of_clique hSc hSq⟩
  · exact ⟨2, e556_copy_of_clique hSc hSq⟩

private lemma e556_cycle_adj_succ {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (cycleGraph n).Adj ⟨k % n, Nat.mod_lt _ (by omega)⟩
      ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj]
  right
  rw [sub_eq_iff_eq_add']
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one]
  change (k + 1) % (m + 2) = (k % (m + 2) + 1) % (m + 2)
  rw [Nat.add_mod k 1 (m + 2), Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]

private lemma e556_no_cycle_bipartite {V : Type*} {H : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (χ : V → Bool) (hχ : ∀ x y, H.Adj x y → χ x ≠ χ y) :
    ¬ (cycleGraph n ⊑ H) := by
  rintro ⟨φ⟩
  have hpar : ∀ k : ℕ, χ (φ ⟨k % n, Nat.mod_lt _ (by omega)⟩) =
      if k % 2 = 0 then χ (φ ⟨0, by omega⟩) else !χ (φ ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hne := hχ _ _ (φ.toHom.map_rel' (e556_cycle_adj_succ hn k))
      change χ (φ ⟨k % n, Nat.mod_lt _ (by omega)⟩) ≠
        χ (φ ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩) at hne
      rw [ih] at hne
      by_cases hk : k % 2 = 0
      · rw [if_pos hk] at hne
        rw [if_neg (show (k + 1) % 2 ≠ 0 by omega)]
        cases hb0 : χ (φ ⟨0, by omega⟩) <;>
          cases hb1 : χ (φ ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩) <;> simp_all
      · rw [if_neg hk] at hne
        rw [if_pos (show (k + 1) % 2 = 0 by omega)]
        cases hb0 : χ (φ ⟨0, by omega⟩) <;>
          cases hb1 : χ (φ ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩) <;> simp_all
  have hn_eq := hpar n
  have hmod : (⟨n % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext (Nat.mod_self n)
  rw [hmod, if_neg (by have := Nat.odd_iff.mp hodd; omega)] at hn_eq
  cases hb0 : χ (φ ⟨0, by omega⟩) <;> (rw [hb0] at hn_eq; exact Bool.noConfusion hn_eq)

private def e556_col (m : ℕ) (i : Fin 3) : SimpleGraph (Fin 4 × Fin m) :=
  if i.val = 0 then
    { Adj := fun u v => u.1 = v.1 ∧ u.2 ≠ v.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  else if i.val = 1 then
    { Adj := fun u v => u.1.val / 2 = v.1.val / 2 ∧ u.1.val % 2 ≠ v.1.val % 2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  else
    { Adj := fun u v => u.1.val / 2 ≠ v.1.val / 2
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }

private lemma e556_no_mono_lt {n N : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (hN_le : N ≤ 4 * (n - 1))
    (hN : ∀ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i) : False := by
  let ι : Fin N → Fin 4 × Fin (n - 1) := fun x =>
    finProdFinEquiv.symm (Fin.castLE hN_le x)
  have hι_inj : Function.Injective ι :=
    finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hN_le)
  let c : Fin 3 → SimpleGraph (Fin N) := fun i => (e556_col (n - 1) i).comap ι
  have hcol : (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c := by
    refine ⟨?_, ?_⟩
    · ext x y
      rw [top_adj, iSup_adj]
      constructor
      · intro hxy
        have hne : ι x ≠ ι y := fun h => hxy (hι_inj h)
        by_cases hd : (ι x).1.val / 2 = (ι y).1.val / 2
        · by_cases hm : (ι x).1.val % 2 = (ι y).1.val % 2
          · refine ⟨0, ?_⟩
            have h1 : (ι x).1 = (ι y).1 := Fin.ext (by omega)
            have h2 : (ι x).2 ≠ (ι y).2 := fun h => hne (Prod.ext h1 h)
            exact ⟨h1, h2⟩
          · exact ⟨1, hd, hm⟩
        · exact ⟨2, hd⟩
      · rintro ⟨i, hi⟩ rfl
        exact (c i).loopless.irrefl x hi
    · intro i j hij
      rw [disjoint_iff]
      ext x y
      simp only [inf_adj, bot_adj, iff_false, not_and]
      intro h1 h2
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · exact h2.2 (congrArg (fun a : Fin 4 => a.val % 2) h1.1)
      · exact h2 (congrArg (fun a : Fin 4 => a.val / 2) h1.1)
      · exact h1.2 (congrArg (fun a : Fin 4 => a.val % 2) h2.1)
      · exact hne rfl
      · exact h2 h1.1
      · exact h1 (congrArg (fun a : Fin 4 => a.val / 2) h2.1)
      · exact h1 h2.1
      · exact hne rfl
  obtain ⟨i, ⟨φ⟩⟩ := hN c hcol
  let ψ : (cycleGraph n).Copy (e556_col (n - 1) i) :=
    ⟨⟨fun x => ι (φ x), fun hadj => φ.toHom.map_rel' hadj⟩, hι_inj.comp φ.injective⟩
  fin_cases i
  · have hblk : ∀ k : ℕ, (ψ ⟨k % n, Nat.mod_lt _ (by omega)⟩).1 = (ψ ⟨0, by omega⟩).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact ((ψ.toHom.map_rel' (e556_cycle_adj_succ hn k)).1.symm).trans ih
    have hinj2 : Function.Injective (fun x : Fin n => (ψ x).2) := by
      intro x y hxy
      apply ψ.injective
      apply Prod.ext
      · have hx := hblk x.val
        have hy := hblk y.val
        rw [show (⟨x.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = x from
              Fin.ext (Nat.mod_eq_of_lt x.isLt)] at hx
        rw [show (⟨y.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = y from
              Fin.ext (Nat.mod_eq_of_lt y.isLt)] at hy
        exact hx.trans hy.symm
      · exact hxy
    have hle := Fintype.card_le_of_injective _ hinj2
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    omega
  · exact e556_no_cycle_bipartite hn hodd (fun u => decide (u.1.val % 2 = 1))
      (fun u v hadj heq => by
        have hne : u.1.val % 2 ≠ v.1.val % 2 := hadj.2
        have hiff : (u.1.val % 2 = 1) ↔ (v.1.val % 2 = 1) := by simpa using heq
        omega) ⟨ψ⟩
  · exact e556_no_cycle_bipartite hn hodd (fun u => decide (u.1.val / 2 = 1))
      (fun u v hadj heq => by
        have hne : u.1.val / 2 ≠ v.1.val / 2 := hadj
        have hiff : (u.1.val / 2 = 1) ↔ (v.1.val / 2 = 1) := by simpa using heq
        have hu := u.1.isLt; have hv := v.1.isLt
        omega) ⟨ψ⟩

theorem erdos_556.variants.odd_lower_bound (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3 := by
  refine le_csInf (e556_ramsey3_nonempty n) fun N hN => ?_
  by_contra hlt
  exact e556_no_mono_lt hn hodd (by omega) hN

end OpenProofs.Erdos556
