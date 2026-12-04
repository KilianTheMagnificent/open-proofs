import FormalConjectures.Arxiv.«2507.17780».«1»

/-!
# `Arxiv.«2507.17780».tx_graffiti_conjecture_1`

Upstream: `Arxiv.«2507.17780».tx_graffiti_conjecture_1` (category research solved), `FormalConjectures/Arxiv/2507.17780/1.lean` line 60.
Proof idea: Combine two bounds for a connected graph `G` with maximum degree `Δ ≥ 2`:
(1) Favaron–Mahéo–Saclé (1991), `residue G ≤ G.indepNum`, proved by strong induction on list length
for monotonicity of `residueAux` under single unit transfers (`tx1_UnitUp`) and bounded
decrement-by-two steps (`tx1_DropTwo`) on valid descending sequences, together with edge transfers
away from a maximum-degree vertex `v` in `G - v` showing both step validity and
`residue G ≤ residue (G - v)`;
(2) `G.annihilationNumber ≤ (Δ - 1) * G.indepNum`: for `Δ = 2` via 2-coloring of an acyclic graph
(`G` itself if it has a vertex of degree `≤ 1`, or `G - v₀` if `G` is 2-regular); for `Δ = 3` via
the linear bound `6 * a(G) ≤ ∑ (6 - d(v)) ≤ ∑ 12 / (d(v) + 1) = 12 * W(G)` and Caro–Wei `W(G) ≤ α(G)`;
and for `Δ ≥ 4` via `m ≤ (n - a) * Δ`, Cauchy–Schwarz `n² ≤ (2m + n) * W(G)`, and the exact square
identity `8Δ((Δ - 1)n² - a(2Δ(n - a) + n)) = (4Δa - (2Δ + 1)n)² + (4Δ² - 12Δ - 1)n² ≥ 0`.
Adding the two inequalities yields `a(G) + R(G) ≤ Δ * α(G)`.
-/

open SimpleGraph
open Arxiv.«2507.17780»

namespace OpenProofs.Arxiv.«2507.17780»

private lemma tx1_mem_nbr {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {v w : α} :
    w ∈ G.neighborFinset v ↔ G.Adj v w := by
  rw [SimpleGraph.mem_neighborFinset]

/- ### Part A: Havel–Hakimi residue bound (Favaron–Mahéo–Saclé) -/

private def tx1_decrTop (r : ℕ) (t : List ℕ) : List ℕ :=
  (t.take r).map (· - 1) ++ t.drop r

private lemma tx1_decrTop_length (r : ℕ) (t : List ℕ) :
    (tx1_decrTop r t).length = t.length := by
  simp only [tx1_decrTop, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

private lemma tx1_decrTop_getElem (r : ℕ) (t : List ℕ) (i : ℕ)
    (hi : i < (tx1_decrTop r t).length) :
    (tx1_decrTop r t)[i] =
      if i < r then t[i]'(by rw [tx1_decrTop_length] at hi; exact hi) - 1
      else t[i]'(by rw [tx1_decrTop_length] at hi; exact hi) := by
  have hit : i < t.length := by rwa [tx1_decrTop_length] at hi
  unfold tx1_decrTop at hi ⊢
  by_cases hir : i < r
  · have hlt : i < ((t.take r).map (· - 1)).length := by simp; omega
    rw [List.getElem_append_left hlt, List.getElem_map, List.getElem_take, if_pos hir]
  · have hle : ((t.take r).map (· - 1)).length ≤ i := by simp; omega
    rw [List.getElem_append_right hle, List.getElem_drop, if_neg hir]
    congr 1
    simp only [List.length_map, List.length_take]
    omega

private lemma tx1_decrTop_set (r : ℕ) (t : List ℕ) (p v : ℕ) :
    tx1_decrTop r (t.set p v) = (tx1_decrTop r t).set p (if p < r then v - 1 else v) := by
  apply List.ext_getElem
  · simp [tx1_decrTop_length]
  · intro i h1 h2
    rw [tx1_decrTop_getElem]
    conv_rhs => rw [List.getElem_set]
    by_cases hpi : p = i
    · subst hpi
      simp
    · rw [if_neg hpi, tx1_decrTop_getElem]
      simp [hpi]

private lemma tx1_decrTop_succ (r : ℕ) (t : List ℕ) (hr : r < t.length) :
    tx1_decrTop (r + 1) t = (tx1_decrTop r t).set r (t[r] - 1) := by
  apply List.ext_getElem
  · simp [tx1_decrTop_length]
  · intro i h1 h2
    rw [tx1_decrTop_getElem, List.getElem_set]
    rcases lt_trichotomy i r with hlt | heq | hgt
    · rw [if_pos (by omega), if_neg (by omega), tx1_decrTop_getElem, if_pos hlt]
    · subst heq
      rw [if_pos (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_neg (by omega), tx1_decrTop_getElem, if_neg (by omega)]

private lemma tx1_set_comm (l : List ℕ) (p q u v : ℕ) (hpq : p ≠ q) :
    (l.set p u).set q v = (l.set q v).set p u := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set]
    by_cases hqi : q = i
    · subst hqi
      simp [hpq]
    · simp [hqi]

private lemma tx1_set_set (l : List ℕ) (p u v : ℕ) :
    (l.set p u).set p v = l.set p v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set]
    by_cases hpi : p = i <;> simp [hpi]

private lemma tx1_getD_eq_getElem (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (by simpa using hi)

private lemma tx1_havelHakimiStep_eq_sort (d : ℕ) (rest : List ℕ) :
    havelHakimiStep (d :: rest) = (↑(tx1_decrTop d rest) : Multiset ℕ).sort (· ≥ ·) := by
  rw [Multiset.coe_sort]
  change ((rest.splitAt d).1.map (· - 1) ++ (rest.splitAt d).2).mergeSort (· ≥ ·) =
    ((rest.take d).map (· - 1) ++ rest.drop d).mergeSort (fun a b => decide (a ≥ b))
  rw [List.splitAt_eq]

private lemma tx1_hh_coe (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest) : Multiset ℕ) = ↑(tx1_decrTop d rest) := by
  rw [tx1_havelHakimiStep_eq_sort, Multiset.sort_eq]

private lemma tx1_hh_pairwise (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).Pairwise (· ≥ ·) := by
  rw [tx1_havelHakimiStep_eq_sort]
  exact Multiset.pairwise_sort _ _

private lemma tx1_hh_eq_of_coe {d₁ d₂ : ℕ} {r₁ r₂ : List ℕ}
    (h : (tx1_decrTop d₁ r₁ : Multiset ℕ) = ↑(tx1_decrTop d₂ r₂)) :
    havelHakimiStep (d₁ :: r₁) = havelHakimiStep (d₂ :: r₂) := by
  rw [tx1_havelHakimiStep_eq_sort, tx1_havelHakimiStep_eq_sort, h]

private lemma tx1_residueAux_nil : residueAux [] = 0 := by
  rw [residueAux.eq_def]

private lemma tx1_residueAux_zero (s : List ℕ) : residueAux (0 :: s) = 1 + s.length := by
  rw [residueAux.eq_def]
  rfl

private lemma tx1_residueAux_succ (d : ℕ) (rest : List ℕ) :
    residueAux ((d + 1) :: rest) = residueAux (havelHakimiStep ((d + 1) :: rest)) := by
  conv_lhs => rw [residueAux.eq_def]
  rfl

private lemma tx1_residueAux_le_length (l : List ℕ) : residueAux l ≤ l.length := by
  suffices h : ∀ n (s : List ℕ), s.length = n → residueAux s ≤ n from h l.length l rfl
  intro n
  refine Nat.strong_induction_on n fun n ih s hs => ?_
  cases s with
  | nil => rw [tx1_residueAux_nil]; omega
  | cons d rest =>
    cases d with
    | zero =>
      rw [tx1_residueAux_zero]
      simp only [List.length_cons] at hs
      omega
    | succ d' =>
      rw [tx1_residueAux_succ]
      simp only [List.length_cons] at hs
      have hsub := ih rest.length (by omega) (havelHakimiStep ((d' + 1) :: rest))
        (havelHakimiStep_length_cons _ _)
      omega

private lemma tx1_eq_of_pairwise_coe {a b : List ℕ}
    (ha : a.Pairwise (· ≥ ·)) (hb : b.Pairwise (· ≥ ·))
    (h : (a : Multiset ℕ) = (b : Multiset ℕ)) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have := congrArg Multiset.card h
      simp at this
  | cons x xs ih =>
    cases b with
    | nil =>
      have := congrArg Multiset.card h
      simp at this
    | cons y ys =>
      have hxa := List.pairwise_cons.mp ha
      have hyb := List.pairwise_cons.mp hb
      have hxy : x ≤ y := by
        have hm : x ∈ ((y :: ys : List ℕ) : Multiset ℕ) := by rw [← h]; simp
        rw [Multiset.mem_coe, List.mem_cons] at hm
        rcases hm with rfl | hys
        · exact le_rfl
        · exact hyb.1 x hys
      have hyx : y ≤ x := by
        have hm : y ∈ ((x :: xs : List ℕ) : Multiset ℕ) := by rw [h]; simp
        rw [Multiset.mem_coe, List.mem_cons] at hm
        rcases hm with rfl | hxs
        · exact le_rfl
        · exact hxa.1 y hxs
      have heq : x = y := by omega
      subst heq
      congr 1
      apply ih hxa.2 hyb.2
      exact (Multiset.cons_inj_right x).mp h

private lemma tx1_head_eq_of_pairwise_mem {a₀ : ℕ} {ta : List ℕ}
    (h : (a₀ :: ta).Pairwise (· ≥ ·)) {m : ℕ}
    (hm : m ∈ ((a₀ :: ta : List ℕ) : Multiset ℕ))
    (hle : ∀ z ∈ ((a₀ :: ta : List ℕ) : Multiset ℕ), z ≤ m) :
    a₀ = m := by
  have h1 : a₀ ≤ m := hle a₀ (by simp)
  have h2 : m ≤ a₀ := by
    rw [Multiset.mem_coe, List.mem_cons] at hm
    rcases hm with rfl | hmt
    · exact le_rfl
    · exact (List.pairwise_cons.mp h).1 m hmt
  omega

private lemma tx1_anti {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[j] ≤ l[i] := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hl) _ _ hi hj hlt

private lemma tx1_coe_set (l : List ℕ) (p v : ℕ) (hp : p < l.length) :
    l[p] ::ₘ (l.set p v : Multiset ℕ) = v ::ₘ (l : Multiset ℕ) := by
  induction l generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    cases p with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, ← Multiset.cons_coe]
      exact Multiset.cons_swap x v _
    | succ k =>
      have hk : k < xs.length := by simpa using hp
      simp only [List.getElem_cons_succ, List.set_cons_succ, ← Multiset.cons_coe]
      rw [Multiset.cons_swap (xs[k]'hk) x _, ih k hk, Multiset.cons_swap x v _]

private lemma tx1_coe_set_eq_of_getElem_eq (l : List ℕ) (p q v : ℕ)
    (hp : p < l.length) (hq : q < l.length) (heq : l[p] = l[q]) :
    (l.set p v : Multiset ℕ) = (l.set q v : Multiset ℕ) := by
  have h1 := tx1_coe_set l p v hp
  have h2 := tx1_coe_set l q v hq
  rw [← heq] at h2
  exact (Multiset.cons_inj_right l[p]).mp (h1.trans h2.symm)

private lemma tx1_coe_set_split (l : List ℕ) (p v : ℕ) (hp : p < l.length) :
    ∃ rest : Multiset ℕ,
      (l : Multiset ℕ) = l[p] ::ₘ rest ∧ (l.set p v : Multiset ℕ) = v ::ₘ rest := by
  refine ⟨(l : Multiset ℕ).erase l[p], ?_, ?_⟩
  · exact (Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem hp))).symm
  · have h := tx1_coe_set l p v hp
    have hr : (l : Multiset ℕ) = l[p] ::ₘ (l : Multiset ℕ).erase l[p] :=
      (Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem hp))).symm
    rw [hr, Multiset.cons_swap] at h
    exact (Multiset.cons_inj_right l[p]).mp h

private lemma tx1_exists_rest_two (l : List ℕ) (p q : ℕ)
    (hp : p < l.length) (hq : q < l.length) (hpq : p < q) :
    ∃ rest : Multiset ℕ, (l : Multiset ℕ) = l[p] ::ₘ l[q] ::ₘ rest := by
  induction l generalizing p q with
  | nil => simp at hp
  | cons x xs ih =>
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ k =>
        have hk : k < xs.length := by simpa using hq
        refine ⟨(xs : Multiset ℕ).erase xs[k], ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [← Multiset.cons_coe, Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem hk))]
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        have hp' : p' < xs.length := by simpa using hp
        have hq' : q' < xs.length := by simpa using hq
        obtain ⟨r, hr⟩ := ih p' q' hp' hq' (by omega)
        refine ⟨x ::ₘ r, ?_⟩
        simp only [List.getElem_cons_succ]
        rw [← Multiset.cons_coe, hr, Multiset.cons_swap x (xs[p']'hp') _,
          Multiset.cons_swap x (xs[q']'hq') _]

private lemma tx1_coe_set_set_split (l : List ℕ) (p q u v : ℕ)
    (hp : p < l.length) (hq : q < l.length) (hpq : p ≠ q) :
    ∃ rest : Multiset ℕ,
      (l : Multiset ℕ) = l[p] ::ₘ l[q] ::ₘ rest ∧
      ((l.set p u).set q v : Multiset ℕ) = u ::ₘ v ::ₘ rest := by
  have hrest_ex : ∃ rest : Multiset ℕ, (l : Multiset ℕ) = l[p] ::ₘ l[q] ::ₘ rest := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact tx1_exists_rest_two l p q hp hq hlt
    · obtain ⟨r, hr⟩ := tx1_exists_rest_two l q p hq hp hgt
      exact ⟨r, by rw [hr, Multiset.cons_swap]⟩
  obtain ⟨rest, hrest⟩ := hrest_ex
  have hq' : q < (l.set p u).length := by rwa [List.length_set]
  have h1 := tx1_coe_set l p u hp
  have h2 := tx1_coe_set (l.set p u) q v hq'
  have hget : (l.set p u)[q]'hq' = l[q] := by simp [hpq]
  rw [hget] at h2
  have h12 : l[p] ::ₘ l[q] ::ₘ ((l.set p u).set q v : Multiset ℕ) =
      u ::ₘ v ::ₘ (l : Multiset ℕ) := by
    calc l[p] ::ₘ l[q] ::ₘ ((l.set p u).set q v : Multiset ℕ)
        = l[p] ::ₘ (v ::ₘ (l.set p u : Multiset ℕ)) := by rw [h2]
      _ = v ::ₘ (l[p] ::ₘ (l.set p u : Multiset ℕ)) := Multiset.cons_swap _ _ _
      _ = v ::ₘ (u ::ₘ (l : Multiset ℕ)) := by rw [h1]
      _ = u ::ₘ v ::ₘ (l : Multiset ℕ) := Multiset.cons_swap _ _ _
  rw [hrest] at h12
  have hswap : u ::ₘ v ::ₘ l[p] ::ₘ l[q] ::ₘ rest =
      l[p] ::ₘ l[q] ::ₘ u ::ₘ v ::ₘ rest := by
    calc u ::ₘ v ::ₘ l[p] ::ₘ l[q] ::ₘ rest
        = u ::ₘ l[p] ::ₘ v ::ₘ l[q] ::ₘ rest := by rw [Multiset.cons_swap v l[p]]
      _ = l[p] ::ₘ u ::ₘ v ::ₘ l[q] ::ₘ rest := by rw [Multiset.cons_swap u l[p]]
      _ = l[p] ::ₘ u ::ₘ l[q] ::ₘ v ::ₘ rest := by rw [Multiset.cons_swap v l[q]]
      _ = l[p] ::ₘ l[q] ::ₘ u ::ₘ v ::ₘ rest := by rw [Multiset.cons_swap u l[q]]
  rw [hswap] at h12
  exact ⟨rest, hrest, (Multiset.cons_inj_right l[q]).mp ((Multiset.cons_inj_right l[p]).mp h12)⟩

private lemma tx1_coe_two_single_sets (l : List ℕ) (p q u v : ℕ)
    (hp : p < l.length) (hq : q < l.length) (hpq : p < q) :
    ∃ rest : Multiset ℕ,
      (l.set p u : Multiset ℕ) = u ::ₘ l[q] ::ₘ rest ∧
      (l.set q v : Multiset ℕ) = l[p] ::ₘ v ::ₘ rest := by
  obtain ⟨rest, hrest⟩ := tx1_exists_rest_two l p q hp hq hpq
  refine ⟨rest, ?_, ?_⟩
  · have h1 := tx1_coe_set l p u hp
    rw [hrest, Multiset.cons_swap u l[p]] at h1
    exact (Multiset.cons_inj_right l[p]).mp h1
  · have h2 := tx1_coe_set l q v hq
    rw [hrest, Multiset.cons_swap l[p] l[q], Multiset.cons_swap v l[q]] at h2
    have := (Multiset.cons_inj_right l[q]).mp h2
    rw [Multiset.cons_swap v l[p]] at this
    exact this

private lemma tx1_exists_first {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {x : ℕ} (hx : x ∈ l) :
    ∃ i : ℕ, ∃ hi : i < l.length, l[i] = x ∧
      (∀ k (hk : k < i), x < l[k]'(by omega)) ∧
      (l.set i (x + 1)).Pairwise (· ≥ ·) := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    have hpa := List.pairwise_cons.mp hl
    by_cases hax : a = x
    · subst hax
      refine ⟨0, by simp, rfl, fun k hk => by omega, ?_⟩
      simp only [List.set_cons_zero, List.pairwise_cons]
      exact ⟨fun b hb => Nat.le_trans (hpa.1 b hb) (Nat.le_succ _), hpa.2⟩
    · have hxs : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact (hax rfl).elim
        · exact hmem
      obtain ⟨i, hi, hix, hlt, hpw⟩ := ih hpa.2 hxs
      have hxa : x < a := by
        have := hpa.1 x hxs
        omega
      refine ⟨i + 1, by simpa using hi, by simpa using hix, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa using hxa
        | succ k' => exact hlt k' (by omega)
      · simp only [List.set_cons_succ, List.pairwise_cons]
        refine ⟨fun b hb => ?_, hpw⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        simp only [List.getElem_set]
        by_cases hij : i = j
        · rw [if_pos hij]; omega
        · rw [if_neg hij]
          have hjas : j < as.length := by simpa using hj
          exact hpa.1 as[j] (List.getElem_mem hjas)

private lemma tx1_exists_last {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {y : ℕ} (hy : y ∈ l) :
    ∃ j : ℕ, ∃ hj : j < l.length, l[j] = y ∧
      (∀ k (hk : k < l.length), j < k → l[k] < y) ∧
      (l.set j (y - 1)).Pairwise (· ≥ ·) := by
  induction l with
  | nil => cases hy
  | cons a as ih =>
    have hpa := List.pairwise_cons.mp hl
    by_cases hys : y ∈ as
    · obtain ⟨j, hj, hjy, hgt, hpw⟩ := ih hpa.2 hys
      refine ⟨j + 1, by simpa using hj, by simpa using hjy, ?_, ?_⟩
      · intro k hk hjk
        cases k with
        | zero => omega
        | succ k' => exact hgt k' (by simpa using hk) (by omega)
      · simp only [List.set_cons_succ, List.pairwise_cons]
        refine ⟨fun b hb => ?_, hpw⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        simp only [List.getElem_set]
        by_cases hji : j = i
        · rw [if_pos hji]
          have := hpa.1 y hys
          omega
        · rw [if_neg hji]
          have hias : i < as.length := by simpa using hi
          exact hpa.1 as[i] (List.getElem_mem hias)
    · have hay : a = y := by
        rcases List.mem_cons.mp hy with rfl | hmem
        · rfl
        · exact (hys hmem).elim
      subst hay
      refine ⟨0, by simp, rfl, ?_, ?_⟩
      · intro k hk h0k
        cases k with
        | zero => omega
        | succ k' =>
          have hmem : as[k']'(by simpa using hk) ∈ as := List.getElem_mem _
          have hle := hpa.1 _ hmem
          have hne : as[k']'(by simpa using hk) ≠ a := fun heq => hys (heq ▸ hmem)
          simp only [List.getElem_cons_succ]
          omega
      · simp only [List.set_cons_zero, List.pairwise_cons]
        refine ⟨fun b hb => ?_, hpa.2⟩
        have hle := hpa.1 b hb
        have hne : b ≠ a := fun heq => hys (heq ▸ hb)
        omega

private lemma tx1_two_last_dec {t : List ℕ} (ht : t.Pairwise (· ≥ ·))
    {u v : ℕ} {rest : Multiset ℕ} (hv : 1 ≤ v) (hvu : v ≤ u)
    (hcoe : (t : Multiset ℕ) = u ::ₘ v ::ₘ rest) :
    ∃ p q : ℕ, ∃ hp : p < t.length, ∃ hq : q < t.length,
      p < q ∧ t[p] = u ∧ t[q] = v ∧
      ((t.set p (u - 1)).set q (v - 1)).Pairwise (· ≥ ·) ∧
      (((t.set p (u - 1)).set q (v - 1) : List ℕ) : Multiset ℕ) =
        (u - 1) ::ₘ (v - 1) ::ₘ rest := by
  have hmu : u ∈ t := Multiset.mem_coe.mp (by rw [hcoe]; simp)
  obtain ⟨p, hp, hpu, hpgt, ht1_pw⟩ := tx1_exists_last ht hmu
  let t₁ := t.set p (u - 1)
  have ht1_coe : (t₁ : Multiset ℕ) = (u - 1) ::ₘ v ::ₘ rest := by
    have h := tx1_coe_set t p (u - 1) hp
    rw [hpu, hcoe, Multiset.cons_swap (u - 1) u] at h
    exact (Multiset.cons_inj_right u).mp h
  have hmv1 : v ∈ t₁ := Multiset.mem_coe.mp (by rw [ht1_coe]; simp)
  obtain ⟨q, hq1, hqv, hqgt, ht2_pw⟩ := tx1_exists_last ht1_pw hmv1
  have hq : q < t.length := by simpa [t₁] using hq1
  have ht2_coe : ((t₁.set q (v - 1) : List ℕ) : Multiset ℕ) =
      (u - 1) ::ₘ (v - 1) ::ₘ rest := by
    have h := tx1_coe_set t₁ q (v - 1) hq1
    rw [hqv, ht1_coe, Multiset.cons_swap (u - 1) v, Multiset.cons_swap (v - 1) v] at h
    have := (Multiset.cons_inj_right v).mp h
    rw [Multiset.cons_swap (v - 1) (u - 1)] at this
    exact this
  rcases hvu.eq_or_lt with rfl | hlt
  · have hqp : q < p := by
      rcases lt_trichotomy q p with h1 | h2 | h3
      · exact h1
      · subst h2
        have : (t.set q (v - 1))[q]'hq1 = v - 1 := by simp
        omega
      · have : (t.set p (v - 1))[q]'hq1 = t[q] := by simp [show p ≠ q by omega]
        have := hpgt q hq h3
        omega
    have htq : t[q] = v := by
      have : (t.set p (v - 1))[q]'hq1 = t[q] := by simp [show p ≠ q by omega]
      omega
    have hcomm : (t.set q (v - 1)).set p (v - 1) = t₁.set q (v - 1) :=
      tx1_set_comm t q p (v - 1) (v - 1) (by omega)
    exact ⟨q, p, hq, hp, hqp, htq, hpu, hcomm ▸ ht2_pw, hcomm ▸ ht2_coe⟩
  · have hmv : v ∈ t := Multiset.mem_coe.mp (by rw [hcoe]; simp)
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hmv
    have hpk : p < k := by
      by_contra hle
      have := tx1_anti ht hk hp (by omega)
      omega
    have hk1 : k < (t.set p (u - 1)).length := by simpa using hk
    have ht1k : (t.set p (u - 1))[k]'hk1 = v := by
      simp [show p ≠ k by omega, hkv]
    have hkq : k ≤ q := by
      by_contra hlt2
      have := hqgt k hk1 (by omega)
      omega
    have hpq : p < q := by omega
    have htq : t[q] = v := by
      have : (t.set p (u - 1))[q]'hq1 = t[q] := by simp [show p ≠ q by omega]
      omega
    exact ⟨p, q, hp, hq, hpq, hpu, htq, ht2_pw, ht2_coe⟩

private inductive tx1_StepValid : List ℕ → Prop
  | nil : tx1_StepValid []
  | zero (s : List ℕ) : tx1_StepValid (0 :: s)
  | succ (d : ℕ) (rest : List ℕ)
      (hlen : d + 1 ≤ rest.length)
      (hpos : ∀ i (hi : i < d + 1), 1 ≤ rest[i]'(by omega))
      (hnext : tx1_StepValid (havelHakimiStep ((d + 1) :: rest))) :
      tx1_StepValid ((d + 1) :: rest)

private lemma tx1_sv_hlen {d : ℕ} {rest : List ℕ}
    (hv : tx1_StepValid ((d + 1) :: rest)) : d + 1 ≤ rest.length := by
  cases hv with | succ _ _ hlen _ _ => exact hlen

private lemma tx1_sv_hpos {d : ℕ} {rest : List ℕ}
    (hv : tx1_StepValid ((d + 1) :: rest)) (i : ℕ) (hi : i < d + 1) :
    1 ≤ rest[i]'(by have := tx1_sv_hlen hv; omega) := by
  cases hv with | succ _ _ _ hpos _ => exact hpos i hi

private lemma tx1_sv_hnext {d : ℕ} {rest : List ℕ}
    (hv : tx1_StepValid ((d + 1) :: rest)) :
    tx1_StepValid (havelHakimiStep ((d + 1) :: rest)) := by
  cases hv with | succ _ _ _ _ hnext => exact hnext

private lemma tx1_le_getElem_of_filter_card {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {k m : ℕ} (hk : k < l.length)
    (hcnt : k + 1 ≤ ((l : Multiset ℕ).filter (m ≤ ·)).card) :
    m ≤ l[k] := by
  by_contra hlt
  have hlt' : l[k] < m := by omega
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hdrop : ((l.drop k : List ℕ).filter (fun x => decide (m ≤ x))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    have hkj : k + j < l.length := by simp only [List.length_drop] at hj; omega
    have hle := tx1_anti hl hk hkj (by omega)
    simp only [decide_eq_true_eq]
    omega
  have hcard_eq : ((l : Multiset ℕ).filter (m ≤ ·)).card =
      (l.filter (fun x => decide (m ≤ x))).length := by
    rw [Multiset.filter_coe, Multiset.coe_card]
  have hle_k : (l.filter (fun x => decide (m ≤ x))).length ≤ k := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, hdrop, List.append_nil]
    exact le_trans (List.length_filter_le _ _) (by simp)
  omega

private lemma tx1_tail_floor (d : ℕ) (t : List ℕ)
    (hp : ((d + 1) :: t).Pairwise (· ≥ ·))
    (hv : tx1_StepValid ((d + 1) :: t)) :
    t[d]'(by have := tx1_sv_hlen hv; omega) ≤
      (havelHakimiStep ((d + 1) :: t)).getD ((havelHakimiStep ((d + 1) :: t)).headD 0) 0 + 1 := by
  have hlen : d + 1 ≤ t.length := tx1_sv_hlen hv
  have hpt : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hp).2
  have hbound : ∀ z ∈ t, z ≤ d + 1 := (List.pairwise_cons.mp hp).1
  set l := havelHakimiStep ((d + 1) :: t)
  have hll : l.length = t.length := havelHakimiStep_length_cons _ _
  have hpl : l.Pairwise (· ≥ ·) := tx1_hh_pairwise _ _
  have hcl : (l : Multiset ℕ) = ↑(tx1_decrTop (d + 1) t) := tx1_hh_coe _ _
  have hvl : tx1_StepValid l := tx1_sv_hnext hv
  have hne : l ≠ [] := by intro h; rw [h] at hll; simp at hll; omega
  cases hle_eq : l with
  | nil => exact (hne hle_eq).elim
  | cons r' ls =>
    rw [← hle_eq]
    have hhead : l.headD 0 = r' := by rw [hle_eq]; rfl
    rw [hhead]
    cases r' with
    | zero =>
      have hget0 : l.getD 0 0 = 0 := by rw [hle_eq]; rfl
      rw [hget0]
      have hmem : t[d]'(by omega) - 1 ∈ l := by
        rw [← Multiset.mem_coe, hcl, Multiset.mem_coe]
        have hd_lt : d < (tx1_decrTop (d + 1) t).length := by rw [tx1_decrTop_length]; omega
        have heq : (tx1_decrTop (d + 1) t)[d]'hd_lt = t[d]'(by omega) - 1 := by
          rw [tx1_decrTop_getElem, if_pos (by omega)]
        rw [← heq]
        exact List.getElem_mem hd_lt
      rw [hle_eq] at hmem hpl
      rcases List.mem_cons.mp hmem with h0 | hls
      · omega
      · have := (List.pairwise_cons.mp hpl).1 _ hls
        omega
    | succ e' =>
      have hr'_lt : e' + 1 < l.length := by
        rw [hle_eq] at hvl ⊢
        have := tx1_sv_hlen hvl
        simp only [List.length_cons]
        omega
      rw [tx1_getD_eq_getElem l (e' + 1) hr'_lt]
      set c := t[d]'(by omega)
      suffices h : c - 1 ≤ l[e' + 1]'hr'_lt by omega
      apply tx1_le_getElem_of_filter_card hpl hr'_lt
      rw [hcl, Multiset.filter_coe, Multiset.coe_card]
      set dt := tx1_decrTop (d + 1) t
      have hdt_len : dt.length = t.length := tx1_decrTop_length _ _
      have hfirst : ∀ i (hi : i < d + 1), c - 1 ≤ dt[i]'(by omega) := by
        intro i hi
        change c - 1 ≤ (tx1_decrTop (d + 1) t)[i]'(by rw [tx1_decrTop_length]; omega)
        rw [tx1_decrTop_getElem, if_pos hi]
        have := tx1_anti hpt (by omega : i < t.length) (by omega : d < t.length) (by omega)
        omega
      by_cases hcmp : e' + 1 < d + 1
      · have htake : (dt.take (d + 1)).filter (fun x => decide (c - 1 ≤ x)) = dt.take (d + 1) := by
          rw [List.filter_eq_self]
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hid : i < d + 1 := by simp only [List.length_take] at hi; omega
          rw [List.getElem_take]
          exact decide_eq_true (hfirst i hid)
        have hsub : (dt.take (d + 1)).length ≤ (dt.filter (fun x => decide (c - 1 ≤ x))).length := by
          conv_rhs => rw [← List.take_append_drop (d + 1) dt, List.filter_append]
          rw [htake, List.length_append]
          omega
        simp only [List.length_take] at hsub
        omega
      · have hmem_r : e' + 1 ∈ dt := by
          have : e' + 1 ∈ l := by rw [hle_eq]; simp
          rwa [← Multiset.mem_coe, hcl, Multiset.mem_coe] at this
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem_r
        have hjt : j < t.length := by omega
        have hjd : d + 1 ≤ j := by
          by_contra hjlt
          have hge : dt[j]'hj = t[j]'hjt - 1 := by
            change (tx1_decrTop (d + 1) t)[j]'hj = _
            rw [tx1_decrTop_getElem, if_pos (by omega)]
          have htj := hbound (t[j]'hjt) (List.getElem_mem hjt)
          omega
        have hdt_j : dt[j]'hj = t[j]'hjt := by
          change (tx1_decrTop (d + 1) t)[j]'hj = _
          rw [tx1_decrTop_getElem, if_neg (by omega)]
        have htj_le : t[j]'hjt ≤ d + 1 := hbound _ (List.getElem_mem hjt)
        have he_eq : e' = d := by omega
        have htd1_lt : d + 1 < t.length := by omega
        have htd1_ge : d + 1 ≤ t[d + 1]'htd1_lt := by
          have := tx1_anti hpt htd1_lt hjt hjd
          omega
        have htake : (dt.take (d + 2)).filter (fun x => decide (c - 1 ≤ x)) = dt.take (d + 2) := by
          rw [List.filter_eq_self]
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hid : i < d + 2 := by simp only [List.length_take] at hi; omega
          rw [List.getElem_take, decide_eq_true_eq]
          by_cases hil : i < d + 1
          · exact hfirst i hil
          · have hi_eq : i = d + 1 := by omega
            subst hi_eq
            have hdt_eq : dt[d + 1]'(by omega) = t[d + 1]'htd1_lt := by
              change (tx1_decrTop (d + 1) t)[d + 1]'(by rw [tx1_decrTop_length]; omega) = _
              rw [tx1_decrTop_getElem, if_neg (by omega)]
            have hcle : c ≤ d + 1 := hbound _ (List.getElem_mem _)
            omega
        have hsub : (dt.take (d + 2)).length ≤ (dt.filter (fun x => decide (c - 1 ≤ x))).length := by
          conv_rhs => rw [← List.take_append_drop (d + 2) dt, List.filter_append]
          rw [htake, List.length_append]
          omega
        simp only [List.length_take] at hsub
        omega

private def tx1_UnitUp (a b : List ℕ) : Prop :=
  ∃ x y : ℕ, ∃ rest : Multiset ℕ,
    1 ≤ y ∧ y ≤ x ∧
    (a : Multiset ℕ) = x ::ₘ y ::ₘ rest ∧
    (b : Multiset ℕ) = (x + 1) ::ₘ (y - 1) ::ₘ rest

private def tx1_DropTwo (a b : List ℕ) : Prop :=
  let c := a.getD (a.headD 0) 0
  (∃ u v : ℕ, ∃ rest : Multiset ℕ,
    1 ≤ u ∧ 1 ≤ v ∧ v ≤ c + 1 ∧
    (a : Multiset ℕ) = u ::ₘ v ::ₘ rest ∧
    (b : Multiset ℕ) = (u - 1) ::ₘ (v - 1) ::ₘ rest) ∨
  (∃ w : ℕ, ∃ rest : Multiset ℕ,
    2 ≤ w ∧ w ≤ c + 1 ∧
    (a : Multiset ℕ) = w ::ₘ rest ∧
    (b : Multiset ℕ) = (w - 2) ::ₘ rest)

private lemma tx1_residueAux_mono :
    ∀ n (a b : List ℕ), a.length = n → b.length = n →
      a.Pairwise (· ≥ ·) → b.Pairwise (· ≥ ·) →
      tx1_StepValid a → tx1_StepValid b →
      (tx1_UnitUp a b ∨ tx1_DropTwo a b) →
      residueAux a ≤ residueAux b := by
  intro n
  refine Nat.strong_induction_on n fun n ih a b hla hlb hpa hpb hva hvb hrel => ?_
  cases a with
  | nil =>
    cases b with
    | nil => exact le_rfl
    | cons _ _ => simp at hla hlb; omega
  | cons a₀ ta =>
    cases b with
    | nil => simp at hla hlb; omega
    | cons b₀ tb =>
      have htlen : tb.length = ta.length := by simp at hla hlb; omega
      cases b₀ with
      | zero =>
        rw [tx1_residueAux_zero]
        have := tx1_residueAux_le_length (a₀ :: ta)
        simp only [List.length_cons] at this
        omega
      | succ e =>
        cases a₀ with
        | zero =>
          exfalso
          have hall0 : ∀ z ∈ ((0 :: ta : List ℕ) : Multiset ℕ), z = 0 := by
            intro z hz
            rw [Multiset.mem_coe, List.mem_cons] at hz
            rcases hz with rfl | hzt
            · rfl
            · have := (List.pairwise_cons.mp hpa).1 z hzt; omega
          rcases hrel with ⟨x, y, rest, hy1, hyx, ha_eq, _⟩ |
              (⟨u, v, rest, hu1, _, _, ha_eq, _⟩ | ⟨w, rest, hw2, _, ha_eq, _⟩)
          · have := hall0 y (by rw [ha_eq]; simp); omega
          · have := hall0 u (by rw [ha_eq]; simp); omega
          · have := hall0 w (by rw [ha_eq]; simp); omega
        | succ d =>
          have hta_pw : ta.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpa).2
          have htb_pw : tb.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpb).2
          have hta_le : ∀ z ∈ ta, z ≤ d + 1 := (List.pairwise_cons.mp hpa).1
          have htb_le : ∀ z ∈ tb, z ≤ e + 1 := (List.pairwise_cons.mp hpb).1
          have ha_len : d + 1 ≤ ta.length := tx1_sv_hlen hva
          have hb_len : e + 1 ≤ tb.length := tx1_sv_hlen hvb
          set r := d + 1
          set c := ta[d]'(by omega)
          have hc_eq : (r :: ta).getD ((r :: ta).headD 0) 0 = c := by
            change ta.getD d 0 = c
            exact tx1_getD_eq_getElem ta d (by omega)
          rw [tx1_residueAux_succ d ta, tx1_residueAux_succ e tb]
          set a' := havelHakimiStep (r :: ta)
          set b' := havelHakimiStep ((e + 1) :: tb)
          have ha'_len : a'.length = ta.length := havelHakimiStep_length_cons _ _
          have hb'_len : b'.length = ta.length := by
            rw [havelHakimiStep_length_cons, htlen]
          have hta_lt : ta.length < n := by simp at hla; omega
          have ha'_pw : a'.Pairwise (· ≥ ·) := tx1_hh_pairwise _ _
          have hb'_pw : b'.Pairwise (· ≥ ·) := tx1_hh_pairwise _ _
          have ha'_sv : tx1_StepValid a' := tx1_sv_hnext hva
          have hb'_sv : tx1_StepValid b' := tx1_sv_hnext hvb
          have ha'_coe : (a' : Multiset ℕ) = ↑(tx1_decrTop r ta) := tx1_hh_coe _ _
          have hb'_coe : (b' : Multiset ℕ) = ↑(tx1_decrTop (e + 1) tb) := tx1_hh_coe _ _
          have hfloor : c ≤ a'.getD (a'.headD 0) 0 + 1 := tx1_tail_floor d ta hpa hva
          have hstep : (tx1_UnitUp a' b' ∨ tx1_DropTwo a' b') →
              residueAux a' ≤ residueAux b' :=
            ih ta.length hta_lt a' b' ha'_len hb'_len ha'_pw hb'_pw ha'_sv hb'_sv
          have hall_a : ∀ z ∈ ((r :: ta : List ℕ) : Multiset ℕ), z ≤ r := by
            intro z hz
            rw [Multiset.mem_coe, List.mem_cons] at hz
            rcases hz with rfl | hzt
            · exact le_rfl
            · exact hta_le z hzt
          have hall_b : ∀ z ∈ (((e + 1) :: tb : List ℕ) : Multiset ℕ), z ≤ e + 1 := by
            intro z hz
            rw [Multiset.mem_coe, List.mem_cons] at hz
            rcases hz with rfl | hzt
            · exact le_rfl
            · exact htb_le z hzt
          rcases hrel with ⟨x, y, rest, hy1, hyx, ha_eq, hb_eq⟩ | hdrop
          · -- Case 1: UnitUp
            have hxr : x ≤ r := hall_a x (by rw [ha_eq]; simp)
            rcases hxr.lt_or_eq with hlt | rfl
            · -- Subcase 1.1: x < r, so b₀ = r
              have hr_rest : r ∈ rest := by
                have hm : r ∈ x ::ₘ y ::ₘ rest := by rw [← ha_eq]; simp
                simp only [Multiset.mem_cons] at hm
                rcases hm with h1 | h2 | h3
                · omega
                · omega
                · exact h3
              have hb0_eq : e + 1 = r := by
                apply tx1_head_eq_of_pairwise_mem hpb
                · rw [hb_eq]; simp [hr_rest]
                · intro z hz
                  rw [hb_eq] at hz
                  simp only [Multiset.mem_cons] at hz
                  rcases hz with rfl | rfl | hzr
                  · omega
                  · omega
                  · exact hall_a z (by rw [ha_eq]; simp [hzr])
              let rest' := rest.erase r
              have hrest_eq : rest = r ::ₘ rest' := (Multiset.cons_erase hr_rest).symm
              have hta_coe : (ta : Multiset ℕ) = x ::ₘ y ::ₘ rest' := by
                have h := ha_eq
                rw [hrest_eq, Multiset.cons_swap y r, Multiset.cons_swap x r] at h
                exact (Multiset.cons_inj_right r).mp h
              have htb_coe : (tb : Multiset ℕ) = (x + 1) ::ₘ (y - 1) ::ₘ rest' := by
                have h := hb_eq
                rw [hb0_eq, hrest_eq, Multiset.cons_swap (y - 1) r,
                  Multiset.cons_swap (x + 1) r] at h
                exact (Multiset.cons_inj_right r).mp h
              have hmx : x ∈ ta := Multiset.mem_coe.mp (by rw [hta_coe]; simp)
              obtain ⟨i, hi, hix, hilt, ht1_pw⟩ := tx1_exists_first hta_pw hmx
              let t₁ := ta.set i (x + 1)
              have ht1_coe : (t₁ : Multiset ℕ) = (x + 1) ::ₘ y ::ₘ rest' := by
                have h := tx1_coe_set ta i (x + 1) hi
                rw [hix, hta_coe, Multiset.cons_swap (x + 1) x] at h
                exact (Multiset.cons_inj_right x).mp h
              have hmy : y ∈ t₁ := Multiset.mem_coe.mp (by rw [ht1_coe]; simp)
              obtain ⟨j, hj1, hjy, _, ht2_pw⟩ := tx1_exists_last ht1_pw hmy
              have hj : j < ta.length := by simpa [t₁] using hj1
              have hij : i < j := by
                rcases lt_trichotomy i j with h1 | h2 | h3
                · exact h1
                · subst h2
                  have : (ta.set i (x + 1))[i]'hj1 = x + 1 := by simp
                  omega
                · have : (ta.set i (x + 1))[j]'hj1 = ta[j] := by simp [show i ≠ j by omega]
                  have := hilt j h3
                  omega
              have htaj : ta[j] = y := by
                have : (ta.set i (x + 1))[j]'hj1 = ta[j] := by simp [show i ≠ j by omega]
                omega
              have ht2_coe : ((t₁.set j (y - 1) : List ℕ) : Multiset ℕ) = (tb : Multiset ℕ) := by
                have h := tx1_coe_set t₁ j (y - 1) hj1
                rw [hjy, ht1_coe, Multiset.cons_swap (x + 1) y,
                  Multiset.cons_swap (y - 1) y] at h
                have := (Multiset.cons_inj_right y).mp h
                rw [Multiset.cons_swap (y - 1) (x + 1)] at this
                exact this.trans htb_coe.symm
              have htb_eq : tb = (ta.set i (x + 1)).set j (y - 1) :=
                (tx1_eq_of_pairwise_coe ht2_pw htb_pw ht2_coe).symm
              set L := tx1_decrTop r ta
              have hL_len : L.length = ta.length := tx1_decrTop_length r ta
              have hdt_b : tx1_decrTop (e + 1) tb =
                  (L.set i (if i < r then x else x + 1)).set j
                    (if j < r then y - 2 else y - 1) := by
                rw [hb0_eq, htb_eq, tx1_decrTop_set, tx1_decrTop_set]
                have h1 : (if i < r then x + 1 - 1 else x + 1) = if i < r then x else x + 1 := by
                  split_ifs <;> omega
                have h2 : (if j < r then y - 1 - 1 else y - 1) =
                    if j < r then y - 2 else y - 1 := by split_ifs <;> omega
                rw [h1, h2]
              obtain ⟨s, hsL, hsb⟩ := tx1_coe_set_set_split L i j
                (if i < r then x else x + 1) (if j < r then y - 2 else y - 1)
                (by omega) (by omega) (by omega)
              rw [← hdt_b, ← hb'_coe] at hsb
              rw [← ha'_coe] at hsL
              have hLi : L[i]'(by omega) = if i < r then x - 1 else x := by
                change (tx1_decrTop r ta)[i]'(by rw [tx1_decrTop_length]; omega) = _
                rw [tx1_decrTop_getElem, hix]
              have hLj : L[j]'(by omega) = if j < r then y - 1 else y := by
                change (tx1_decrTop r ta)[j]'(by rw [tx1_decrTop_length]; omega) = _
                rw [tx1_decrTop_getElem, htaj]
              rw [hLi, hLj] at hsL
              by_cases hjr : j < r
              · have hir : i < r := by omega
                have hy2 : 2 ≤ y := by
                  have hpos := tx1_sv_hpos hvb j (by omega)
                  have htbj : tb[j]'(by omega) = y - 1 := by simp [htb_eq]
                  omega
                apply hstep (Or.inl ⟨x - 1, y - 1, s, by omega, by omega, ?_, ?_⟩)
                · simpa [hir, hjr] using hsL
                · have h1 : x - 1 + 1 = x := by omega
                  have h2 : y - 1 - 1 = y - 2 := by omega
                  rw [h1, h2]; simpa [hir, hjr] using hsb
              · by_cases hir : i < r
                · rcases hyx.eq_or_lt with rfl | hylt
                  · have heq : a' = b' := by
                      apply tx1_eq_of_pairwise_coe ha'_pw hb'_pw
                      simp only [hir, hjr, ite_true, ite_false] at hsL hsb
                      rw [hsL, hsb, Multiset.cons_swap]
                    rw [heq]
                  · apply hstep (Or.inl ⟨x - 1, y, s, hy1, by omega, ?_, ?_⟩)
                    · simpa [hir, hjr] using hsL
                    · have h1 : x - 1 + 1 = x := by omega
                      rw [h1]; simpa [hir, hjr] using hsb
                · apply hstep (Or.inl ⟨x, y, s, hy1, hyx, ?_, ?_⟩)
                  · simpa [hir, hjr] using hsL
                  · simpa [hir, hjr] using hsb
            · -- Subcase 1.2: x = r, so b₀ = r + 1
              have hb0_eq : e + 1 = r + 1 := by
                apply tx1_head_eq_of_pairwise_mem hpb
                · rw [hb_eq]; simp
                · intro z hz
                  rw [hb_eq] at hz
                  simp only [Multiset.mem_cons] at hz
                  rcases hz with rfl | rfl | hzr
                  · exact le_rfl
                  · omega
                  · have := hall_a z (by rw [ha_eq]; simp [hzr]); omega
              have hr_lt : r < ta.length := by omega
              have hta_coe : (ta : Multiset ℕ) = y ::ₘ rest :=
                (Multiset.cons_inj_right r).mp ha_eq
              have htb_coe : (tb : Multiset ℕ) = (y - 1) ::ₘ rest := by
                rw [hb0_eq] at hb_eq
                exact (Multiset.cons_inj_right (r + 1)).mp hb_eq
              have hmy : y ∈ ta := Multiset.mem_coe.mp (by rw [hta_coe]; simp)
              obtain ⟨j, hj, hjy, _, hpw_j⟩ := tx1_exists_last hta_pw hmy
              have htb_eq : tb = ta.set j (y - 1) := by
                apply (tx1_eq_of_pairwise_coe hpw_j htb_pw _).symm
                have h := tx1_coe_set ta j (y - 1) hj
                rw [hjy, hta_coe, Multiset.cons_swap (y - 1) y] at h
                exact ((Multiset.cons_inj_right y).mp h).trans htb_coe.symm
              set L := tx1_decrTop r ta
              have hL_len : L.length = ta.length := tx1_decrTop_length r ta
              have htb_r_pos : 1 ≤ tb[r]'(by omega) := tx1_sv_hpos hvb r (by omega)
              have hdt_b : tx1_decrTop (e + 1) tb =
                  (L.set j (if j < r then y - 2 else y - 1)).set r (tb[r]'(by omega) - 1) := by
                have hfirst : tx1_decrTop r tb = L.set j (if j < r then y - 2 else y - 1) := by
                  rw [htb_eq, tx1_decrTop_set]
                  have hs : (if j < r then y - 1 - 1 else y - 1) =
                      if j < r then y - 2 else y - 1 := by split_ifs <;> omega
                  rw [hs]
                rw [hb0_eq, tx1_decrTop_succ r tb (by omega), hfirst]
              by_cases hjr_eq : j = r
              · subst hjr_eq
                have htbr : tb[r]'(by omega) = y - 1 := by simp [htb_eq]
                have hy2 : 2 ≤ y := by omega
                have hdt_b' : tx1_decrTop (e + 1) tb = L.set r (y - 2) := by
                  rw [hdt_b, htbr, if_neg (by omega), tx1_set_set]
                  rw [show y - 1 - 1 = y - 2 by omega]
                obtain ⟨s, hsL, hsb⟩ := tx1_coe_set_split L r (y - 2) (by omega)
                rw [← hdt_b', ← hb'_coe] at hsb
                rw [← ha'_coe] at hsL
                have hLr : L[r]'(by omega) = y := by
                  change (tx1_decrTop r ta)[r]'(by rw [tx1_decrTop_length]; omega) = _
                  rw [tx1_decrTop_getElem, if_neg (by omega), hjy]
                rw [hLr] at hsL
                have hy_le_c : y ≤ c := by
                  rw [← hjy]
                  exact tx1_anti hta_pw (by omega) hr_lt (by omega)
                exact hstep (Or.inr (Or.inr ⟨y, s, hy2, by omega, hsL, hsb⟩))
              · have htbr : tb[r]'(by omega) = ta[r]'hr_lt := by simp [htb_eq, hjr_eq]
                obtain ⟨s, hsL, hsb⟩ := tx1_coe_set_set_split L j r
                  (if j < r then y - 2 else y - 1) (tb[r]'(by omega) - 1)
                  (by omega) (by omega) hjr_eq
                rw [← hdt_b, ← hb'_coe] at hsb
                rw [← ha'_coe] at hsL
                have hLj : L[j]'(by omega) = if j < r then y - 1 else y := by
                  change (tx1_decrTop r ta)[j]'(by rw [tx1_decrTop_length]; omega) = _
                  rw [tx1_decrTop_getElem, hjy]
                have hLr : L[r]'(by omega) = ta[r]'hr_lt := by
                  change (tx1_decrTop r ta)[r]'(by rw [tx1_decrTop_length]; omega) = _
                  rw [tx1_decrTop_getElem, if_neg (by omega)]
                rw [hLj, hLr] at hsL
                rw [htbr] at hsb
                have htar_le_c : ta[r]'hr_lt ≤ c := tx1_anti hta_pw (by omega) hr_lt (by omega)
                have htar_pos : 1 ≤ ta[r]'hr_lt := by omega
                have hu0_pos : 1 ≤ if j < r then y - 1 else y := by
                  by_cases hjlt : j < r
                  · rw [if_pos hjlt]
                    have hpj := tx1_sv_hpos hvb j (by omega)
                    have htbj : tb[j]'(by omega) = y - 1 := by simp [htb_eq]
                    omega
                  · rw [if_neg hjlt]; exact hy1
                have hu0_sub : (if j < r then y - 1 else y) - 1 =
                    if j < r then y - 2 else y - 1 := by split_ifs <;> omega
                rw [← hu0_sub] at hsb
                exact hstep (Or.inr (Or.inl ⟨if j < r then y - 1 else y, ta[r]'hr_lt, s,
                  hu0_pos, htar_pos, by omega, hsL, hsb⟩))
          · -- Case 2: DropTwo
            change (∃ u v rest, _) ∨ (∃ w rest, _) at hdrop
            rw [hc_eq] at hdrop
            rcases hdrop with ⟨u0, v0, rest, hu0, hv0, hv0c, ha_eq0, hb_eq0⟩ |
                ⟨w, rest, hw2, hwc, ha_eq, hb_eq⟩
            · -- Subcase 2.1: distinct u, v; WLOG v ≤ u
              have hwlog : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ v ≤ u ∧ v ≤ c + 1 ∧
                  ((r :: ta : List ℕ) : Multiset ℕ) = u ::ₘ v ::ₘ rest ∧
                  (((e + 1) :: tb : List ℕ) : Multiset ℕ) = (u - 1) ::ₘ (v - 1) ::ₘ rest := by
                by_cases hle : v0 ≤ u0
                · exact ⟨u0, v0, hu0, hv0, hle, hv0c, ha_eq0, hb_eq0⟩
                · refine ⟨v0, u0, hv0, hu0, by omega, by omega, ?_, ?_⟩
                  · rw [ha_eq0, Multiset.cons_swap]
                  · rw [hb_eq0, Multiset.cons_swap]
              obtain ⟨u, v, hu1, hv1, hvu, hvc, ha_eq, hb_eq⟩ := hwlog
              have hur : u ≤ r := hall_a u (by rw [ha_eq]; simp)
              have hb0_le : e + 1 ≤ r := by
                have hm : e + 1 ∈ (u - 1) ::ₘ (v - 1) ::ₘ rest := by rw [← hb_eq]; simp
                simp only [Multiset.mem_cons] at hm
                rcases hm with h1 | h2 | h3
                · omega
                · omega
                · exact hall_a (e + 1) (by rw [ha_eq]; simp [h3])
              rcases hb0_le.eq_or_lt with hb0_eq | hb0_lt
              · -- Subcase 2.1a: b₀ = r
                have hr_rest : r ∈ rest := by
                  have hm : r ∈ (u - 1) ::ₘ (v - 1) ::ₘ rest := by
                    rw [← hb_eq, hb0_eq]; simp
                  simp only [Multiset.mem_cons] at hm
                  rcases hm with h1 | h2 | h3
                  · omega
                  · omega
                  · exact h3
                let rest' := rest.erase r
                have hrest_eq : rest = r ::ₘ rest' := (Multiset.cons_erase hr_rest).symm
                have hta_coe : (ta : Multiset ℕ) = u ::ₘ v ::ₘ rest' := by
                  have h := ha_eq
                  rw [hrest_eq, Multiset.cons_swap v r, Multiset.cons_swap u r] at h
                  exact (Multiset.cons_inj_right r).mp h
                have htb_coe : (tb : Multiset ℕ) = (u - 1) ::ₘ (v - 1) ::ₘ rest' := by
                  have h := hb_eq
                  rw [hb0_eq, hrest_eq, Multiset.cons_swap (v - 1) r,
                    Multiset.cons_swap (u - 1) r] at h
                  exact (Multiset.cons_inj_right r).mp h
                obtain ⟨p, q, hp, hq, hpq, hpu, hqv, hpw2, hcoe2⟩ :=
                  tx1_two_last_dec hta_pw hv1 hvu hta_coe
                have htb_eq : tb = (ta.set p (u - 1)).set q (v - 1) :=
                  (tx1_eq_of_pairwise_coe hpw2 htb_pw (hcoe2.trans htb_coe.symm)).symm
                set L := tx1_decrTop r ta
                have hL_len : L.length = ta.length := tx1_decrTop_length r ta
                let u' := if p < r then u - 1 else u
                let v' := if q < r then v - 1 else v
                have hdt_b : tx1_decrTop (e + 1) tb = (L.set p (u' - 1)).set q (v' - 1) := by
                  rw [hb0_eq, htb_eq, tx1_decrTop_set, tx1_decrTop_set]
                  congr 1
                  · congr 1; simp only [u']; split_ifs <;> omega
                  · simp only [v']; split_ifs <;> omega
                obtain ⟨s, hsL, hsb⟩ := tx1_coe_set_set_split L p q (u' - 1) (v' - 1)
                  (by omega) (by omega) (by omega)
                rw [← hdt_b, ← hb'_coe] at hsb
                rw [← ha'_coe] at hsL
                have hLp : L[p]'(by omega) = u' := by
                  change (tx1_decrTop r ta)[p]'(by rw [tx1_decrTop_length]; omega) = _
                  rw [tx1_decrTop_getElem, hpu]
                have hLq : L[q]'(by omega) = v' := by
                  change (tx1_decrTop r ta)[q]'(by rw [tx1_decrTop_length]; omega) = _
                  rw [tx1_decrTop_getElem, hqv]
                rw [hLp, hLq] at hsL
                have hu'_pos : 1 ≤ u' := by
                  simp only [u']
                  by_cases hpr : p < r
                  · rw [if_pos hpr]
                    have := tx1_sv_hpos hvb p (by omega)
                    have htbp : tb[p]'(by omega) = u - 1 := by
                      simp [htb_eq, show q ≠ p by omega]
                    omega
                  · rw [if_neg hpr]; exact hu1
                have hv'_pos : 1 ≤ v' := by
                  simp only [v']
                  by_cases hqr : q < r
                  · rw [if_pos hqr]
                    have := tx1_sv_hpos hvb q (by omega)
                    have htbq : tb[q]'(by omega) = v - 1 := by simp [htb_eq]
                    omega
                  · rw [if_neg hqr]; exact hv1
                have hv'_le : v' ≤ c := by
                  simp only [v']
                  by_cases hqr : q < r
                  · rw [if_pos hqr]; omega
                  · rw [if_neg hqr, ← hqv]
                    exact tx1_anti hta_pw (by omega) hq (by omega)
                exact hstep (Or.inr (Or.inl ⟨u', v', s, hu'_pos, hv'_pos, by omega, hsL, hsb⟩))
              · -- Subcase 2.1b: b₀ < r, so u = r, b₀ = d ≥ 1
                have hr_nrest : r ∉ rest := fun h => by
                  have := hall_b r (by rw [hb_eq]; simp [h]); omega
                have hu_eq : u = r := by
                  have hm : r ∈ u ::ₘ v ::ₘ rest := by rw [← ha_eq]; simp
                  simp only [Multiset.mem_cons] at hm
                  rcases hm with h1 | h2 | h3
                  · exact h1.symm
                  · omega
                  · exact (hr_nrest h3).elim
                subst hu_eq
                have hb0_eq : e + 1 = d := by
                  have hm : d ∈ (r - 1) ::ₘ (v - 1) ::ₘ rest := by
                    change d ∈ d ::ₘ _; simp
                  have := hall_b d (by rw [hb_eq]; exact hm)
                  omega
                have hd_pos : 1 ≤ d := by omega
                have hta_coe : (ta : Multiset ℕ) = v ::ₘ rest :=
                  (Multiset.cons_inj_right r).mp ha_eq
                have htb_coe : (tb : Multiset ℕ) = (v - 1) ::ₘ rest := by
                  have h := hb_eq
                  have hr1 : r - 1 = d := by omega
                  rw [hb0_eq, hr1] at h
                  exact (Multiset.cons_inj_right d).mp h
                have hrest_le : ∀ z ∈ rest, z ≤ d := fun z hz => by
                  have := hall_b z (by rw [hb_eq]; simp [hz]); omega
                rcases hvu.eq_or_lt with rfl | hv_lt
                · -- v = r: a' = b' by swapping indices 0 and d
                  cases ta with
                  | nil => simp at ha_len
                  | cons ta₀ ts =>
                    have hta0 : ta₀ = r := by
                      apply tx1_head_eq_of_pairwise_mem hta_pw
                      · rw [hta_coe]; simp
                      · intro z hz
                        rw [Multiset.mem_coe] at hz
                        exact hta_le z hz
                    subst hta0
                    have hts_coe : (ts : Multiset ℕ) = rest :=
                      (Multiset.cons_inj_right r).mp hta_coe
                    have hts_pw : ts.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hta_pw).2
                    have hts_le : ∀ z ∈ ts, z ≤ d := fun z hz =>
                      hrest_le z (hts_coe ▸ Multiset.mem_coe.mpr hz)
                    have htb_eq : tb = d :: ts := by
                      apply (tx1_eq_of_pairwise_coe _ htb_pw _).symm
                      · exact List.pairwise_cons.mpr ⟨hts_le, hts_pw⟩
                      · rw [htb_coe, ← hts_coe]; rfl
                    have hts_d_lt : d - 1 < ts.length := by simp at ha_len; omega
                    have htsd : ts[d - 1]'hts_d_lt = d := by
                      have h1 : ts[d - 1]'hts_d_lt ≤ d := hts_le _ (List.getElem_mem _)
                      have h2 : c = ts[d - 1]'hts_d_lt := by
                        simp only [c]
                        cases d with
                        | zero => omega
                        | succ d' => rfl
                      omega
                    set L := tx1_decrTop r (r :: ts)
                    have hL_len : L.length = ts.length + 1 := tx1_decrTop_length _ _
                    have hswap_eq : tx1_decrTop (e + 1) tb = (L.set 0 (d - 1)).set d d := by
                      rw [hb0_eq, htb_eq]
                      apply List.ext_getElem
                      · simp [tx1_decrTop_length, hL_len]
                      · intro i h1 h2
                        rw [tx1_decrTop_getElem, List.getElem_set, List.getElem_set]
                        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
                        · rw [if_pos (by omega : 0 < d), if_neg (by omega), if_pos rfl]
                          rfl
                        · rcases lt_trichotomy i d with hlt | heq | hgt
                          · rw [if_pos hlt, if_neg (by omega), if_neg (by omega)]
                            change (d :: ts)[i]'(by rw [tx1_decrTop_length] at h1; exact h1) - 1 =
                              (tx1_decrTop r (r :: ts))[i]'(by rw [tx1_decrTop_length] at h1 ⊢; simpa using h1)
                            rw [tx1_decrTop_getElem, if_pos (by omega)]
                            cases i with
                            | zero => omega
                            | succ k => rfl
                          · subst heq
                            rw [if_neg (by omega), if_pos rfl]
                            cases i with
                            | zero => omega
                            | succ d' => exact htsd
                          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                            change (d :: ts)[i]'(by rw [tx1_decrTop_length] at h1; exact h1) =
                              (tx1_decrTop r (r :: ts))[i]'(by rw [tx1_decrTop_length] at h1 ⊢; simpa using h1)
                            rw [tx1_decrTop_getElem, if_neg (by omega)]
                            cases i with
                            | zero => omega
                            | succ k => rfl
                    obtain ⟨s, hsL, hsb⟩ := tx1_coe_set_set_split L 0 d (d - 1) d
                      (by omega) (by omega) (by omega)
                    have hL0 : L[0]'(by omega) = d := by
                      change (tx1_decrTop r (r :: ts))[0]'(by rw [tx1_decrTop_length]; simp) = d
                      rw [tx1_decrTop_getElem, if_pos (by omega)]
                      change r - 1 = d; omega
                    have hLd : L[d]'(by omega) = d - 1 := by
                      change (tx1_decrTop r (r :: ts))[d]'(by rw [tx1_decrTop_length]; simp; omega) = d - 1
                      rw [tx1_decrTop_getElem, if_pos (by omega)]
                      cases d with
                      | zero => omega
                      | succ d' =>
                        simp only [List.getElem_cons_succ]
                        exact congrArg (· - 1) htsd
                    have heq : a' = b' := by
                      apply tx1_eq_of_pairwise_coe ha'_pw hb'_pw
                      rw [ha'_coe, hb'_coe, hswap_eq, hsL, hsb, hL0, hLd, Multiset.cons_swap]
                    rw [heq]
                · -- v < r
                  have hmv : v ∈ ta := Multiset.mem_coe.mp (by rw [hta_coe]; simp)
                  obtain ⟨j, hj, hjv, hjgt, hpw_j⟩ := tx1_exists_last hta_pw hmv
                  have htb_eq : tb = ta.set j (v - 1) := by
                    apply (tx1_eq_of_pairwise_coe hpw_j htb_pw _).symm
                    have h := tx1_coe_set ta j (v - 1) hj
                    rw [hjv, hta_coe, Multiset.cons_swap (v - 1) v] at h
                    exact ((Multiset.cons_inj_right v).mp h).trans htb_coe.symm
                  set L := tx1_decrTop d ta
                  have hL_len : L.length = ta.length := tx1_decrTop_length d ta
                  have hdt_a : tx1_decrTop r ta = L.set d (c - 1) :=
                    tx1_decrTop_succ d ta (by omega)
                  have hdt_b : tx1_decrTop (e + 1) tb =
                      L.set j (if j < d then v - 2 else v - 1) := by
                    rw [hb0_eq, htb_eq, tx1_decrTop_set]
                    have hs : (if j < d then v - 1 - 1 else v - 1) =
                        if j < d then v - 2 else v - 1 := by split_ifs <;> omega
                    rw [hs]
                  have hLd : L[d]'(by omega) = c := by
                    change (tx1_decrTop d ta)[d]'(by rw [tx1_decrTop_length]; omega) = c
                    rw [tx1_decrTop_getElem, if_neg (by omega)]
                  rcases lt_trichotomy j d with hlt | heq | hgt
                  · have hcv : c < v := hjgt d (by omega) hlt
                    have hveq : v = c + 1 := by omega
                    have hLj : L[j]'(by omega) = c := by
                      change (tx1_decrTop d ta)[j]'(by rw [tx1_decrTop_length]; omega) = c
                      rw [tx1_decrTop_getElem, if_pos hlt, hjv]; omega
                    have hab : a' = b' := by
                      apply tx1_hh_eq_of_coe
                      rw [hdt_a, hdt_b, if_pos hlt, show v - 2 = c - 1 by omega]
                      exact tx1_coe_set_eq_of_getElem_eq L d j (c - 1) (by omega) (by omega)
                        (by rw [hLd, hLj])
                    rw [hab]
                  · subst heq
                    have hab : a' = b' := by
                      apply tx1_hh_eq_of_coe
                      rw [hdt_a, hdt_b, if_neg (by omega)]
                      have : v = c := hjv.symm
                      rw [this]
                    rw [hab]
                  · have hvc_le : v ≤ c := by
                      rw [← hjv]
                      exact tx1_anti hta_pw (by omega) hj (by omega)
                    have hLj : L[j]'(by omega) = v := by
                      change (tx1_decrTop d ta)[j]'(by rw [tx1_decrTop_length]; omega) = v
                      rw [tx1_decrTop_getElem, if_neg (by omega), hjv]
                    obtain ⟨s, hsa, hsb⟩ := tx1_coe_two_single_sets L d j (c - 1) (v - 1)
                      (by omega) (by omega) hgt
                    rw [hLj] at hsa
                    rw [hLd] at hsb
                    rw [← hdt_a, ← ha'_coe] at hsa
                    have hdt_b' : tx1_decrTop (e + 1) tb = L.set j (v - 1) := by
                      rw [hdt_b, if_neg (by omega)]
                    rw [← hdt_b', ← hb'_coe] at hsb
                    rcases hvc_le.eq_or_lt with rfl | hvclt
                    · have hab : a' = b' := by
                        apply tx1_eq_of_pairwise_coe ha'_pw hb'_pw
                        rw [hsa, hsb, Multiset.cons_swap]
                      rw [hab]
                    · apply hstep (Or.inl ⟨c - 1, v, s, hv1, by omega, hsa, ?_⟩)
                      rwa [show c - 1 + 1 = c by omega]
            · -- Subcase 2.2: single -2 on w
              have hwr : w ≤ r := hall_a w (by rw [ha_eq]; simp)
              have hb0_le : e + 1 ≤ r := by
                have hm : e + 1 ∈ (w - 2) ::ₘ rest := by rw [← hb_eq]; simp
                simp only [Multiset.mem_cons] at hm
                rcases hm with h1 | h2
                · omega
                · exact hall_a (e + 1) (by rw [ha_eq]; simp [h2])
              rcases hb0_le.eq_or_lt with hb0_eq | hb0_lt
              · -- Subcase 2.2a: b₀ = r
                have hr_rest : r ∈ rest := by
                  have hm : r ∈ (w - 2) ::ₘ rest := by rw [← hb_eq, hb0_eq]; simp
                  simp only [Multiset.mem_cons] at hm
                  rcases hm with h1 | h2
                  · omega
                  · exact h2
                let rest' := rest.erase r
                have hrest_eq : rest = r ::ₘ rest' := (Multiset.cons_erase hr_rest).symm
                have hta_coe : (ta : Multiset ℕ) = w ::ₘ rest' := by
                  have h := ha_eq
                  rw [hrest_eq, Multiset.cons_swap w r] at h
                  exact (Multiset.cons_inj_right r).mp h
                have htb_coe : (tb : Multiset ℕ) = (w - 2) ::ₘ rest' := by
                  have h := hb_eq
                  rw [hb0_eq, hrest_eq, Multiset.cons_swap (w - 2) r] at h
                  exact (Multiset.cons_inj_right r).mp h
                have hmw : w ∈ ta := Multiset.mem_coe.mp (by rw [hta_coe]; simp)
                obtain ⟨p, hp, hpw, _, ht1_pw⟩ := tx1_exists_last hta_pw hmw
                let t₁ := ta.set p (w - 1)
                have ht1_coe : (t₁ : Multiset ℕ) = (w - 1) ::ₘ rest' := by
                  have h := tx1_coe_set ta p (w - 1) hp
                  rw [hpw, hta_coe, Multiset.cons_swap (w - 1) w] at h
                  exact (Multiset.cons_inj_right w).mp h
                have hmw1 : w - 1 ∈ t₁ := Multiset.mem_coe.mp (by rw [ht1_coe]; simp)
                obtain ⟨q, hq1, hqw1, hqgt, ht2_pw⟩ := tx1_exists_last ht1_pw hmw1
                have hq : q < ta.length := by simpa [t₁] using hq1
                have htb_eq : tb = t₁.set q (w - 2) := by
                  apply (tx1_eq_of_pairwise_coe ht2_pw htb_pw _).symm
                  have h := tx1_coe_set t₁ q (w - 2) hq1
                  rw [hqw1, ht1_coe, Multiset.cons_swap (w - 2) (w - 1)] at h
                  exact ((Multiset.cons_inj_right (w - 1)).mp h).trans htb_coe.symm
                have hpq_le : p ≤ q := by
                  by_contra hlt
                  have hp1 : p < (ta.set p (w - 1)).length := by simpa using hp
                  have : (ta.set p (w - 1))[p]'hp1 = w - 1 := by simp
                  have := hqgt p hp1 (by omega)
                  omega
                set L := tx1_decrTop r ta
                have hL_len : L.length = ta.length := tx1_decrTop_length r ta
                rcases hpq_le.eq_or_lt with rfl | hpq
                · have htb_eq' : tb = ta.set p (w - 2) := by
                    rw [htb_eq]; exact tx1_set_set ta p (w - 1) (w - 2)
                  let w' := if p < r then w - 1 else w
                  have hdt_b : tx1_decrTop (e + 1) tb = L.set p (w' - 2) := by
                    rw [hb0_eq, htb_eq', tx1_decrTop_set]
                    have hs : (if p < r then w - 2 - 1 else w - 2) = w' - 2 := by
                      simp only [w']; split_ifs <;> omega
                    rw [hs]
                  obtain ⟨s, hsL, hsb⟩ := tx1_coe_set_split L p (w' - 2) (by omega)
                  rw [← hdt_b, ← hb'_coe] at hsb
                  rw [← ha'_coe] at hsL
                  have hLp : L[p]'(by omega) = w' := by
                    change (tx1_decrTop r ta)[p]'(by rw [tx1_decrTop_length]; omega) = _
                    rw [tx1_decrTop_getElem, hpw]
                  rw [hLp] at hsL
                  have hw'_ge2 : 2 ≤ w' := by
                    simp only [w']
                    by_cases hpr : p < r
                    · rw [if_pos hpr]
                      have := tx1_sv_hpos hvb p (by omega)
                      have htbp : tb[p]'(by omega) = w - 2 := by simp [htb_eq']
                      omega
                    · rw [if_neg hpr]; exact hw2
                  have hw'_le : w' ≤ c := by
                    simp only [w']
                    by_cases hpr : p < r
                    · rw [if_pos hpr]; omega
                    · rw [if_neg hpr, ← hpw]
                      exact tx1_anti hta_pw (by omega) hp (by omega)
                  exact hstep (Or.inr (Or.inr ⟨w', s, hw'_ge2, by omega, hsL, hsb⟩))
                · have htaq : ta[q] = w - 1 := by
                    have : (ta.set p (w - 1))[q]'hq1 = ta[q] := by simp [show p ≠ q by omega]
                    omega
                  let u' := if p < r then w - 1 else w
                  let v' := if q < r then w - 2 else w - 1
                  have hdt_b : tx1_decrTop (e + 1) tb = (L.set p (u' - 1)).set q (v' - 1) := by
                    rw [hb0_eq, htb_eq, tx1_decrTop_set, tx1_decrTop_set]
                    have h1 : (if p < r then w - 1 - 1 else w - 1) = u' - 1 := by
                      simp only [u']; split_ifs <;> omega
                    have h2 : (if q < r then w - 2 - 1 else w - 2) = v' - 1 := by
                      simp only [v']; split_ifs <;> omega
                    rw [h1, h2]
                  obtain ⟨s, hsL, hsb⟩ := tx1_coe_set_set_split L p q (u' - 1) (v' - 1)
                    (by omega) (by omega) (by omega)
                  rw [← hdt_b, ← hb'_coe] at hsb
                  rw [← ha'_coe] at hsL
                  have hLp : L[p]'(by omega) = u' := by
                    change (tx1_decrTop r ta)[p]'(by rw [tx1_decrTop_length]; omega) = _
                    rw [tx1_decrTop_getElem, hpw]
                  have hLq : L[q]'(by omega) = v' := by
                    change (tx1_decrTop r ta)[q]'(by rw [tx1_decrTop_length]; omega) = _
                    rw [tx1_decrTop_getElem, htaq]
                    simp only [v']; split_ifs <;> omega
                  rw [hLp, hLq] at hsL
                  have hu'_pos : 1 ≤ u' := by simp only [u']; split_ifs <;> omega
                  have hv'_pos : 1 ≤ v' := by
                    simp only [v']
                    by_cases hqr : q < r
                    · rw [if_pos hqr]
                      have := tx1_sv_hpos hvb q (by omega)
                      have htbq : tb[q]'(by omega) = w - 2 := by simp [htb_eq]
                      omega
                    · rw [if_neg hqr]; omega
                  have hv'_le : v' ≤ c := by simp only [v']; split_ifs <;> omega
                  exact hstep (Or.inr (Or.inl ⟨u', v', s, hu'_pos, hv'_pos, by omega, hsL, hsb⟩))
              · -- Subcase 2.2b: b₀ < r, so w = r ≥ 2, b₀ = d, a' = b'
                have hr_nrest : r ∉ rest := fun h => by
                  have := hall_b r (by rw [hb_eq]; simp [h]); omega
                have hw_eq : w = r := by
                  have hm : r ∈ w ::ₘ rest := by rw [← ha_eq]; simp
                  simp only [Multiset.mem_cons] at hm
                  rcases hm with h1 | h2
                  · exact h1.symm
                  · exact (hr_nrest h2).elim
                subst hw_eq
                have hta_coe : (ta : Multiset ℕ) = rest :=
                  (Multiset.cons_inj_right r).mp ha_eq
                have hta_le_d : ∀ z ∈ ta, z ≤ d := fun z hz => by
                  have := hall_b z (by rw [hb_eq]; simp [hta_coe ▸ Multiset.mem_coe.mpr hz])
                  omega
                have hcd : c = d := by
                  have h1 : c ≤ d := hta_le_d c (List.getElem_mem _)
                  omega
                have hmd : d ∈ ta := hcd ▸ List.getElem_mem (by omega : d < ta.length)
                have hb0_eq : e + 1 = d := by
                  have h1 := hall_b d (by rw [hb_eq]; simp [hta_coe ▸ Multiset.mem_coe.mpr hmd])
                  omega
                obtain ⟨j, hj, hjd, hjgt, hpw_j⟩ := tx1_exists_last hta_pw hmd
                have hdj : d ≤ j := by
                  by_contra hlt
                  have := hjgt d (by omega) (by omega)
                  omega
                have htb_eq : tb = ta.set j (d - 1) := by
                  apply (tx1_eq_of_pairwise_coe hpw_j htb_pw _).symm
                  have h := tx1_coe_set ta j (d - 1) hj
                  rw [hjd, hta_coe] at h
                  have hr2 : r - 2 = d - 1 := by omega
                  rw [hb0_eq, hr2] at hb_eq
                  rw [← hb_eq] at h
                  exact (Multiset.cons_inj_right d).mp h
                set L := tx1_decrTop d ta
                have hL_len : L.length = ta.length := tx1_decrTop_length d ta
                have hdt_a : tx1_decrTop r ta = L.set d (d - 1) := by
                  rw [tx1_decrTop_succ d ta (by omega)]; exact congrArg (L.set d) (by omega)
                have hdt_b : tx1_decrTop (e + 1) tb = L.set j (d - 1) := by
                  rw [hb0_eq, htb_eq, tx1_decrTop_set, if_neg (by omega)]
                have hLd : L[d]'(by omega) = d := by
                  change (tx1_decrTop d ta)[d]'(by rw [tx1_decrTop_length]; omega) = d
                  rw [tx1_decrTop_getElem, if_neg (by omega)]; exact hcd
                have hLj : L[j]'(by omega) = d := by
                  change (tx1_decrTop d ta)[j]'(by rw [tx1_decrTop_length]; omega) = d
                  rw [tx1_decrTop_getElem, if_neg (by omega)]; exact hjd
                have hab : a' = b' := by
                  apply tx1_hh_eq_of_coe
                  rw [hdt_a, hdt_b]
                  exact tx1_coe_set_eq_of_getElem_eq L d j (d - 1) (by omega) (by omega)
                    (by rw [hLd, hLj])
                rw [hab]

private noncomputable def tx1_degSeq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)

private lemma tx1_exists_private_nbr {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] {x y : β}
    (_hxy : x ≠ y) (hdeg : H.degree y < H.degree x) :
    ∃ w : β, w ≠ x ∧ w ≠ y ∧ H.Adj x w ∧ ¬ H.Adj y w := by
  have hlt : ((H.neighborFinset y).erase x).card < ((H.neighborFinset x).erase y).card := by
    by_cases hadj : H.Adj x y
    · have h1 : y ∈ H.neighborFinset x := tx1_mem_nbr.mpr hadj
      have h2 : x ∈ H.neighborFinset y := tx1_mem_nbr.mpr hadj.symm
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h2,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      have hdy : 1 ≤ H.degree y := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, h2⟩
      omega
    · have h1 : y ∉ H.neighborFinset x := fun h => hadj (tx1_mem_nbr.mp h)
      have h2 : x ∉ H.neighborFinset y := fun h => hadj (tx1_mem_nbr.mp h).symm
      rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg
  obtain ⟨w, hwx, hwy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne_y : w ≠ y := Finset.ne_of_mem_erase hwx
  have hadj_x : H.Adj x w := tx1_mem_nbr.mp (Finset.mem_of_mem_erase hwx)
  have hne_x : w ≠ x := (H.ne_of_adj hadj_x).symm
  have hnadj_y : ¬ H.Adj y w := fun h =>
    hwy (Finset.mem_erase.mpr ⟨hne_x, tx1_mem_nbr.mpr h⟩)
  exact ⟨w, hne_x, hne_y, hadj_x, hnadj_y⟩

private def tx1_moveAdj {β : Type*} [DecidableEq β]
    (H : SimpleGraph β) (x y w a b : β) : Prop :=
  (H.Adj a b ∧ s(a, b) ≠ s(x, w)) ∨ s(a, b) = s(y, w)

private instance tx1_decMoveAdj {β : Type*} [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (x y w : β) :
    DecidableRel (tx1_moveAdj H x y w) := fun a b => by
  unfold tx1_moveAdj
  infer_instance

private def tx1_moveEdge {β : Type*} [DecidableEq β]
    (H : SimpleGraph β) (x y w : β) (hwy : w ≠ y) : SimpleGraph β where
  Adj := tx1_moveAdj H x y w
  symm := ⟨fun a b h => by
    unfold tx1_moveAdj at h ⊢
    rw [Sym2.eq_swap]
    rcases h with ⟨hab, hne⟩ | heq
    · exact Or.inl ⟨hab.symm, hne⟩
    · exact Or.inr heq⟩
  loopless := ⟨fun a h => by
    unfold tx1_moveAdj at h
    rcases h with ⟨haa, _⟩ | heq
    · exact H.loopless.irrefl a haa
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hwy (h2.symm.trans h1)
      · exact hwy (h1.symm.trans h2)⟩

private instance tx1_decMoveEdge {β : Type*} [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (x y w : β) (hwy : w ≠ y) :
    DecidableRel (tx1_moveEdge H x y w hwy).Adj :=
  tx1_decMoveAdj H x y w

private lemma tx1_moveEdge_deg_x {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] {x y w : β}
    (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (hxw : H.Adj x w) :
    (tx1_moveEdge H x y w hwy).degree x = H.degree x - 1 := by
  have hnf : (tx1_moveEdge H x y w hwy).neighborFinset x = (H.neighborFinset x).erase w := by
    ext b
    rw [tx1_mem_nbr, Finset.mem_erase, tx1_mem_nbr]
    constructor
    · intro h
      rcases h with ⟨hxb, hne⟩ | heq
      · exact ⟨fun hbw => hne (hbw ▸ rfl), hxb⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hxy h1).elim
        · exact (hwx h1.symm).elim
    · rintro ⟨hbw, hxb⟩
      refine Or.inl ⟨hxb, fun heq => ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbw h2
      · exact hwx h1.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
    Finset.card_erase_of_mem (tx1_mem_nbr.mpr hxw), SimpleGraph.card_neighborFinset_eq_degree]

private lemma tx1_moveEdge_deg_y {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] {x y w : β}
    (hxy : x ≠ y) (hwy : w ≠ y) (hyw : ¬ H.Adj y w) :
    (tx1_moveEdge H x y w hwy).degree y = H.degree y + 1 := by
  have hnf : (tx1_moveEdge H x y w hwy).neighborFinset y = insert w (H.neighborFinset y) := by
    ext b
    rw [tx1_mem_nbr, Finset.mem_insert, tx1_mem_nbr]
    constructor
    · intro h
      rcases h with ⟨hyb, _⟩ | heq
      · exact Or.inr hyb
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl h2
        · exact (hwy h1.symm).elim
    · rintro (rfl | hyb)
      · exact Or.inr rfl
      · refine Or.inl ⟨hyb, fun heq => ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy h1.symm
        · exact hwy h1.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
    Finset.card_insert_of_notMem (fun h => hyw (tx1_mem_nbr.mp h)),
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma tx1_moveEdge_deg_other {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] {x y w u : β}
    (hwx : w ≠ x) (hwy : w ≠ y) (hxw : H.Adj x w) (hyw : ¬ H.Adj y w)
    (hux : u ≠ x) (huy : u ≠ y) :
    (tx1_moveEdge H x y w hwy).degree u = H.degree u := by
  by_cases huw : u = w
  · rw [huw]
    have hnf : (tx1_moveEdge H x y w hwy).neighborFinset w =
        insert y ((H.neighborFinset w).erase x) := by
      ext b
      rw [tx1_mem_nbr, Finset.mem_insert, Finset.mem_erase, tx1_mem_nbr]
      constructor
      · intro h
        rcases h with ⟨hub, hne⟩ | heq
        · refine Or.inr ⟨fun hbx => hne ?_, hub⟩
          rw [hbx, Sym2.eq_swap]
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hwy h1).elim
          · exact Or.inl h2
      · rintro (rfl | ⟨hbx, hub⟩)
        · exact Or.inr Sym2.eq_swap
        · refine Or.inl ⟨hub, fun heq => ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hwx h1
          · exact hbx h2
    have hx_mem : x ∈ H.neighborFinset w := tx1_mem_nbr.mpr hxw.symm
    have hy_nmem : y ∉ (H.neighborFinset w).erase x := fun h =>
      hyw (tx1_mem_nbr.mp (Finset.mem_of_mem_erase h)).symm
    have hpos : 1 ≤ (H.neighborFinset w).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      Finset.card_insert_of_notMem hy_nmem, Finset.card_erase_of_mem hx_mem,
      SimpleGraph.card_neighborFinset_eq_degree]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
    omega
  · have hnf : (tx1_moveEdge H x y w hwy).neighborFinset u = H.neighborFinset u := by
      ext b
      rw [tx1_mem_nbr, tx1_mem_nbr]
      constructor
      · intro h
        rcases h with ⟨hub, _⟩ | heq
        · exact hub
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (huy h1).elim
          · exact (huw h1).elim
      · intro hub
        refine Or.inl ⟨hub, fun heq => ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hux h1
        · exact huw h1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      SimpleGraph.card_neighborFinset_eq_degree]

private instance tx1_induceDec {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] (s : Set α) :
    DecidableRel (G.induce s).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))

private lemma tx1_indepNum_induce_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (s : Set α) :
    (G.induce s).indepNum ≤ G.indepNum := by
  have : Finite s := Subtype.finite
  obtain ⟨I, hI⟩ := (G.induce s).maximumIndepSet_exists
  rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum I hI]
  let I' : Finset α := I.map (Function.Embedding.subtype _)
  have hcard : I'.card = I.card := Finset.card_map _
  rw [← hcard]
  refine SimpleGraph.IsIndepSet.card_le_indepNum ?_
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact hI.isIndepSet (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
    (fun hab => hxy (congrArg Subtype.val hab))

private lemma tx1_stepValid_and_residue_le.{u} :
    ∀ n (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      Fintype.card α = n →
      tx1_StepValid (tx1_degSeq G) ∧ residue G ≤ G.indepNum := by
  intro n
  refine Nat.strong_induction_on n fun n ih α _ _ G _ hcard_α => ?_
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard_α
    have hseq : tx1_degSeq G = [] := by
      unfold tx1_degSeq
      simp [Finset.univ_eq_empty]
    refine ⟨hseq ▸ tx1_StepValid.nil, ?_⟩
    change residueAux (tx1_degSeq G) ≤ G.indepNum
    rw [hseq, tx1_residueAux_nil]
    exact Nat.zero_le _
  · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, _, hv_max⟩ :=
      Finset.exists_max_image Finset.univ (fun w => G.degree w) Finset.univ_nonempty
    cases hdv : G.degree v with
    | zero =>
      have hall0 : ∀ w : α, G.degree w = 0 := fun w => by
        have := hv_max w (Finset.mem_univ w); omega
      have hlen : (tx1_degSeq G).length = n := by
        unfold tx1_degSeq; simp [hcard_α]
      cases hseq : tx1_degSeq G with
      | nil => rw [hseq] at hlen; simp at hlen; omega
      | cons d0 ts =>
        have hd0 : d0 = 0 := by
          have hm : d0 ∈ (tx1_degSeq G : Multiset ℕ) := by rw [hseq]; simp
          unfold tx1_degSeq at hm
          rw [Multiset.sort_eq, Multiset.mem_map] at hm
          rcases hm with ⟨w, _, rfl⟩
          exact hall0 w
        subst hd0
        refine ⟨tx1_StepValid.zero ts, ?_⟩
        change residueAux (tx1_degSeq G) ≤ G.indepNum
        rw [hseq, tx1_residueAux_zero]
        rw [hseq, List.length_cons] at hlen
        have hind : G.IsIndepSet (Finset.univ : Finset α) := by
          intro x _ y _ _ hadj
          have hpos : 1 ≤ G.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨y, tx1_mem_nbr.mpr hadj⟩
          have := hall0 x
          omega
        have hle := hind.card_le_indepNum
        rw [Finset.card_univ, hcard_α] at hle
        omega
    | succ d =>
      let β := {u : α // u ≠ v}
      have hmap_univ : (Finset.univ : Finset β).map (Function.Embedding.subtype _) =
          Finset.univ.erase v := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_subtype, true_and,
          Finset.mem_erase, and_true]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      have hcard_β : Fintype.card β = n - 1 := by
        rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.subtype _), hmap_univ,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard_α]
      have hβ_sv : ∀ (H : SimpleGraph β) [DecidableRel H.Adj],
          tx1_StepValid (tx1_degSeq H) := fun H _ =>
        (ih (n - 1) (by omega) β H hcard_β).1
      let degV : β → ℕ := fun u => G.degree u.1
      let t : List ℕ := (Finset.univ.val.map degV).sort (· ≥ ·)
      have hG_seq : tx1_degSeq G = (d + 1) :: t := by
        unfold tx1_degSeq
        have huniv_val : (Finset.univ : Finset α).val = v ::ₘ (Finset.univ.erase v).val := by
          rw [Finset.erase_val]
          exact (Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ v))).symm
        have herase_val : (Finset.univ.erase v).val =
            (Finset.univ : Finset β).val.map Subtype.val := by
          simpa [Finset.map_val] using congrArg Finset.val hmap_univ.symm
        rw [huniv_val, Multiset.map_cons, hdv, herase_val, Multiset.map_map]
        apply Multiset.sort_cons
        intro b hb
        rw [Multiset.mem_map] at hb
        rcases hb with ⟨u, _, rfl⟩
        have := hv_max u.1 (Finset.mem_univ u.1)
        change G.degree u.1 ≤ d + 1
        omega
      have hinner : ∀ M (H : SimpleGraph β) [DecidableRel H.Adj] (S : Finset β),
          S.card = d + 1 →
          (∀ u : β, H.degree u + (if u ∈ S then 1 else 0) = degV u) →
          (∑ u : β, degV u) - (∑ u ∈ S, degV u) = M →
          tx1_StepValid (tx1_degSeq G) ∧ residue G ≤ residue H := by
        intro M
        refine Nat.strong_induction_on M fun M ihM H _ S hScard hHdeg hMeq => ?_
        by_cases htop : ∀ x : β, x ∉ S → ∀ y : β, y ∈ S → degV x ≤ degV y
        · -- S is a top-(d+1) degree subset: HH(tx1_degSeq G) = tx1_degSeq H
          let lS : List ℕ := (S.val.map degV).sort (· ≥ ·)
          let lC : List ℕ := (Sᶜ.val.map degV).sort (· ≥ ·)
          have hlS_len : lS.length = d + 1 := by
            simp only [lS, Multiset.length_sort, Multiset.card_map, Finset.card_val, hScard]
          have hpw_app : (lS ++ lC).Pairwise (· ≥ ·) := by
            rw [List.pairwise_append]
            refine ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, fun a ha b hb => ?_⟩
            simp only [lS, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val] at ha
            simp only [lC, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val,
              Finset.mem_compl] at hb
            rcases ha with ⟨y, hy, rfl⟩
            rcases hb with ⟨x, hx, rfl⟩
            exact htop x hx y hy
          have hval_split : (Finset.univ : Finset β).val = S.val + Sᶜ.val := by
            have hu : S.disjUnion Sᶜ disjoint_compl_right = Finset.univ := by
              ext x; simp
            have hv := congrArg Finset.val hu.symm
            rwa [Finset.disjUnion_val] at hv
          have ht_eq : t = lS ++ lC := by
            apply tx1_eq_of_pairwise_coe (Multiset.pairwise_sort _ _) hpw_app
            simp only [Multiset.sort_eq, ← Multiset.coe_add, lS, lC, hval_split,
              Multiset.map_add]
          have hhh_eq : havelHakimiStep ((d + 1) :: t) = tx1_degSeq H := by
            apply tx1_eq_of_pairwise_coe (tx1_hh_pairwise _ _) (Multiset.pairwise_sort _ _)
            rw [tx1_hh_coe]
            rw [Multiset.sort_eq, hval_split, Multiset.map_add, ht_eq]
            unfold tx1_decrTop
            rw [List.take_left' hlS_len, List.drop_left' hlS_len, ← Multiset.coe_add,
              ← Multiset.map_coe]
            dsimp only [lS, lC]
            rw [Multiset.sort_eq, Multiset.sort_eq, Multiset.map_map]
            congr 1
            · refine Multiset.map_congr rfl fun u hu => ?_
              have h := hHdeg u
              rw [if_pos (Finset.mem_val.mp hu)] at h
              change degV u - 1 = H.degree u
              omega
            · refine Multiset.map_congr rfl fun u hu => ?_
              have h := hHdeg u
              have hnu : u ∉ S := Finset.mem_compl.mp (Finset.mem_val.mp hu)
              rw [if_neg hnu] at h
              omega
          have ht_len : d + 1 ≤ t.length := by rw [ht_eq, List.length_append, hlS_len]; omega
          have ht_pos : ∀ i (hi : i < d + 1), 1 ≤ t[i]'(by omega) := by
            intro i hi
            have hm : t[i]'(by omega) ∈ lS := by
              have htake : t.take (d + 1) = lS := by rw [ht_eq, List.take_left' hlS_len]
              rw [← htake]
              have hti : i < (t.take (d + 1)).length := by simp; omega
              have hget : (t.take (d + 1))[i]'hti = t[i]'(by omega) := List.getElem_take
              rw [← hget]
              exact List.getElem_mem hti
            simp only [lS, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val] at hm
            rcases hm with ⟨u, hu, heq⟩
            rw [← heq]
            have h := hHdeg u
            rw [if_pos hu] at h
            omega
          have hsv_G : tx1_StepValid (tx1_degSeq G) := by
            rw [hG_seq]
            exact tx1_StepValid.succ d t ht_len ht_pos (hhh_eq ▸ hβ_sv H)
          refine ⟨hsv_G, ?_⟩
          change residueAux (tx1_degSeq G) ≤ residueAux (tx1_degSeq H)
          rw [hG_seq, tx1_residueAux_succ, hhh_eq]
        · -- Found x ∉ S, y ∈ S with degV y < degV x: move one edge in H
          push Not at htop
          rcases htop with ⟨x, hx, y, hy, hlt_deg⟩
          have hxy : x ≠ y := fun h => hx (h ▸ hy)
          have hHx : H.degree x = degV x := by
            have := hHdeg x; rw [if_neg hx] at this; omega
          have hHy : H.degree y + 1 = degV y := by
            have := hHdeg y; rw [if_pos hy] at this; omega
          obtain ⟨w, hwx, hwy, hxw, hyw⟩ := tx1_exists_private_nbr H hxy (by omega)
          let H' := tx1_moveEdge H x y w hwy
          let S' := insert x (S.erase y)
          have hx_ne : x ∉ S.erase y := fun h => hx (Finset.mem_of_mem_erase h)
          have hS'card : S'.card = d + 1 := by
            rw [Finset.card_insert_of_notMem hx_ne, Finset.card_erase_of_mem hy, hScard]
            omega
          have hH'x : H'.degree x = H.degree x - 1 :=
            tx1_moveEdge_deg_x H hxy hwx hwy hxw
          have hH'y : H'.degree y = H.degree y + 1 :=
            tx1_moveEdge_deg_y H hxy hwy hyw
          have hH'o : ∀ u : β, u ≠ x → u ≠ y → H'.degree u = H.degree u := fun u hux huy =>
            tx1_moveEdge_deg_other H hwx hwy hxw hyw hux huy
          have hH'deg : ∀ u : β, H'.degree u + (if u ∈ S' then 1 else 0) = degV u := by
            intro u
            by_cases hux : u = x
            · subst hux
              rw [hH'x, if_pos (Finset.mem_insert_self _ _)]
              omega
            · by_cases huy : u = y
              · subst huy
                have hny : u ∉ S' := by
                  simp only [S', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
                  exact ⟨hux, fun h => (h rfl).elim⟩
                rw [hH'y, if_neg hny]
                omega
              · have hmem_iff : u ∈ S' ↔ u ∈ S := by
                  simp [S', hux, huy]
                rw [hH'o u hux huy]
                by_cases huS : u ∈ S
                · rw [if_pos (hmem_iff.mpr huS)]
                  have h := hHdeg u; rw [if_pos huS] at h; exact h
                · rw [if_neg (fun hm => huS (hmem_iff.mp hm))]
                  have h := hHdeg u; rw [if_neg huS] at h; exact h
          have hsum_gt : ∑ u ∈ S, degV u < ∑ u ∈ S', degV u := by
            have h1 : ∑ u ∈ S', degV u = degV x + ∑ u ∈ S.erase y, degV u :=
              Finset.sum_insert hx_ne
            have h2 : degV y + ∑ u ∈ S.erase y, degV u = ∑ u ∈ S, degV u :=
              Finset.add_sum_erase S degV hy
            omega
          have hsum_le : ∑ u ∈ S', degV u ≤ ∑ u : β, degV u :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ S')
          have hM' : (∑ u : β, degV u) - ∑ u ∈ S', degV u < M := by omega
          obtain ⟨hsv_G, hres_le⟩ := ihM _ hM' H' S' hS'card hH'deg rfl
          refine ⟨hsv_G, le_trans hres_le ?_⟩
          have hup : tx1_UnitUp (tx1_degSeq H') (tx1_degSeq H) := by
            let rem : Finset β := (Finset.univ.erase x).erase y
            have hy_mem : y ∈ Finset.univ.erase x :=
              Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
            have huniv_val : (Finset.univ : Finset β).val = x ::ₘ y ::ₘ rem.val := by
              have h1 : (Finset.univ : Finset β).val = x ::ₘ (Finset.univ.erase x).val := by
                rw [Finset.erase_val]
                exact (Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ x))).symm
              have h2 : (Finset.univ.erase x).val = y ::ₘ rem.val := by
                rw [Finset.erase_val]
                exact (Multiset.cons_erase (Finset.mem_val.mpr hy_mem)).symm
              rw [h1, h2]
            have hrem_eq : rem.val.map (fun u => H'.degree u) =
                rem.val.map (fun u => H.degree u) := by
              refine Multiset.map_congr rfl fun u hu => ?_
              have hm := Finset.mem_val.mp hu
              have huy : u ≠ y := Finset.ne_of_mem_erase hm
              have hux : u ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
              exact hH'o u hux huy
            refine ⟨H.degree x - 1, H.degree y + 1, rem.val.map (fun u => H.degree u),
              by omega, by omega, ?_, ?_⟩
            · unfold tx1_degSeq
              rw [Multiset.sort_eq, huniv_val, Multiset.map_cons, Multiset.map_cons,
                hH'x, hH'y, hrem_eq]
            · unfold tx1_degSeq
              rw [Multiset.sort_eq, huniv_val, Multiset.map_cons, Multiset.map_cons]
              rw [show H.degree x - 1 + 1 = H.degree x by omega,
                show H.degree y + 1 - 1 = H.degree y by omega]
          change residueAux (tx1_degSeq H') ≤ residueAux (tx1_degSeq H)
          exact tx1_residueAux_mono (n - 1) (tx1_degSeq H') (tx1_degSeq H)
            (by unfold tx1_degSeq; simp [hcard_β])
            (by unfold tx1_degSeq; simp [hcard_β])
            (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
            (hβ_sv H') (hβ_sv H) (Or.inl hup)
      let S₀ : Finset β := Finset.univ.filter (fun u : β => G.Adj v u.1)
      have hS₀_map : S₀.map (Function.Embedding.subtype _) = G.neighborFinset v := by
        ext x
        rw [Finset.mem_map, tx1_mem_nbr]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rw [@Finset.mem_filter] at ha
          exact ha.2
        · intro hvx
          refine ⟨⟨x, (G.ne_of_adj hvx).symm⟩, ?_, rfl⟩
          rw [@Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hvx⟩
      have hS₀_card : S₀.card = d + 1 := by
        rw [← Finset.card_map (Function.Embedding.subtype _), hS₀_map,
          SimpleGraph.card_neighborFinset_eq_degree, hdv]
      have hH₀_deg : ∀ u : β,
          (G.induce {w : α | w ≠ v}).degree u + (if u ∈ S₀ then 1 else 0) = degV u := by
        intro u
        have hnm : ((G.induce {w : α | w ≠ v}).neighborFinset u).map
            (Function.Embedding.subtype _) = (G.neighborFinset u.1).erase v := by
          ext x
          rw [Finset.mem_map, Finset.mem_erase, tx1_mem_nbr]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨a.2, (tx1_mem_nbr (G := G.induce {w : α | w ≠ v})).mp ha⟩
          · rintro ⟨hxv, hux⟩
            exact ⟨⟨x, hxv⟩, (tx1_mem_nbr (G := G.induce {w : α | w ≠ v})).mpr hux, rfl⟩
        have hc : (G.induce {w : α | w ≠ v}).degree u = ((G.neighborFinset u.1).erase v).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← Finset.card_map (Function.Embedding.subtype _), hnm]
        rw [hc]
        by_cases hu : u ∈ S₀
        · rw [if_pos hu]
          rw [@Finset.mem_filter] at hu
          have hvm : v ∈ G.neighborFinset u.1 := tx1_mem_nbr.mpr hu.2.symm
          have hpos : 1 ≤ (G.neighborFinset u.1).card := Finset.card_pos.mpr ⟨v, hvm⟩
          rw [Finset.card_erase_of_mem hvm, SimpleGraph.card_neighborFinset_eq_degree]
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
          change G.degree u.1 - 1 + 1 = G.degree u.1
          omega
        · rw [if_neg hu]
          have hvnm : v ∉ G.neighborFinset u.1 := fun h => by
            apply hu
            rw [@Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (tx1_mem_nbr.mp h).symm⟩
          rw [Finset.erase_eq_of_notMem hvnm, SimpleGraph.card_neighborFinset_eq_degree]
          rfl
      obtain ⟨hsv_G, hres_H₀⟩ :=
        hinner _ (G.induce {w : α | w ≠ v}) S₀ hS₀_card hH₀_deg rfl
      refine ⟨hsv_G, le_trans hres_H₀
        (le_trans (ih (n - 1) (by omega) β (G.induce {w : α | w ≠ v}) hcard_β).2 ?_)⟩
      exact tx1_indepNum_induce_le G {w : α | w ≠ v}

/-- Favaron–Mahéo–Saclé (1991): the Havel–Hakimi residue is at most the independence number. -/
theorem tx1_residue_le_indepNum.{u} {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    residue G ≤ G.indepNum :=
  (tx1_stepValid_and_residue_le (Fintype.card α) α G rfl).2

/- ### Part B: Caro–Wei inequality -/

private lemma tx1_caro_wei_aux.{u} :
    ∀ n (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      Fintype.card α = n →
      (∑ v : α, (1 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ)) ≤ (G.indepNum : ℝ) := by
  intro n
  refine Nat.strong_induction_on n fun n ih α _ _ G _ hcard_α => ?_
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard_α
    simp [Finset.univ_eq_empty]
  · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, _, hv_min⟩ :=
      Finset.exists_min_image Finset.univ (fun w => G.degree w) Finset.univ_nonempty
    let Ncl : Finset α := insert v (G.neighborFinset v)
    have hvn : v ∉ G.neighborFinset v := fun h => G.loopless.irrefl v (tx1_mem_nbr.mp h)
    have hNcl_card : Ncl.card = G.degree v + 1 := by
      rw [Finset.card_insert_of_notMem hvn, SimpleGraph.card_neighborFinset_eq_degree]
    have hsplit : (∑ w : α, (1 : ℝ) / ((G.degree w + 1 : ℕ) : ℝ)) =
        (∑ w ∈ Ncl, (1 : ℝ) / ((G.degree w + 1 : ℕ) : ℝ)) +
        (∑ w ∈ Nclᶜ, (1 : ℝ) / ((G.degree w + 1 : ℕ) : ℝ)) :=
      (Finset.sum_add_sum_compl Ncl _).symm
    have hdv_pos : (0 : ℝ) < ((G.degree v + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hpart1 : (∑ w ∈ Ncl, (1 : ℝ) / ((G.degree w + 1 : ℕ) : ℝ)) ≤ 1 := by
      calc (∑ w ∈ Ncl, (1 : ℝ) / ((G.degree w + 1 : ℕ) : ℝ))
          ≤ ∑ _w ∈ Ncl, (1 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hle : ((G.degree v + 1 : ℕ) : ℝ) ≤ ((G.degree w + 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.succ_le_succ (hv_min w (Finset.mem_univ w)))
            exact one_div_le_one_div_of_le hdv_pos hle
        _ = (Ncl.card : ℝ) * ((1 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [hNcl_card]
            field_simp [hdv_pos.ne']
    let β := {w : α // w ∉ Ncl}
    have hmap : (Finset.univ : Finset β).map (Function.Embedding.subtype _) = Nclᶜ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_subtype, true_and,
        Finset.mem_compl]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    have hcard_β : Fintype.card β = Nclᶜ.card := by
      rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.subtype _), hmap]
    have hlt_n : Fintype.card β < n := by
      have htot := Finset.card_add_card_compl Ncl
      rw [hcard_α] at htot
      omega
    have hpart2 : (∑ w ∈ Nclᶜ, (1 : ℝ) / ((G.degree w + 1 : ℕ) : ℝ)) ≤
        ((G.induce {w : α | w ∉ Ncl}).indepNum : ℝ) := by
      rw [← hmap, Finset.sum_map]
      refine le_trans ?_ (ih (Fintype.card β) hlt_n β (G.induce {w : α | w ∉ Ncl}) rfl)
      refine Finset.sum_le_sum fun u _ => ?_
      have hd_le : (G.induce {w : α | w ∉ Ncl}).degree u ≤ G.degree u.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_map (Function.Embedding.subtype _)]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_map] at hx
        rcases hx with ⟨a, ha, rfl⟩
        exact tx1_mem_nbr.mpr ((tx1_mem_nbr (G := G.induce {w : α | w ∉ Ncl})).mp ha)
      have hpos : (0 : ℝ) < (((G.induce {w : α | w ∉ Ncl}).degree u + 1 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.succ_pos _)
      exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (Nat.succ_le_succ hd_le))
    have halpha : (G.induce {w : α | w ∉ Ncl}).indepNum + 1 ≤ G.indepNum := by
      obtain ⟨I, hI⟩ := (G.induce {w : α | w ∉ Ncl}).maximumIndepSet_exists
      rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum I hI]
      let I' : Finset α := insert v (I.map (Function.Embedding.subtype _))
      have hv_nmem : v ∉ I.map (Function.Embedding.subtype _) := by
        rw [Finset.mem_map]
        rintro ⟨a, _, hav⟩
        apply a.2
        change a.1 = v at hav
        rw [hav]
        exact Finset.mem_insert_self v _
      have hI'_card : I'.card = I.card + 1 := by
        rw [Finset.card_insert_of_notMem hv_nmem, Finset.card_map]
      rw [← hI'_card]
      refine SimpleGraph.IsIndepSet.card_le_indepNum ?_
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map] at hx hy
      rcases hx with rfl | ⟨a, ha, rfl⟩
      · rcases hy with rfl | ⟨b, _, rfl⟩
        · exact (hxy rfl).elim
        · exact fun hadj => b.2 (Finset.mem_insert_of_mem (tx1_mem_nbr.mpr hadj))
      · rcases hy with rfl | ⟨b, hb, rfl⟩
        · exact fun hadj => a.2 (Finset.mem_insert_of_mem (tx1_mem_nbr.mpr hadj.symm))
        · exact hI.isIndepSet (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
            (fun hab => hxy (congrArg Subtype.val hab))
    have halpha_r : ((G.induce {w : α | w ∉ Ncl}).indepNum : ℝ) + 1 ≤ (G.indepNum : ℝ) := by
      exact_mod_cast halpha
    linarith only [hsplit, hpart1, hpart2, halpha_r]

/-- Caro–Wei inequality: `∑ v, 1 / (d(v) + 1) ≤ α(G)`. -/
theorem tx1_caro_wei.{u} {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    (∑ v : α, (1 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ)) ≤ (G.indepNum : ℝ) :=
  tx1_caro_wei_aux (Fintype.card α) α G rfl

/- ### Part C: Annihilation number bound `a(G) ≤ (Δ - 1) * α(G)` -/

private lemma tx1_annihilation_le_of {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ S : Multiset ℕ, S ≤ degreeMultiset G → S.sum ≤ G.edgeFinset.card → S.card ≤ k) :
    G.annihilationNumber ≤ k := by
  change (Finset.Iic (degreeMultiset G) |>.filter (fun S ↦ S.sum ≤ G.edgeFinset.card)).sup
    Multiset.card ≤ k
  refine Finset.sup_le fun S hS => ?_
  rw [@Finset.mem_filter] at hS
  exact h S (Finset.mem_Iic.mp hS.1) hS.2

private lemma tx1_multiset_map_sum_le {S M : Multiset ℕ} (h : S ≤ M) (f : ℕ → ℕ) :
    (S.map f).sum ≤ (M.map f).sum := by
  obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.sum_add]
  omega

private lemma tx1_indepNum_of_coloringTwo {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) (c : H.Coloring (Fin 2)) :
    (Fintype.card β + 1) / 2 ≤ H.indepNum := by
  let A : Finset β := Finset.univ.filter (fun v => c v = 0)
  let B : Finset β := Finset.univ.filter (fun v => c v = 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rw [@Finset.mem_filter] at hvA hvB
    have h01 : (0 : Fin 2) = 1 := hvA.2.symm.trans hvB.2
    exact absurd h01 (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    match c v with
    | ⟨0, _⟩ => exact Or.inl ⟨Finset.mem_univ v, rfl⟩
    | ⟨1, _⟩ => exact Or.inr ⟨Finset.mem_univ v, rfl⟩
  have hsum : A.card + B.card = Fintype.card β := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hA : A.card ≤ H.indepNum := by
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun u hu v hv _ hadj => ?_
    rw [Finset.mem_coe, @Finset.mem_filter] at hu hv
    exact c.valid hadj (hu.2.trans hv.2.symm)
  have hB : B.card ≤ H.indepNum := by
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun u hu v hv _ hadj => ?_
    rw [Finset.mem_coe, @Finset.mem_filter] at hu hv
    exact c.valid hadj (hu.2.trans hv.2.symm)
  omega

private lemma tx1_walk_length_pos {β : Type*} {H : SimpleGraph β} {u v : β}
    (p : H.Walk u v) (h : u ≠ v) : 1 ≤ p.length := by
  cases p with
  | nil => exact (h rfl).elim
  | cons _ r => change 1 ≤ r.length + 1; omega

private lemma tx1_walk_last_edge {β : Type*} {H : SimpleGraph β} {u x : β}
    (p : H.Walk u x) (hp : 1 ≤ p.length) :
    ∃ a ∈ p.support, H.Adj a x ∧ s(a, x) ∈ p.edges := by
  induction p with
  | nil => change 1 ≤ 0 at hp; omega
  | @cons a b c hab q ih =>
    cases q with
    | nil => exact ⟨a, by simp, hab, by simp⟩
    | cons hbc r =>
      obtain ⟨z, hzs, hzc, hze⟩ := ih (by change 1 ≤ r.length + 1; omega)
      exact ⟨z, List.mem_cons_of_mem a hzs, hzc, List.mem_cons_of_mem _ hze⟩

private lemma tx1_walk_first_edge {β : Type*} {H : SimpleGraph β} {x w : β}
    (p : H.Walk x w) (hp : 1 ≤ p.length) :
    ∃ b ∈ p.support, H.Adj x b ∧ s(x, b) ∈ p.edges := by
  cases p with
  | nil => change 1 ≤ 0 at hp; omega
  | cons hxb q => exact ⟨_, by simp, hxb, by simp⟩

private lemma tx1_mem_support_append_left {β : Type*} {H : SimpleGraph β} {u v w z : β}
    (p : H.Walk u v) (q : H.Walk v w) (hz : z ∈ p.support) : z ∈ (p.append q).support := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact q.start_mem_support
  | cons h r ih =>
    rcases List.mem_cons.mp hz with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q hr)

private lemma tx1_mem_support_append_right {β : Type*} {H : SimpleGraph β} {u v w z : β}
    (p : H.Walk u v) (q : H.Walk v w) (hz : z ∈ q.support) : z ∈ (p.append q).support := by
  induction p with
  | nil => exact hz
  | cons h r ih => exact List.mem_cons_of_mem _ (ih q hz)

private lemma tx1_acyclic_of_deg_le_two {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj]
    (hdeg : ∀ w, H.degree w ≤ 2)
    (hlow : ∀ w, ∃ u, H.Reachable w u ∧ H.degree u ≤ 1) :
    H.IsAcyclic := by
  intro v c hc
  have htwo : ∀ x ∈ c.support, ∃ a b : β, a ≠ b ∧
      a ∈ c.support ∧ b ∈ c.support ∧ H.Adj x a ∧ H.Adj x b := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | @cons _ a _ hxa q =>
        have hq_ne : 1 ≤ q.length := by
          have hlen := hc.three_le_length
          change 3 ≤ q.length + 1 at hlen
          omega
        obtain ⟨b, hbs, hbx, hbe⟩ := tx1_walk_last_edge q hq_ne
        have hnod := (List.nodup_cons.mp hc.edges_nodup).1
        have hab : a ≠ b := by
          intro h; subst h
          change s(x, a) ∉ q.edges at hnod
          rw [Sym2.eq_swap] at hbe
          exact hnod hbe
        exact ⟨a, b, hab, List.mem_cons_of_mem x q.start_mem_support,
          List.mem_cons_of_mem x hbs, hxa, hbx.symm⟩
    · let p₁ := c.takeUntil x hx
      let p₂ := c.dropUntil x hx
      have hspec : p₁.append p₂ = c := c.take_spec hx
      have hp1_ne : 1 ≤ p₁.length := tx1_walk_length_pos p₁ (Ne.symm hxv)
      have hp2_ne : 1 ≤ p₂.length := tx1_walk_length_pos p₂ hxv
      obtain ⟨a, has, hax, hae⟩ := tx1_walk_last_edge p₁ hp1_ne
      obtain ⟨b, hbs, hxb, hbe⟩ := tx1_walk_first_edge p₂ hp2_ne
      have hab : a ≠ b := by
        intro h; subst h
        have hnod : (p₁.edges ++ p₂.edges).Nodup := by
          rw [← SimpleGraph.Walk.edges_append, hspec]
          exact hc.edges_nodup
        exact (List.nodup_append.mp hnod).2.2 _ hae _ hbe Sym2.eq_swap
      exact ⟨a, b, hab, hspec ▸ tx1_mem_support_append_left p₁ p₂ has,
        hspec ▸ tx1_mem_support_append_right p₁ p₂ hbs, hax.symm, hxb⟩
  have hclosed : ∀ x y : β, x ∈ c.support → H.Adj x y → y ∈ c.support := by
    intro x y hx hxy
    obtain ⟨a, b, hab, has, hbs, hxa, hxb⟩ := htwo x hx
    have hsub : ({a, b} : Finset β) ⊆ H.neighborFinset x := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact tx1_mem_nbr.mpr hxa
      · exact tx1_mem_nbr.mpr hxb
    have hcard_ab : ({a, b} : Finset β).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hcard_le : (H.neighborFinset x).card ≤ ({a, b} : Finset β).card := by
      rw [hcard_ab, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg x
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
    have hym : y ∈ ({a, b} : Finset β) := heq ▸ tx1_mem_nbr.mpr hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl <;> assumption
  have hreach_mem : ∀ x u : β, H.Reachable x u → x ∈ c.support → u ∈ c.support := by
    intro x u ⟨p⟩ hx
    induction p with
    | nil => exact hx
    | cons h r ih => exact ih (hclosed _ _ hx h)
  obtain ⟨u, hru, hdu⟩ := hlow v
  have hus : u ∈ c.support := hreach_mem v u hru c.start_mem_support
  obtain ⟨a, b, hab, _, _, hua, hub⟩ := htwo u hus
  have hge2 : 2 ≤ H.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({a, b} : Finset β) ⊆ H.neighborFinset u := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact tx1_mem_nbr.mpr hua
      · exact tx1_mem_nbr.mpr hub
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton] at this
    exact this
  omega

private lemma tx1_cs_inv {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ v, 0 < f v) :
    (Fintype.card α : ℝ) ^ 2 ≤ (∑ v : α, f v) * (∑ v : α, 1 / f v) := by
  have hnn : 0 ≤ ∑ u : α, ∑ v : α, (f u - f v) ^ 2 / (f u * f v) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hf u) (hf v)).le
  have hterm : ∀ u v : α, (f u - f v) ^ 2 / (f u * f v) =
      f u * (1 / f v) + f v * (1 / f u) - 2 := fun u v => by
    have hu : f u ≠ 0 := (hf u).ne'
    have hv : f v ≠ 0 := (hf v).ne'
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hnn
  have h1 : (∑ u : α, ∑ v : α, f u * (1 / f v)) = (∑ u : α, f u) * (∑ v : α, 1 / f v) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  have h2 : (∑ u : α, ∑ v : α, f v * (1 / f u)) = (∑ v : α, f v) * (∑ u : α, 1 / f u) := by
    rw [Finset.sum_comm]
    exact h1
  rw [h1, h2] at hnn
  nlinarith only [hnn]

private lemma tx1_annihilation_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hDeg : 2 ≤ G.maxDegree) :
    G.annihilationNumber ≤ (G.maxDegree - 1) * G.indepNum := by
  set n := Fintype.card V
  set m := G.edgeFinset.card
  have hhand : ∑ v : V, G.degree v = 2 * m := G.sum_degrees_eq_twice_card_edges
  have hdm_sum : (degreeMultiset G).sum = 2 * m := by
    change (Finset.univ.val.map (fun v => G.degree v)).sum = 2 * m
    exact hhand
  have hdm_card : (degreeMultiset G).card = n := by
    change (Finset.univ.val.map (fun v => G.degree v)).card = Fintype.card V
    simp
  have hdm_le : ∀ x ∈ degreeMultiset G, x ≤ G.maxDegree := by
    intro x hx
    change x ∈ Finset.univ.val.map (fun v => G.degree v) at hx
    rcases Multiset.mem_map.mp hx with ⟨v, _, rfl⟩
    exact G.degree_le_maxDegree v
  by_cases hΔ2 : G.maxDegree = 2
  · rw [hΔ2, show (2 - 1) * G.indepNum = G.indepNum by omega]
    by_cases hreg : ∀ v : V, G.degree v = 2
    · -- 2-regular connected graph (cycle)
      have hmn : m = n := by
        have h : ∑ _v : V, (2 : ℕ) = 2 * m := by
          rw [← hhand]; exact Finset.sum_congr rfl fun v _ => (hreg v).symm
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
        omega
      have ha_le : G.annihilationNumber ≤ n / 2 := by
        refine tx1_annihilation_le_of G fun S hS hSsum => ?_
        have h2 : ∀ x ∈ S, x = 2 := fun x hx => by
          have hm : x ∈ degreeMultiset G := Multiset.mem_of_le hS hx
          change x ∈ Finset.univ.val.map (fun v => G.degree v) at hm
          rcases Multiset.mem_map.mp hm with ⟨v, _, rfl⟩
          exact hreg v
        have hsum2 : S.sum = 2 * S.card := by
          clear hS hSsum
          induction S using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            have ha := h2 a (by simp)
            have hs := ih fun x hx => h2 x (Multiset.mem_cons_of_mem hx)
            simp [ha, hs]; omega
        omega
      obtain ⟨v₀⟩ := hConn.nonempty
      let β := {u : V // u ≠ v₀}
      have hmap : (Finset.univ : Finset β).map (Function.Embedding.subtype _) =
          Finset.univ.erase v₀ := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_subtype, true_and,
          Finset.mem_erase, and_true]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      have hcard_β : Fintype.card β = n - 1 := by
        rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.subtype _), hmap,
          Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      have hH_le : ∀ w : β, (G.induce {u : V | u ≠ v₀}).degree w ≤ 2 := fun w => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_map (Function.Embedding.subtype _)]
        have hsub : ((G.induce {u : V | u ≠ v₀}).neighborFinset w).map
            (Function.Embedding.subtype _) ⊆ G.neighborFinset w.1 := fun x hx => by
          rw [Finset.mem_map] at hx
          rcases hx with ⟨a, ha, rfl⟩
          exact tx1_mem_nbr.mpr ((tx1_mem_nbr (G := G.induce {u : V | u ≠ v₀})).mp ha)
        have := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w.1] at this
        exact this
      have hH_low : ∀ w : β, ∃ u : β,
          (G.induce {u : V | u ≠ v₀}).Reachable w u ∧
          (G.induce {u : V | u ≠ v₀}).degree u ≤ 1 := by
        have hwalk : ∀ (x y : V) (p : G.Walk x y), y = v₀ → ∀ (hx : x ≠ v₀),
            ∃ u : β, (G.induce {u : V | u ≠ v₀}).Reachable ⟨x, hx⟩ u ∧
              (G.induce {u : V | u ≠ v₀}).degree u ≤ 1 := by
          intro x y p
          induction p with
          | nil => intro hy hx; exact (hx hy).elim
          | @cons a b _ hab q ih =>
            intro hc ha
            by_cases hb : b = v₀
            · refine ⟨⟨a, ha⟩, SimpleGraph.Reachable.refl _, ?_⟩
              rw [← SimpleGraph.card_neighborFinset_eq_degree,
                ← Finset.card_map (Function.Embedding.subtype _)]
              have hsub : ((G.induce {u : V | u ≠ v₀}).neighborFinset ⟨a, ha⟩).map
                  (Function.Embedding.subtype _) ⊆ (G.neighborFinset a).erase v₀ := fun z hz => by
                rw [Finset.mem_map] at hz
                rcases hz with ⟨c', hc', rfl⟩
                exact Finset.mem_erase.mpr
                  ⟨c'.2, tx1_mem_nbr.mpr ((tx1_mem_nbr (G := G.induce {u : V | u ≠ v₀})).mp hc')⟩
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (tx1_mem_nbr.mpr (hb ▸ hab)),
                SimpleGraph.card_neighborFinset_eq_degree, hreg a] at this
              omega
            · obtain ⟨u, hru, hdu⟩ := ih hc hb
              have hadj_H : (G.induce {u : V | u ≠ v₀}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
              exact ⟨u, hadj_H.reachable.trans hru, hdu⟩
        intro w
        obtain ⟨p⟩ := hConn w.1 v₀
        exact hwalk w.1 v₀ p rfl w.2
      have hAcyc : (G.induce {u : V | u ≠ v₀}).IsAcyclic :=
        tx1_acyclic_of_deg_le_two (G.induce {u : V | u ≠ v₀}) hH_le hH_low
      have hcol := tx1_indepNum_of_coloringTwo (G.induce {u : V | u ≠ v₀}) hAcyc.coloringTwo
      have hcard_eq : Fintype.card ↑({u : V | u ≠ v₀} : Set V) = n - 1 :=
        (congrArg (@Fintype.card β) (Subsingleton.elim _ _)).trans hcard_β
      rw [hcard_eq] at hcol
      have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr hConn.nonempty
      have hind := tx1_indepNum_induce_le G {u : V | u ≠ v₀}
      omega
    · -- Connected graph with maxDegree 2 and a vertex of degree ≤ 1 (tree)
      push Not at hreg
      obtain ⟨v₀, hv₀⟩ := hreg
      have hdeg_le2 : ∀ w : V, G.degree w ≤ 2 := fun w => hΔ2 ▸ G.degree_le_maxDegree w
      have hv₀_le1 : G.degree v₀ ≤ 1 := by have := hdeg_le2 v₀; omega
      have hAcyc : G.IsAcyclic :=
        tx1_acyclic_of_deg_le_two G hdeg_le2 (fun w => ⟨v₀, hConn w v₀, hv₀_le1⟩)
      have hTree : G.IsTree := ⟨hConn, hAcyc⟩
      have hmeq : m + 1 = n := hTree.card_edgeFinset
      have hsum_sub : (∑ v : V, (2 - G.degree v)) + (∑ v : V, G.degree v) = 2 * n := by
        rw [← Finset.sum_add_distrib]
        have h : ∀ v : V, (2 - G.degree v) + G.degree v = 2 := fun v => by
          have := hdeg_le2 v; omega
        simp_rw [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        omega
      have ha_le : G.annihilationNumber ≤ (n + 1) / 2 := by
        refine tx1_annihilation_le_of G fun S hS hSsum => ?_
        have hle2 : ∀ x ∈ S, x ≤ 2 := fun x hx => hΔ2 ▸ hdm_le x (Multiset.mem_of_le hS hx)
        have hid : 2 * S.card = S.sum + (S.map (2 - ·)).sum := by
          clear hS hSsum
          induction S using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            have ha := hle2 a (by simp)
            have hs := ih fun x hx => hle2 x (Multiset.mem_cons_of_mem hx)
            simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons]
            omega
        have hmap_le : (S.map (2 - ·)).sum ≤ ∑ v : V, (2 - G.degree v) := by
          have h := tx1_multiset_map_sum_le hS (2 - ·)
          change (S.map (2 - ·)).sum ≤ ((Finset.univ.val.map (fun v => G.degree v)).map (2 - ·)).sum at h
          rw [Multiset.map_map] at h
          exact h
        omega
      have hcol := tx1_indepNum_of_coloringTwo G hTree.coloringTwo
      omega
  · by_cases hΔ3 : G.maxDegree = 3
    · rw [hΔ3, show (3 - 1) * G.indepNum = 2 * G.indepNum by omega]
      have hdeg_le3 : ∀ w : V, G.degree w ≤ 3 := fun w => hΔ3 ▸ G.degree_le_maxDegree w
      have hsum1 : (∑ v : V, (6 - 2 * G.degree v)) + 2 * (∑ v : V, G.degree v) = 6 * n := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have h : ∀ v : V, (6 - 2 * G.degree v) + 2 * G.degree v = 6 := fun v => by
          have := hdeg_le3 v; omega
        simp_rw [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        omega
      have hsum2 : (∑ v : V, (6 - G.degree v)) + (∑ v : V, G.degree v) = 6 * n := by
        rw [← Finset.sum_add_distrib]
        have h : ∀ v : V, (6 - G.degree v) + G.degree v = 6 := fun v => by
          have := hdeg_le3 v; omega
        simp_rw [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        omega
      refine tx1_annihilation_le_of G fun S hS hSsum => ?_
      have hle3 : ∀ x ∈ S, x ≤ 3 := fun x hx => hΔ3 ▸ hdm_le x (Multiset.mem_of_le hS hx)
      have hid : 6 * S.card = 2 * S.sum + (S.map (fun x => 6 - 2 * x)).sum := by
        clear hS hSsum
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have ha := hle3 a (by simp)
          have hs := ih fun x hx => hle3 x (Multiset.mem_cons_of_mem hx)
          simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons]
          omega
      have hmap_le : (S.map (fun x => 6 - 2 * x)).sum ≤ ∑ v : V, (6 - 2 * G.degree v) := by
        have h := tx1_multiset_map_sum_le hS (fun x => 6 - 2 * x)
        change _ ≤ ((Finset.univ.val.map (fun v => G.degree v)).map (fun x => 6 - 2 * x)).sum at h
        rw [Multiset.map_map] at h
        exact h
      have h6_nat : 6 * S.card ≤ ∑ v : V, (6 - G.degree v) := by omega
      have h6_r : (6 : ℝ) * (S.card : ℝ) ≤ ∑ v : V, ((6 - G.degree v : ℕ) : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr h6_nat
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h
        exact h
      have hpt : ∑ v : V, ((6 - G.degree v : ℕ) : ℝ) ≤
          12 * ∑ v : V, (1 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        have hd := hdeg_le3 v
        interval_cases (G.degree v) <;> norm_num
      have hW := tx1_caro_wei G
      have hle_r : (S.card : ℝ) ≤ ((2 * G.indepNum : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith only [h6_r, hpt, hW]
      exact Nat.cast_le.mp hle_r
    · -- Δ ≥ 4: AM-HM quadratic bound
      have hΔ4 : 4 ≤ G.maxDegree := by omega
      have hΔr : (4 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ4
      set W : ℝ := ∑ v : V, (1 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ)
      have hW : W ≤ (G.indepNum : ℝ) := tx1_caro_wei G
      have hf_sum : (∑ v : V, ((G.degree v + 1 : ℕ) : ℝ)) = 2 * (m : ℝ) + (n : ℝ) := by
        have hnat : ∑ v : V, (G.degree v + 1) = 2 * m + n := by
          rw [Finset.sum_add_distrib, hhand, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_one]
        have hr := congrArg (Nat.cast (R := ℝ)) hnat
        rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
        exact hr
      have hcs : (n : ℝ) ^ 2 ≤ (2 * (m : ℝ) + (n : ℝ)) * W := by
        have h := tx1_cs_inv (fun v : V => ((G.degree v + 1 : ℕ) : ℝ))
          (fun v => Nat.cast_pos.mpr (Nat.succ_pos _))
        rw [hf_sum] at h
        exact h
      have hden_pos : (0 : ℝ) < 2 * (m : ℝ) + (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hConn.nonempty)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith only [hn_pos, hm_nn]
      refine tx1_annihilation_le_of G fun S hS hSsum => ?_
      obtain ⟨T, hST⟩ := Multiset.le_iff_exists_add.mp hS
      set a := S.card
      have hcard_add : a + T.card = n := by
        have := congrArg Multiset.card hST
        rw [Multiset.card_add, hdm_card] at this
        omega
      have hsum_add : S.sum + T.sum = 2 * m := by
        have := congrArg Multiset.sum hST
        rw [Multiset.sum_add, hdm_sum] at this
        omega
      have hT_le : ∀ x ∈ T, x ≤ G.maxDegree := fun x hx =>
        hdm_le x (hST ▸ Multiset.mem_add.mpr (Or.inr hx))
      have hT_sum : T.sum ≤ T.card * G.maxDegree := by
        clear hST hcard_add hsum_add
        induction T using Multiset.induction_on with
        | empty => simp
        | cons x t ih =>
          have hx := hT_le x (by simp)
          have ht := ih fun y hy => hT_le y (Multiset.mem_cons_of_mem hy)
          simp only [Multiset.sum_cons, Multiset.card_cons]
          nlinarith only [hx, ht]
      have ha_le_n : a ≤ n := by omega
      have hmr : (m : ℝ) ≤ ((n : ℝ) - (a : ℝ)) * (G.maxDegree : ℝ) := by
        have hmnat : m ≤ (n - a) * G.maxDegree := by
          have : T.card = n - a := by omega
          rw [this] at hT_sum
          omega
        have hr : (m : ℝ) ≤ (((n - a) * G.maxDegree : ℕ) : ℝ) := Nat.cast_le.mpr hmnat
        rw [Nat.cast_mul, Nat.cast_sub ha_le_n] at hr
        exact hr
      have hstep1 : (a : ℝ) * (2 * (m : ℝ) + (n : ℝ)) ≤
          (a : ℝ) * (2 * (G.maxDegree : ℝ) * ((n : ℝ) - (a : ℝ)) + (n : ℝ)) := by
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        nlinarith only [ha0, hmr]
      have hquad : 8 * (G.maxDegree : ℝ) *
          (((G.maxDegree : ℝ) - 1) * (n : ℝ) ^ 2 -
            (a : ℝ) * (2 * (G.maxDegree : ℝ) * ((n : ℝ) - (a : ℝ)) + (n : ℝ))) =
          (4 * (G.maxDegree : ℝ) * (a : ℝ) - (2 * (G.maxDegree : ℝ) + 1) * (n : ℝ)) ^ 2 +
          (4 * (G.maxDegree : ℝ) ^ 2 - 12 * (G.maxDegree : ℝ) - 1) * (n : ℝ) ^ 2 := by ring
      have hstep2 : (a : ℝ) * (2 * (G.maxDegree : ℝ) * ((n : ℝ) - (a : ℝ)) + (n : ℝ)) ≤
          ((G.maxDegree : ℝ) - 1) * (n : ℝ) ^ 2 := by
        have hdisc : (0 : ℝ) ≤ 4 * (G.maxDegree : ℝ) ^ 2 - 12 * (G.maxDegree : ℝ) - 1 := by
          nlinarith only [hΔr]
        have hsq1 : (0 : ℝ) ≤
            (4 * (G.maxDegree : ℝ) * (a : ℝ) - (2 * (G.maxDegree : ℝ) + 1) * (n : ℝ)) ^ 2 :=
          sq_nonneg _
        have hsq2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
        have hrhs : (0 : ℝ) ≤ 8 * (G.maxDegree : ℝ) *
            (((G.maxDegree : ℝ) - 1) * (n : ℝ) ^ 2 -
              (a : ℝ) * (2 * (G.maxDegree : ℝ) * ((n : ℝ) - (a : ℝ)) + (n : ℝ))) := by
          rw [hquad]; nlinarith only [hsq1, hsq2, hdisc]
        nlinarith only [hrhs, hΔr]
      have hstep3 : (a : ℝ) * (2 * (m : ℝ) + (n : ℝ)) ≤
          ((G.maxDegree : ℝ) - 1) * ((2 * (m : ℝ) + (n : ℝ)) * W) := by
        nlinarith only [hstep1, hstep2, hcs, hΔr]
      have ha_le_W : (a : ℝ) ≤ ((G.maxDegree : ℝ) - 1) * W := by
        nlinarith only [hstep3, hden_pos]
      have ha_le_alpha : (a : ℝ) ≤ (((G.maxDegree - 1) * G.indepNum : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ G.maxDegree), Nat.cast_one]
        nlinarith only [ha_le_W, hW, hΔr]
      exact Nat.cast_le.mp ha_le_alpha

theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hConn : G.Connected)
    (_hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + residue G : ℝ) / G.maxDegree ≤ G.indepNum := by
  have hR : residue G ≤ G.indepNum := tx1_residue_le_indepNum G
  have hA : G.annihilationNumber ≤ (G.maxDegree - 1) * G.indepNum :=
    tx1_annihilation_le G _hConn _hDeg
  have hsum_nat : G.annihilationNumber + residue G ≤ G.maxDegree * G.indepNum := by
    have hmul : (G.maxDegree - 1) * G.indepNum + G.indepNum = G.maxDegree * G.indepNum := by
      calc (G.maxDegree - 1) * G.indepNum + G.indepNum
          = (G.maxDegree - 1 + 1) * G.indepNum := by ring
        _ = G.maxDegree * G.indepNum := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hpos : (0 : ℝ) < (G.maxDegree : ℝ) := by
    have h : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast _hDeg
    linarith only [h]
  rw [div_le_iff₀ hpos]
  have hsum_r : ((G.annihilationNumber + residue G : ℕ) : ℝ) ≤
      ((G.maxDegree * G.indepNum : ℕ) : ℝ) := Nat.cast_le.mpr hsum_nat
  rw [Nat.cast_add, Nat.cast_mul, mul_comm (G.maxDegree : ℝ)] at hsum_r
  exact hsum_r

end OpenProofs.Arxiv.«2507.17780»
