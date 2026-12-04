import FormalConjectures.Paper.MonochromaticQuantumGraph

/-!
# `MonochromaticQuantumGraph.eqSystem_no_solution_nnreal_even_ge6_ge3`

Upstream: `MonochromaticQuantumGraph.eqSystem_no_solution_nnreal_even_ge6_ge3` (category research solved), `FormalConjectures/Paper/MonochromaticQuantumGraph.lean` line 353.
Proof idea: Following Bogdanov's combinatorial argument, we first show that for a nonnegative weight function `W : WeightsN N D ℝ≥0` and any strictly increasing vertex list `L`, `0 < pmSumListAux W ι L.length L` holds if and only if there is a fixed-point-free involution `σ` preserving `L` whose edges `(x, σ x)` with `x < σ x` all have positive weight under `ι`. Applying `EqSystemN N D W` to three distinct constant colorings yields three fixed-point-free involutions `σ₀, σ₁, σ₂` whose monochromatic edges have positive weight, and forbids any non-constant `3`-coloring whose three color classes are closed under `σ₀, σ₁, σ₂` respectively. Using only colors `0` and `1`, the union of `σ₀` and `σ₁` must form a single Hamiltonian cycle of length `N`, alternating between `σ₀`- and `σ₁`-edges. Transporting `σ₂` to the cycle `Fin N` gives a fixed-point-free involution `τ`: if some chord of `τ` connects vertices of opposite parity, shifting by an even offset places that chord at `(0, d)` with odd `d` and lets us validly `3`-color `{0, d}` and the two complementary arcs; if every chord of `τ` preserves parity, shifting to a shortest chord `(0, d)` (even `2 ≤ d ≤ N / 2`, swapping colors `0` and `1` if the shift is odd) forces `b = τ(1)` to be odd with `d < b < N`, so coloring `{0, 1, d, b}` with color `2` and the three remaining arcs with colors `0, 1, 0` yields a valid non-constant `3`-coloring since `N ≥ 6`, contradiction.
-/

open scoped Matrix
open scoped NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.MonochromaticQuantumGraph

section Helpers

private lemma vertices_zero : vertices 0 = [] := rfl

private lemma vertices_succ (N : Nat) :
    vertices (N + 1) = (0 : Fin (N + 1)) :: (vertices N).map Fin.succ := rfl

private lemma pmSumListAux_zero {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (L : List (V N)) :
    pmSumListAux W ι 0 L = 1 := rfl

private lemma pmSumListAux_one {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (L : List (V N)) :
    pmSumListAux W ι 1 L = 0 := rfl

private lemma pmSumListAux_cons_cons {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (n : Nat) (v w : V N) (ws : List (V N)) :
    pmSumListAux W ι (n + 2) (v :: w :: ws) =
      ((w :: ws).map (fun u =>
        W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι n ((w :: ws).erase u))).sum := rfl

private lemma vertices_length : ∀ N : Nat, (vertices N).length = N
  | 0 => rfl
  | N + 1 => by
    rw [vertices_succ, List.length_cons, List.length_map, vertices_length N]

private lemma mem_vertices : ∀ (N : Nat) (x : V N), x ∈ vertices N
  | 0, x => Fin.elim0 x
  | N + 1, x => by
    rw [vertices_succ]
    refine Fin.cases ?_ ?_ x
    · exact List.mem_cons_self
    · intro y
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, mem_vertices N y, rfl⟩)

private lemma vertices_pairwise_lt : ∀ N : Nat, (vertices N).Pairwise (· < ·)
  | 0 => by
    rw [vertices_zero]
    exact List.Pairwise.nil
  | N + 1 => by
    rw [vertices_succ, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      exact Fin.succ_pos z
    · rw [List.pairwise_map]
      exact (vertices_pairwise_lt N).imp (fun h => Fin.succ_lt_succ_iff.mpr h)

private lemma isChain_const {N D : Nat} (c : Fin D) :
    ∀ L : List (V N), List.IsChain (fun v w : V N => (fun _ => c) v = (fun _ => c) w) L
  | [] => List.IsChain.nil
  | [a] => List.IsChain.singleton a
  | _ :: b :: t => List.IsChain.cons_cons rfl (isChain_const c (b :: t))

private lemma allEqual_const (N D : Nat) (c : Fin D) :
    allEqual (N := N) (fun _ => c) :=
  isChain_const c (vertices N)

private lemma isChain_eq_all {N D : Nat} (ι : V N → Fin D) :
    ∀ L : List (V N), List.IsChain (fun v w => ι v = ι w) L →
      ∀ x ∈ L, ∀ y ∈ L, ι x = ι y
  | [], _, _, hx, _, _ => absurd hx List.not_mem_nil
  | [u], _, x, hx, y, hy => by
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
  | u :: v :: t, h, x, hx, y, hy => by
    rcases List.isChain_cons_cons.mp h with ⟨huv, hvt⟩
    have ih := isChain_eq_all ι (v :: t) hvt
    have hxv : ι x = ι v := by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact huv
      · exact ih x hx' v List.mem_cons_self
    have hyv : ι y = ι v := by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact huv
      · exact ih y hy' v List.mem_cons_self
    exact hxv.trans hyv.symm

private lemma not_allEqual_of_ne {N D : Nat} {ι : V N → Fin D} {a b : V N}
    (hab : ι a ≠ ι b) : ¬ allEqual ι := by
  intro h
  exact hab (isChain_eq_all ι (vertices N) h a (mem_vertices N a) b (mem_vertices N b))

private lemma nnreal_list_sum_pos_iff : ∀ xs : List ℝ≥0, 0 < xs.sum ↔ ∃ x ∈ xs, 0 < x
  | [] => by simp
  | a :: xs => by
    rw [List.sum_cons, pos_iff_ne_zero]
    constructor
    · intro h
      by_cases ha : a = 0
      · subst ha
        rw [zero_add] at h
        have hxs : 0 < xs.sum := pos_iff_ne_zero.mpr h
        rcases (nnreal_list_sum_pos_iff xs).mp hxs with ⟨x, hx, hpos⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hpos⟩
      · exact ⟨a, List.mem_cons_self, pos_iff_ne_zero.mpr ha⟩
    · rintro ⟨x, hx, hpos⟩
      intro hzero
      rcases add_eq_zero.mp hzero with ⟨ha0, hxs0⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (pos_iff_ne_zero.mp hpos) ha0
      · have hxspos : 0 < xs.sum := (nnreal_list_sum_pos_iff xs).mpr ⟨x, hx', hpos⟩
        exact (pos_iff_ne_zero.mp hxspos) hxs0

private lemma pmSumListAux_pos_iff_matching {N D : Nat}
    (W : WeightsN N D ℝ≥0) (ι : V N → Fin D) :
    ∀ n : Nat, ∀ L : List (V N), L.length = n → L.Pairwise (· < ·) →
      (0 < pmSumListAux W ι n L ↔
        ∃ σ : V N → V N,
          (∀ x ∈ L, σ x ∈ L) ∧
          (∀ x ∈ L, σ (σ x) = x) ∧
          (∀ x ∈ L, σ x ≠ x) ∧
          (∀ x ∈ L, x < σ x → 0 < W (mkEdge x (σ x) (ι x) (ι (σ x))))) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih L hlen hpair
  match L with
  | [] =>
    have hn : n = 0 := hlen.symm
    subst hn
    rw [pmSumListAux_zero]
    constructor
    · intro _
      exact ⟨id, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    · intro _
      exact zero_lt_one
  | [v] =>
    have hn : n = 1 := hlen.symm
    subst hn
    rw [pmSumListAux_one]
    constructor
    · intro h
      exact absurd h (lt_irrefl 0)
    · rintro ⟨σ, hmem, _, hne, _⟩
      have h1 : σ v ∈ [v] := hmem v List.mem_cons_self
      exact False.elim (hne v List.mem_cons_self (List.mem_singleton.mp h1))
  | v :: w :: ws =>
    have hn : n = ws.length + 2 := hlen.symm
    subst hn
    rw [pmSumListAux_cons_cons, nnreal_list_sum_pos_iff]
    set vs : List (V N) := w :: ws
    have hlt_v : ∀ u ∈ vs, v < u := (List.pairwise_cons.mp hpair).1
    have hpair_vs : vs.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have hnodup_vs : vs.Nodup := hpair_vs.imp (fun h => ne_of_lt h)
    have hv_not_vs : v ∉ vs := fun hv => (lt_irrefl v) (hlt_v v hv)
    constructor
    · rintro ⟨val, hval, hpos⟩
      rcases List.mem_map.mp hval with ⟨u, hu_vs, rfl⟩
      have hmul : W (mkEdge v u (ι v) (ι u)) ≠ 0 ∧ pmSumListAux W ι ws.length (vs.erase u) ≠ 0 :=
        mul_ne_zero_iff.mp (pos_iff_ne_zero.mp hpos)
      have hWvu : 0 < W (mkEdge v u (ι v) (ι u)) := pos_iff_ne_zero.mpr hmul.1
      have hsub_pos : 0 < pmSumListAux W ι ws.length (vs.erase u) := pos_iff_ne_zero.mpr hmul.2
      have hlen_er : (vs.erase u).length = ws.length := by
        rw [List.length_erase_of_mem hu_vs]
        rfl
      have hpair_er : (vs.erase u).Pairwise (· < ·) := hpair_vs.sublist List.erase_sublist
      have hlt_len : ws.length < ws.length + 2 := by omega
      rcases (ih ws.length hlt_len (vs.erase u) hlen_er hpair_er).mp hsub_pos with
        ⟨σ', hmem', hinv', hne', hW'⟩
      have hvu : v < u := hlt_v u hu_vs
      have hvu_ne : v ≠ u := ne_of_lt hvu
      let σ : V N → V N := fun x => if x = v then u else if x = u then v else σ' x
      have hmem_er_iff : ∀ x, x ∈ vs.erase u ↔ x ∈ vs ∧ x ≠ u := by
        intro x
        rw [hnodup_vs.mem_erase_iff, and_comm]
      have hσ_v : σ v = u := by simp [σ]
      have hσ_u : σ u = v := by simp [σ, hvu_ne.symm]
      have hσ_other : ∀ x, x ≠ v → x ≠ u → σ x = σ' x := by
        intro x hxv hxu
        simp [σ, hxv, hxu]
      refine ⟨σ, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxv : x = v
        · rw [hxv, hσ_v]; exact List.mem_cons_of_mem _ hu_vs
        · by_cases hxu : x = u
          · rw [hxu, hσ_u]; exact List.mem_cons_self
          · have hx_vs : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
            have hx_er : x ∈ vs.erase u := (hmem_er_iff x).mpr ⟨hx_vs, hxu⟩
            rw [hσ_other x hxv hxu]
            exact List.mem_cons_of_mem _ ((hmem_er_iff (σ' x)).mp (hmem' x hx_er)).1
      · intro x hx
        by_cases hxv : x = v
        · rw [hxv, hσ_v, hσ_u]
        · by_cases hxu : x = u
          · rw [hxu, hσ_u, hσ_v]
          · have hx_vs : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
            have hx_er : x ∈ vs.erase u := (hmem_er_iff x).mpr ⟨hx_vs, hxu⟩
            have hσ'x_er : σ' x ∈ vs.erase u := hmem' x hx_er
            have hσ'x_vs : σ' x ∈ vs := ((hmem_er_iff (σ' x)).mp hσ'x_er).1
            have hσ'x_neu : σ' x ≠ u := ((hmem_er_iff (σ' x)).mp hσ'x_er).2
            have hσ'x_nev : σ' x ≠ v := fun h => hv_not_vs (h ▸ hσ'x_vs)
            rw [hσ_other x hxv hxu, hσ_other (σ' x) hσ'x_nev hσ'x_neu, hinv' x hx_er]
      · intro x hx
        by_cases hxv : x = v
        · rw [hxv, hσ_v]; exact hvu_ne.symm
        · by_cases hxu : x = u
          · rw [hxu, hσ_u]; exact hvu_ne
          · have hx_vs : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
            have hx_er : x ∈ vs.erase u := (hmem_er_iff x).mpr ⟨hx_vs, hxu⟩
            rw [hσ_other x hxv hxu]
            exact hne' x hx_er
      · intro x hx hxlt
        by_cases hxv : x = v
        · subst hxv
          rw [hσ_v]
          exact hWvu
        · by_cases hxu : x = u
          · subst hxu
            rw [hσ_u] at hxlt
            exact absurd (lt_trans hvu hxlt) (lt_irrefl v)
          · have hx_vs : x ∈ vs := (List.mem_cons.mp hx).resolve_left hxv
            have hx_er : x ∈ vs.erase u := (hmem_er_iff x).mpr ⟨hx_vs, hxu⟩
            rw [hσ_other x hxv hxu] at hxlt ⊢
            exact hW' x hx_er hxlt
    · rintro ⟨σ, hmem, hinv, hne, hW⟩
      set u : V N := σ v
      have hu_mem : u ∈ v :: vs := hmem v List.mem_cons_self
      have hu_nev : u ≠ v := hne v List.mem_cons_self
      have hu_vs : u ∈ vs := (List.mem_cons.mp hu_mem).resolve_left hu_nev
      have hvu : v < u := hlt_v u hu_vs
      have hWvu : 0 < W (mkEdge v u (ι v) (ι u)) := hW v List.mem_cons_self hvu
      have hmem_er_iff : ∀ x, x ∈ vs.erase u ↔ x ∈ vs ∧ x ≠ u := by
        intro x
        rw [hnodup_vs.mem_erase_iff, and_comm]
      have hlen_er : (vs.erase u).length = ws.length := by
        rw [List.length_erase_of_mem hu_vs]
        rfl
      have hpair_er : (vs.erase u).Pairwise (· < ·) := hpair_vs.sublist List.erase_sublist
      have hlt_len : ws.length < ws.length + 2 := by omega
      have hsub_pos : 0 < pmSumListAux W ι ws.length (vs.erase u) := by
        refine (ih ws.length hlt_len (vs.erase u) hlen_er hpair_er).mpr ⟨σ, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hx_vs : x ∈ vs := ((hmem_er_iff x).mp hx).1
          have hx_neu : x ≠ u := ((hmem_er_iff x).mp hx).2
          have hx_L : x ∈ v :: vs := List.mem_cons_of_mem _ hx_vs
          have hσx_L : σ x ∈ v :: vs := hmem x hx_L
          have hσx_nev : σ x ≠ v := by
            intro h
            have : x = u := by
              calc x = σ (σ x) := (hinv x hx_L).symm
                _ = σ v := by rw [h]
            exact hx_neu this
          have hσx_neu : σ x ≠ u := by
            intro h
            have : x = v := by
              calc x = σ (σ x) := (hinv x hx_L).symm
                _ = σ (σ v) := by rw [h]
                _ = v := hinv v List.mem_cons_self
            exact hv_not_vs (this ▸ hx_vs)
          exact (hmem_er_iff (σ x)).mpr ⟨(List.mem_cons.mp hσx_L).resolve_left hσx_nev, hσx_neu⟩
        · intro x hx
          exact hinv x (List.mem_cons_of_mem _ ((hmem_er_iff x).mp hx).1)
        · intro x hx
          exact hne x (List.mem_cons_of_mem _ ((hmem_er_iff x).mp hx).1)
        · intro x hx hxlt
          exact hW x (List.mem_cons_of_mem _ ((hmem_er_iff x).mp hx).1) hxlt
      refine ⟨W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι ws.length (vs.erase u), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨u, hu_vs, rfl⟩
      · exact pos_iff_ne_zero.mpr (mul_ne_zero (pos_iff_ne_zero.mp hWvu) (pos_iff_ne_zero.mp hsub_pos))

private lemma pmSumN_pos_iff_matching {N D : Nat}
    (W : WeightsN N D ℝ≥0) (ι : V N → Fin D) :
    0 < pmSumN N D W ι ↔
      ∃ σ : V N → V N,
        (∀ x, σ (σ x) = x) ∧
        (∀ x, σ x ≠ x) ∧
        (∀ x, x < σ x → 0 < W (mkEdge x (σ x) (ι x) (ι (σ x)))) := by
  change 0 < pmSumListAux W ι (vertices N).length (vertices N) ↔ _
  rw [pmSumListAux_pos_iff_matching W ι (vertices N).length (vertices N) rfl (vertices_pairwise_lt N)]
  constructor
  · rintro ⟨σ, _, hinv, hne, hW⟩
    exact ⟨σ, fun x => hinv x (mem_vertices N x), fun x => hne x (mem_vertices N x),
      fun x hx => hW x (mem_vertices N x) hx⟩
  · rintro ⟨σ, hinv, hne, hW⟩
    exact ⟨σ, fun x _ => mem_vertices N (σ x), fun x _ => hinv x,
      fun x _ => hne x, fun x _ hx => hW x hx⟩

private lemma no_valid_3coloring {N D : Nat} (hD3 : D ≥ 3)
    (W : WeightsN N D ℝ≥0) (hW : EqSystemN N D W)
    (σ₀ σ₁ σ₂ : V N → V N)
    (hinv₀ : ∀ x, σ₀ (σ₀ x) = x) (hne₀ : ∀ x, σ₀ x ≠ x)
    (hpos₀ : ∀ x, x < σ₀ x → 0 < W (mkEdge x (σ₀ x) ⟨0, by omega⟩ ⟨0, by omega⟩))
    (hinv₁ : ∀ x, σ₁ (σ₁ x) = x) (hne₁ : ∀ x, σ₁ x ≠ x)
    (hpos₁ : ∀ x, x < σ₁ x → 0 < W (mkEdge x (σ₁ x) ⟨1, by omega⟩ ⟨1, by omega⟩))
    (hinv₂ : ∀ x, σ₂ (σ₂ x) = x) (hne₂ : ∀ x, σ₂ x ≠ x)
    (hpos₂ : ∀ x, x < σ₂ x → 0 < W (mkEdge x (σ₂ x) ⟨2, by omega⟩ ⟨2, by omega⟩))
    (color : V N → Fin 3)
    (hcl₀ : ∀ x, color x = 0 → color (σ₀ x) = 0)
    (hcl₁ : ∀ x, color x = 1 → color (σ₁ x) = 1)
    (hcl₂ : ∀ x, color x = 2 → color (σ₂ x) = 2)
    (hnonconst : ∃ a b : V N, color a ≠ color b) : False := by
  let ι : V N → Fin D := fun x => ⟨(color x).1, by omega⟩
  let σ : V N → V N := fun x =>
    if color x = 0 then σ₀ x else if color x = 1 then σ₁ x else σ₂ x
  have hσ0 : ∀ x, color x = 0 → σ x = σ₀ x := fun x h => by simp [σ, h]
  have hσ1 : ∀ x, color x = 1 → σ x = σ₁ x := fun x h => by simp [σ, h]
  have hσ2 : ∀ x, color x = 2 → σ x = σ₂ x := fun x h => by simp [σ, h]
  have hcolor_cases : ∀ x, color x = 0 ∨ color x = 1 ∨ color x = 2 := by
    intro x
    have hx := (color x).2
    by_cases h0 : (color x).1 = 0
    · left; exact Fin.ext h0
    · by_cases h1 : (color x).1 = 1
      · right; left; exact Fin.ext h1
      · right; right; exact Fin.ext (by omega)
  have hcol_σ : ∀ x, color (σ x) = color x := by
    intro x
    rcases hcolor_cases x with h0 | h1 | h2
    · rw [hσ0 x h0, hcl₀ x h0, h0]
    · rw [hσ1 x h1, hcl₁ x h1, h1]
    · rw [hσ2 x h2, hcl₂ x h2, h2]
  have hι_σ : ∀ x, ι (σ x) = ι x := by
    intro x
    apply Fin.ext
    change (color (σ x)).1 = (color x).1
    rw [hcol_σ x]
  have hinv_σ : ∀ x, σ (σ x) = x := by
    intro x
    rcases hcolor_cases x with h0 | h1 | h2
    · rw [hσ0 x h0, hσ0 (σ₀ x) (hcl₀ x h0), hinv₀ x]
    · rw [hσ1 x h1, hσ1 (σ₁ x) (hcl₁ x h1), hinv₁ x]
    · rw [hσ2 x h2, hσ2 (σ₂ x) (hcl₂ x h2), hinv₂ x]
  have hne_σ : ∀ x, σ x ≠ x := by
    intro x
    rcases hcolor_cases x with h0 | h1 | h2
    · rw [hσ0 x h0]; exact hne₀ x
    · rw [hσ1 x h1]; exact hne₁ x
    · rw [hσ2 x h2]; exact hne₂ x
  have hpos_σ : ∀ x, x < σ x → 0 < W (mkEdge x (σ x) (ι x) (ι (σ x))) := by
    intro x hx
    rw [hι_σ x]
    rcases hcolor_cases x with h0 | h1 | h2
    · rw [hσ0 x h0] at hx ⊢
      have hι0 : ι x = ⟨0, by omega⟩ := by
        apply Fin.ext; change (color x).1 = 0; rw [h0]; rfl
      rw [hι0]; exact hpos₀ x hx
    · rw [hσ1 x h1] at hx ⊢
      have hι1 : ι x = ⟨1, by omega⟩ := by
        apply Fin.ext; change (color x).1 = 1; rw [h1]; rfl
      rw [hι1]; exact hpos₁ x hx
    · rw [hσ2 x h2] at hx ⊢
      have hι2 : ι x = ⟨2, by omega⟩ := by
        apply Fin.ext; change (color x).1 = 2; rw [h2]; rfl
      rw [hι2]; exact hpos₂ x hx
  have hpm_pos : 0 < pmSumN N D W ι :=
    (pmSumN_pos_iff_matching W ι).mpr ⟨σ, hinv_σ, hne_σ, hpos_σ⟩
  rcases hnonconst with ⟨a, b, hab⟩
  have hι_ne : ι a ≠ ι b := by
    intro heq
    apply hab
    apply Fin.ext
    exact congrArg (Fin.val : Fin D → Nat) heq
  have hnot_eq : ¬ allEqual ι := not_allEqual_of_ne hι_ne
  have hpm_zero : pmSumN N D W ι = 0 := by
    rw [hW ι, if_neg hnot_eq]
  rw [hpm_zero] at hpm_pos
  exact lt_irrefl 0 hpm_pos

private lemma iterate_comp_ne_left {α : Type*} (σ₀ σ₁ : α → α)
    (hinv₀ : ∀ x, σ₀ (σ₀ x) = x) (hne₀ : ∀ x, σ₀ x ≠ x)
    (hinv₁ : ∀ x, σ₁ (σ₁ x) = x) (hne₁ : ∀ x, σ₁ x ≠ x) :
    ∀ r : Nat, ∀ x : α, (σ₁ ∘ σ₀)^[r] x ≠ σ₀ x := by
  intro r
  refine Nat.strongRecOn r ?_
  intro r ih x h
  match r with
  | 0 =>
    exact hne₀ x h.symm
  | 1 =>
    exact hne₁ (σ₀ x) h
  | r' + 2 =>
    have hstep : (σ₁ ∘ σ₀)^[r' + 2] x = σ₁ (σ₀ ((σ₁ ∘ σ₀)^[r' + 1] x)) := by
      rw [Function.iterate_succ_apply']
      rfl
    have h1 : σ₀ (σ₁ ((σ₁ ∘ σ₀)^[r' + 2] x)) = σ₀ (σ₁ (σ₀ x)) := congrArg (σ₀ ∘ σ₁) h
    rw [hstep, hinv₁, hinv₀] at h1
    rw [Function.iterate_succ_apply] at h1
    exact ih r' (by omega) ((σ₁ ∘ σ₀) x) h1

private def stepPlus (N : Nat) (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩

private def stepMinus (N : Nat) (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.1 + N - 1) % N, Nat.mod_lt _ hN⟩

private def m0 (N : Nat) (hN : 0 < N) (i : Fin N) : Fin N :=
  if i.1 % 2 = 0 then stepPlus N hN i else stepMinus N hN i

private def m1 (N : Nat) (hN : 0 < N) (i : Fin N) : Fin N :=
  if i.1 % 2 = 1 then stepPlus N hN i else stepMinus N hN i

private def rotEquiv (N : Nat) (hN : 0 < N) (s : Nat) : Fin N ≃ Fin N where
  toFun i := ⟨(i.1 + s) % N, Nat.mod_lt _ hN⟩
  invFun j := ⟨(j.1 + (N - s % N)) % N, Nat.mod_lt _ hN⟩
  left_inv i := by
    apply Fin.ext
    change ((i.1 + s) % N + (N - s % N)) % N = i.1
    have hs : s % N < N := Nat.mod_lt s hN
    have hi : i.1 < N := i.2
    have h1 : ((i.1 + s) % N + (N - s % N)) % N = (i.1 + s + (N - s % N)) % N :=
      Nat.ModEq.add_right (N - s % N) (Nat.mod_modEq (i.1 + s) N)
    have hdiv : N * (s / N) + s % N = s := Nat.div_add_mod s N
    have hmul : N * (s / N + 1) = N * (s / N) + N := by rw [Nat.mul_add, mul_one]
    have h2 : i.1 + s + (N - s % N) = i.1 + N * (s / N + 1) := by omega
    rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  right_inv j := by
    apply Fin.ext
    change ((j.1 + (N - s % N)) % N + s) % N = j.1
    have hs : s % N < N := Nat.mod_lt s hN
    have hj : j.1 < N := j.2
    have h1 : ((j.1 + (N - s % N)) % N + s) % N = (j.1 + (N - s % N) + s) % N :=
      Nat.ModEq.add_right s (Nat.mod_modEq (j.1 + (N - s % N)) N)
    have hdiv : N * (s / N) + s % N = s := Nat.div_add_mod s N
    have hmul : N * (s / N + 1) = N * (s / N) + N := by rw [Nat.mul_add, mul_one]
    have h2 : j.1 + (N - s % N) + s = j.1 + N * (s / N + 1) := by omega
    rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private def rotConj (N : Nat) (hN : 0 < N) (s : Nat) (τ : Fin N → Fin N) (i : Fin N) : Fin N :=
  (rotEquiv N hN s).symm (τ (rotEquiv N hN s i))

private lemma rotEquiv_stepPlus (N : Nat) (hN : 0 < N) (s : Nat) (i : Fin N) :
    rotEquiv N hN s (stepPlus N hN i) = stepPlus N hN (rotEquiv N hN s i) := by
  apply Fin.ext
  change ((i.1 + 1) % N + s) % N = ((i.1 + s) % N + 1) % N
  have h1 : ((i.1 + 1) % N + s) % N = (i.1 + 1 + s) % N :=
    Nat.ModEq.add_right s (Nat.mod_modEq (i.1 + 1) N)
  have h2 : ((i.1 + s) % N + 1) % N = (i.1 + s + 1) % N :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq (i.1 + s) N)
  rw [h1, h2]
  congr 1; omega

private lemma rotEquiv_stepMinus (N : Nat) (hN : 0 < N) (s : Nat) (i : Fin N) :
    rotEquiv N hN s (stepMinus N hN i) = stepMinus N hN (rotEquiv N hN s i) := by
  apply Fin.ext
  change ((i.1 + N - 1) % N + s) % N = ((i.1 + s) % N + N - 1) % N
  have h1 : ((i.1 + N - 1) % N + s) % N = (i.1 + N - 1 + s) % N :=
    Nat.ModEq.add_right s (Nat.mod_modEq (i.1 + N - 1) N)
  have h2 : (i.1 + s) % N + N - 1 = (i.1 + s) % N + (N - 1) := by omega
  have h3 : ((i.1 + s) % N + (N - 1)) % N = (i.1 + s + (N - 1)) % N :=
    Nat.ModEq.add_right (N - 1) (Nat.mod_modEq (i.1 + s) N)
  rw [h1, h2, h3]
  congr 1; omega

private lemma mod_even_parity {N a : Nat} (hNeven : Even N) : (a % N) % 2 = a % 2 := by
  rcases hNeven with ⟨k, rfl⟩
  have hdiv : 2 ∣ (k + k) := ⟨k, by omega⟩
  exact Nat.mod_mod_of_dvd a hdiv

private lemma rotEquiv_m0_even (N : Nat) (hN : 0 < N) (hNeven : Even N) {s : Nat} (hs : s % 2 = 0)
    (i : Fin N) : rotEquiv N hN s (m0 N hN i) = m0 N hN (rotEquiv N hN s i) := by
  have hpar : (rotEquiv N hN s i).1 % 2 = i.1 % 2 := by
    change ((i.1 + s) % N) % 2 = i.1 % 2
    rw [mod_even_parity hNeven]
    omega
  simp only [m0, hpar]
  split_ifs
  · exact rotEquiv_stepPlus N hN s i
  · exact rotEquiv_stepMinus N hN s i

private lemma rotEquiv_m1_even (N : Nat) (hN : 0 < N) (hNeven : Even N) {s : Nat} (hs : s % 2 = 0)
    (i : Fin N) : rotEquiv N hN s (m1 N hN i) = m1 N hN (rotEquiv N hN s i) := by
  have hpar : (rotEquiv N hN s i).1 % 2 = i.1 % 2 := by
    change ((i.1 + s) % N) % 2 = i.1 % 2
    rw [mod_even_parity hNeven]
    omega
  simp only [m1, hpar]
  split_ifs
  · exact rotEquiv_stepPlus N hN s i
  · exact rotEquiv_stepMinus N hN s i

private lemma rotEquiv_m0_odd (N : Nat) (hN : 0 < N) (hNeven : Even N) {s : Nat} (hs : s % 2 = 1)
    (i : Fin N) : rotEquiv N hN s (m0 N hN i) = m1 N hN (rotEquiv N hN s i) := by
  have hpar : (rotEquiv N hN s i).1 % 2 = 1 ↔ i.1 % 2 = 0 := by
    change ((i.1 + s) % N) % 2 = 1 ↔ i.1 % 2 = 0
    rw [mod_even_parity hNeven]
    omega
  simp only [m0, m1, hpar]
  split_ifs
  · exact rotEquiv_stepPlus N hN s i
  · exact rotEquiv_stepMinus N hN s i

private lemma rotEquiv_m1_odd (N : Nat) (hN : 0 < N) (hNeven : Even N) {s : Nat} (hs : s % 2 = 1)
    (i : Fin N) : rotEquiv N hN s (m1 N hN i) = m0 N hN (rotEquiv N hN s i) := by
  have hpar : (rotEquiv N hN s i).1 % 2 = 0 ↔ i.1 % 2 = 1 := by
    change ((i.1 + s) % N) % 2 = 0 ↔ i.1 % 2 = 1
    rw [mod_even_parity hNeven]
    omega
  simp only [m0, m1, hpar]
  split_ifs
  · exact rotEquiv_stepPlus N hN s i
  · exact rotEquiv_stepMinus N hN s i

private lemma transport_no_coloring_rot {N : Nat} (hN : 0 < N) (hNeven : Even N) (s : Nat)
    (τ : Fin N → Fin N)
    (hno : ∀ color : Fin N → Fin 3,
      (∀ i, color i = 0 → color (m0 N hN i) = 0) →
      (∀ i, color i = 1 → color (m1 N hN i) = 1) →
      (∀ i, color i = 2 → color (τ i) = 2) →
      (∃ a b, color a ≠ color b) → False) :
    ∀ color : Fin N → Fin 3,
      (∀ i, color i = 0 → color (m0 N hN i) = 0) →
      (∀ i, color i = 1 → color (m1 N hN i) = 1) →
      (∀ i, color i = 2 → color (rotConj N hN s τ i) = 2) →
      (∃ a b, color a ≠ color b) → False := by
  intro color hc0 hc1 hc2 hne
  let r := rotEquiv N hN s
  by_cases hs : s % 2 = 0
  · refine hno (fun j => color (r.symm j)) ?_ ?_ ?_ ?_
    · intro j hj
      have hrm : r.symm (m0 N hN j) = m0 N hN (r.symm j) := by
        apply r.injective
        rw [r.apply_symm_apply, rotEquiv_m0_even N hN hNeven hs, r.apply_symm_apply]
      rw [hrm]
      exact hc0 (r.symm j) hj
    · intro j hj
      have hrm : r.symm (m1 N hN j) = m1 N hN (r.symm j) := by
        apply r.injective
        rw [r.apply_symm_apply, rotEquiv_m1_even N hN hNeven hs, r.apply_symm_apply]
      rw [hrm]
      exact hc1 (r.symm j) hj
    · intro j hj
      have hrt : r.symm (τ j) = rotConj N hN s τ (r.symm j) := by
        simp only [rotConj, r, (rotEquiv N hN s).apply_symm_apply]
      rw [hrt]
      exact hc2 (r.symm j) hj
    · rcases hne with ⟨a, b, hab⟩
      refine ⟨r a, r b, ?_⟩
      simpa using hab
  · have hs1 : s % 2 = 1 := by omega
    let swap01 : Fin 3 → Fin 3 := fun c => if c = 0 then 1 else if c = 1 then 0 else 2
    have hswap0 : ∀ c : Fin 3, swap01 c = 0 ↔ c = 1 := by decide
    have hswap1 : ∀ c : Fin 3, swap01 c = 1 ↔ c = 0 := by decide
    have hswap2 : ∀ c : Fin 3, swap01 c = 2 ↔ c = 2 := by decide
    have hswap_inj : Function.Injective swap01 := by decide
    refine hno (fun j => swap01 (color (r.symm j))) ?_ ?_ ?_ ?_
    · intro j hj
      rw [hswap0] at hj ⊢
      have hrm : r.symm (m0 N hN j) = m1 N hN (r.symm j) := by
        apply r.injective
        rw [r.apply_symm_apply, rotEquiv_m1_odd N hN hNeven hs1, r.apply_symm_apply]
      rw [hrm]
      exact hc1 (r.symm j) hj
    · intro j hj
      rw [hswap1] at hj ⊢
      have hrm : r.symm (m1 N hN j) = m0 N hN (r.symm j) := by
        apply r.injective
        rw [r.apply_symm_apply, rotEquiv_m0_odd N hN hNeven hs1, r.apply_symm_apply]
      rw [hrm]
      exact hc0 (r.symm j) hj
    · intro j hj
      rw [hswap2] at hj ⊢
      have hrt : r.symm (τ j) = rotConj N hN s τ (r.symm j) := by
        simp only [rotConj, r, (rotEquiv N hN s).apply_symm_apply]
      rw [hrt]
      exact hc2 (r.symm j) hj
    · rcases hne with ⟨a, b, hab⟩
      refine ⟨r a, r b, ?_⟩
      intro heq
      have heq' := hswap_inj heq
      simp only [r.symm_apply_apply] at heq'
      exact hab heq'

private lemma chord_contradiction {N : Nat} (hN6 : N ≥ 6) (hNeven : Even N)
    (τ : Fin N → Fin N)
    (hτ_inv : ∀ i, τ (τ i) = i)
    (hτ_ne : ∀ i, τ i ≠ i)
    (hno : ∀ color : Fin N → Fin 3,
      (∀ i, color i = 0 → color (m0 N (by omega) i) = 0) →
      (∀ i, color i = 1 → color (m1 N (by omega) i) = 1) →
      (∀ i, color i = 2 → color (τ i) = 2) →
      (∃ a b, color a ≠ color b) → False) : False := by
  have hN : 0 < N := by omega
  by_cases hodd_chord : ∃ i : Fin N, i.1 % 2 ≠ (τ i).1 % 2
  · -- Case A: some chord connects vertices of opposite parity
    rcases hodd_chord with ⟨i, hi⟩
    have hex_even : ∃ u : Fin N, u.1 % 2 = 0 ∧ (τ u).1 % 2 = 1 := by
      by_cases hi0 : i.1 % 2 = 0
      · exact ⟨i, hi0, by omega⟩
      · exact ⟨τ i, by omega, by rw [hτ_inv]; omega⟩
    rcases hex_even with ⟨u, hu_even, hτu_odd⟩
    let r := rotEquiv N hN u.1
    have hno' := transport_no_coloring_rot hN hNeven u.1 τ hno
    set τ' : Fin N → Fin N := rotConj N hN u.1 τ
    have hτ'_inv : ∀ x, τ' (τ' x) = x := by
      intro x; simp only [τ', rotConj, (rotEquiv N hN u.1).apply_symm_apply, hτ_inv,
        (rotEquiv N hN u.1).symm_apply_apply]
    set d : Nat := (τ' ⟨0, hN⟩).1
    have hd_lt : d < N := (τ' ⟨0, hN⟩).2
    have hd_odd : d % 2 = 1 := by
      have hr0 : r ⟨0, hN⟩ = u := by
        apply Fin.ext
        change (0 + u.1) % N = u.1
        rw [zero_add, Nat.mod_eq_of_lt u.2]
      have hd_eq : d = ((τ u).1 + (N - u.1 % N)) % N := by
        change (r.symm (τ (r ⟨0, hN⟩))).1 = _
        rw [hr0]; rfl
      rw [hd_eq, mod_even_parity hNeven, Nat.mod_eq_of_lt u.2]
      rcases hNeven with ⟨k, hk⟩
      omega
    have hτ'0 : τ' ⟨0, hN⟩ = ⟨d, hd_lt⟩ := by
      apply Fin.ext; rfl
    have hτ'd : τ' ⟨d, hd_lt⟩ = ⟨0, hN⟩ := by
      rw [← hτ'0, hτ'_inv]
    let color : Fin N → Fin 3 := fun x =>
      if x.1 = 0 ∨ x.1 = d then 2 else if x.1 < d then 1 else 0
    refine hno' color ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x.1 ≠ 0 := by intro h; simp [color, h] at hx
      have hxd : x.1 ≠ d := by intro h; simp [color, h] at hx
      have hxgt : d < x.1 := by
        by_contra hle
        have hlt : x.1 < d := by omega
        simp [color, hx0, hxd, hlt] at hx
      have hm0_gt : d < (m0 N hN x).1 := by
        have hxlt := x.2
        rcases hNeven with ⟨k, hk⟩
        by_cases hxp : x.1 % 2 = 0
        · simp only [m0, hxp, ↓reduceIte, stepPlus]
          change d < (x.1 + 1) % N
          have h1 : x.1 + 1 < N := by omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · simp only [m0, hxp, ↓reduceIte, stepMinus]
          change d < (x.1 + N - 1) % N
          have h1 : x.1 + N - 1 = (x.1 - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have h1 : (m0 N hN x).1 ≠ 0 := by omega
      have h2 : (m0 N hN x).1 ≠ d := by omega
      have h3 : ¬ (m0 N hN x).1 < d := by omega
      simp [color, h1, h2, h3]
    · intro x hx
      have hx0 : x.1 ≠ 0 := by intro h; simp [color, h] at hx
      have hxd : x.1 ≠ d := by intro h; simp [color, h] at hx
      have hxlt : x.1 < d := by
        by_contra hge
        simp [color, hx0, hxd, hge] at hx
      have hm1_bounds : 0 < (m1 N hN x).1 ∧ (m1 N hN x).1 < d := by
        by_cases hxp : x.1 % 2 = 1
        · simp only [m1, hxp, ↓reduceIte, stepPlus]
          have h1 : x.1 + 1 < N := by omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · simp only [m1, hxp, ↓reduceIte, stepMinus]
          have h1 : x.1 + N - 1 = (x.1 - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have h1 : (m1 N hN x).1 ≠ 0 := by omega
      have h2 : (m1 N hN x).1 ≠ d := by omega
      simp [color, h1, h2, hm1_bounds.2]
    · intro x hx
      have hxd0 : x.1 = 0 ∨ x.1 = d := by
        by_contra hne
        push Not at hne
        by_cases hlt : x.1 < d
        · simp [color, hne.1, hne.2, hlt] at hx
        · simp [color, hne.1, hne.2, hlt] at hx
      rcases hxd0 with hx0 | hxd
      · have : x = ⟨0, hN⟩ := Fin.ext hx0
        rw [this, hτ'0]; simp [color]
      · have : x = ⟨d, hd_lt⟩ := Fin.ext hxd
        rw [this, hτ'd]; simp [color]
    · refine ⟨⟨0, hN⟩, ?_⟩
      by_cases hd1 : d = 1
      · refine ⟨⟨2, by omega⟩, ?_⟩
        simp [color, hd1]
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have h1ne : (1 : Nat) ≠ d := fun h => hd1 h.symm
        by_cases h1lt : 1 < d
        · simp [color, h1ne, h1lt]
        · simp [color, h1ne, h1lt]
  · -- Case B: every chord preserves parity
    push Not at hodd_chord
    let dist : Fin N → Nat := fun i => ((τ i).1 + N - i.1) % N
    have hdist_even : ∀ i, dist i % 2 = 0 := by
      intro i
      change (((τ i).1 + N - i.1) % N) % 2 = 0
      rw [mod_even_parity hNeven]
      have hpi := hodd_chord i
      have hi := i.2
      rcases hNeven with ⟨k, hk⟩
      omega
    have hdist_pos : ∀ i, 0 < dist i := by
      intro i
      change 0 < ((τ i).1 + N - i.1) % N
      have hi := i.2
      have hτi := (τ i).2
      have hne_val : (τ i).1 ≠ i.1 := fun h => hτ_ne i (Fin.ext h)
      by_cases hle : i.1 ≤ (τ i).1
      · have heq : (τ i).1 + N - i.1 = ((τ i).1 - i.1) + N := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hdist_sum : ∀ i, dist i + dist (τ i) = N := by
      intro i
      change ((τ i).1 + N - i.1) % N + ((τ (τ i)).1 + N - (τ i).1) % N = N
      rw [hτ_inv]
      have hi := i.2
      have hτi := (τ i).2
      have hne_val : (τ i).1 ≠ i.1 := fun h => hτ_ne i (Fin.ext h)
      by_cases hle : i.1 ≤ (τ i).1
      · have h1 : (τ i).1 + N - i.1 = ((τ i).1 - i.1) + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · have h2 : i.1 + N - (τ i).1 = (i.1 - (τ i).1) + N := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin N)) dist ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    set d : Nat := dist i₀
    have hd_even : d % 2 = 0 := hdist_even i₀
    have hd_ge2 : 2 ≤ d := by
      have := hdist_pos i₀
      omega
    have hd_le_half : 2 * d ≤ N := by
      have hmin_τ := hi₀_min (τ i₀) (Finset.mem_univ _)
      have hsum := hdist_sum i₀
      omega
    have hd_lt : d < N := by omega
    let r := rotEquiv N hN i₀.1
    have hno' := transport_no_coloring_rot hN hNeven i₀.1 τ hno
    set τ' : Fin N → Fin N := rotConj N hN i₀.1 τ
    have hτ'_inv : ∀ x, τ' (τ' x) = x := by
      intro x; simp only [τ', rotConj, (rotEquiv N hN i₀.1).apply_symm_apply, hτ_inv,
        (rotEquiv N hN i₀.1).symm_apply_apply]
    have hτ'_par : ∀ x, (τ' x).1 % 2 = x.1 % 2 := by
      intro x
      change ((τ (r x)).1 + (N - i₀.1 % N)) % N % 2 = x.1 % 2
      rw [mod_even_parity hNeven, Nat.mod_eq_of_lt i₀.2]
      have h1 : (τ (r x)).1 % 2 = (r x).1 % 2 := (hodd_chord (r x)).symm
      have h2 : (r x).1 % 2 = (x.1 + i₀.1) % 2 := by
        change ((x.1 + i₀.1) % N) % 2 = (x.1 + i₀.1) % 2
        exact mod_even_parity hNeven
      rcases hNeven with ⟨k, hk⟩
      have hi₀ := i₀.2
      omega
    have hτ'0 : τ' ⟨0, hN⟩ = ⟨d, hd_lt⟩ := by
      apply Fin.ext
      have hr0 : r ⟨0, hN⟩ = i₀ := by
        apply Fin.ext
        change (0 + i₀.1) % N = i₀.1
        rw [zero_add, Nat.mod_eq_of_lt i₀.2]
      change (r.symm (τ (r ⟨0, hN⟩))).1 = ((τ i₀).1 + N - i₀.1) % N
      rw [hr0]
      change ((τ i₀).1 + (N - i₀.1 % N)) % N = ((τ i₀).1 + N - i₀.1) % N
      rw [Nat.mod_eq_of_lt i₀.2]
      have hi₀ := i₀.2
      congr 1; omega
    have hτ'd : τ' ⟨d, hd_lt⟩ = ⟨0, hN⟩ := by
      rw [← hτ'0, hτ'_inv]
    set b : Nat := (τ' ⟨1, by omega⟩).1
    have hb_lt : b < N := (τ' ⟨1, by omega⟩).2
    have hb_odd : b % 2 = 1 := by
      have := hτ'_par ⟨1, by omega⟩
      exact this
    have hτ'1 : τ' ⟨1, by omega⟩ = ⟨b, hb_lt⟩ := by
      apply Fin.ext; rfl
    have hτ'b : τ' ⟨b, hb_lt⟩ = ⟨1, by omega⟩ := by
      rw [← hτ'1, hτ'_inv]
    have hb_gt_d : d < b := by
      let j₁ : Fin N := r ⟨1, by omega⟩
      have hτj₁ : (τ j₁).1 = (b + i₀.1) % N := by
        have hrb : r ⟨b, hb_lt⟩ = τ j₁ := by
          rw [← hτ'1]
          exact r.apply_symm_apply (τ j₁)
        exact (congrArg Fin.val hrb).symm
      have hdist_j₁ : dist j₁ = b - 1 := by
        change ((τ j₁).1 + N - j₁.1) % N = b - 1
        have hj₁_val : j₁.1 = (1 + i₀.1) % N := rfl
        have hstep1 : ((b - 1) + j₁.1) % N = (τ j₁).1 := by
          rw [hj₁_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hτj₁]
          congr 1; omega
        have hj₁_lt : j₁.1 < N := j₁.2
        have hstep2 : ((τ j₁).1 + N - j₁.1) % N = ((τ j₁).1 + (N - j₁.1)) % N := by
          congr 1; omega
        rw [hstep2, ← hstep1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hstep3 : b - 1 + j₁.1 + (N - j₁.1) = (b - 1) + N := by omega
        rw [hstep3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmin_j₁ : d ≤ dist j₁ := hi₀_min j₁ (Finset.mem_univ _)
      omega
    let color : Fin N → Fin 3 := fun x =>
      if x.1 = 0 ∨ x.1 = 1 ∨ x.1 = d ∨ x.1 = b then 2
      else if x.1 < d then 0
      else if x.1 < b then 1
      else 0
    refine hno' color ?_ ?_ ?_ ?_
    · intro x hx
      have hnot2 : ¬ (x.1 = 0 ∨ x.1 = 1 ∨ x.1 = d ∨ x.1 = b) := by
        intro h; simp [color, h] at hx
      have hcases : (2 ≤ x.1 ∧ x.1 < d) ∨ (b < x.1 ∧ x.1 < N) := by
        by_cases hlt_d : x.1 < d
        · left; omega
        · by_cases hlt_b : x.1 < b
          · simp [color, hnot2, hlt_d, hlt_b] at hx
          · right; have := x.2; omega
      rcases hcases with ⟨hx2, hxd⟩ | ⟨hxb, hxN⟩
      · have hm0_in : 2 ≤ (m0 N hN x).1 ∧ (m0 N hN x).1 < d := by
          by_cases hxp : x.1 % 2 = 0
          · simp only [m0, hxp, ↓reduceIte, stepPlus]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · simp only [m0, hxp, ↓reduceIte, stepMinus]
            have h1 : x.1 + N - 1 = (x.1 - 1) + N := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : ¬ ((m0 N hN x).1 = 0 ∨ (m0 N hN x).1 = 1 ∨ (m0 N hN x).1 = d ∨ (m0 N hN x).1 = b) := by omega
        simp [color, h1, hm0_in.2]
      · have hm0_in : b < (m0 N hN x).1 := by
          rcases hNeven with ⟨k, hk⟩
          by_cases hxp : x.1 % 2 = 0
          · simp only [m0, hxp, ↓reduceIte, stepPlus]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · simp only [m0, hxp, ↓reduceIte, stepMinus]
            have h1 : x.1 + N - 1 = (x.1 - 1) + N := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : ¬ ((m0 N hN x).1 = 0 ∨ (m0 N hN x).1 = 1 ∨ (m0 N hN x).1 = d ∨ (m0 N hN x).1 = b) := by omega
        have h2 : ¬ (m0 N hN x).1 < d := by omega
        have h3 : ¬ (m0 N hN x).1 < b := by omega
        simp [color, h1, h2, h3]
    · intro x hx
      have hnot2 : ¬ (x.1 = 0 ∨ x.1 = 1 ∨ x.1 = d ∨ x.1 = b) := by
        intro h; simp [color, h] at hx
      have hx_in : d < x.1 ∧ x.1 < b := by
        by_cases hlt_d : x.1 < d
        · simp [color, hnot2, hlt_d] at hx
        · by_cases hlt_b : x.1 < b
          · omega
          · simp [color, hnot2, hlt_d, hlt_b] at hx
      have hm1_in : d < (m1 N hN x).1 ∧ (m1 N hN x).1 < b := by
        by_cases hxp : x.1 % 2 = 1
        · simp only [m1, hxp, ↓reduceIte, stepPlus]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [m1, hxp, ↓reduceIte, stepMinus]
          have h1 : x.1 + N - 1 = (x.1 - 1) + N := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have h1 : ¬ ((m1 N hN x).1 = 0 ∨ (m1 N hN x).1 = 1 ∨ (m1 N hN x).1 = d ∨ (m1 N hN x).1 = b) := by omega
      have h2 : ¬ (m1 N hN x).1 < d := by omega
      simp [color, h1, h2, hm1_in.2]
    · intro x hx
      have hin2 : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = d ∨ x.1 = b := by
        by_contra hnot2
        by_cases hlt_d : x.1 < d
        · simp [color, hnot2, hlt_d] at hx
        · by_cases hlt_b : x.1 < b
          · simp [color, hnot2, hlt_d, hlt_b] at hx
          · simp [color, hnot2, hlt_d, hlt_b] at hx
      rcases hin2 with hx0 | hx1 | hxd | hxb
      · have : x = ⟨0, hN⟩ := Fin.ext hx0
        rw [this, hτ'0]; simp [color]
      · have : x = ⟨1, by omega⟩ := Fin.ext hx1
        rw [this, hτ'1]; simp [color]
      · have : x = ⟨d, hd_lt⟩ := Fin.ext hxd
        rw [this, hτ'd]; simp [color]
      · have : x = ⟨b, hb_lt⟩ := Fin.ext hxb
        rw [this, hτ'b]; simp [color]
    · refine ⟨⟨0, hN⟩, ?_⟩
      have hex_out : ∃ z : Fin N, ¬ (z.1 = 0 ∨ z.1 = 1 ∨ z.1 = d ∨ z.1 = b) := by
        by_cases h2 : 2 ≠ d ∧ 2 ≠ b
        · exact ⟨⟨2, by omega⟩, by dsimp; omega⟩
        · by_cases h3 : 3 ≠ d ∧ 3 ≠ b
          · exact ⟨⟨3, by omega⟩, by dsimp; omega⟩
          · exact ⟨⟨4, by omega⟩, by dsimp; omega⟩
      rcases hex_out with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hc0 : color ⟨0, hN⟩ = 2 := by simp [color]
      rw [hc0]
      by_cases hlt_d : z.1 < d
      · simp [color, hz, hlt_d]
      · by_cases hlt_b : z.1 < b
        · simp [color, hz, hlt_d, hlt_b]
        · simp [color, hz, hlt_d, hlt_b]

end Helpers

theorem eqSystem_no_solution_nnreal_even_ge6_ge3 :
    ∀ N D : Nat,
      N ≥ 6 → Even N → D ≥ 3 →
        ¬ ∃ W : WeightsN N D ℝ≥0, EqSystemN N D W := by
  intro N D hN6 hNeven hD3 hEx
  rcases hEx with ⟨W, hW⟩
  have hN : 0 < N := by omega
  have h0_pos : 0 < pmSumN N D W (fun _ => ⟨0, by omega⟩) := by
    rw [hW, if_pos (allEqual_const N D _)]
    exact zero_lt_one
  have h1_pos : 0 < pmSumN N D W (fun _ => ⟨1, by omega⟩) := by
    rw [hW, if_pos (allEqual_const N D _)]
    exact zero_lt_one
  have h2_pos : 0 < pmSumN N D W (fun _ => ⟨2, by omega⟩) := by
    rw [hW, if_pos (allEqual_const N D _)]
    exact zero_lt_one
  rcases (pmSumN_pos_iff_matching W _).mp h0_pos with ⟨σ₀, hinv₀, hne₀, hpos₀⟩
  rcases (pmSumN_pos_iff_matching W _).mp h1_pos with ⟨σ₁, hinv₁, hne₁, hpos₁⟩
  rcases (pmSumN_pos_iff_matching W _).mp h2_pos with ⟨σ₂, hinv₂, hne₂, hpos₂⟩
  have hno := no_valid_3coloring hD3 W hW σ₀ σ₁ σ₂
    hinv₀ hne₀ hpos₀ hinv₁ hne₁ hpos₁ hinv₂ hne₂ hpos₂
  -- Step 4: σ₀ ∪ σ₁ forms a single Hamiltonian cycle
  have hconn : ∀ S : V N → Prop,
      (∀ x, S x → S (σ₀ x)) → (∀ x, S x → S (σ₁ x)) → (∃ a, S a) → ∀ x, S x := by
    classical
    intro S hS₀ hS₁ ⟨a, ha⟩ x
    by_contra hx
    refine hno (fun y => if S y then 0 else 1) ?_ ?_ ?_ ?_
    · intro y hy
      have hyS : S y := by
        by_contra hny; simp [hny] at hy
      simp [hS₀ y hyS]
    · intro y hy
      have hnyS : ¬ S y := by
        intro hyS; simp [hyS] at hy
      have hny1 : ¬ S (σ₁ y) := fun h => hnyS (by simpa [hinv₁ y] using hS₁ (σ₁ y) h)
      simp [hny1]
    · intro y hy
      by_cases hyS : S y <;> simp [hyS] at hy
    · refine ⟨a, x, ?_⟩
      simp [ha, hx]
  let f : V N → V N := σ₁ ∘ σ₀
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (σ₀ ∘ σ₁) hxy
    simpa [f, Function.comp, hinv₁, hinv₀] using h1
  let v₀ : V N := ⟨0, hN⟩
  have hex_per : ∃ p : Nat, 0 < p ∧ f^[p] v₀ = v₀ := by
    have hcard : Fintype.card (V N) < Fintype.card (Fin (N + 1)) := by
      simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) => f^[k.1] v₀) hcard
    have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases hlt : i.1 < j.1
    · refine ⟨j.1 - i.1, by omega, ?_⟩
      have hsplit : f^[j.1] v₀ = f^[i.1] (f^[j.1 - i.1] v₀) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      have heq' : f^[i.1] (f^[j.1 - i.1] v₀) = f^[i.1] v₀ := by
        rw [← hsplit, ← heq]
      exact (hf_inj.iterate i.1) heq'
    · have hgt : j.1 < i.1 := by omega
      refine ⟨i.1 - j.1, by omega, ?_⟩
      have hsplit : f^[i.1] v₀ = f^[j.1] (f^[i.1 - j.1] v₀) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
      have heq' : f^[j.1] (f^[i.1 - j.1] v₀) = f^[j.1] v₀ := by
        rw [← hsplit, heq]
      exact (hf_inj.iterate j.1) heq'
  classical
  let p : Nat := Nat.find hex_per
  have hp_spec : 0 < p ∧ f^[p] v₀ = v₀ := Nat.find_spec hex_per
  have hp_pos : 0 < p := hp_spec.1
  have hp_per : f^[p] v₀ = v₀ := hp_spec.2
  have hp_min : ∀ q, 0 < q → q < p → f^[q] v₀ ≠ v₀ := by
    intro q hq0 hqp hq
    exact Nat.find_min hex_per hqp ⟨hq0, hq⟩
  let cyc : Nat → V N := fun k =>
    if k % 2 = 0 then f^[k / 2] v₀ else σ₀ (f^[k / 2] v₀)
  have hcyc_even : ∀ m, cyc (2 * m) = f^[m] v₀ := by
    intro m
    simp only [cyc, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
  have hcyc_odd : ∀ m, cyc (2 * m + 1) = σ₀ (f^[m] v₀) := by
    intro m
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [cyc, hmod, one_ne_zero, ↓reduceIte, hdiv]
  have hcyc_σ₀_even : ∀ m, σ₀ (cyc (2 * m)) = cyc (2 * m + 1) := by
    intro m; rw [hcyc_even, hcyc_odd]
  have hcyc_σ₀_odd : ∀ m, σ₀ (cyc (2 * m + 1)) = cyc (2 * m) := by
    intro m; rw [hcyc_odd, hcyc_even, hinv₀]
  have hcyc_σ₁_odd : ∀ m, σ₁ (cyc (2 * m + 1)) = cyc (2 * (m + 1)) := by
    intro m
    rw [hcyc_odd, hcyc_even, Function.iterate_succ_apply']
    rfl
  have hcyc_σ₁_even_succ : ∀ m, σ₁ (cyc (2 * (m + 1))) = cyc (2 * m + 1) := by
    intro m
    rw [← hcyc_σ₁_odd m, hinv₁]
  have hcyc0 : cyc 0 = v₀ := hcyc_even 0
  have hcyc_σ₁_zero : σ₁ (cyc 0) = cyc (2 * (p - 1) + 1) := by
    have h1 : cyc (2 * p) = cyc 0 := by
      rw [hcyc_even, hp_per, hcyc0]
    have h2 : 2 * p = 2 * ((p - 1) + 1) := by omega
    rw [← h1, h2, hcyc_σ₁_even_succ]
  -- S_p = {cyc k | k < 2 * p} is closed under σ₀ and σ₁, hence equals all of V N
  have hcyc_surj : ∀ x : V N, ∃ k : Fin (2 * p), cyc k.1 = x := by
    have hall : ∀ x : V N, ∃ k < 2 * p, cyc k = x := by
      refine hconn (fun x => ∃ k < 2 * p, cyc k = x) ?_ ?_ ⟨v₀, 0, by omega, hcyc0⟩
      · rintro x ⟨k, hk, rfl⟩
        by_cases hkp : k % 2 = 0
        · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
          exact ⟨2 * m + 1, by omega, (hcyc_σ₀_even m).symm⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
          exact ⟨2 * m, by omega, (hcyc_σ₀_odd m).symm⟩
      · rintro x ⟨k, hk, rfl⟩
        by_cases hkp : k % 2 = 1
        · by_cases hlast : k = 2 * (p - 1) + 1
          · refine ⟨0, by omega, ?_⟩
            rw [hlast, ← hcyc_σ₁_zero, hinv₁]
          · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
            exact ⟨2 * (m + 1), by omega, (hcyc_σ₁_odd m).symm⟩
        · by_cases hk0 : k = 0
          · refine ⟨2 * (p - 1) + 1, by omega, ?_⟩
            rw [hk0, hcyc_σ₁_zero]
          · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (m + 1) := ⟨k / 2 - 1, by omega⟩
            exact ⟨2 * m + 1, by omega, (hcyc_σ₁_even_succ m).symm⟩
    intro x
    rcases hall x with ⟨k, hk, hkx⟩
    exact ⟨⟨k, hk⟩, hkx⟩
  -- cyc is injective on Fin (2 * p)
  have hcyc_inj : Function.Injective (fun k : Fin (2 * p) => cyc k.1) := by
    intro a b hab
    have hno_cross : ∀ i j : Nat, f^[i] v₀ ≠ σ₀ (f^[j] v₀) := by
      intro i j h
      by_cases hij : j ≤ i
      · have h1 : f^[i - j] (f^[j] v₀) = σ₀ (f^[j] v₀) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]; exact h
        exact iterate_comp_ne_left σ₀ σ₁ hinv₀ hne₀ hinv₁ hne₁ (i - j) (f^[j] v₀) h1
      · have h1 : f^[j - i] (f^[i] v₀) = σ₀ (f^[i] v₀) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          have h2 : σ₀ (f^[i] v₀) = f^[j] v₀ := by
            have := congrArg σ₀ h
            rwa [hinv₀] at this
          exact h2.symm
        exact iterate_comp_ne_left σ₀ σ₁ hinv₀ hne₀ hinv₁ hne₁ (j - i) (f^[i] v₀) h1
    have hf_inj_p : ∀ i j, i < p → j < p → f^[i] v₀ = f^[j] v₀ → i = j := by
      intro i j hi hj heq
      by_contra hne
      by_cases hij : i < j
      · have hsplit : f^[j] v₀ = f^[i] (f^[j - i] v₀) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij)]
        have hper : f^[j - i] v₀ = v₀ :=
          (hf_inj.iterate i) (by rw [← hsplit, ← heq])
        exact hp_min (j - i) (by omega) (by omega) hper
      · have hji : j < i := by omega
        have hsplit : f^[i] v₀ = f^[j] (f^[i - j] v₀) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hji)]
        have hper : f^[i - j] v₀ = v₀ :=
          (hf_inj.iterate j) (by rw [← hsplit, heq])
        exact hp_min (i - j) (by omega) (by omega) hper
    apply Fin.ext
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
    · simp only [cyc, ha, hb, ↓reduceIte] at hab
      have hdiv := hf_inj_p (a.1 / 2) (b.1 / 2) (by omega) (by omega) hab
      omega
    · simp only [cyc, ha, hb, ↓reduceIte] at hab
      exact absurd hab (hno_cross (a.1 / 2) (b.1 / 2))
    · simp only [cyc, ha, hb, ↓reduceIte] at hab
      exact absurd hab.symm (hno_cross (b.1 / 2) (a.1 / 2))
    · simp only [cyc, ha, hb, ↓reduceIte] at hab
      have hab' : f^[a.1 / 2] v₀ = f^[b.1 / 2] v₀ := by
        simpa [hinv₀] using congrArg σ₀ hab
      have hdiv := hf_inj_p (a.1 / 2) (b.1 / 2) (by omega) (by omega) hab'
      omega
  have hcyc_bij : Function.Bijective (fun k : Fin (2 * p) => cyc k.1) :=
    ⟨hcyc_inj, hcyc_surj⟩
  have h2p_eq_N : 2 * p = N := by
    have hc := Fintype.card_of_bijective hcyc_bij
    simpa using hc
  let e : Fin N ≃ V N :=
    Equiv.ofBijective (fun i : Fin N => cyc i.1) (by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have h1 : (⟨i.1, by omega⟩ : Fin (2 * p)) = ⟨j.1, by omega⟩ := hcyc_inj hij
        exact Fin.ext (congrArg (Fin.val : Fin (2 * p) → Nat) h1)
      · intro x
        rcases hcyc_surj x with ⟨k, hk⟩
        exact ⟨⟨k.1, by omega⟩, hk⟩)
  have he_m0 : ∀ i : Fin N, σ₀ (e i) = e (m0 N hN i) := by
    intro i
    change σ₀ (cyc i.1) = cyc (m0 N hN i).1
    have hi := i.2
    rcases hNeven with ⟨k, hk⟩
    by_cases hp : i.1 % 2 = 0
    · simp only [m0, hp, ↓reduceIte, stepPlus]
      change σ₀ (cyc i.1) = cyc ((i.1 + 1) % N)
      rw [Nat.mod_eq_of_lt (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, i.1 = 2 * m := ⟨i.1 / 2, by omega⟩
      rw [hm]
      exact hcyc_σ₀_even m
    · simp only [m0, hp, ↓reduceIte, stepMinus]
      change σ₀ (cyc i.1) = cyc ((i.1 + N - 1) % N)
      have h1 : i.1 + N - 1 = (i.1 - 1) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, i.1 = 2 * m + 1 := ⟨i.1 / 2, by omega⟩
      have him : i.1 - 1 = 2 * m := by omega
      rw [him, hm]
      exact hcyc_σ₀_odd m
  have he_m1 : ∀ i : Fin N, σ₁ (e i) = e (m1 N hN i) := by
    intro i
    change σ₁ (cyc i.1) = cyc (m1 N hN i).1
    have hi := i.2
    rcases hNeven with ⟨k, hk⟩
    by_cases hp : i.1 % 2 = 1
    · simp only [m1, hp, ↓reduceIte, stepPlus]
      change σ₁ (cyc i.1) = cyc ((i.1 + 1) % N)
      by_cases hlast : i.1 + 1 = N
      · rw [hlast, Nat.mod_self]
        have hi_last : i.1 = 2 * (p - 1) + 1 := by omega
        rw [hi_last, ← hcyc_σ₁_zero, hinv₁]
      · rw [Nat.mod_eq_of_lt (by omega)]
        obtain ⟨m, hm⟩ : ∃ m, i.1 = 2 * m + 1 := ⟨i.1 / 2, by omega⟩
        have hip1 : i.1 + 1 = 2 * (m + 1) := by omega
        rw [hip1, hm]
        exact hcyc_σ₁_odd m
    · simp only [m1, hp, ↓reduceIte, stepMinus]
      change σ₁ (cyc i.1) = cyc ((i.1 + N - 1) % N)
      by_cases hi0 : i.1 = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hNm1 : N - 1 = 2 * (p - 1) + 1 := by omega
        rw [hNm1]
        exact hcyc_σ₁_zero
      · have h1 : i.1 + N - 1 = (i.1 - 1) + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨m, hm⟩ : ∃ m, i.1 = 2 * (m + 1) := ⟨i.1 / 2 - 1, by omega⟩
        have him : i.1 - 1 = 2 * m + 1 := by omega
        rw [him, hm]
        exact hcyc_σ₁_even_succ m
  -- Step 5: transport σ₂ to Fin N and derive contradiction
  let τ : Fin N → Fin N := fun i => e.symm (σ₂ (e i))
  have hτ_inv : ∀ i, τ (τ i) = i := by
    intro i; simp only [τ, e.apply_symm_apply, hinv₂, e.symm_apply_apply]
  have hτ_ne : ∀ i, τ i ≠ i := by
    intro i h
    have h1 := congrArg e h
    simp only [τ, e.apply_symm_apply] at h1
    exact hne₂ (e i) h1
  refine chord_contradiction hN6 hNeven τ hτ_inv hτ_ne ?_
  intro color hc0 hc1 hc2 hne
  refine hno (fun x => color (e.symm x)) ?_ ?_ ?_ ?_
  · intro x hx
    have h1 : e.symm (σ₀ x) = m0 N hN (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply, ← he_m0, e.apply_symm_apply]
    rw [h1]
    exact hc0 (e.symm x) hx
  · intro x hx
    have h1 : e.symm (σ₁ x) = m1 N hN (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply, ← he_m1, e.apply_symm_apply]
    rw [h1]
    exact hc1 (e.symm x) hx
  · intro x hx
    have h1 : e.symm (σ₂ x) = τ (e.symm x) := by
      simp only [τ, e.apply_symm_apply]
    rw [h1]
    exact hc2 (e.symm x) hx
  · rcases hne with ⟨a, b, hab⟩
    exact ⟨e a, e b, by simpa using hab⟩

end OpenProofs.MonochromaticQuantumGraph
