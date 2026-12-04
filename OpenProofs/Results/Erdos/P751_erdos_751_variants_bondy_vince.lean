import FormalConjectures.ErdosProblems.«751»

/-!
# `Erdos751.erdos_751.variants.bondy_vince`

Upstream: `Erdos751.erdos_751.variants.bondy_vince` (category research solved), `FormalConjectures/ErdosProblems/751.lean` line 75.
Proof idea: We prove Bondy and Vince's (1998) stronger theorem by strong induction on `n`: every
simple graph `G` on `Fin n` with `n ≥ 3` and at most two vertices of degree `< 3` ("bad" vertices)
contains two cycles whose lengths differ by `1` or `2`. Minimal counterexamples have `δ(G) ≥ 2`
(deleting a vertex of degree `≤ 1` yields at most two bad vertices) and are 2-connected (splitting
at a cut-vertex or disconnected component yields a smaller side with at most one internal bad
vertex). Fix `x` in the bad set if nonempty (so at most one other bad vertex exists), and take a
maximal connected `H ∋ x` such that `R := V \ H` still contains a cycle `C` of length `L ≥ 3`.
Let `S := N(H) ∩ R`. By maximality, `R \ {s}` is acyclic for every `s ∈ S`, so `S ⊆ V(C)`, and
2-connectivity gives `|S| ≥ 2`. If `|S| ≥ 3`, then `C` is chordless and `R = V(C)`, so `|S| ≥ L - 1`;
shifting `S` on `Fin L` by `d = (L - 1) / 2` finds two vertices of `S` at cycle distances `d` and
`L - d` (which differ by `1` or `2`), and routing through `H` yields two cycles of lengths
`ℓ + d` and `ℓ + (L - d)`. If `|S| = 2`, say `S = {s₁, s₂}`, either `R \ S` has no bad vertex
(done by induction on `G[R]`), or `R \ S` contains the unique bad vertex `y ≠ x`; degree counting
in the acyclic graph `T := G[R \ {s₁}]` forces `∑ d_T = 2(|T| - 1)`, so `T` is connected with
`d_T(s₂) = d_T(y) = 1`, `d_T(w) = 2` for `w ∈ T \ {s₂, y}`, and `s₁` adjacent to all of `T \ {s₂}`.
Taking a path from `s₂` to `y` in `T` together with a path through `H` produces two cycles whose
lengths differ by `1`. The cycle-transfer helper is reused by the sibling `Erdos751` proofs.
-/

open Erdos751

namespace OpenProofs.Erdos751

lemma erdos751_cycleLengths_mono_of_inj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) : G.cycleLengths ⊆ H.cycleLengths := by
  rintro m ⟨a, w, hw, rfl⟩
  exact ⟨f a, w.map f, hw.map hf, w.length_map f⟩

private def bv_HasCloseCycles {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m ∈ G.cycleLengths, ∃ m' ∈ G.cycleLengths, m < m' ∧ m' ≤ m + 2

private lemma bv_close_of_inj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (h : bv_HasCloseCycles G) :
    bv_HasCloseCycles H := by
  rcases h with ⟨m, hm, m', hm', hlt, hle⟩
  exact ⟨m, erdos751_cycleLengths_mono_of_inj f hf hm,
    m', erdos751_cycleLengths_mono_of_inj f hf hm', hlt, hle⟩

private lemma bv_add_mod_inj {L s a b : ℕ} (hs : s < L) (ha : a < L) (hb : b < L)
    (h : (a + s) % L = (b + s) % L) : a = b := by
  by_cases ha' : a + s < L <;> by_cases hb' : b + s < L
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · rw [Nat.mod_eq_of_lt ha', show b + s = (b + s - L) + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [show a + s = (a + s - L) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at h; omega
  · rw [show a + s = (a + s - L) + L by omega, show b + s = (b + s - L) + L by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma bv_add_dist_mod {L i j : ℕ} (hi : i < L) (hj : j < L) :
    (i + (j + L - i) % L) % L = j := by
  by_cases h : i ≤ j
  · rw [show j + L - i = (j - i) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j - i < L by omega), show i + (j - i) = j by omega,
      Nat.mod_eq_of_lt hj]
  · rw [Nat.mod_eq_of_lt (show j + L - i < L by omega),
      show i + (j + L - i) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma bv_succ_mod_eq {L a : ℕ} : ((a % L) + 1) % L = (a + 1) % L := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma bv_adj_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    G.Adj (p.getVert i) (p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj q ih =>
    cases i with
    | zero => simpa using hadj
    | succ j =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      exact ih j (by omega)

private lemma bv_walk_of_fun {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) (f : ℕ → V),
      (∀ i : ℕ, i < k → G.Adj (f i) (f (i + 1))) →
      ∃ p : G.Walk (f 0) (f k),
        p.length = k ∧ p.support = (List.range (k + 1)).map f := by
  intro k
  induction k with
  | zero =>
    intro f _
    exact ⟨SimpleGraph.Walk.nil, rfl, by simp⟩
  | succ k ih =>
    intro f hadj
    obtain ⟨p, hlen, hsup⟩ := ih (fun i => f (i + 1)) (fun i hi => hadj (i + 1) (by omega))
    refine ⟨SimpleGraph.Walk.cons (hadj 0 (by omega)) p, by simp [hlen], ?_⟩
    simp only [SimpleGraph.Walk.support_cons, hsup, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1

private lemma bv_cycle_of_fun {V : Type*} {G : SimpleGraph V} (L : ℕ) (hL : 3 ≤ L)
    (v : Fin L → V) (hinj : Function.Injective v)
    (hadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    L ∈ G.cycleLengths := by
  let f : ℕ → V := fun i => v ⟨i % L, Nat.mod_lt _ (by omega)⟩
  have hf_adj : ∀ i : ℕ, i < L → G.Adj (f i) (f (i + 1)) := fun i _ => by
    have hstep := hadj ⟨i % L, Nat.mod_lt _ (by omega)⟩
    have hm : (i % L + 1) % L = (i + 1) % L := bv_succ_mod_eq
    simpa only [f, hm] using hstep
  obtain ⟨p, hlen, hsup⟩ :=
    bv_walk_of_fun (L - 1) (fun i => f (i + 1)) (fun i hi => hf_adj (i + 1) (by omega))
  have h1 : f ((L - 1) + 1) = f 0 := by
    rw [Nat.sub_add_cancel (by omega)]
    simp [f]
  let p' : G.Walk (f 1) (f 0) := p.copy rfl h1
  let c : G.Walk (f 0) (f 0) := SimpleGraph.Walk.cons (hf_adj 0 (by omega)) p'
  refine ⟨f 0, c, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def,
        SimpleGraph.Walk.support_tail_of_not_nil c SimpleGraph.Walk.not_nil_cons]
      simp only [c, p', SimpleGraph.Walk.support_cons, List.tail_cons,
        SimpleGraph.Walk.support_copy, hsup]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have hfin : (⟨(a + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(b + 1) % L, Nat.mod_lt _ (by omega)⟩ := hinj hab
      have hval := congrArg (fun z : Fin L => z.val) hfin
      dsimp only at hval
      by_cases ha' : a + 1 < L <;> by_cases hb' : b + 1 < L
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval; omega
      · have hbe : b + 1 = L := by omega
        rw [Nat.mod_eq_of_lt ha', hbe, Nat.mod_self] at hval; omega
      · have hae : a + 1 = L := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hval; omega
      · omega
    · simp only [c, p', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hlen]
      omega
  · simp only [c, p', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hlen]
    omega

private lemma bv_fun_of_cycle {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : m ∈ G.cycleLengths) :
    3 ≤ m ∧ ∃ v : Fin m → V, Function.Injective v ∧
      ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ ((Nat.zero_le i.val).trans_lt i.isLt)⟩) := by
  rcases hm with ⟨a, w, hw, rfl⟩
  have h3 : 3 ≤ w.length := hw.three_le_length
  refine ⟨h3, fun i => w.getVert i.val, ?_, ?_⟩
  · intro i j hij
    have := hw.getVert_injOn'
      (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hij
    exact Fin.ext this
  · intro i
    by_cases hi : i.val + 1 < w.length
    · rw [show (⟨(i.val + 1) % w.length, _⟩ : Fin w.length) = ⟨i.val + 1, hi⟩ from
        Fin.ext (Nat.mod_eq_of_lt hi)]
      exact bv_adj_getVert_succ w i.val (by omega)
    · have hieq : i.val + 1 = w.length := by omega
      have hmod : (i.val + 1) % w.length = 0 := by rw [hieq, Nat.mod_self]
      rw [show (⟨(i.val + 1) % w.length, _⟩ : Fin w.length) = ⟨0, by omega⟩ from Fin.ext hmod]
      have hstep := bv_adj_getVert_succ w i.val (by omega)
      rw [hieq, SimpleGraph.Walk.getVert_length] at hstep
      simpa only [SimpleGraph.Walk.getVert_zero] using hstep

private lemma bv_cycle_of_two_paths {V : Type*} {G : SimpleGraph V}
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b)
    (f : Fin a → V) (g : Fin b → V)
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hdisj : ∀ (x : Fin a) (y : Fin b), f x ≠ g y)
    (hfadj : ∀ x : ℕ, (hx : x + 1 < a) → G.Adj (f ⟨x, by omega⟩) (f ⟨x + 1, hx⟩))
    (hgadj : ∀ y : ℕ, (hy : y + 1 < b) → G.Adj (g ⟨y, by omega⟩) (g ⟨y + 1, hy⟩))
    (hfg : G.Adj (f ⟨a - 1, by omega⟩) (g ⟨0, by omega⟩))
    (hgf : G.Adj (g ⟨b - 1, by omega⟩) (f ⟨0, by omega⟩)) :
    a + b ∈ G.cycleLengths := by
  let v : Fin (a + b) → V := fun i =>
    if h : i.val < a then f ⟨i.val, h⟩ else g ⟨i.val - a, by omega⟩
  refine bv_cycle_of_fun (a + b) hab v ?_ ?_
  · intro i j hij
    dsimp only [v] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext (by
        have := congrArg (fun z : Fin a => z.val) (hfi hij); dsimp only at this; omega)
    · exact False.elim (hdisj _ _ hij)
    · exact False.elim (hdisj _ _ hij.symm)
    · exact Fin.ext (by
        have := congrArg (fun z : Fin b => z.val) (hgi hij); dsimp only at this; omega)
  · intro i
    dsimp only [v]
    by_cases h1 : i.val + 1 < a
    · have hm : (i.val + 1) % (a + b) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hidx : (⟨(i.val + 1) % (a + b), by omega⟩ : Fin a) = ⟨i.val + 1, h1⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact hfadj i.val h1
    · by_cases h2 : i.val < a
      · have hm : (i.val + 1) % (a + b) = a := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [dif_pos h2, dif_neg (by omega)]
        rw [show (⟨i.val, h2⟩ : Fin a) = ⟨a - 1, by omega⟩ from Fin.ext (by dsimp only; omega),
          show (⟨(i.val + 1) % (a + b) - a, by omega⟩ : Fin b) = ⟨0, by omega⟩ from
            Fin.ext (by dsimp only; omega)]
        exact hfg
      · by_cases h3 : i.val + 1 < a + b
        · have hm : (i.val + 1) % (a + b) = i.val + 1 := Nat.mod_eq_of_lt h3
          rw [dif_neg h2, dif_neg (by omega)]
          rw [show (⟨(i.val + 1) % (a + b) - a, by omega⟩ : Fin b) = ⟨i.val - a + 1, by omega⟩ from
            Fin.ext (by dsimp only; omega)]
          exact hgadj (i.val - a) (by omega)
        · have hm : (i.val + 1) % (a + b) = 0 := by
            rw [show i.val + 1 = a + b by omega, Nat.mod_self]
          rw [dif_neg h2, dif_pos (by omega)]
          rw [show (⟨i.val - a, by omega⟩ : Fin b) = ⟨b - 1, by omega⟩ from
              Fin.ext (by dsimp only; omega),
            show (⟨(i.val + 1) % (a + b), by omega⟩ : Fin a) = ⟨0, by omega⟩ from
              Fin.ext (by dsimp only; omega)]
          exact hgf

private lemma bv_prepend_path {V : Type*} {G : SimpleGraph V} {u h₁ h₂ : V}
    (p : G.Walk h₁ h₂) (hp : p.IsPath) (hu : G.Adj u h₁) (hunot : u ∉ p.support) :
    ∃ f : Fin (p.length + 2) → V,
      Function.Injective f ∧
      f ⟨0, by omega⟩ = u ∧
      f ⟨p.length + 1, by omega⟩ = h₂ ∧
      (∀ x : ℕ, (hx : x + 1 < p.length + 2) → G.Adj (f ⟨x, by omega⟩) (f ⟨x + 1, hx⟩)) ∧
      (∀ x : Fin (p.length + 2), x.val ≠ 0 → f x ∈ p.support) := by
  let f : Fin (p.length + 2) → V := fun x =>
    if _h : x.val = 0 then u else p.getVert (x.val - 1)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only [f] at hxy
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos hx, dif_neg hy] at hxy
      exact False.elim (hunot (hxy ▸ p.getVert_mem_support _))
    · rw [dif_neg hx, dif_pos hy] at hxy
      exact False.elim (hunot (hxy.symm ▸ p.getVert_mem_support _))
    · rw [dif_neg hx, dif_neg hy] at hxy
      have := hp.getVert_injOn
        (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) hxy
      exact Fin.ext (by omega)
  · simp [f]
  · simp [f]
  · intro x hx
    dsimp only [f]
    by_cases hx0 : x = 0
    · subst hx0
      rw [dif_pos rfl, dif_neg (by omega)]
      simpa using hu
    · rw [dif_neg hx0, dif_neg (by omega)]
      rw [show x + 1 - 1 = (x - 1) + 1 by omega]
      exact bv_adj_getVert_succ p (x - 1) (by omega)
  · intro x hx
    dsimp only [f]
    rw [dif_neg hx]
    exact p.getVert_mem_support _

private lemma bv_arc_fwd_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L a d : ℕ} (hL : 3 ≤ L) (ha : 2 ≤ a) (hd1 : 1 ≤ d) (hdL : d < L)
    (v : Fin L → V) (hvi : Function.Injective v)
    (hvadj : ∀ k : Fin L, G.Adj (v k) (v ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (i : Fin L) (f : Fin a → V) (hfi : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = v i)
    (hfend : G.Adj (f ⟨a - 1, by omega⟩) (v ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩))
    (hfadj : ∀ x : ℕ, (hx : x + 1 < a) → G.Adj (f ⟨x, by omega⟩) (f ⟨x + 1, hx⟩))
    (hfdisj : ∀ (x : Fin a), x.val ≠ 0 → ∀ (k : Fin L), f x ≠ v k)
    (hfU : ∀ x : Fin a, f x ∈ U)
    (hvU : ∀ t : ℕ, t < L - d → v ⟨(i.val + d + t) % L, Nat.mod_lt _ (by omega)⟩ ∈ U) :
    a + (L - d) ∈ (G.induce U).cycleLengths := by
  let f' : Fin a → U := fun x => ⟨f x, hfU x⟩
  let g' : Fin (L - d) → U := fun t =>
    ⟨v ⟨(i.val + d + t.val) % L, Nat.mod_lt _ (by omega)⟩, hvU t.val t.isLt⟩
  refine bv_cycle_of_two_paths a (L - d) (by omega) (by omega) (by omega) f' g'
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y h; exact hfi (congrArg Subtype.val h)
  · intro t₁ t₂ h
    have hv := hvi (congrArg Subtype.val h)
    have hval := congrArg (fun z : Fin L => z.val) hv
    dsimp only at hval
    rw [show i.val + d + t₁.val = (d + t₁.val) + i.val by omega,
      show i.val + d + t₂.val = (d + t₂.val) + i.val by omega] at hval
    have := bv_add_mod_inj i.isLt (by omega) (by omega) hval
    exact Fin.ext (by omega)
  · intro x t h
    have heq : f x = v ⟨(i.val + d + t.val) % L, Nat.mod_lt _ (by omega)⟩ :=
      congrArg Subtype.val h
    by_cases hx0 : x.val = 0
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, hf0] at heq
      have hval := congrArg (fun z : Fin L => z.val) (hvi heq)
      dsimp only at hval
      have hval' : (0 + i.val) % L = ((d + t.val) + i.val) % L := by
        rw [zero_add, Nat.mod_eq_of_lt i.isLt, hval]; congr 1; omega
      have := bv_add_mod_inj i.isLt (by omega) (by omega) hval'
      omega
    · exact hfdisj x hx0 _ heq
  · intro x hx; exact hfadj x hx
  · intro t ht
    change G.Adj (v ⟨(i.val + d + t) % L, _⟩) (v ⟨(i.val + d + (t + 1)) % L, _⟩)
    have hstep := hvadj ⟨(i.val + d + t) % L, Nat.mod_lt _ (by omega)⟩
    have hm : ((i.val + d + t) % L + 1) % L = (i.val + d + (t + 1)) % L := by
      rw [bv_succ_mod_eq, show i.val + d + t + 1 = i.val + d + (t + 1) by omega]
    simpa only [hm] using hstep
  · change G.Adj (f ⟨a - 1, _⟩) (v ⟨(i.val + d + 0) % L, _⟩)
    simpa only [add_zero] using hfend
  · change G.Adj (v ⟨(i.val + d + (L - d - 1)) % L, _⟩) (f ⟨0, _⟩)
    rw [hf0]
    have hstep := hvadj ⟨(i.val + d + (L - d - 1)) % L, Nat.mod_lt _ (by omega)⟩
    have hm : ((i.val + d + (L - d - 1)) % L + 1) % L = i.val := by
      rw [bv_succ_mod_eq, show i.val + d + (L - d - 1) + 1 = i.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    simpa only [hm, Fin.eta] using hstep

private lemma bv_arc_bwd_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L a d : ℕ} (hL : 3 ≤ L) (ha : 2 ≤ a) (hd1 : 1 ≤ d) (hdL : d < L)
    (v : Fin L → V) (hvi : Function.Injective v)
    (hvadj : ∀ k : Fin L, G.Adj (v k) (v ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (i : Fin L) (f : Fin a → V) (hfi : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = v i)
    (hfend : G.Adj (f ⟨a - 1, by omega⟩) (v ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩))
    (hfadj : ∀ x : ℕ, (hx : x + 1 < a) → G.Adj (f ⟨x, by omega⟩) (f ⟨x + 1, hx⟩))
    (hfdisj : ∀ (x : Fin a), x.val ≠ 0 → ∀ (k : Fin L), f x ≠ v k)
    (hfU : ∀ x : Fin a, f x ∈ U)
    (hvU : ∀ t : ℕ, t < d → v ⟨(i.val + d - t) % L, Nat.mod_lt _ (by omega)⟩ ∈ U) :
    a + d ∈ (G.induce U).cycleLengths := by
  let f' : Fin a → U := fun x => ⟨f x, hfU x⟩
  let g' : Fin d → U := fun t =>
    ⟨v ⟨(i.val + d - t.val) % L, Nat.mod_lt _ (by omega)⟩, hvU t.val t.isLt⟩
  refine bv_cycle_of_two_paths a d (by omega) (by omega) (by omega) f' g'
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y h; exact hfi (congrArg Subtype.val h)
  · intro t₁ t₂ h
    have hv := hvi (congrArg Subtype.val h)
    have hval := congrArg (fun z : Fin L => z.val) hv
    dsimp only at hval
    rw [show i.val + d - t₁.val = (d - t₁.val) + i.val by omega,
      show i.val + d - t₂.val = (d - t₂.val) + i.val by omega] at hval
    have := bv_add_mod_inj i.isLt (by omega) (by omega) hval
    exact Fin.ext (by omega)
  · intro x t h
    have heq : f x = v ⟨(i.val + d - t.val) % L, Nat.mod_lt _ (by omega)⟩ :=
      congrArg Subtype.val h
    by_cases hx0 : x.val = 0
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, hf0] at heq
      have hval := congrArg (fun z : Fin L => z.val) (hvi heq)
      dsimp only at hval
      have hval' : (0 + i.val) % L = ((d - t.val) + i.val) % L := by
        rw [zero_add, Nat.mod_eq_of_lt i.isLt, hval]; congr 1; omega
      have := bv_add_mod_inj i.isLt (by omega) (by omega) hval'
      omega
    · exact hfdisj x hx0 _ heq
  · intro x hx; exact hfadj x hx
  · intro t ht
    change G.Adj (v ⟨(i.val + d - t) % L, _⟩) (v ⟨(i.val + d - (t + 1)) % L, _⟩)
    have hstep := hvadj ⟨(i.val + d - (t + 1)) % L, Nat.mod_lt _ (by omega)⟩
    have hm : ((i.val + d - (t + 1)) % L + 1) % L = (i.val + d - t) % L := by
      rw [bv_succ_mod_eq, show i.val + d - (t + 1) + 1 = i.val + d - t by omega]
    exact SimpleGraph.Adj.symm (by simpa only [hm] using hstep)
  · change G.Adj (f ⟨a - 1, _⟩) (v ⟨(i.val + d - 0) % L, _⟩)
    simpa only [Nat.sub_zero] using hfend
  · change G.Adj (v ⟨(i.val + d - (d - 1)) % L, _⟩) (f ⟨0, _⟩)
    rw [hf0]
    have hstep := hvadj i
    have hm : i.val + d - (d - 1) = i.val + 1 := by omega
    rw [show (⟨(i.val + d - (d - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
      ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp only; rw [hm])]
    exact SimpleGraph.Adj.symm hstep

private lemma bv_degree_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : V) (hw : w ∈ S) :
    (G.induce (S : Set V)).degree ⟨w, hw⟩ = (G.neighborFinset w ∩ S).card := by
  let GS := G.induce (S : Set V)
  rw [← GS.card_neighborFinset_eq_degree ⟨w, hw⟩]
  have himg : (GS.neighborFinset ⟨w, hw⟩).image Subtype.val = G.neighborFinset w ∩ S := by
    ext u
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_inter,
      Subtype.exists, Finset.mem_coe]
    constructor
    · rintro ⟨a, ha, hadj, rfl⟩; exact ⟨hadj, ha⟩
    · rintro ⟨hadj, hu⟩; exact ⟨u, hu, hadj, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

private lemma bv_acyclic_max_path_start_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : G.cycleLengths = ∅) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (_hlen : 1 ≤ p.length)
    (hmax : ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ p.length) :
    G.degree a ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ (G.neighborFinset a).card := by
    rw [G.card_neighborFinset_eq_degree]; omega
  let a₁ : V := p.getVert 1
  have hne_sub : ((G.neighborFinset a).erase a₁).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_erase_le (s := G.neighborFinset a) (a := a₁)
    by_cases hm : a₁ ∈ G.neighborFinset a
    · rw [Finset.card_erase_of_mem hm]; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨z, hz⟩ := hne_sub
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
  rcases hz with ⟨hza₁, hadj⟩
  have hza : z ≠ a := hadj.ne'
  have hzmem : z ∈ p.support := by
    by_contra hnot
    have hcons : (SimpleGraph.Walk.cons hadj.symm p).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons]
      exact List.nodup_cons.mpr ⟨hnot, hp.support_nodup⟩
    have := hmax z b (SimpleGraph.Walk.cons hadj.symm p) hcons
    simp only [SimpleGraph.Walk.length_cons] at this
    omega
  obtain ⟨k, hkz, hkle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzmem
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp only [SimpleGraph.Walk.getVert_zero] at hkz; exact hza hkz.symm
    · exact hza₁ hkz.symm
  have hcyc : k + 1 ∈ G.cycleLengths := by
    refine bv_cycle_of_fun (k + 1) (by omega) (fun i => p.getVert i.val) ?_ ?_
    · intro i j hij
      exact Fin.ext (hp.getVert_injOn
        (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) hij)
    · intro i
      by_cases hi : i.val < k
      · rw [show (⟨(i.val + 1) % (k + 1), _⟩ : Fin (k + 1)) = ⟨i.val + 1, by omega⟩ from
          Fin.ext (Nat.mod_eq_of_lt (by omega))]
        exact bv_adj_getVert_succ p i.val (by omega)
      · have hik : i.val = k := by omega
        have hm : (i.val + 1) % (k + 1) = 0 := by rw [show i.val + 1 = k + 1 by omega, Nat.mod_self]
        rw [show (⟨(i.val + 1) % (k + 1), _⟩ : Fin (k + 1)) = ⟨0, by omega⟩ from Fin.ext hm]
        rw [show i.val = k from hik, hkz, SimpleGraph.Walk.getVert_zero]
        exact hadj.symm
  rw [hacyc] at hcyc
  exact hcyc

private lemma bv_acyclic_two_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hacyc : G.cycleLengths = ∅) :
    2 ≤ (Finset.univ.filter (fun v : V => G.degree v ≤ 1)).card := by
  by_contra hlt
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hpos : 1 ≤ p.length := by
    have hbig : (Finset.univ.filter (fun w : V => ¬ G.degree w ≤ 1)).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun w : V => G.degree w ≤ 1)
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w₀, hw₀⟩ := hbig
    have hd2 : 2 ≤ (G.neighborFinset w₀).card := by
      rw [G.card_neighborFinset_eq_degree]
      have := (Finset.mem_filter.mp hw₀).2; omega
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w₀).card)
    have hadj : G.Adj w₀ w₁ := (SimpleGraph.mem_neighborFinset G w₀ w₁).mp hw₁
    let q : G.Walk w₀ w₁ := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have hq : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [q, hadj.ne]
    have := hmax w₀ w₁ q hq
    simpa [q] using this
  have huv : u ≠ v := by
    intro heq
    have h0l : p.getVert 0 = p.getVert p.length := by
      simp [heq]
    have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]) h0l
    omega
  have hdu : G.degree u ≤ 1 := bv_acyclic_max_path_start_deg G hacyc p hp hpos hmax
  have hdv : G.degree v ≤ 1 := bv_acyclic_max_path_start_deg G hacyc p.reverse hp.reverse
    (by simpa using hpos) (fun u' v' p' hp' => by simpa using hmax u' v' p' hp')
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ.filter (fun w : V => G.degree w ≤ 1) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rcases hw with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_pair huv] at this
  omega

private lemma bv_acyclic_sum_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (S : Finset V), S.card = k → 1 ≤ k →
      (G.induce (S : Set V)).cycleLengths = ∅ →
      ∑ w ∈ S, (G.neighborFinset w ∩ S).card ≤ 2 * (k - 1) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro S hScard _ hacyc
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
      simp only [Finset.sum_singleton]
      have : G.neighborFinset u ∩ {u} = ∅ := by
        ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro hadj rfl; exact G.loopless.irrefl x hadj
      rw [this]; simp
    · let GS := G.induce (S : Set V)
      have hcard_coe : Fintype.card (S : Set V) = m + 1 := by
        convert (Fintype.card_coe S).trans hScard; exact Finset.mem_coe
      have h2 := bv_acyclic_two_deg_le_one GS (by omega) hacyc
      obtain ⟨⟨u, huS⟩, hu_mem⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter (fun v : (S : Set V) => GS.degree v ≤ 1)).card)
      have hdu : (G.neighborFinset u ∩ S).card ≤ 1 := by
        rw [← bv_degree_induce_eq G S u huS]
        exact (Finset.mem_filter.mp hu_mem).2
      let S' : Finset V := S.erase u
      have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem huS, hScard]; omega
      have hacyc' : (G.induce (S' : Set V)).cycleLengths = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun l hl => ?_
        let emb : G.induce (S' : Set V) →g GS :=
          ⟨fun z => ⟨z.val, Finset.mem_of_mem_erase z.2⟩, fun h => h⟩
        have hinj : Function.Injective emb :=
          fun a b h => Subtype.ext (congrArg (fun z : (S : Set V) => z.val) h)
        have := erdos751_cycleLengths_mono_of_inj emb hinj hl
        rw [hacyc] at this; exact this
      have hih := ih S' hS'card (by omega) hacyc'
      have hstep : ∀ w ∈ S',
          (G.neighborFinset w ∩ S).card ≤
            (G.neighborFinset w ∩ S').card + (if G.Adj u w then 1 else 0) := by
        intro w _
        by_cases hadj : G.Adj u w
        · rw [if_pos hadj]
          have hsub : G.neighborFinset w ∩ S ⊆ insert u (G.neighborFinset w ∩ S') := by
            intro z hz
            rw [Finset.mem_inter] at hz
            by_cases hzu : z = u
            · subst hzu; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨hz.1, Finset.mem_erase.mpr ⟨hzu, hz.2⟩⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        · rw [if_neg hadj, add_zero]
          refine Finset.card_le_card fun z hz => ?_
          rw [Finset.mem_inter] at hz
          have hzu : z ≠ u := by
            rintro rfl
            exact hadj ((SimpleGraph.mem_neighborFinset G w z).mp hz.1).symm
          exact Finset.mem_inter.mpr ⟨hz.1, Finset.mem_erase.mpr ⟨hzu, hz.2⟩⟩
      have hsum_adj : ∑ w ∈ S', (if G.Adj u w then 1 else 0) = (G.neighborFinset u ∩ S).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext w
        simp only [S', Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨_, hwS⟩, hadj⟩; exact ⟨hadj, hwS⟩
        · rintro ⟨hadj, hwS⟩; exact ⟨⟨hadj.ne', hwS⟩, hadj⟩
      have hsplit : ∑ w ∈ S, (G.neighborFinset w ∩ S).card =
          (G.neighborFinset u ∩ S).card + ∑ w ∈ S', (G.neighborFinset w ∩ S).card :=
        (Finset.add_sum_erase S (fun w => (G.neighborFinset w ∩ S).card) huS).symm
      have hle_sum : ∑ w ∈ S', (G.neighborFinset w ∩ S).card ≤
          (∑ w ∈ S', (G.neighborFinset w ∩ S').card) +
            ∑ w ∈ S', (if G.Adj u w then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hstep
      omega

private lemma bv_acyclic_connected_of_sum_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : 1 ≤ S.card)
    (hacyc : (G.induce (S : Set V)).cycleLengths = ∅)
    (hsum : ∑ w ∈ S, (G.neighborFinset w ∩ S).card = 2 * (S.card - 1)) :
    (G.induce (S : Set V)).Connected := by
  let GS := G.induce (S : Set V)
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hne : Nonempty (S : Set V) := ⟨⟨a, haS⟩⟩
  by_contra hnc
  let : DecidablePred (fun w : V => ∃ hw : w ∈ S, GS.Reachable ⟨a, haS⟩ ⟨w, hw⟩) :=
    Classical.decPred _
  let C₁ : Finset V := S.filter (fun w => ∃ hw : w ∈ S, GS.Reachable ⟨a, haS⟩ ⟨w, hw⟩)
  let C₂ : Finset V := S \ C₁
  have haC₁ : a ∈ C₁ := Finset.mem_filter.mpr ⟨haS, ⟨haS, SimpleGraph.Reachable.refl _⟩⟩
  have hC₁_pos : 1 ≤ C₁.card := Finset.card_pos.mpr ⟨a, haC₁⟩
  have hC₂_pos : 1 ≤ C₂.card := by
    apply Finset.card_pos.mpr
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnc
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    have hxC₁ : x ∈ C₁ := by
      by_contra hnx
      have : x ∈ C₂ := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hyC₁ : y ∈ C₁ := by
      by_contra hny
      have : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨hy, hny⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    obtain ⟨_, rx⟩ := (Finset.mem_filter.mp hxC₁).2
    obtain ⟨_, ry⟩ := (Finset.mem_filter.mp hyC₁).2
    exact rx.symm.trans ry
  have hC₁_sub : C₁ ⊆ S := Finset.filter_subset _ _
  have hC₂_sub : C₂ ⊆ S := Finset.sdiff_subset
  have hno_edge : ∀ u ∈ C₁, ∀ w ∈ C₂, ¬ G.Adj u w := by
    intro u hu w hw hadj
    obtain ⟨huS, ru⟩ := (Finset.mem_filter.mp hu).2
    have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
    have hwnot : w ∉ C₁ := (Finset.mem_sdiff.mp hw).2
    have rw_reach : GS.Reachable ⟨a, haS⟩ ⟨w, hwS⟩ :=
      ru.trans (SimpleGraph.Adj.reachable hadj)
    exact hwnot (Finset.mem_filter.mpr ⟨hwS, hwS, rw_reach⟩)
  have hacyc_sub : ∀ T : Finset V, T ⊆ S → (G.induce (T : Set V)).cycleLengths = ∅ := by
    intro T hTS
    refine Set.eq_empty_of_forall_notMem fun l hl => ?_
    let emb : G.induce (T : Set V) →g GS := ⟨fun z => ⟨z.val, hTS z.2⟩, fun h => h⟩
    have := erdos751_cycleLengths_mono_of_inj emb
      (fun x y h => Subtype.ext (congrArg (fun z : (S : Set V) => z.val) h)) hl
    rw [hacyc] at this; exact this
  have hle1 := bv_acyclic_sum_deg_le G C₁.card C₁ rfl hC₁_pos (hacyc_sub C₁ hC₁_sub)
  have hle2 := bv_acyclic_sum_deg_le G C₂.card C₂ rfl hC₂_pos (hacyc_sub C₂ hC₂_sub)
  have heq1 : ∀ w ∈ C₁, G.neighborFinset w ∩ S = G.neighborFinset w ∩ C₁ := by
    intro w hw; ext z
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hzS⟩
      refine ⟨hadj, ?_⟩
      by_contra hnz
      exact hno_edge w hw z (Finset.mem_sdiff.mpr ⟨hzS, hnz⟩) hadj
    · rintro ⟨hadj, hz⟩; exact ⟨hadj, hC₁_sub hz⟩
  have heq2 : ∀ w ∈ C₂, G.neighborFinset w ∩ S = G.neighborFinset w ∩ C₂ := by
    intro w hw; ext z
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hzS⟩
      refine ⟨hadj, Finset.mem_sdiff.mpr ⟨hzS, fun hz1 => hno_edge z hz1 w hw hadj.symm⟩⟩
    · rintro ⟨hadj, hz⟩; exact ⟨hadj, hC₂_sub hz⟩
  have hdisj : Disjoint C₁ C₂ := disjoint_sdiff_self_right
  have hunion : C₁ ∪ C₂ = S := Finset.union_sdiff_of_subset hC₁_sub
  have hcards : C₁.card + C₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_split : ∑ w ∈ S, (G.neighborFinset w ∩ S).card =
      (∑ w ∈ C₁, (G.neighborFinset w ∩ C₁).card) +
        (∑ w ∈ C₂, (G.neighborFinset w ∩ C₂).card) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl fun w hw => by rw [hunion, heq1 w hw]
    · exact Finset.sum_congr rfl fun w hw => by rw [hunion, heq2 w hw]
  omega

private lemma bv_apply_ih {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (ih : ∀ m : ℕ, m < n → ∀ (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj],
      3 ≤ m → (Finset.univ.filter (fun v : Fin m => G'.degree v < 3)).card ≤ 2 →
      bv_HasCloseCycles G')
    (S : Finset (Fin n)) (hS3 : 3 ≤ S.card) (hSn : S.card < n)
    (hbad : (S.filter (fun w => (G.neighborFinset w ∩ S).card < 3)).card ≤ 2) :
    bv_HasCloseCycles G := by
  let GS := G.induce (S : Set (Fin n))
  let e : Fin S.card ≃ (S : Set (Fin n)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let G' : SimpleGraph (Fin S.card) := GS.comap e
  let : DecidableRel G'.Adj := fun a b => ‹DecidableRel G.Adj› (e a).val (e b).val
  let iso : G' ≃g GS :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hbad' : (Finset.univ.filter (fun a : Fin S.card => G'.degree a < 3)).card ≤ 2 := by
    have hsub : (Finset.univ.filter (fun a : Fin S.card => G'.degree a < 3)).image
        (fun a => (e a).val) ⊆ S.filter (fun w => (G.neighborFinset w ∩ S).card < 3) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      have hda : G'.degree a < 3 := (Finset.mem_filter.mp ha).2
      have hdeq : G'.degree a = (G.neighborFinset (e a).val ∩ S).card := by
        calc G'.degree a = GS.degree (iso a) := (iso.degree_eq a).symm
          _ = GS.degree ⟨(e a).val, (e a).2⟩ := by congr! 1
          _ = (G.neighborFinset (e a).val ∩ S).card :=
              bv_degree_induce_eq G S (e a).val (e a).2
      exact Finset.mem_filter.mpr ⟨(e a).2, by omega⟩
    have hinj : Function.Injective (fun a : Fin S.card => (e a).val) :=
      Subtype.val_injective.comp e.injective
    calc (Finset.univ.filter (fun a : Fin S.card => G'.degree a < 3)).card
        = ((Finset.univ.filter (fun a : Fin S.card => G'.degree a < 3)).image
            (fun a => (e a).val)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (S.filter (fun w => (G.neighborFinset w ∩ S).card < 3)).card := Finset.card_le_card hsub
      _ ≤ 2 := hbad
  have hcl := ih S.card hSn G' hS3 hbad'
  let f : G' →g G := ⟨fun a => (e a).val, fun h => h⟩
  exact bv_close_of_inj f (Subtype.val_injective.comp e.injective) hcl

private lemma bv_main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ n → (Finset.univ.filter (fun v : Fin n => G.degree v < 3)).card ≤ 2 →
    bv_HasCloseCycles G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hn hbad_le
    let bad : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => G.degree v < 3)
    have hbad_card : bad.card ≤ 2 := hbad_le
    have hn4 : 4 ≤ n := by
      by_contra hlt
      have hn3 : n = 3 := by omega
      have hall : bad = Finset.univ := by
        ext v
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := G.degree_lt_card_verts v
        rw [Fintype.card_fin] at this; omega
      rw [hall, Finset.card_univ, Fintype.card_fin] at hbad_card
      omega
    -- Step 1: reduce if some vertex has degree ≤ 1
    by_cases hdeg1 : ∃ u : Fin n, G.degree u ≤ 1
    · rcases hdeg1 with ⟨u, hdu⟩
      have hu_bad : u ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
      let S : Finset (Fin n) := Finset.univ.erase u
      have hScard : S.card = n - 1 := by simp [S]
      refine bv_apply_ih ih S (by omega) (by omega) ?_
      have hsub : S.filter (fun w => (G.neighborFinset w ∩ S).card < 3) ⊆
          bad.erase u ∪ G.neighborFinset u := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hdw⟩
        have hwu : w ≠ u := (Finset.mem_erase.mp hwS).1
        by_cases hadj : G.Adj u w
        · exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u w).mpr hadj)
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu,
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩)
          have heq : G.neighborFinset w ∩ S = G.neighborFinset w := by
            refine Finset.inter_eq_left.mpr fun z hz => ?_
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩
            rintro rfl
            exact hadj ((SimpleGraph.mem_neighborFinset G w z).mp hz).symm
          rw [heq, G.card_neighborFinset_eq_degree] at hdw
          exact hdw
      calc (S.filter (fun w => (G.neighborFinset w ∩ S).card < 3)).card
          ≤ (bad.erase u ∪ G.neighborFinset u).card := Finset.card_le_card hsub
        _ ≤ (bad.erase u).card + (G.neighborFinset u).card := Finset.card_union_le _ _
        _ = (bad.card - 1) + G.degree u := by
            rw [Finset.card_erase_of_mem hu_bad, G.card_neighborFinset_eq_degree]
        _ ≤ 2 := by
            have : 1 ≤ bad.card := Finset.card_pos.mpr ⟨u, hu_bad⟩
            omega
    have hmin2 : ∀ v : Fin n, 2 ≤ G.degree v := by
      intro v; by_contra h; exact hdeg1 ⟨v, by omega⟩
    -- Step 2: reduce if G is disconnected
    by_cases hconn : G.Connected
    swap
    · let v₀ : Fin n := ⟨0, by omega⟩
      let : DecidablePred (fun w : Fin n => G.Reachable v₀ w) := Classical.decPred _
      let C₀ : Finset (Fin n) := Finset.univ.filter (fun w => G.Reachable v₀ w)
      have hv₀C₀ : v₀ ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      have hC₀_lt : C₀.card < n := by
        by_contra hge
        have hall : C₀ = Finset.univ := Finset.eq_univ_of_card C₀ (by
          have := Finset.card_le_univ C₀; rw [Fintype.card_fin] at this ⊢; omega)
        apply hconn
        refine { preconnected := fun x y => ?_, nonempty := ⟨v₀⟩ }
        have hx : G.Reachable v₀ x := (Finset.mem_filter.mp (hall ▸ Finset.mem_univ x)).2
        have hy : G.Reachable v₀ y := (Finset.mem_filter.mp (hall ▸ Finset.mem_univ y)).2
        exact hx.symm.trans hy
      have hNsub : insert v₀ (G.neighborFinset v₀) ⊆ C₀ := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwn
        · exact hv₀C₀
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            SimpleGraph.Adj.reachable ((SimpleGraph.mem_neighborFinset G v₀ w).mp hwn)⟩
      have hC₀_3 : 3 ≤ C₀.card := by
        have h1 := Finset.card_le_card hNsub
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
          G.card_neighborFinset_eq_degree] at h1
        have := hmin2 v₀; omega
      refine bv_apply_ih ih C₀ hC₀_3 hC₀_lt ?_
      refine (Finset.card_le_card fun w hw => ?_).trans hbad_card
      rcases Finset.mem_filter.mp hw with ⟨hwC₀, hdw⟩
      have rw0 : G.Reachable v₀ w := (Finset.mem_filter.mp hwC₀).2
      have heq : G.neighborFinset w ∩ C₀ = G.neighborFinset w :=
        Finset.inter_eq_left.mpr fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          rw0.trans (SimpleGraph.Adj.reachable ((SimpleGraph.mem_neighborFinset G w z).mp hz))⟩
      rw [heq, G.card_neighborFinset_eq_degree] at hdw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdw⟩
    -- Step 3: reduce if G has a cut-vertex
    by_cases h2conn : ∀ c : Fin n, (G.induce ((Finset.univ.erase c : Finset (Fin n)) : Set (Fin n))).Connected
    swap
    · push Not at h2conn
      rcases h2conn with ⟨c, hnc⟩
      let Uc : Finset (Fin n) := Finset.univ.erase c
      have hUc_card : Uc.card = n - 1 := by simp [Uc]
      let Gc := G.induce (Uc : Set (Fin n))
      obtain ⟨a, haUc⟩ := Finset.card_pos.mp (by omega : 0 < Uc.card)
      let : DecidablePred (fun w : Fin n => ∃ hw : w ∈ Uc, Gc.Reachable ⟨a, haUc⟩ ⟨w, hw⟩) :=
        Classical.decPred _
      let C₁ : Finset (Fin n) := Uc.filter (fun w => ∃ hw : w ∈ Uc, Gc.Reachable ⟨a, haUc⟩ ⟨w, hw⟩)
      let C₂ : Finset (Fin n) := Uc \ C₁
      have hC₁_ne : C₁.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haUc, haUc, SimpleGraph.Reachable.refl _⟩⟩
      have hC₂_ne : C₂.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hnc
        refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨a, haUc⟩⟩ }
        have hx1 : x ∈ C₁ := by
          by_contra h; have : x ∈ C₂ := Finset.mem_sdiff.mpr ⟨hx, h⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        have hy1 : y ∈ C₁ := by
          by_contra h; have : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨hy, h⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        obtain ⟨_, rx⟩ := (Finset.mem_filter.mp hx1).2
        obtain ⟨_, ry⟩ := (Finset.mem_filter.mp hy1).2
        exact rx.symm.trans ry
      have hno : ∀ u ∈ C₁, ∀ w ∈ C₂, ¬ G.Adj u w := by
        intro u hu w hw hadj
        obtain ⟨huU, ru⟩ := (Finset.mem_filter.mp hu).2
        have hwU : w ∈ Uc := (Finset.mem_sdiff.mp hw).1
        exact (Finset.mem_sdiff.mp hw).2
          (Finset.mem_filter.mpr ⟨hwU, hwU, ru.trans (SimpleGraph.Adj.reachable hadj)⟩)
      have hdisj : Disjoint C₁ C₂ := disjoint_sdiff_self_right
      have hbad_split : (bad ∩ C₁).card ≤ 1 ∨ (bad ∩ C₂).card ≤ 1 := by
        have hdisj_b : Disjoint (bad ∩ C₁) (bad ∩ C₂) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
        have hsum : (bad ∩ C₁).card + (bad ∩ C₂).card = (bad ∩ C₁ ∪ bad ∩ C₂).card :=
          (Finset.card_union_of_disjoint hdisj_b).symm
        have hsub : bad ∩ C₁ ∪ bad ∩ C₂ ⊆ bad :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have := Finset.card_le_card hsub
        omega
      have hside : ∀ (C : Finset (Fin n)), C ⊆ Uc → C.Nonempty → C.card < Uc.card →
          (∀ u ∈ C, ∀ w ∈ Uc \ C, ¬ G.Adj u w) → (bad ∩ C).card ≤ 1 →
          bv_HasCloseCycles G := by
        intro C hCU hCne hClt hCno hCbad
        have hc_not : c ∉ C := fun hc => (Finset.mem_erase.mp (hCU hc)).1 rfl
        have hC2 : 2 ≤ C.card := by
          obtain ⟨u, huC⟩ := hCne
          have hsub : (G.neighborFinset u).erase c ⊆ C.erase u := by
            intro z hz
            rcases Finset.mem_erase.mp hz with ⟨hzc, hzn⟩
            have hadj : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hzn
            have hzU : z ∈ Uc := Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ z⟩
            refine Finset.mem_erase.mpr ⟨hadj.ne', ?_⟩
            by_contra hnz
            exact hCno u huC z (Finset.mem_sdiff.mpr ⟨hzU, hnz⟩) hadj
          have h1 := Finset.card_le_card hsub
          have h2 : 1 ≤ ((G.neighborFinset u).erase c).card := by
            have := hmin2 u
            rw [← G.card_neighborFinset_eq_degree] at this
            by_cases hm : c ∈ G.neighborFinset u
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega
          rw [Finset.card_erase_of_mem huC] at h1
          omega
        let S : Finset (Fin n) := insert c C
        have hScard : S.card = C.card + 1 := Finset.card_insert_of_notMem hc_not
        refine bv_apply_ih ih S (by omega) (by omega) ?_
        have hsub : S.filter (fun w => (G.neighborFinset w ∩ S).card < 3) ⊆ insert c (bad ∩ C) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hdw⟩
          rcases Finset.mem_insert.mp hwS with rfl | hwC
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨?_, hwC⟩)
            have heq : G.neighborFinset w ∩ S = G.neighborFinset w := by
              refine Finset.inter_eq_left.mpr fun z hz => ?_
              by_cases hzc : z = c
              · subst hzc; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem ?_
                by_contra hnz
                exact hCno w hwC z (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ z⟩, hnz⟩)
                  ((SimpleGraph.mem_neighborFinset G w z).mp hz)
            rw [heq, G.card_neighborFinset_eq_degree] at hdw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdw⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      have hcards : C₁.card + C₂.card = Uc.card := by
        rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rcases hbad_split with hb1 | hb2
      · exact hside C₁ (Finset.filter_subset _ _) hC₁_ne
          (by have := Finset.card_pos.mpr hC₂_ne; omega) hno hb1
      · refine hside C₂ Finset.sdiff_subset hC₂_ne
          (by have := Finset.card_pos.mpr hC₁_ne; omega) ?_ hb2
        intro u hu w hw hadj
        have hw1 : w ∈ C₁ := by
          rcases Finset.mem_sdiff.mp hw with ⟨hwU, hwn2⟩
          by_contra hwn1
          exact hwn2 (Finset.mem_sdiff.mpr ⟨hwU, hwn1⟩)
        exact hno w hw1 u hu hadj.symm
    -- Step 4: choose base vertex x with |(bad.erase x)| ≤ 1, show G - x has a cycle
    have hx_ex : ∃ x : Fin n, (bad.erase x).card ≤ 1 := by
      by_cases hbe : bad.Nonempty
      · obtain ⟨x, hx⟩ := hbe
        exact ⟨x, by rw [Finset.card_erase_of_mem hx]; omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hbe
        exact ⟨⟨0, by omega⟩, by simp [hbe]⟩
    rcases hx_ex with ⟨x, hbad_x⟩
    let P_good : Finset (Fin n) → Prop := fun H =>
      x ∈ H ∧ (G.induce (H : Set (Fin n))).Connected ∧
        (G.induce ((Finset.univ \ H : Finset (Fin n)) : Set (Fin n))).cycleLengths.Nonempty
    have hH0 : P_good {x} := by
      refine ⟨Finset.mem_singleton_self x, ?_, ?_⟩
      · refine { preconnected := fun a b => ?_, nonempty := ⟨⟨x, Finset.mem_singleton_self x⟩⟩ }
        have ha : a.val = x := Finset.mem_singleton.mp a.2
        have hb : b.val = x := Finset.mem_singleton.mp b.2
        rw [Subtype.ext (ha.trans hb.symm)]
      · by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        let Rx : Finset (Fin n) := Finset.univ \ {x}
        have hRx_card : Rx.card = n - 1 := by
          rw [show Rx = Finset.univ.erase x by ext z; simp [Rx]]
          simp
        let GRx := G.induce (Rx : Set (Fin n))
        have hcard_Rx : Fintype.card (Rx : Set (Fin n)) = n - 1 := by
          convert (Fintype.card_coe Rx).trans hRx_card; exact Finset.mem_coe
        have h2 := bv_acyclic_two_deg_le_one GRx (by omega) hemp
        have hsub : (Finset.univ.filter (fun w : (Rx : Set (Fin n)) => GRx.degree w ≤ 1)).image
            Subtype.val ⊆ bad.erase x := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨⟨w', hw'⟩, hmem, rfl⟩
          have hdw : (G.neighborFinset w' ∩ Rx).card ≤ 1 := by
            rw [← bv_degree_induce_eq G Rx w' hw']
            exact (Finset.mem_filter.mp hmem).2
          have hwx : w' ≠ x := by
            have := (Finset.mem_sdiff.mp hw').2; simpa using this
          have hNsub : G.neighborFinset w' ⊆ insert x (G.neighborFinset w' ∩ Rx) := by
            intro z hz
            by_cases hzx : z = x
            · subst hzx; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                ⟨hz, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simpa using hzx⟩⟩)
          have hdg : G.degree w' < 3 := by
            rw [← G.card_neighborFinset_eq_degree]
            have := (Finset.card_le_card hNsub).trans (Finset.card_insert_le _ _)
            omega
          exact Finset.mem_erase.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ w', hdg⟩⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at this
        omega
    -- Step 5: maximize |H| satisfying P_good
    let : DecidablePred P_good := Classical.decPred _
    let goodF : Finset (Finset (Fin n)) := Finset.univ.filter P_good
    have hgood_ne : goodF.Nonempty := ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH0⟩⟩
    obtain ⟨H, hH_mem, hH_max⟩ := Finset.exists_max_image goodF Finset.card hgood_ne
    obtain ⟨hxH, hH_conn, hR_cyc⟩ := (Finset.mem_filter.mp hH_mem).2
    let R : Finset (Fin n) := Finset.univ \ H
    let GR := G.induce (R : Set (Fin n))
    let S : Finset (Fin n) := R.filter (fun w => ∃ h ∈ H, G.Adj h w)
    have hS_sub_R : S ⊆ R := Finset.filter_subset _ _
    have hHR_disj : ∀ h ∈ H, ∀ r ∈ R, h ≠ r := by
      rintro h hh r hr rfl; exact (Finset.mem_sdiff.mp hr).2 hh
    -- Property 5A: R.erase s is acyclic for every s ∈ S
    have h5A : ∀ s ∈ S, (G.induce ((R.erase s : Finset (Fin n)) : Set (Fin n))).cycleLengths = ∅ := by
      intro s hs
      have hsR : s ∈ R := (Finset.mem_filter.mp hs).1
      obtain ⟨hs_h, hsh_mem, hsh_adj⟩ := (Finset.mem_filter.mp hs).2
      have hs_notH : s ∉ H := (Finset.mem_sdiff.mp hsR).2
      by_contra hne
      have hnon : (G.induce ((Finset.univ \ insert s H : Finset (Fin n)) : Set (Fin n))).cycleLengths.Nonempty := by
        rw [show Finset.univ \ insert s H = R.erase s by
          ext z; simp only [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
            Finset.mem_univ, true_and, not_or]]
        exact Set.nonempty_iff_ne_empty.mpr hne
      have hH'_conn : (G.induce ((insert s H : Finset (Fin n)) : Set (Fin n))).Connected := by
        let GH' := G.induce ((insert s H : Finset (Fin n)) : Set (Fin n))
        have hlift : ∀ a : (H : Set (Fin n)),
            GH'.Reachable ⟨x, Finset.mem_insert_of_mem hxH⟩ ⟨a.val, Finset.mem_insert_of_mem a.2⟩ := by
          intro a
          obtain ⟨w⟩ := hH_conn ⟨x, hxH⟩ a
          let emb : G.induce (H : Set (Fin n)) →g GH' :=
            ⟨fun z => ⟨z.val, Finset.mem_insert_of_mem z.2⟩, fun h => h⟩
          exact ⟨w.map emb⟩
        have hs_reach : GH'.Reachable ⟨x, Finset.mem_insert_of_mem hxH⟩
            ⟨s, Finset.mem_insert_self s H⟩ :=
          (hlift ⟨hs_h, hsh_mem⟩).trans (SimpleGraph.Adj.reachable hsh_adj)
        refine ⟨fun a b => ?_⟩
        have hto : ∀ z : (insert s H : Finset (Fin n)),
            GH'.Reachable ⟨x, Finset.mem_insert_of_mem hxH⟩ z := fun ⟨z, hz⟩ => by
          rcases Finset.mem_insert.mp hz with rfl | hzH
          · exact hs_reach
          · exact hlift ⟨z, hzH⟩
        exact (hto a).symm.trans (hto b)
      have hH'_good : insert s H ∈ goodF :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hxH, hH'_conn, hnon⟩
      have hle := hH_max (insert s H) hH'_good
      rw [Finset.card_insert_of_notMem hs_notH] at hle
      omega
    -- Fix a cycle C of length L ≥ 3 in GR
    obtain ⟨L, hL_mem⟩ := hR_cyc
    obtain ⟨hL3, vR, hvR_inj, hvR_adj⟩ := bv_fun_of_cycle hL_mem
    let v : Fin L → Fin n := fun i => (vR i).val
    have hv_mem : ∀ i : Fin L, v i ∈ R := fun i => (vR i).2
    have hv_inj : Function.Injective v := Subtype.val_injective.comp hvR_inj
    have hv_adj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := hvR_adj
    let VC : Finset (Fin n) := Finset.univ.image v
    have hVC_sub : VC ⊆ R := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact hv_mem i
    have hVC_card : VC.card = L := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    have hR3 : 3 ≤ R.card := by have := Finset.card_le_card hVC_sub; omega
    -- Property 5B: S ⊆ VC
    have hS_sub_VC : S ⊆ VC := by
      intro s hs
      by_contra hnot
      have hcyc : L ∈ (G.induce ((R.erase s : Finset (Fin n)) : Set (Fin n))).cycleLengths := by
        refine bv_cycle_of_fun L hL3
          (fun i => ⟨v i, Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)), hv_mem i⟩⟩)
          (fun i j h => hv_inj (congrArg (fun z : ((R.erase s : Finset (Fin n)) : Set (Fin n)) => z.val) h))
          (fun i => hv_adj i)
      rw [h5A s hs] at hcyc; exact hcyc
    -- Helper: given s₁, s₂ ∈ S, build a simple path f from s₁ through H adjacent to s₂
    have hpath_H : ∀ (s₁ s₂ : Fin n), s₁ ∈ S → s₂ ∈ S →
        ∃ (k : ℕ) (f : Fin (k + 2) → Fin n),
          Function.Injective f ∧
          f ⟨0, by omega⟩ = s₁ ∧
          G.Adj (f ⟨k + 1, by omega⟩) s₂ ∧
          (∀ t : ℕ, (ht : t + 1 < k + 2) → G.Adj (f ⟨t, by omega⟩) (f ⟨t + 1, ht⟩)) ∧
          (∀ t : Fin (k + 2), t.val ≠ 0 → f t ∈ H) := by
      intro s₁ s₂ hs₁ hs₂
      obtain ⟨h₁, hh₁, hadj₁⟩ := (Finset.mem_filter.mp hs₁).2
      obtain ⟨h₂, hh₂, hadj₂⟩ := (Finset.mem_filter.mp hs₂).2
      obtain ⟨q, hq⟩ := (hH_conn ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩).exists_isPath
      let emb : G.induce (H : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let qG : G.Walk h₁ h₂ := q.map emb
      have hqG : qG.IsPath := hq.map Subtype.val_injective
      have hqG_H : ∀ z ∈ qG.support, z ∈ H := by
        intro z hz
        rw [SimpleGraph.Walk.support_map] at hz
        rcases List.mem_map.mp hz with ⟨⟨a, ha⟩, _, rfl⟩
        exact ha
      have hs₁_not : s₁ ∉ qG.support := fun hm =>
        hHR_disj s₁ (hqG_H s₁ hm) s₁ (hS_sub_R hs₁) rfl
      obtain ⟨f, hfi, hf0, hfe, hfadj, hfmem⟩ :=
        bv_prepend_path qG hqG hadj₁.symm hs₁_not
      exact ⟨qG.length, f, hfi, hf0, hfe.symm ▸ hadj₂, hfadj,
        fun t ht => hqG_H _ (hfmem t ht)⟩
    -- Property 5C: 2 ≤ S.card
    have hS2 : 2 ≤ S.card := by
      by_contra hlt
      have : S.card = 0 ∨ S.card = 1 := by omega
      rcases this with h0 | h1
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        have hno : ∀ h ∈ H, ∀ r ∈ R, ¬ G.Adj h r := fun h hh r hr hadj => by
          have : r ∈ S := Finset.mem_filter.mpr ⟨hr, h, hh, hadj⟩
          rw [hSe] at this; exact Finset.notMem_empty _ this
        obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        obtain ⟨w⟩ := hconn x r₀
        have hstay : ∀ {a b : Fin n} (p : G.Walk a b), a ∈ H → b ∈ H := by
          intro a b p
          induction p with
          | nil => exact id
          | @cons u z _ hadj _ ihp =>
            intro hu
            refine ihp ?_
            by_contra hnz
            exact hno u hu z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnz⟩) hadj
        exact (Finset.mem_sdiff.mp hr₀).2 (hstay w hxH)
      · obtain ⟨s, hSe⟩ := Finset.card_eq_one.mp h1
        have hsR : s ∈ R := hS_sub_R (hSe ▸ Finset.mem_singleton_self s)
        have hno : ∀ h ∈ H, ∀ r ∈ R.erase s, ¬ G.Adj h r := fun h hh r hr hadj => by
          have hrR : r ∈ R := Finset.mem_of_mem_erase hr
          have hrs : r ≠ s := (Finset.mem_erase.mp hr).1
          have : r ∈ S := Finset.mem_filter.mpr ⟨hrR, h, hh, hadj⟩
          rw [hSe, Finset.mem_singleton] at this; exact hrs this
        have hRe_pos : 0 < (R.erase s).card := by rw [Finset.card_erase_of_mem hsR]; omega
        obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hRe_pos
        have hxs : x ≠ s := hHR_disj x hxH s hsR
        have hr₀s : r₀ ≠ s := (Finset.mem_erase.mp hr₀).1
        let Us := Finset.univ.erase s
        obtain ⟨w⟩ := h2conn s ⟨x, Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ x⟩⟩
          ⟨r₀, Finset.mem_erase.mpr ⟨hr₀s, Finset.mem_univ r₀⟩⟩
        have hstay : ∀ {a b : (Us : Set (Fin n))} (p : (G.induce (Us : Set (Fin n))).Walk a b),
            a.val ∈ H → b.val ∈ H := by
          intro a b p
          induction p with
          | nil => exact id
          | @cons u z _ hadj _ ihp =>
            intro hu
            refine ihp ?_
            by_contra hnz
            have hzs : z.val ≠ s := (Finset.mem_erase.mp z.2).1
            exact hno u.val hu z.val
              (Finset.mem_erase.mpr ⟨hzs, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z.val, hnz⟩⟩) hadj
        exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr₀)).2 (hstay w hxH)
    -- Split: Case A (3 ≤ S.card) vs Case B (S.card = 2)
    by_cases hS3 : 3 ≤ S.card
    · -- Case A.1: C is chordless
      have hchordless : ∀ i j : Fin L, G.Adj (v i) (v j) →
          (j.val + L - i.val) % L = 1 ∨ (j.val + L - i.val) % L = L - 1 := by
        intro i j hadj
        have hij : i ≠ j := fun h => G.loopless.irrefl (v i) (h ▸ hadj)
        set d : ℕ := (j.val + L - i.val) % L
        have hd_lt : d < L := Nat.mod_lt _ (by omega)
        have hd_pos : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          have := bv_add_dist_mod i.isLt j.isLt
          change (i.val + d) % L = j.val at this
          rw [hd0, add_zero, Nat.mod_eq_of_lt i.isLt] at this
          exact hij (Fin.ext this)
        by_contra hbad_d
        have hd2 : 2 ≤ d := by omega
        have hdL2 : d ≤ L - 2 := by omega
        have hex_s : (S \ {v i, v j}).Nonempty := by
          apply Finset.card_pos.mp
          have h1 : (S \ {v i, v j}).card + (S ∩ {v i, v j}).card = S.card :=
            Finset.card_sdiff_add_card_inter _ _
          have h2 : (S ∩ {v i, v j}).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_two)
          omega
        obtain ⟨s, hs_mem⟩ := hex_s
        rcases Finset.mem_sdiff.mp hs_mem with ⟨hsS, hs_not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
        rcases Finset.mem_image.mp (hS_sub_VC hsS) with ⟨k, _, rfl⟩
        have hki : k ≠ i := fun h => hs_not.1 (congrArg v h)
        have hkj : k ≠ j := fun h => hs_not.2 (congrArg v h)
        set dk : ℕ := (k.val + L - i.val) % L
        have hdk_lt : dk < L := Nat.mod_lt _ (by omega)
        have hdk_pos : 1 ≤ dk := by
          by_contra h0
          have hdk0 : dk = 0 := by omega
          have := bv_add_dist_mod i.isLt k.isLt
          change (i.val + dk) % L = k.val at this
          rw [hdk0, add_zero, Nat.mod_eq_of_lt i.isLt] at this
          exact hki (Fin.ext this.symm)
        have hdk_ne : dk ≠ d := by
          intro heq
          have h1 := bv_add_dist_mod i.isLt k.isLt
          have h2 := bv_add_dist_mod i.isLt j.isLt
          change (i.val + dk) % L = k.val at h1
          change (i.val + d) % L = j.val at h2
          rw [heq, h2] at h1
          exact hkj (Fin.ext h1.symm)
        have hj_eq : (⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j :=
          Fin.ext (bv_add_dist_mod i.isLt j.isLt)
        have hk_eq : (⟨(i.val + dk) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = k :=
          Fin.ext (bv_add_dist_mod i.isLt k.isLt)
        by_cases hcmp : dk < d
        · have hcyc : L - d + 1 ∈
              (G.induce ((R.erase (v k) : Finset (Fin n)) : Set (Fin n))).cycleLengths := by
            let g : Fin (L - d + 1) → (R.erase (v k) : Set (Fin n)) := fun t =>
              ⟨v ⟨(i.val + d + t.val) % L, Nat.mod_lt _ (by omega)⟩,
               Finset.mem_erase.mpr ⟨fun heq => by
                 have hv := congrArg (fun z : Fin L => z.val) (hv_inj heq)
                 dsimp only at hv
                 rw [← hk_eq] at hv; dsimp only at hv
                 by_cases htl : t.val < L - d
                 · rw [show i.val + d + t.val = (d + t.val) + i.val by omega,
                     show i.val + dk = dk + i.val by omega] at hv
                   have := bv_add_mod_inj i.isLt (by omega) hdk_lt hv; omega
                 · have hte : t.val = L - d := by omega
                   rw [hte, show i.val + d + (L - d) = 0 + i.val + L by omega,
                     Nat.add_mod_right, show i.val + dk = dk + i.val by omega] at hv
                   have := bv_add_mod_inj i.isLt (by omega) hdk_lt hv; omega,
                 hv_mem _⟩⟩
            refine bv_cycle_of_fun (L - d + 1) (by omega) g ?_ ?_
            · intro t₁ t₂ h
              have hv := congrArg (fun z : Fin L => z.val)
                (hv_inj (congrArg (fun z : ((R.erase (v k) : Finset (Fin n)) : Set (Fin n)) => z.val) h))
              dsimp only at hv
              by_cases h1 : t₁.val < L - d <;> by_cases h2 : t₂.val < L - d
              · rw [show i.val + d + t₁.val = (d + t₁.val) + i.val by omega,
                  show i.val + d + t₂.val = (d + t₂.val) + i.val by omega] at hv
                have := bv_add_mod_inj i.isLt (by omega) (by omega) hv
                exact Fin.ext (by omega)
              · have h2e : t₂.val = L - d := by omega
                rw [h2e, show i.val + d + t₁.val = (d + t₁.val) + i.val by omega,
                  show i.val + d + (L - d) = 0 + i.val + L by omega, Nat.add_mod_right] at hv
                have := bv_add_mod_inj i.isLt (by omega) (by omega) hv; omega
              · have h1e : t₁.val = L - d := by omega
                rw [h1e, show i.val + d + (L - d) = 0 + i.val + L by omega, Nat.add_mod_right,
                  show i.val + d + t₂.val = (d + t₂.val) + i.val by omega] at hv
                have := bv_add_mod_inj i.isLt (by omega) (by omega) hv; omega
              · exact Fin.ext (by omega)
            · intro t
              change G.Adj (v ⟨(i.val + d + t.val) % L, Nat.mod_lt _ (by omega)⟩)
                (v ⟨(i.val + d + (t.val + 1) % (L - d + 1)) % L, Nat.mod_lt _ (by omega)⟩)
              by_cases htl : t.val < L - d
              · have hstep := hv_adj ⟨(i.val + d + t.val) % L, Nat.mod_lt _ (by omega)⟩
                have hidx : (⟨(i.val + d + (t.val + 1) % (L - d + 1)) % L,
                    Nat.mod_lt _ (by omega)⟩ : Fin L) =
                    ⟨((i.val + d + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
                  dsimp only
                  rw [Nat.mod_eq_of_lt (show t.val + 1 < L - d + 1 by omega), bv_succ_mod_eq]
                  congr 1)
                rw [hidx]; exact hstep
              · have hte : t.val = L - d := by omega
                have h1 : (⟨(i.val + d + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
                  Fin.ext (by
                    dsimp only
                    rw [hte, show i.val + d + (L - d) = i.val + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt i.isLt])
                have h2 : (⟨(i.val + d + (t.val + 1) % (L - d + 1)) % L,
                    Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
                  exact (Fin.ext (by dsimp only; rw [hte, Nat.mod_self, add_zero])).trans hj_eq
                rw [h1, h2]; exact hadj
          rw [h5A (v k) hsS] at hcyc; exact hcyc
        · have hcyc : d + 1 ∈
              (G.induce ((R.erase (v k) : Finset (Fin n)) : Set (Fin n))).cycleLengths := by
            let g : Fin (d + 1) → (R.erase (v k) : Set (Fin n)) := fun t =>
              ⟨v ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩,
               Finset.mem_erase.mpr ⟨fun heq => by
                 have hv := congrArg (fun z : Fin L => z.val) (hv_inj heq)
                 dsimp only at hv
                 rw [← hk_eq] at hv; dsimp only at hv
                 rw [show i.val + t.val = t.val + i.val by omega,
                   show i.val + dk = dk + i.val by omega] at hv
                 have := bv_add_mod_inj i.isLt (by omega) hdk_lt hv; omega,
                 hv_mem _⟩⟩
            refine bv_cycle_of_fun (d + 1) (by omega) g ?_ ?_
            · intro t₁ t₂ h
              have hv := congrArg (fun z : Fin L => z.val)
                (hv_inj (congrArg (fun z : ((R.erase (v k) : Finset (Fin n)) : Set (Fin n)) => z.val) h))
              dsimp only at hv
              rw [show i.val + t₁.val = t₁.val + i.val by omega,
                show i.val + t₂.val = t₂.val + i.val by omega] at hv
              exact Fin.ext (bv_add_mod_inj i.isLt (by omega) (by omega) hv)
            · intro t
              change G.Adj (v ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)
                (v ⟨(i.val + (t.val + 1) % (d + 1)) % L, Nat.mod_lt _ (by omega)⟩)
              by_cases htl : t.val < d
              · have hstep := hv_adj ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
                have hidx : (⟨(i.val + (t.val + 1) % (d + 1)) % L,
                    Nat.mod_lt _ (by omega)⟩ : Fin L) =
                    ⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
                  dsimp only
                  rw [Nat.mod_eq_of_lt (show t.val + 1 < d + 1 by omega), bv_succ_mod_eq]
                  congr 1)
                rw [hidx]; exact hstep
              · have hte : t.val = d := by omega
                have h1 : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
                  exact (Fin.ext (by dsimp only; rw [hte])).trans hj_eq
                have h2 : (⟨(i.val + (t.val + 1) % (d + 1)) % L,
                    Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
                  Fin.ext (by
                    dsimp only; rw [hte, Nat.mod_self, add_zero, Nat.mod_eq_of_lt i.isLt])
                rw [h1, h2]; exact hadj.symm
          rw [h5A (v k) hsS] at hcyc; exact hcyc
      -- Case A.2: R = VC
      have hR_eq_VC : R = VC := by
        refine Finset.Subset.antisymm ?_ hVC_sub
        by_contra hnsub
        obtain ⟨u, huR, hu_not⟩ := Finset.not_subset.mp hnsub
        let D : Finset (Fin n) := R \ VC
        have huD : u ∈ D := Finset.mem_sdiff.mpr ⟨huR, hu_not⟩
        let GD := G.induce (D : Set (Fin n))
        let : DecidablePred (fun w : Fin n => ∃ hw : w ∈ D, GD.Reachable ⟨u, huD⟩ ⟨w, hw⟩) :=
          Classical.decPred _
        let K : Finset (Fin n) := D.filter (fun w => ∃ hw : w ∈ D, GD.Reachable ⟨u, huD⟩ ⟨w, hw⟩)
        have huK : u ∈ K := Finset.mem_filter.mpr ⟨huD, huD, SimpleGraph.Reachable.refl _⟩
        have hK_sub_D : K ⊆ D := Finset.filter_subset _ _
        have hK_no_out : ∀ w ∈ K, ∀ z : Fin n, G.Adj w z → z ∈ K ∨ z ∈ VC := by
          intro w hw z hadj
          by_cases hzVC : z ∈ VC
          · exact Or.inr hzVC
          · refine Or.inl ?_
            have hwD : w ∈ D := hK_sub_D hw
            have hzR : z ∈ R := by
              by_contra hnz
              have hzH : z ∈ H := by
                by_contra hnzH; exact hnz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnzH⟩)
              have hwS : w ∈ S :=
                Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwD).1, z, hzH, hadj.symm⟩
              exact (Finset.mem_sdiff.mp hwD).2 (hS_sub_VC hwS)
            have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨hzR, hzVC⟩
            obtain ⟨_, rw_reach⟩ := (Finset.mem_filter.mp hw).2
            exact Finset.mem_filter.mpr ⟨hzD, hzD, rw_reach.trans (SimpleGraph.Adj.reachable hadj)⟩
        let A : Finset (Fin n) := VC.filter (fun z => ∃ w ∈ K, G.Adj w z)
        have hA2 : 2 ≤ A.card := by
          by_contra hlt
          have : A.card = 0 ∨ A.card = 1 := by omega
          rcases this with h0 | h1
          · have hAe : A = ∅ := Finset.card_eq_zero.mp h0
            obtain ⟨w⟩ := hconn u x
            have hstay : ∀ {a b : Fin n} (p : G.Walk a b), a ∈ K → b ∈ K := by
              intro a b p
              induction p with
              | nil => exact id
              | @cons p1 p2 _ hadj _ ihp =>
                intro hp1
                rcases hK_no_out p1 hp1 p2 hadj with hp2K | hp2VC
                · exact ihp hp2K
                · have : p2 ∈ A := Finset.mem_filter.mpr ⟨hp2VC, p1, hp1, hadj⟩
                  rw [hAe] at this; exact False.elim (Finset.notMem_empty _ this)
            have hxK : x ∈ K := hstay w huK
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hK_sub_D hxK)).1).2 hxH
          · obtain ⟨a₀, hAe⟩ := Finset.card_eq_one.mp h1
            have ha₀VC : a₀ ∈ VC := (Finset.mem_filter.mp (hAe ▸ Finset.mem_singleton_self a₀)).1
            have hua₀ : u ≠ a₀ := fun h => hu_not (h ▸ ha₀VC)
            have hxa₀ : x ≠ a₀ := hHR_disj x hxH a₀ (hVC_sub ha₀VC)
            let Ua := Finset.univ.erase a₀
            obtain ⟨w⟩ := h2conn a₀ ⟨u, Finset.mem_erase.mpr ⟨hua₀, Finset.mem_univ u⟩⟩
              ⟨x, Finset.mem_erase.mpr ⟨hxa₀, Finset.mem_univ x⟩⟩
            have hstay : ∀ {a b : (Ua : Set (Fin n))} (p : (G.induce (Ua : Set (Fin n))).Walk a b),
                a.val ∈ K → b.val ∈ K := by
              intro a b p
              induction p with
              | nil => exact id
              | @cons p1 p2 _ hadj _ ihp =>
                intro hp1
                rcases hK_no_out p1.val hp1 p2.val hadj with hp2K | hp2VC
                · exact ihp hp2K
                · have : p2.val ∈ A := Finset.mem_filter.mpr ⟨hp2VC, p1.val, hp1, hadj⟩
                  rw [hAe, Finset.mem_singleton] at this
                  exact False.elim ((Finset.mem_erase.mp p2.2).1 this)
            have hxK : x ∈ K := hstay w huK
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hK_sub_D hxK)).1).2 hxH
        obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        rcases Finset.mem_filter.mp ha₁ with ⟨ha₁VC, w₁, hw₁K, hadj₁⟩
        rcases Finset.mem_filter.mp ha₂ with ⟨ha₂VC, w₂, hw₂K, hadj₂⟩
        rcases Finset.mem_image.mp ha₁VC with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp ha₂VC with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => ha_ne (congrArg v h)
        have hK_reach : GD.Reachable ⟨w₁, hK_sub_D hw₁K⟩ ⟨w₂, hK_sub_D hw₂K⟩ :=
          (Finset.mem_filter.mp hw₁K).2.2.symm.trans (Finset.mem_filter.mp hw₂K).2.2
        obtain ⟨q, hq⟩ := hK_reach.exists_isPath
        let emb : GD →g G := ⟨Subtype.val, fun h => h⟩
        let qG : G.Walk w₁ w₂ := q.map emb
        have hqG : qG.IsPath := hq.map Subtype.val_injective
        have hqG_D : ∀ z ∈ qG.support, z ∈ D := by
          intro z hz
          rw [SimpleGraph.Walk.support_map] at hz
          rcases List.mem_map.mp hz with ⟨⟨b, hb⟩, _, rfl⟩; exact hb
        have hvi_not : v i ∉ qG.support := fun hm =>
          (Finset.mem_sdiff.mp (hqG_D _ hm)).2 (Finset.mem_image_of_mem v (Finset.mem_univ i))
        obtain ⟨f, hfi, hf0, hfe, hfadj, hfmem⟩ := bv_prepend_path qG hqG hadj₁.symm hvi_not
        have hex_s : (S \ {v i, v j}).Nonempty := by
          apply Finset.card_pos.mp
          have h1 : (S \ {v i, v j}).card + (S ∩ {v i, v j}).card = S.card :=
            Finset.card_sdiff_add_card_inter _ _
          have h2 : (S ∩ {v i, v j}).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
          omega
        obtain ⟨s, hs_mem⟩ := hex_s
        rcases Finset.mem_sdiff.mp hs_mem with ⟨hsS, hs_not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
        rcases Finset.mem_image.mp (hS_sub_VC hsS) with ⟨k, _, rfl⟩
        have hki : k ≠ i := fun h => hs_not.1 (congrArg v h)
        have hkj : k ≠ j := fun h => hs_not.2 (congrArg v h)
        set d : ℕ := (j.val + L - i.val) % L
        set dk : ℕ := (k.val + L - i.val) % L
        have hd_lt : d < L := Nat.mod_lt _ (by omega)
        have hdk_lt : dk < L := Nat.mod_lt _ (by omega)
        have hd_pos : 1 ≤ d := by
          by_contra h0; have hd0 : d = 0 := by omega
          have := bv_add_dist_mod i.isLt j.isLt
          change (i.val + d) % L = j.val at this
          rw [hd0, add_zero, Nat.mod_eq_of_lt i.isLt] at this
          exact hij (Fin.ext this)
        have hdk_pos : 1 ≤ dk := by
          by_contra h0; have hdk0 : dk = 0 := by omega
          have := bv_add_dist_mod i.isLt k.isLt
          change (i.val + dk) % L = k.val at this
          rw [hdk0, add_zero, Nat.mod_eq_of_lt i.isLt] at this
          exact hki (Fin.ext this.symm)
        have hdk_ne : dk ≠ d := by
          intro heq
          have h1 := bv_add_dist_mod i.isLt k.isLt
          have h2 := bv_add_dist_mod i.isLt j.isLt
          change (i.val + dk) % L = k.val at h1; change (i.val + d) % L = j.val at h2
          rw [heq, h2] at h1; exact hkj (Fin.ext h1.symm)
        have hj_eq : (⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j :=
          Fin.ext (bv_add_dist_mod i.isLt j.isLt)
        have hk_eq : (⟨(i.val + dk) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = k :=
          Fin.ext (bv_add_dist_mod i.isLt k.isLt)
        have hfdisj : ∀ (t : Fin (qG.length + 2)), t.val ≠ 0 → ∀ (m : Fin L), f t ≠ v m :=
          fun t ht m heq =>
            (Finset.mem_sdiff.mp (hqG_D _ (hfmem t ht))).2
              (heq ▸ Finset.mem_image_of_mem v (Finset.mem_univ m))
        have hfU : ∀ t : Fin (qG.length + 2),
            f t ∈ ((R.erase (v k) : Finset (Fin n)) : Set (Fin n)) := fun t => by
          rw [Finset.mem_coe, Finset.mem_erase]
          by_cases ht0 : t.val = 0
          · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, hf0]
            exact ⟨fun heq => hki (hv_inj heq.symm), hv_mem i⟩
          · exact ⟨hfdisj t ht0 k, (Finset.mem_sdiff.mp (hqG_D _ (hfmem t ht0))).1⟩
        have hfend : G.Adj (f ⟨qG.length + 2 - 1, by omega⟩)
            (v ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩) := by
          rw [hj_eq, show (⟨qG.length + 2 - 1, by omega⟩ : Fin (qG.length + 2)) =
            ⟨qG.length + 1, by omega⟩ from Fin.ext (by dsimp only; omega), hfe]
          exact hadj₂
        by_cases hcmp : dk < d
        · have hcyc := bv_arc_fwd_cycle hL3 (by omega) hd_pos hd_lt v hv_inj hv_adj i f hfi hf0
            hfend hfadj hfdisj hfU (fun t ht => by
              rw [Finset.mem_coe, Finset.mem_erase]
              refine ⟨fun heq => ?_, hv_mem _⟩
              have hv := congrArg (fun z : Fin L => z.val) (hv_inj heq)
              dsimp only at hv; rw [← hk_eq] at hv; dsimp only at hv
              rw [show i.val + d + t = (d + t) + i.val by omega,
                show i.val + dk = dk + i.val by omega] at hv
              have := bv_add_mod_inj i.isLt (by omega) hdk_lt hv; omega)
          rw [h5A (v k) hsS] at hcyc; exact hcyc
        · have hcyc := bv_arc_bwd_cycle hL3 (by omega) hd_pos hd_lt v hv_inj hv_adj i f hfi hf0
            hfend hfadj hfdisj hfU (fun t ht => by
              rw [Finset.mem_coe, Finset.mem_erase]
              refine ⟨fun heq => ?_, hv_mem _⟩
              have hv := congrArg (fun z : Fin L => z.val) (hv_inj heq)
              dsimp only at hv; rw [← hk_eq] at hv; dsimp only at hv
              rw [show i.val + d - t = (d - t) + i.val by omega,
                show i.val + dk = dk + i.val by omega] at hv
              have := bv_add_mod_inj i.isLt (by omega) hdk_lt hv; omega)
          rw [h5A (v k) hsS] at hcyc; exact hcyc
      -- Case A.3: L ≤ S.card + 1
      have hL_le_S : L ≤ S.card + 1 := by
        have hsub : VC \ S ⊆ bad.erase x := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzVC, hznotS⟩
          rcases Finset.mem_image.mp hzVC with ⟨i, _, rfl⟩
          have hne_x : v i ≠ x := (hHR_disj x hxH (v i) (hv_mem i)).symm
          refine Finset.mem_erase.mpr ⟨hne_x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hNsub : G.neighborFinset (v i) ⊆
              {v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩,
               v ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩} := by
            intro w hw
            have hadj : G.Adj (v i) w := (SimpleGraph.mem_neighborFinset G (v i) w).mp hw
            have hwR : w ∈ R := by
              by_contra hnw
              have hwH : w ∈ H := by
                by_contra hnwH; exact hnw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnwH⟩)
              exact hznotS (Finset.mem_filter.mpr ⟨hv_mem i, w, hwH, hadj.symm⟩)
            rw [hR_eq_VC] at hwR
            rcases Finset.mem_image.mp hwR with ⟨j, _, rfl⟩
            have hd := hchordless i j hadj
            have hj_eq : j = ⟨(i.val + (j.val + L - i.val) % L) % L, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (bv_add_dist_mod i.isLt j.isLt).symm
            rw [hj_eq]
            rcases hd with h1 | h2
            · rw [h1]; exact Finset.mem_insert_self _ _
            · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [← G.card_neighborFinset_eq_degree]
          have := (Finset.card_le_card hNsub).trans Finset.card_le_two
          omega
        have hsplit : (VC \ S).card + S.card = VC.card :=
          Finset.card_sdiff_add_card_eq_card hS_sub_VC
        have := (Finset.card_le_card hsub).trans hbad_x
        omega
      -- Case A.4: Pigeonhole shift by d = (L - 1) / 2 and theta-cycles
      let d : ℕ := (L - 1) / 2
      have hd1 : 1 ≤ d := by omega
      have hdL : d < L := by omega
      let T : Finset (Fin L) := Finset.univ.filter (fun i => v i ∈ S)
      have hT_card : T.card = S.card := by
        have himg : T.image v = S := by
          ext z; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hz
            rcases Finset.mem_image.mp (hS_sub_VC hz) with ⟨i, _, rfl⟩
            exact ⟨i, hz, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hv_inj]
      let sh : Fin L → Fin L := fun i => ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩
      have hsh_inj : Function.Injective sh := fun a b h =>
        Fin.ext (bv_add_mod_inj hdL a.isLt b.isLt (congrArg (fun z : Fin L => z.val) h))
      have hnot_disj : ¬ Disjoint T (T.image sh) := by
        intro hdj
        have hu : (T ∪ T.image sh).card = T.card + (T.image sh).card :=
          Finset.card_union_of_disjoint hdj
        rw [Finset.card_image_of_injective _ hsh_inj] at hu
        have hle : (T ∪ T.image sh).card ≤ L := by
          have := Finset.card_le_univ (T ∪ T.image sh)
          rwa [Fintype.card_fin] at this
        omega
      rw [Finset.not_disjoint_iff] at hnot_disj
      rcases hnot_disj with ⟨j, hjT, hjIm⟩
      rcases Finset.mem_image.mp hjIm with ⟨i, hiT, rfl⟩
      have hiS : v i ∈ S := (Finset.mem_filter.mp hiT).2
      have hjS : v (sh i) ∈ S := (Finset.mem_filter.mp hjT).2
      obtain ⟨k, f, hfi, hf0, hfend, hfadj, hfH⟩ := hpath_H (v i) (v (sh i)) hiS hjS
      have hfdisj : ∀ (t : Fin (k + 2)), t.val ≠ 0 → ∀ (m : Fin L), f t ≠ v m :=
        fun t ht m => hHR_disj (f t) (hfH t ht) (v m) (hv_mem m)
      have hfend' : G.Adj (f ⟨k + 2 - 1, by omega⟩)
          (v ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩) := by
        simpa only [show k + 2 - 1 = k + 1 by omega] using hfend
      let embU : G.induce (Set.univ : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      have hc_bwd : k + 2 + d ∈ G.cycleLengths :=
        erdos751_cycleLengths_mono_of_inj embU Subtype.val_injective
          (bv_arc_bwd_cycle hL3 (by omega) hd1 hdL v hv_inj hv_adj i f hfi hf0 hfend' hfadj
            hfdisj (fun _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _))
      have hc_fwd : k + 2 + (L - d) ∈ G.cycleLengths :=
        erdos751_cycleLengths_mono_of_inj embU Subtype.val_injective
          (bv_arc_fwd_cycle hL3 (by omega) hd1 hdL v hv_inj hv_adj i f hfi hf0 hfend' hfadj
            hfdisj (fun _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _))
      exact ⟨k + 2 + d, hc_bwd, k + 2 + (L - d), hc_fwd, by omega, by omega⟩
    · -- Case B: S.card = 2
      have hS_eq2 : S.card = 2 := by omega
      obtain ⟨s₁, s₂, hsne, hSeq⟩ := Finset.card_eq_two.mp hS_eq2
      have hs₁S : s₁ ∈ S := hSeq ▸ Finset.mem_insert_self _ _
      have hs₂S : s₂ ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hs₁R : s₁ ∈ R := hS_sub_R hs₁S
      have hs₂R : s₂ ∈ R := hS_sub_R hs₂S
      have hR_lt : R.card < n := by
        have hsub : R ⊆ Finset.univ.erase x := fun z hz =>
          Finset.mem_erase.mpr ⟨(hHR_disj x hxH z hz).symm, Finset.mem_univ z⟩
        have := Finset.card_le_card hsub; simp at this; omega
      have hN_in_R : ∀ w ∈ R, w ≠ s₁ → w ≠ s₂ → G.neighborFinset w ⊆ R := by
        intro w hwR hw1 hw2 z hz
        by_contra hnz
        have hzH : z ∈ H := by
          by_contra hnzH; exact hnz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnzH⟩)
        have hwS : w ∈ S := Finset.mem_filter.mpr
          ⟨hwR, z, hzH, ((SimpleGraph.mem_neighborFinset G w z).mp hz).symm⟩
        rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with rfl | rfl <;> contradiction
      -- Subcase B1: no bad vertex in R \ {s₁, s₂}
      by_cases hB1 : ∀ w ∈ R, w ≠ s₁ → w ≠ s₂ → 3 ≤ G.degree w
      · refine bv_apply_ih ih R hR3 hR_lt ?_
        have hsub : R.filter (fun w => (G.neighborFinset w ∩ R).card < 3) ⊆ {s₁, s₂} := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwR, hdw⟩
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have heq : G.neighborFinset w ∩ R = G.neighborFinset w :=
            Finset.inter_eq_left.mpr (hN_in_R w hwR hnot.1 hnot.2)
          rw [heq, G.card_neighborFinset_eq_degree] at hdw
          have := hB1 w hwR hnot.1 hnot.2; omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      -- Subcase B2: unique bad vertex y ∈ R \ {s₁, s₂}
      push Not at hB1
      rcases hB1 with ⟨y, hyR, hy1, hy2, hdy⟩
      have hy_badx : y ∈ bad.erase x := Finset.mem_erase.mpr
        ⟨(hHR_disj x hxH y hyR).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdy⟩⟩
      have hbadx_eq : bad.erase x = {y} := by
        have h1 : (bad.erase x).card = 1 := by
          have := Finset.card_pos.mpr ⟨y, hy_badx⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        rw [hz, Finset.mem_singleton] at hy_badx
        subst hy_badx; exact hz
      have hgood_other : ∀ w ∈ R, w ≠ s₁ → w ≠ s₂ → w ≠ y → 3 ≤ G.degree w := by
        intro w hwR _ _ hwy
        by_contra hlt
        have hw_bx : w ∈ bad.erase x := Finset.mem_erase.mpr
          ⟨(hHR_disj x hxH w hwR).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩⟩
        rw [hbadx_eq, Finset.mem_singleton] at hw_bx
        exact hwy hw_bx
      let Ts : Finset (Fin n) := R.erase s₁
      have hTs_card : Ts.card = R.card - 1 := Finset.card_erase_of_mem hs₁R
      have hTs2 : 2 ≤ Ts.card := by omega
      have hs₂T : s₂ ∈ Ts := Finset.mem_erase.mpr ⟨hsne.symm, hs₂R⟩
      have hyT : y ∈ Ts := Finset.mem_erase.mpr ⟨hy1, hyR⟩
      have hacycT : (G.induce (Ts : Set (Fin n))).cycleLengths = ∅ := h5A s₁ hs₁S
      have hsum_le : ∑ w ∈ Ts, (G.neighborFinset w ∩ Ts).card ≤ 2 * (Ts.card - 1) :=
        bv_acyclic_sum_deg_le G Ts.card Ts rfl (by omega) hacycT
      have hdeg_drop : ∀ w ∈ Ts, w ≠ s₂ →
          G.degree w ≤ (G.neighborFinset w ∩ Ts).card + (if G.Adj s₁ w then 1 else 0) := by
        intro w hwT hw2
        have hwR : w ∈ R := Finset.mem_of_mem_erase hwT
        have hw1 : w ≠ s₁ := (Finset.mem_erase.mp hwT).1
        have hNR := hN_in_R w hwR hw1 hw2
        rw [← G.card_neighborFinset_eq_degree]
        by_cases hadj : G.Adj s₁ w
        · rw [if_pos hadj]
          have hsub : G.neighborFinset w ⊆ insert s₁ (G.neighborFinset w ∩ Ts) := fun z hz => by
            by_cases hzs : z = s₁
            · subst hzs; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨hz, Finset.mem_erase.mpr ⟨hzs, hNR hz⟩⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        · rw [if_neg hadj, add_zero]
          refine Finset.card_le_card fun z hz =>
            Finset.mem_inter.mpr ⟨hz, Finset.mem_erase.mpr ⟨?_, hNR hz⟩⟩
          rintro rfl
          exact hadj ((SimpleGraph.mem_neighborFinset G w z).mp hz).symm
      have hds₂_ge : 1 ≤ (G.neighborFinset s₂ ∩ Ts).card := by
        rcases Finset.mem_image.mp (hS_sub_VC hs₂S) with ⟨i, _, hi_eq⟩
        let a₁ : Fin n := v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        let a₂ : Fin n := v ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
        have ha_ne : a₁ ≠ a₂ := fun heq => by
          have hv := congrArg (fun z : Fin L => z.val) (hv_inj heq)
          dsimp only at hv
          rw [show i.val + 1 = 1 + i.val by omega,
            show i.val + (L - 1) = (L - 1) + i.val by omega] at hv
          have := bv_add_mod_inj i.isLt (by omega) (by omega) hv; omega
        have hadj1 : G.Adj s₂ a₁ := hi_eq ▸ hv_adj i
        have hadj2 : G.Adj s₂ a₂ := by
          have hstep := hv_adj ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
          have hm : ((i.val + (L - 1)) % L + 1) % L = i.val := by
            rw [bv_succ_mod_eq, show i.val + (L - 1) + 1 = i.val + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [← hi_eq]
          exact SimpleGraph.Adj.symm (by simpa only [hm, Fin.eta] using hstep)
        by_cases h1 : a₁ = s₁
        · have h2 : a₂ ≠ s₁ := fun h => ha_ne (h1.trans h.symm)
          exact Finset.card_pos.mpr ⟨a₂, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G s₂ a₂).mpr hadj2,
             Finset.mem_erase.mpr ⟨h2, hv_mem _⟩⟩⟩
        · exact Finset.card_pos.mpr ⟨a₁, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G s₂ a₁).mpr hadj1,
             Finset.mem_erase.mpr ⟨h1, hv_mem _⟩⟩⟩
      have hdy_ge : 1 ≤ (G.neighborFinset y ∩ Ts).card := by
        have := hdeg_drop y hyT hy2; have := hmin2 y; split_ifs at * <;> omega
      let M : Finset (Fin n) := (Ts.erase s₂).erase y
      have hM_card : M.card = Ts.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy2, hyT⟩),
          Finset.card_erase_of_mem hs₂T]
        omega
      have hdM_ge : ∀ w ∈ M, 2 ≤ (G.neighborFinset w ∩ Ts).card := by
        intro w hw
        have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
        have hw' := Finset.mem_of_mem_erase hw
        have hw2 : w ≠ s₂ := (Finset.mem_erase.mp hw').1
        have hwT : w ∈ Ts := Finset.mem_of_mem_erase hw'
        have := hdeg_drop w hwT hw2
        have := hgood_other w (Finset.mem_of_mem_erase hwT) (Finset.mem_erase.mp hwT).1 hw2 hwy
        split_ifs at * <;> omega
      have hsum_split : ∑ w ∈ Ts, (G.neighborFinset w ∩ Ts).card =
          (G.neighborFinset s₂ ∩ Ts).card + (G.neighborFinset y ∩ Ts).card +
            ∑ w ∈ M, (G.neighborFinset w ∩ Ts).card := by
        have h1 := (Finset.add_sum_erase Ts (fun w => (G.neighborFinset w ∩ Ts).card) hs₂T).symm
        have h2 := (Finset.add_sum_erase (Ts.erase s₂)
          (fun w => (G.neighborFinset w ∩ Ts).card) (Finset.mem_erase.mpr ⟨hy2, hyT⟩)).symm
        rw [h1, h2, ← add_assoc]
      have hsumM_ge : 2 * M.card ≤ ∑ w ∈ M, (G.neighborFinset w ∩ Ts).card := by
        calc 2 * M.card = ∑ _w ∈ M, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ w ∈ M, (G.neighborFinset w ∩ Ts).card := Finset.sum_le_sum hdM_ge
      have hsum_eq : ∑ w ∈ Ts, (G.neighborFinset w ∩ Ts).card = 2 * (Ts.card - 1) := by omega
      have hds₂_eq : (G.neighborFinset s₂ ∩ Ts).card = 1 := by omega
      have hdy_eq : (G.neighborFinset y ∩ Ts).card = 1 := by omega
      have hsumM_eq : ∑ w ∈ M, (G.neighborFinset w ∩ Ts).card = 2 * M.card := by omega
      have hdM_eq : ∀ w ∈ M, (G.neighborFinset w ∩ Ts).card = 2 := by
        intro w hw
        by_contra hne
        have h3 : 3 ≤ (G.neighborFinset w ∩ Ts).card := by have := hdM_ge w hw; omega
        have hsp := (Finset.add_sum_erase M (fun z => (G.neighborFinset z ∩ Ts).card) hw).symm
        have hrest : 2 * (M.erase w).card ≤ ∑ z ∈ M.erase w, (G.neighborFinset z ∩ Ts).card := by
          calc 2 * (M.erase w).card = ∑ _z ∈ M.erase w, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun z hz => hdM_ge z (Finset.mem_of_mem_erase hz)
        rw [Finset.card_erase_of_mem hw] at hrest
        have : 1 ≤ M.card := Finset.card_pos.mpr ⟨w, hw⟩
        omega
      have hs₁_all : ∀ w ∈ Ts, w ≠ s₂ → G.Adj s₁ w := by
        intro w hwT hw2
        by_cases hwy : w = y
        · subst hwy
          have hdd := hdeg_drop w hyT hy2
          have := hmin2 w
          by_contra hna; rw [if_neg hna] at hdd; omega
        · have hwM : w ∈ M := Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hw2, hwT⟩⟩
          have hdd := hdeg_drop w hwT hw2
          have := hgood_other w (Finset.mem_of_mem_erase hwT) (Finset.mem_erase.mp hwT).1 hw2 hwy
          have := hdM_eq w hwM
          by_contra hna; rw [if_neg hna] at hdd; omega
      have hGT_conn : (G.induce (Ts : Set (Fin n))).Connected :=
        bv_acyclic_connected_of_sum_deg_eq G Ts (by omega) hacycT hsum_eq
      obtain ⟨p, hp⟩ := (hGT_conn ⟨s₂, hs₂T⟩ ⟨y, hyT⟩).exists_isPath
      have hp_pos : 1 ≤ p.length := by
        by_contra h0
        have hp0 : p.length = 0 := by omega
        have h00 : p.getVert 0 = p.getVert p.length := by rw [hp0]
        simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h00
        exact hy2 (congrArg Subtype.val h00).symm
      obtain ⟨k, f, hfi, hf0, hfend, hfadj, hfH⟩ := hpath_H s₁ s₂ hs₁S hs₂S
      have hf_not_T : ∀ (t : Fin (k + 2)) (w : Fin n), w ∈ Ts → f t ≠ w := by
        intro t w hwT
        by_cases ht0 : t.val = 0
        · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, hf0]
          exact (Finset.mem_erase.mp hwT).1.symm
        · exact hHR_disj (f t) (hfH t ht0) w (Finset.mem_of_mem_erase hwT)
      have hfend' : G.Adj (f ⟨k + 2 - 1, by omega⟩) s₂ := by
        simpa only [show k + 2 - 1 = k + 1 by omega] using hfend
      by_cases hp2 : 2 ≤ p.length
      · let u₁ : Fin n := (p.getVert 1).val
        let u₂ : Fin n := (p.getVert 2).val
        have hu₁T : u₁ ∈ Ts := (p.getVert 1).2
        have hu₂T : u₂ ∈ Ts := (p.getVert 2).2
        have hu0 : (p.getVert 0).val = s₂ := by simp
        have h01 : s₂ ≠ u₁ := fun heq => by
          have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) (Subtype.ext (hu0.trans heq))
          omega
        have h02 : s₂ ≠ u₂ := fun heq => by
          have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) (Subtype.ext (hu0.trans heq))
          omega
        have h12 : u₁ ≠ u₂ := fun heq => by
          have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) (Subtype.ext heq)
          omega
        have ha01 : G.Adj s₂ u₁ := hu0 ▸ bv_adj_getVert_succ p 0 (by omega)
        have ha12 : G.Adj u₁ u₂ := bv_adj_getVert_succ p 1 (by omega)
        have has1 : G.Adj u₁ s₁ := (hs₁_all u₁ hu₁T h01.symm).symm
        have has2 : G.Adj u₂ s₁ := (hs₁_all u₂ hu₂T h02.symm).symm
        let g₁ : Fin 2 → Fin n := fun t => if t.val = 0 then s₂ else u₁
        let g₂ : Fin 3 → Fin n := fun t => if t.val = 0 then s₂ else if t.val = 1 then u₁ else u₂
        have hc1 : k + 2 + 2 ∈ G.cycleLengths := by
          refine bv_cycle_of_two_paths (k + 2) 2 (by omega) (by omega) (by omega) f g₁ hfi
            ?_ ?_ hfadj ?_ ?_ ?_
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp [g₁, h01, h01.symm] at hab ⊢
          · intro t z; fin_cases z
            · exact hf_not_T t s₂ hs₂T
            · exact hf_not_T t u₁ hu₁T
          · intro t ht; have : t = 0 := by omega
            subst this; exact ha01
          · simpa [g₁] using hfend'
          · change G.Adj (g₁ ⟨1, by omega⟩) (f ⟨0, by omega⟩); rw [hf0]; exact has1
        have hc2 : k + 2 + 3 ∈ G.cycleLengths := by
          refine bv_cycle_of_two_paths (k + 2) 3 (by omega) (by omega) (by omega) f g₂ hfi
            ?_ ?_ hfadj ?_ ?_ ?_
          · intro a b hab
            fin_cases a <;> fin_cases b <;>
              simp [g₂, h01, h01.symm, h02, h02.symm, h12, h12.symm] at hab ⊢
          · intro t z; fin_cases z
            · exact hf_not_T t s₂ hs₂T
            · exact hf_not_T t u₁ hu₁T
            · exact hf_not_T t u₂ hu₂T
          · intro t ht
            have : t = 0 ∨ t = 1 := by omega
            rcases this with rfl | rfl
            · exact ha01
            · exact ha12
          · simpa [g₂] using hfend'
          · change G.Adj (g₂ ⟨2, by omega⟩) (f ⟨0, by omega⟩); rw [hf0]; exact has2
        exact ⟨k + 2 + 2, hc1, k + 2 + 3, hc2, by omega, by omega⟩
      · have hp1 : p.length = 1 := by omega
        have hadj_s₂y : G.Adj s₂ y := by
          have := bv_adj_getVert_succ p 0 (by omega)
          rwa [SimpleGraph.Walk.getVert_zero, zero_add, show (1 : ℕ) = p.length from hp1.symm,
            SimpleGraph.Walk.getVert_length] at this
        have hNs₂ : G.neighborFinset s₂ ∩ Ts = {y} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hds₂_eq
          have hy_in : y ∈ G.neighborFinset s₂ ∩ Ts :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G s₂ y).mpr hadj_s₂y, hyT⟩
          rw [hz, Finset.mem_singleton] at hy_in; subst hy_in; exact hz
        have hNy : G.neighborFinset y ∩ Ts = {s₂} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdy_eq
          have hs_in : s₂ ∈ G.neighborFinset y ∩ Ts :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y s₂).mpr hadj_s₂y.symm, hs₂T⟩
          rw [hz, Finset.mem_singleton] at hs_in; subst hs_in; exact hz
        have hTs_eq : Ts = {s₂, y} := by
          ext z; constructor
          · intro hzT
            obtain ⟨r⟩ := hGT_conn ⟨s₂, hs₂T⟩ ⟨z, hzT⟩
            have hstay : ∀ {a b : (Ts : Set (Fin n))}
                (q : (G.induce (Ts : Set (Fin n))).Walk a b),
                (a.val = s₂ ∨ a.val = y) → (b.val = s₂ ∨ b.val = y) := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons a1 a2 _ hadj _ ihq =>
                rintro (h1 | h1)
                · refine ihq (Or.inr ?_)
                  have : a2.val ∈ G.neighborFinset s₂ ∩ Ts :=
                    Finset.mem_inter.mpr
                      ⟨(SimpleGraph.mem_neighborFinset G s₂ a2.val).mpr (h1 ▸ hadj), a2.2⟩
                  rwa [hNs₂, Finset.mem_singleton] at this
                · refine ihq (Or.inl ?_)
                  have : a2.val ∈ G.neighborFinset y ∩ Ts :=
                    Finset.mem_inter.mpr
                      ⟨(SimpleGraph.mem_neighborFinset G y a2.val).mpr (h1 ▸ hadj), a2.2⟩
                  rwa [hNy, Finset.mem_singleton] at this
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hstay r (Or.inl rfl)
          · intro hz
            rcases Finset.mem_insert.mp hz with rfl | hzy
            · exact hs₂T
            · rw [Finset.mem_singleton.mp hzy]; exact hyT
        have hR_card3 : R.card = 3 := by
          have : Ts.card = 2 := by rw [hTs_eq, Finset.card_pair hy2.symm]
          omega
        have hL_eq3 : L = 3 := by
          have := Finset.card_le_card hVC_sub; omega
        have hadj_s₂s₁ : G.Adj s₂ s₁ := by
          rcases Finset.mem_image.mp (hS_sub_VC hs₁S) with ⟨i₁, _, hi₁⟩
          rcases Finset.mem_image.mp (hS_sub_VC hs₂S) with ⟨i₂, _, hi₂⟩
          have hne_i : i₁.val ≠ i₂.val := fun h => hsne (by rw [← hi₁, ← hi₂, Fin.ext h])
          have hcase : (i₁.val + 1) % L = i₂.val ∨ (i₂.val + 1) % L = i₁.val := by
            have h1 : (i₁.val + 1) % L = (i₁.val + 1) % 3 := congrArg ((i₁.val + 1) % ·) hL_eq3
            have h2 : (i₂.val + 1) % L = (i₂.val + 1) % 3 := congrArg ((i₂.val + 1) % ·) hL_eq3
            rw [h1, h2]
            have := i₁.isLt; have := i₂.isLt; omega
          rcases hcase with h1 | h2
          · have hstep := hv_adj i₁
            rw [show (⟨(i₁.val + 1) % L, _⟩ : Fin L) = i₂ from Fin.ext h1, hi₁, hi₂] at hstep
            exact hstep.symm
          · have hstep := hv_adj i₂
            rw [show (⟨(i₂.val + 1) % L, _⟩ : Fin L) = i₁ from Fin.ext h2, hi₁, hi₂] at hstep
            exact hstep
        have hadj_ys₁ : G.Adj y s₁ := (hs₁_all y hyT hy2).symm
        let g₁ : Fin 1 → Fin n := fun _ => s₂
        let g₂ : Fin 2 → Fin n := fun t => if t.val = 0 then s₂ else y
        have hc1 : k + 2 + 1 ∈ G.cycleLengths := by
          refine bv_cycle_of_two_paths (k + 2) 1 (by omega) (by omega) (by omega) f g₁ hfi
            (fun a b _ => Fin.ext (by omega))
            (fun t _ => hf_not_T t s₂ hs₂T)
            hfadj (fun _ hy => by omega)
            (by simpa [g₁] using hfend')
            (by change G.Adj s₂ (f ⟨0, by omega⟩); rw [hf0]; exact hadj_s₂s₁)
        have hc2 : k + 2 + 2 ∈ G.cycleLengths := by
          refine bv_cycle_of_two_paths (k + 2) 2 (by omega) (by omega) (by omega) f g₂ hfi
            ?_ ?_ hfadj ?_ ?_ ?_
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp [g₂, hy2, hy2.symm] at hab ⊢
          · intro t z; fin_cases z
            · exact hf_not_T t s₂ hs₂T
            · exact hf_not_T t y hyT
          · intro t ht; have : t = 0 := by omega
            subst this; exact hadj_s₂y
          · simpa [g₂] using hfend'
          · change G.Adj (g₂ ⟨1, by omega⟩) (f ⟨0, by omega⟩); rw [hf0]; exact hadj_ys₁
        exact ⟨k + 2 + 1, hc1, k + 2 + 2, hc2, by omega, by omega⟩

theorem erdos_751.variants.bondy_vince {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree) :
    ∃ m ∈ G.cycleLengths, ∃ m' ∈ G.cycleLengths, m < m' ∧ m' ≤ m + 2 := by
  have hneV : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    rw [SimpleGraph.minDegree, Finset.univ_eq_empty, Finset.image_empty,
      Finset.min_empty, WithTop.untopD_top] at hG
    omega
  have hcard : 3 ≤ Fintype.card V := by
    have h1 := G.minDegree_le_maxDegree
    have h2 := G.maxDegree_lt_card_verts
    omega
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let : DecidableRel G'.Adj := fun a b => ‹DecidableRel G.Adj› (e a) (e b)
  let iso : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hbad0 : (Finset.univ.filter (fun a : Fin (Fintype.card V) => G'.degree a < 3)).card ≤ 2 := by
    have hemp : Finset.univ.filter (fun a : Fin (Fintype.card V) => G'.degree a < 3) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      rw [← iso.degree_eq a]
      exact hG.trans (G.minDegree_le_degree (e a))
    rw [hemp]; simp
  exact bv_close_of_inj iso.toHom e.injective (bv_main (Fintype.card V) G' hcard hbad0)

end OpenProofs.Erdos751
