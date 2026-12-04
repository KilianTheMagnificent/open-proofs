import FormalConjectures.ErdosProblems.«743»

/-!
# `Erdos743.erdos_743.variants.bollobas`

Upstream: `Erdos743.erdos_743.variants.bollobas` (category research solved), `FormalConjectures/ErdosProblems/743.lean` line 152.
Proof idea: Set `m = ⌊n / √2⌋`, so `2 m² ≤ n²`. Pack `T_m, T_{m-1}, ..., T_2` greedily in
descending order into `K_n`. Before placing `T_k` (`2 ≤ k ≤ m`), the previously packed trees use
at most `C(m, 2) - C(k, 2)` edges, leaving strictly more than `(n - (k - 1))(k - 2) + C(k - 1, 2)`
edges in the remaining graph `G_rem` by the exact identity
`2(n(n-1) - (m(m-1) - k(k-1)) - (2(n-k+1)(k-2) + (k-1)(k-2))) = (2k - n - 2)² + (n² - 2m²) + 2n + 2m > 0`.
Iteratively removing vertices of degree `< k - 1` yields a nonempty vertex set `U` of minimum
internal degree at least `k - 1`. Ordering `Fin k` by graph distance from a root ensures each
non-root vertex has a unique earlier neighbor, letting us embed `T_k` greedily into `U`.
-/

open Filter SimpleGraph
open Erdos743

namespace OpenProofs.Erdos743

private lemma erdos743_two_mul_choose_two (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    cases a with
    | zero => rfl
    | succ a =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma erdos743_bollobas_arith {n m k : ℕ}
    (h2m2 : 2 * m ^ 2 ≤ n ^ 2) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    (n - (k - 1)) * (k - 2) + (k - 1).choose 2 + (m.choose 2 - k.choose 2) < n.choose 2 := by
  have hmn : m ≤ n := by nlinarith
  have hcn := erdos743_two_mul_choose_two n
  have hcm := erdos743_two_mul_choose_two m
  have hck := erdos743_two_mul_choose_two k
  have hck1 := erdos743_two_mul_choose_two (k - 1)
  have hkm_mul : k * (k - 1) ≤ m * (m - 1) :=
    Nat.mul_le_mul hkm (Nat.sub_le_sub_right hkm 1)
  have hchoose_le : k.choose 2 ≤ m.choose 2 := by omega
  have hz_2m2 : (2 : ℤ) * (m : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
    have h := (Nat.cast_le (α := ℤ)).mpr h2m2
    push_cast at h
    exact h
  have hz_id :
      (2 : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) -
        (2 * ((n : ℤ) - ((k : ℤ) - 1)) * ((k : ℤ) - 2) +
          ((k : ℤ) - 1) * ((k : ℤ) - 2) +
          ((m : ℤ) * ((m : ℤ) - 1) - (k : ℤ) * ((k : ℤ) - 1)))) =
      (2 * (k : ℤ) - (n : ℤ) - 2) ^ 2 + ((n : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2) +
        2 * (n : ℤ) + 2 * (m : ℤ) := by ring
  have hz_pos :
      (2 : ℤ) * ((n : ℤ) - ((k : ℤ) - 1)) * ((k : ℤ) - 2) +
        ((k : ℤ) - 1) * ((k : ℤ) - 2) +
        ((m : ℤ) * ((m : ℤ) - 1) - (k : ℤ) * ((k : ℤ) - 1)) <
      (n : ℤ) * ((n : ℤ) - 1) := by
    have hsq : (0 : ℤ) ≤ (2 * (k : ℤ) - (n : ℤ) - 2) ^ 2 := sq_nonneg _
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    linarith
  have hnat :
      2 * ((n - (k - 1)) * (k - 2)) + (k - 1) * (k - 2) + (m * (m - 1) - k * (k - 1)) <
      n * (n - 1) := by
    have hk1_le_n : k - 1 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hm1 : 1 ≤ m := by omega
    have hk1 : 1 ≤ k := by omega
    zify [hmn, hk2, hkm, hkm_mul, hk1_le_n, hn1, hm1, hk1]
    linarith
  have hck1' : 2 * (k - 1).choose 2 = (k - 1) * (k - 2) := by
    simpa only [show k - 1 - 1 = k - 2 by omega] using hck1
  omega

open scoped Classical in
private noncomputable def erdos743_edgesIn {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ S)

private lemma erdos743_mem_edgesIn {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ erdos743_edgesIn G S ↔ e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ S := by
  simp only [erdos743_edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma erdos743_edgesIn_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    erdos743_edgesIn G ∅ = ∅ := by
  ext e
  simp only [erdos743_mem_edgesIn, Finset.notMem_empty, iff_false]
  intro ⟨_, hw⟩
  induction e using Sym2.ind with
  | _ x y => exact hw x (by simp)

private lemma erdos743_edgesIn_card_erase_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    (erdos743_edgesIn G S).card =
      (erdos743_edgesIn G (S.erase v)).card + (S.filter (G.Adj v)).card := by
  have hunion : erdos743_edgesIn G S =
      erdos743_edgesIn G (S.erase v) ∪ (S.filter (G.Adj v)).image (fun u => s(v, u)) := by
    ext e
    rw [Finset.mem_union, erdos743_mem_edgesIn, erdos743_mem_edgesIn, Finset.mem_image]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro ⟨hadj, hw⟩
        rw [SimpleGraph.mem_edgeSet] at hadj
        have hx : x ∈ S := hw x (by simp)
        have hy : y ∈ S := hw y (by simp)
        by_cases hxv : x = v
        · right
          refine ⟨y, Finset.mem_filter.mpr ⟨hy, hxv ▸ hadj⟩, by rw [hxv]⟩
        · by_cases hyv : y = v
          · right
            refine ⟨x, Finset.mem_filter.mpr ⟨hx, (hyv ▸ hadj).symm⟩, ?_⟩
            rw [hyv, Sym2.eq_swap]
          · left
            refine ⟨hadj, fun w hwm => ?_⟩
            rw [Sym2.mem_iff] at hwm
            rcases hwm with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨hxv, hx⟩
            · exact Finset.mem_erase.mpr ⟨hyv, hy⟩
      · rintro (⟨hadj, hw⟩ | ⟨u, hu, heq⟩)
        · exact ⟨hadj, fun w hwm => Finset.mem_of_mem_erase (hw w hwm)⟩
        · rw [Finset.mem_filter] at hu
          rw [← heq]
          refine ⟨hu.2, fun w hwm => ?_⟩
          rw [Sym2.mem_iff] at hwm
          rcases hwm with rfl | rfl
          · exact hv
          · exact hu.1
  have hdisj : Disjoint (erdos743_edgesIn G (S.erase v))
      ((S.filter (G.Adj v)).image (fun u => s(v, u))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨u, _, rfl⟩
    have hv' : v ∈ S.erase v := (erdos743_mem_edgesIn.mp he1).2 v (by simp)
    exact (Finset.mem_erase.mp hv').1 rfl
  have hinj : Function.Injective (fun u : V => s(v, u)) := by
    intro u₁ u₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]

private lemma erdos743_edgesIn_card_le_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (t : ℕ) (S : Finset V), S.card = t → (erdos743_edgesIn G S).card ≤ t.choose 2 := by
  intro t
  induction t with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    rw [hSe, erdos743_edgesIn_empty]
    simp
  | succ t ih =>
    intro S hS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hcard : (S.erase v).card = t := by
      rw [Finset.card_erase_of_mem hv, hS]
      omega
    have hdeg_le : (S.filter (G.Adj v)).card ≤ t := by
      rw [← hcard]
      refine Finset.card_le_card fun u hu => ?_
      rw [Finset.mem_filter] at hu
      exact Finset.mem_erase.mpr ⟨hu.2.ne.symm, hu.1⟩
    rw [erdos743_edgesIn_card_erase_add G hv]
    have hstep := ih (S.erase v) hcard
    have hch : (t + 1).choose 2 = t.choose 1 + t.choose 2 := Nat.choose_succ_succ t 1
    rw [Nat.choose_one_right] at hch
    omega

private lemma erdos743_edgesIn_complete_card {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (t : ℕ) (S : Finset V), S.card = t →
      (erdos743_edgesIn (completeGraph V) S).card = t.choose 2 := by
  intro t
  induction t with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    rw [hSe, erdos743_edgesIn_empty]
    simp
  | succ t ih =>
    intro S hS
    classical
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hcard : (S.erase v).card = t := by
      rw [Finset.card_erase_of_mem hv, hS]
      omega
    have hfilt : S.filter ((completeGraph V).Adj v) = S.erase v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, completeGraph_eq_top, top_adj, ne_comm,
        and_comm]
    rw [erdos743_edgesIn_card_erase_add (completeGraph V) hv, hfilt, hcard, ih (S.erase v) hcard]
    have hch : (t + 1).choose 2 = t.choose 1 + t.choose 2 := Nat.choose_succ_succ t 1
    rw [Nat.choose_one_right] at hch
    omega

private lemma erdos743_exists_subgraph_minDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) :
    ∀ (t : ℕ) (S : Finset V), S.card = t → d ≤ t →
      (t - d) * (d - 1) + d.choose 2 < (erdos743_edgesIn G S).card →
      ∃ U : Finset V, U.Nonempty ∧ ∀ u ∈ U, d ≤ (U.filter (G.Adj u)).card := by
  intro t
  induction t with
  | zero =>
    intro _ _ hdt _
    omega
  | succ t ih =>
    intro S hS hdt hedges
    by_cases hall : ∀ u ∈ S, d ≤ (S.filter (G.Adj u)).card
    · exact ⟨S, Finset.card_pos.mp (by omega), hall⟩
    · push Not at hall
      obtain ⟨v, hv, hdeg⟩ := hall
      rcases eq_or_lt_of_le hdt with h_eq | h_lt
      · have hle := erdos743_edgesIn_card_le_choose G (t + 1) S hS
        rw [← h_eq] at hle hedges
        simp only [Nat.sub_self, zero_mul, zero_add] at hedges
        omega
      · have hcard : (S.erase v).card = t := by
          rw [Finset.card_erase_of_mem hv, hS]
          omega
        have hpeel := erdos743_edgesIn_card_erase_add G hv
        have hmul : (t + 1 - d) * (d - 1) = (t - d) * (d - 1) + (d - 1) := by
          rw [show t + 1 - d = (t - d) + 1 by omega, add_mul, one_mul]
        exact ih (S.erase v) hcard (by omega) (by omega)

private lemma erdos743_exists_sorted_enum {V : Type*} [DecidableEq V] (key : V → ℕ) :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      ∃ q : Fin m → V, Function.Injective q ∧ (∀ i, q i ∈ S) ∧
        ∀ i j : Fin m, i ≤ j → key (q i) ≤ key (q j) := by
  intro m
  induction m with
  | zero =>
    intro S _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S key hne
    have hcard : (S.erase a).card = m := by
      rw [Finset.card_erase_of_mem haS, hS]
      omega
    obtain ⟨q, hq_inj, hq_mem, hq_mono⟩ := ih (S.erase a) hcard
    let r : Fin (m + 1) → V := fun i =>
      if h : i.1 = 0 then a else q ⟨i.1 - 1, by omega⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [r] at hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos hi, dif_neg hj] at hij
        exact absurd hij.symm (Finset.mem_erase.mp (hq_mem _)).1
      · rw [dif_neg hi, dif_pos hj] at hij
        exact absurd hij (Finset.mem_erase.mp (hq_mem _)).1
      · rw [dif_neg hi, dif_neg hj] at hij
        have hval := congrArg (fun x : Fin m => x.1) (hq_inj hij)
        dsimp only at hval
        exact Fin.ext (by omega)
    · intro i
      dsimp only [r]
      split_ifs with hi
      · exact haS
      · exact Finset.mem_of_mem_erase (hq_mem _)
    · intro i j hij
      dsimp only [r]
      have hij' : i.1 ≤ j.1 := hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · rw [dif_pos hi, dif_pos hj]
      · rw [dif_pos hi, dif_neg hj]
        exact hamin _ (Finset.mem_of_mem_erase (hq_mem _))
      · omega
      · rw [dif_neg hi, dif_neg hj]
        exact hq_mono _ _ (show i.1 - 1 ≤ j.1 - 1 by omega)

private lemma erdos743_walk_first_step {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) :
    ∃ (w : V) (_ : G.Adj u w) (q : G.Walk w v), p.length = q.length + 1 := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj q => exact ⟨w, hadj, q, rfl⟩

private lemma erdos743_exists_walk_of_mem_support {V : Type*} {G : SimpleGraph V}
    {a b c : V} (p : G.Walk a b) (hc : c ∈ p.support) :
    ∃ r : G.Walk a c, r.length ≤ p.length := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
    subst hc
    exact ⟨.nil, le_refl 0⟩
  | @cons x y z hadj q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hc
    rcases hc with rfl | hq
    · exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨r, hr⟩ := ih hq
      exact ⟨.cons hadj r, Nat.succ_le_succ hr⟩

private lemma erdos743_cons_eq_snd {V : Type*} {G : SimpleGraph V}
    {a b₁ b₂ c : V} {h₁ : G.Adj a b₁} {h₂ : G.Adj a b₂}
    {q₁ : G.Walk b₁ c} {q₂ : G.Walk b₂ c}
    (heq : SimpleGraph.Walk.cons h₁ q₁ = SimpleGraph.Walk.cons h₂ q₂) : b₁ = b₂ := by
  have h := congrArg (fun w : G.Walk a c => w.support[1]?) heq
  cases q₁ <;> cases q₂
  · rfl
  · simp at h; exact h
  · simp at h; exact h
  · simp at h; exact h

private lemma erdos743_embed_tree_of_minDeg {k n : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Finset (Fin n)} (hU_ne : U.Nonempty)
    (hU_deg : ∀ u ∈ U, k - 1 ≤ (U.filter (G.Adj u)).card) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧
      ∀ u v : Fin k, T.Adj u v → G.Adj (f u) (f v) := by
  let r₀ : Fin k := ⟨0, by omega⟩
  obtain ⟨e, he_inj, _, he_mono⟩ :=
    erdos743_exists_sorted_enum (fun w : Fin k => T.dist r₀ w) k Finset.univ (Finset.card_fin k)
  have he_surj : Function.Surjective e := Finite.injective_iff_surjective.mp he_inj
  let eEquiv : Fin k ≃ Fin k := Equiv.ofBijective e ⟨he_inj, he_surj⟩
  have he0 : e r₀ = r₀ := by
    obtain ⟨i₀, hi₀⟩ := he_surj r₀
    have hle : T.dist r₀ (e r₀) ≤ T.dist r₀ (e i₀) :=
      he_mono r₀ i₀ (Nat.zero_le _)
    rw [hi₀, SimpleGraph.dist_self] at hle
    exact ((hT.connected r₀ (e r₀)).dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)).symm
  have hparent_ex : ∀ i : Fin k, 0 < i.1 →
      ∃ j : Fin k, j.1 < i.1 ∧ T.Adj (e i) (e j) := by
    intro i hi
    have hne : e i ≠ r₀ := by
      intro h
      have := congrArg (fun x : Fin k => x.1) (he_inj (h.trans he0.symm))
      dsimp only [r₀] at this
      omega
    obtain ⟨p, _, hp_len⟩ := (hT.connected r₀ (e i)).exists_path_of_dist
    obtain ⟨w, hadj, q, hq_len⟩ := erdos743_walk_first_step p.reverse hne
    rw [SimpleGraph.Walk.length_reverse, hp_len] at hq_len
    have hdw : T.dist r₀ w ≤ q.length := by
      have := SimpleGraph.dist_le q.reverse
      rwa [SimpleGraph.Walk.length_reverse] at this
    obtain ⟨j, rfl⟩ := he_surj w
    refine ⟨j, ?_, hadj⟩
    by_contra hge
    have hle : T.dist r₀ (e i) ≤ T.dist r₀ (e j) := he_mono i j (by omega)
    omega
  have hparent_uniq : ∀ i j₁ j₂ : Fin k, j₁.1 < i.1 → j₂.1 < i.1 →
      T.Adj (e i) (e j₁) → T.Adj (e i) (e j₂) → j₁ = j₂ := by
    intro i j₁ j₂ hj₁ hj₂ hadj₁ hadj₂
    have mk_path : ∀ j : Fin k, j.1 < i.1 → (hadj : T.Adj (e i) (e j)) →
        ∃ q : T.Walk (e j) r₀, (SimpleGraph.Walk.cons hadj q).IsPath := by
      intro j hj hadj
      have hle : T.dist r₀ (e j) ≤ T.dist r₀ (e i) := he_mono j i (by omega)
      have hstep : T.dist r₀ (e i) = T.dist r₀ (e j) + 1 := by
        rcases hT.dist_eq_dist_add_one_of_adj r₀ hadj with h | h <;> omega
      obtain ⟨p, hp_path, hp_len⟩ := (hT.connected r₀ (e j)).exists_path_of_dist
      refine ⟨p.reverse, (SimpleGraph.Walk.cons_isPath_iff hadj p.reverse).mpr ⟨hp_path.reverse, ?_⟩⟩
      intro hmem
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      obtain ⟨r, hr_len⟩ := erdos743_exists_walk_of_mem_support p hmem
      have := SimpleGraph.dist_le r
      omega
    obtain ⟨q₁, hq₁⟩ := mk_path j₁ hj₁ hadj₁
    obtain ⟨q₂, hq₂⟩ := mk_path j₂ hj₂ hadj₂
    have heq := (hT.existsUnique_path (e i) r₀).unique hq₁ hq₂
    exact he_inj (erdos743_cons_eq_snd heq)
  have hstep : ∀ m : ℕ, m ≤ k →
      ∃ g : Fin k → Fin n,
        (∀ i : Fin k, i.1 < m → g i ∈ U) ∧
        (∀ i j : Fin k, i.1 < m → j.1 < m → g i = g j → i = j) ∧
        (∀ i j : Fin k, i.1 < m → j.1 < m → T.Adj (e i) (e j) → G.Adj (g i) (g j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨u₀, _⟩ := hU_ne
      exact ⟨fun _ => u₀, fun _ h => by omega, fun _ _ h => by omega, fun _ _ h => by omega⟩
    | succ m ih =>
      intro hm
      cases m with
      | zero =>
        obtain ⟨u₀, hu₀⟩ := hU_ne
        refine ⟨fun _ => u₀, fun _ _ => hu₀, fun i j hi hj _ => Fin.ext (by omega), ?_⟩
        intro i j hi hj hadj
        have hij : i = j := Fin.ext (by omega)
        subst hij
        exact (hadj.ne rfl).elim
      | succ m =>
        obtain ⟨g, hgU, hginj, hgadj⟩ := ih (by omega)
        let im : Fin k := ⟨m + 1, by omega⟩
        obtain ⟨jp, hjp_lt, hjp_adj⟩ := hparent_ex im (by dsimp only [im]; omega)
        let prev : Finset (Fin k) := Finset.univ.filter (fun t : Fin k => t.1 < m + 1)
        have hprev_card : prev.card ≤ m + 1 := by
          have hsub : prev.image Fin.val ⊆ Finset.range (m + 1) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
          calc prev.card
              = (prev.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
            _ = m + 1 := Finset.card_range (m + 1)
        have hjp_mem : jp ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp_lt⟩
        let used : Finset (Fin n) := (prev.erase jp).image g
        have hused_card : used.card ≤ m := by
          calc used.card
              ≤ (prev.erase jp).card := Finset.card_image_le
            _ = prev.card - 1 := Finset.card_erase_of_mem hjp_mem
            _ ≤ m := by omega
        let nbrs : Finset (Fin n) := U.filter (G.Adj (g jp))
        have hnbrs_card : k - 1 ≤ nbrs.card := hU_deg (g jp) (hgU jp hjp_lt)
        have hdiff_ne : (nbrs \ used).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have := Finset.card_le_card hemp
          omega
        obtain ⟨v, hv_diff⟩ := hdiff_ne
        obtain ⟨hv_nbr, hv_nused⟩ := Finset.mem_sdiff.mp hv_diff
        obtain ⟨hvU, hgv⟩ := Finset.mem_filter.mp hv_nbr
        have hv_fresh : ∀ t : Fin k, t.1 < m + 1 → g t ≠ v := by
          intro t ht heq
          by_cases htjp : t = jp
          · subst htjp
            exact hgv.ne heq
          · apply hv_nused
            exact Finset.mem_image.mpr ⟨t,
              Finset.mem_erase.mpr ⟨htjp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩, heq⟩
        let g' : Fin k → Fin n := fun i => if i = im then v else g i
        refine ⟨g', ?_, ?_, ?_⟩
        · intro i hi
          dsimp only [g']
          split_ifs with h
          · exact hvU
          · exact hgU i (by
              have : i.1 ≠ m + 1 := fun hv => h (Fin.ext hv)
              omega)
        · intro i j hi hj hij
          dsimp only [g'] at hij
          by_cases h1 : i = im <;> by_cases h2 : j = im
          · exact h1.trans h2.symm
          · rw [if_pos h1, if_neg h2] at hij
            have hj' : j.1 < m + 1 := by
              have : j.1 ≠ m + 1 := fun hv => h2 (Fin.ext hv)
              omega
            exact absurd hij.symm (hv_fresh j hj')
          · rw [if_neg h1, if_pos h2] at hij
            have hi' : i.1 < m + 1 := by
              have : i.1 ≠ m + 1 := fun hv => h1 (Fin.ext hv)
              omega
            exact absurd hij (hv_fresh i hi')
          · rw [if_neg h1, if_neg h2] at hij
            have hi' : i.1 < m + 1 := by
              have : i.1 ≠ m + 1 := fun hv => h1 (Fin.ext hv)
              omega
            have hj' : j.1 < m + 1 := by
              have : j.1 ≠ m + 1 := fun hv => h2 (Fin.ext hv)
              omega
            exact hginj i j hi' hj' hij
        · intro i j hi hj hadj
          dsimp only [g']
          by_cases h1 : i = im <;> by_cases h2 : j = im
          · subst h1; subst h2
            exact (hadj.ne rfl).elim
          · rw [if_pos h1, if_neg h2]
            subst h1
            have hj' : j.1 < m + 1 := by
              have : j.1 ≠ m + 1 := fun hv => h2 (Fin.ext hv)
              omega
            have hjeq : j = jp := hparent_uniq im j jp hj' hjp_lt hadj hjp_adj
            subst hjeq
            exact hgv.symm
          · rw [if_neg h1, if_pos h2]
            subst h2
            have hi' : i.1 < m + 1 := by
              have : i.1 ≠ m + 1 := fun hv => h1 (Fin.ext hv)
              omega
            have hieq : i = jp := hparent_uniq im i jp hi' hjp_lt hadj.symm hjp_adj
            subst hieq
            exact hgv
          · rw [if_neg h1, if_neg h2]
            have hi' : i.1 < m + 1 := by
              have : i.1 ≠ m + 1 := fun hv => h1 (Fin.ext hv)
              omega
            have hj' : j.1 < m + 1 := by
              have : j.1 ≠ m + 1 := fun hv => h2 (Fin.ext hv)
              omega
            exact hgadj i j hi' hj' hadj
  obtain ⟨g, _, hginj, hgadj⟩ := hstep k (le_refl k)
  refine ⟨fun u => g (eEquiv.symm u), ?_, ?_⟩
  · intro u v huv
    exact eEquiv.symm.injective (hginj _ _ (eEquiv.symm u).2 (eEquiv.symm v).2 huv)
  · intro u v huv
    have hu : e (eEquiv.symm u) = u := eEquiv.apply_symm_apply u
    have hv : e (eEquiv.symm v) = v := eEquiv.apply_symm_apply v
    exact hgadj _ _ (eEquiv.symm u).2 (eEquiv.symm v).2 (by rwa [hu, hv])

theorem erdos_743.variants.bollobas (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 ⌊(n : ℝ) / Real.sqrt 2⌋₊, (T k).IsTree) :
    IsPacking n (Set.Icc 2 ⌊(n : ℝ) / Real.sqrt 2⌋₊) T := by
  classical
  set m : ℕ := ⌊(n : ℝ) / Real.sqrt 2⌋₊
  by_cases hm2 : m < 2
  · refine ⟨fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega),
      fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega),
      fun k => False.elim (by rcases k with ⟨k, h1, h2⟩; omega)⟩
  have h2m2 : 2 * m ^ 2 ≤ n ^ 2 := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hm_le : (m : ℝ) ≤ (n : ℝ) / Real.sqrt 2 := Nat.floor_le (by positivity)
    have hmn_r : (m : ℝ) * Real.sqrt 2 ≤ (n : ℝ) := (le_div_iff₀ hsqrt_pos).mp hm_le
    have hsq_r : ((m : ℝ) * Real.sqrt 2) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmn_r 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq_r
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hmn : m ≤ n := by nlinarith
  have hpack : ∀ s : ℕ, s ≤ m - 1 →
      ∃ f : (k : ℕ) → Fin k → Fin n,
        (∀ k ∈ Finset.Icc (m + 1 - s) m, Function.Injective (f k)) ∧
        ∀ k l : ℕ, k ∈ Finset.Icc (m + 1 - s) m → l ∈ Finset.Icc (m + 1 - s) m → k < l →
          Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun _ _ => ⟨0, by omega⟩, fun k hk => ?_, fun k _ hk => ?_⟩
      · simp only [Finset.mem_Icc] at hk; omega
      · simp only [Finset.mem_Icc] at hk; omega
    | succ s ih =>
      intro hs
      obtain ⟨f, hf_inj, hf_disj⟩ := ih (by omega)
      let k₀ : ℕ := m - s
      have hk₀2 : 2 ≤ k₀ := by omega
      have hk₀m : k₀ ≤ m := by omega
      have hlo_eq : m + 1 - (s + 1) = k₀ := by omega
      have hhi_eq : m + 1 - s = k₀ + 1 := by omega
      rw [hhi_eq] at hf_inj hf_disj
      let usedEdges : Finset (Sym2 (Fin n)) :=
        (Finset.Icc (k₀ + 1) m).biUnion (fun l => erdos743_edgesIn ((T l).map (f l)) Finset.univ)
      have hused_le : usedEdges.card ≤ m.choose 2 - k₀.choose 2 := by
        have hbi : usedEdges.card ≤
            ∑ l ∈ Finset.Icc (k₀ + 1) m,
              (erdos743_edgesIn ((T l).map (f l)) Finset.univ).card :=
          Finset.card_biUnion_le
        have hterm : ∀ l ∈ Finset.Icc (k₀ + 1) m,
            (erdos743_edgesIn ((T l).map (f l)) Finset.univ).card ≤ l - 1 := by
          intro l hl
          obtain ⟨hl_lo, hl_hi⟩ := Finset.mem_Icc.mp hl
          have hsub : erdos743_edgesIn ((T l).map (f l)) Finset.univ ⊆
              ((T l).edgeFinset).image (Sym2.map (f l)) := by
            intro e he
            have hadj := (erdos743_mem_edgesIn.mp he).1
            induction e using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj'] at hadj
              rcases hadj with ⟨_, u, v, huv, hux, hvy⟩
              refine Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩
              simp only [Sym2.map_mk, hux, hvy]
          have hle : (erdos743_edgesIn ((T l).map (f l)) Finset.univ).card ≤
              ((T l).edgeFinset).card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have htree := (hT l ⟨by omega, hl_hi⟩).card_edgeFinset
          rw [Fintype.card_fin] at htree
          omega
        have hsum_eq : ∑ l ∈ Finset.Icc (k₀ + 1) m, (l - 1) = m.choose 2 - k₀.choose 2 := by
          have hun : Finset.Icc 2 k₀ ∪ Finset.Icc (k₀ + 1) m = Finset.Icc 2 m := by
            ext x
            simp only [Finset.mem_union, Finset.mem_Icc]
            omega
          have hdj : Disjoint (Finset.Icc 2 k₀) (Finset.Icc (k₀ + 1) m) :=
            Finset.disjoint_left.mpr fun x h1 h2 => by
              simp only [Finset.mem_Icc] at h1 h2; omega
          have hadd := Finset.sum_union hdj (f := fun l : ℕ => l - 1)
          rw [hun, _root_.Erdos743.sum_Icc_two_sub_one m,
            _root_.Erdos743.sum_Icc_two_sub_one k₀] at hadd
          omega
        exact (hbi.trans (Finset.sum_le_sum hterm)).trans hsum_eq.le
      let G_rem : SimpleGraph (Fin n) :=
        { Adj := fun x y => x ≠ y ∧ s(x, y) ∉ usedEdges
          symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
          loopless := ⟨fun _ h => h.1 rfl⟩ }
      have hK_card : (erdos743_edgesIn (completeGraph (Fin n)) Finset.univ).card = n.choose 2 :=
        erdos743_edgesIn_complete_card n Finset.univ (Finset.card_fin n)
      have hK_sub : erdos743_edgesIn (completeGraph (Fin n)) Finset.univ ⊆
          erdos743_edgesIn G_rem Finset.univ ∪ usedEdges := by
        intro e he
        rw [Finset.mem_union]
        by_cases hu : e ∈ usedEdges
        · exact Or.inr hu
        · left
          rw [erdos743_mem_edgesIn] at he ⊢
          refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hne : x ≠ y := he.1
            exact ⟨hne, hu⟩
      have hrem_card :
          (n - (k₀ - 1)) * (k₀ - 2) + (k₀ - 1).choose 2 <
            (erdos743_edgesIn G_rem Finset.univ).card := by
        have hle := (Finset.card_le_card hK_sub).trans (Finset.card_union_le _ _)
        rw [hK_card] at hle
        have harith := erdos743_bollobas_arith h2m2 hk₀2 hk₀m
        omega
      obtain ⟨U, hU_ne, hU_deg⟩ :=
        erdos743_exists_subgraph_minDeg G_rem (d := k₀ - 1) (by omega)
          n Finset.univ (Finset.card_fin n) (by omega)
          (by simpa only [show k₀ - 1 - 1 = k₀ - 2 by omega] using hrem_card)
      obtain ⟨f₀, hf₀_inj, hf₀_adj⟩ :=
        erdos743_embed_tree_of_minDeg (by omega) (hT k₀ ⟨hk₀2, hk₀m⟩) hU_ne hU_deg
      let f' : (k : ℕ) → Fin k → Fin n := fun k =>
        if h : k = k₀ then fun x => f₀ (Fin.cast h x) else f k
      have hf'_eq : f' k₀ = f₀ := by
        funext x; dsimp only [f']; rw [dif_pos rfl]; rfl
      have hf'_ne : ∀ k, k ≠ k₀ → f' k = f k := by
        intro k hk; dsimp only [f']; rw [dif_neg hk]
      rw [hlo_eq]
      refine ⟨f', ?_, ?_⟩
      · intro k hk
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
        by_cases heq : k = k₀
        · subst heq; rw [hf'_eq]; exact hf₀_inj
        · rw [hf'_ne k heq]; exact hf_inj k (Finset.mem_Icc.mpr ⟨by omega, hk_hi⟩)
      · intro k l hk hl hkl
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
        obtain ⟨hl_lo, hl_hi⟩ := Finset.mem_Icc.mp hl
        have hl_ne : l ≠ k₀ := by omega
        rw [hf'_ne l hl_ne]
        by_cases hk_eq : k = k₀
        · subst hk_eq
          rw [hf'_eq]
          refine Set.disjoint_left.mpr fun e he1 he2 => ?_
          induction e using Sym2.ind with
          | _ x y =>
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj'] at he1
            rcases he1 with ⟨_, u, v, huv, hux, hvy⟩
            have hrem : G_rem.Adj x y := by
              rw [← hux, ← hvy]; exact hf₀_adj u v huv
            apply hrem.2
            refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨by omega, hl_hi⟩, ?_⟩
            exact erdos743_mem_edgesIn.mpr ⟨he2, fun _ _ => Finset.mem_univ _⟩
        · rw [hf'_ne k hk_eq]
          exact hf_disj k l (Finset.mem_Icc.mpr ⟨by omega, hk_hi⟩)
            (Finset.mem_Icc.mpr ⟨by omega, hl_hi⟩) hkl
  obtain ⟨f, hf_inj, hf_disj⟩ := hpack (m - 1) (le_refl _)
  have hstart : m + 1 - (m - 1) = 2 := by omega
  rw [hstart] at hf_inj hf_disj
  refine ⟨fun k => f k.1, ?_, ?_⟩
  · intro k
    exact hf_inj k.1 (Finset.mem_Icc.mpr k.2)
  · intro k l hkl
    exact hf_disj k.1 l.1 (Finset.mem_Icc.mpr k.2) (Finset.mem_Icc.mpr l.2) hkl

end OpenProofs.Erdos743
