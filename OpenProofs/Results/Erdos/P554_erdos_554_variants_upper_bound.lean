import FormalConjectures.ErdosProblems.«554»

/-!
# `Erdos554.erdos_554.variants.upper_bound`

Upstream: `Erdos554.erdos_554.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/554.lean` line 116.
Proof idea: Elementary Bondy–Erdős / Erdős–Graham colour-exhaustion proof without Erdős–Gallai.
If a `k`-edge-colouring `C` of `K_N` has no monochromatic `cycleGraph (2 * n + 1)` (`n, k ≥ 1`),
then for every vertex `v` and colour `c`, the colour-`c` neighbourhood of `v` contains no injective
path on `2 * n` vertices (else prepending `v` closes a monochromatic `C_{2n+1}`). Every graph
without an injective `2n`-path is `(2n - 2)`-degenerate (by a greedy path extension), so every
subset `S` has degree-sum `∑ v ∈ S, deg_S(v) ≤ 4 * (n - 1) * |S|`. By induction on the number `s`
of remaining colours (`|U| + s = k`), any `S` on which every colour `c ∈ U` is `P_{2n}`-free
satisfies `|S| ≤ b(n, k, s)` where `b(0) = 4k(n - 1) + 1` and
`b(t + 1) = (t + 1) * b(t) + 4(k - t - 1)(n - 1) + 1`: pick `v ∈ S` minimizing total degree in `U`
(at most `4(k - s)(n - 1)`) and apply the induction hypothesis to each of the `s` remaining colour
neighbourhoods of `v` inside `S`. For `k = 1, 2` directly and via
`b(n, k, s) ≤ (14 * s - 8) * (s - 1)! * k * n` for `3 ≤ s ≤ k`, we get
`b(n, k, k) < 2 * n * (k + 2)!`, so `N = 2 * n * (k + 2)!` forces a monochromatic `C_{2n+1}`.
-/

open Filter SimpleGraph
open scoped Topology
open Erdos554

namespace OpenProofs.Erdos554

/- ### Section 1: Greedy paths, degeneracy degree-sum bound, and odd cycles -/

private def Erdos554HasPath {V : Type*} (H : SimpleGraph V) (S : Finset V) (len : ℕ) : Prop :=
  ∃ f : Fin len → V, Function.Injective f ∧ (∀ i : Fin len, f i ∈ S) ∧
    ∀ (i : ℕ) (hi : i + 1 < len), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)

private lemma erdos554_greedy_path {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (d : ℕ)
    (hne : S.Nonempty) (hmin : ∀ v ∈ S, d ≤ (S.filter (H.Adj v)).card) :
    ∀ t : ℕ, t ≤ d → Erdos554HasPath H S (t + 1) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨v₀, hv₀⟩ := hne
    exact ⟨fun _ => v₀, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega),
      fun _ => hv₀, fun _ hi => by omega⟩
  | succ t ih =>
    intro htd
    obtain ⟨f, hf_inj, hf_mem, hf_adj⟩ := ih (by omega)
    let last : V := f ⟨t, by omega⟩
    let img : Finset V := Finset.univ.image f
    let prev : Finset V := img.erase last
    have hlast_mem : last ∈ img := Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩
    have himg_card : img.card = t + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hprev_card : prev.card = t := by
      rw [Finset.card_erase_of_mem hlast_mem, himg_card]
      omega
    let nb : Finset V := S.filter (H.Adj last)
    have hnb_card : d ≤ nb.card := hmin last (hf_mem ⟨t, by omega⟩)
    have hdiff_ne : (nb \ prev).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : nb ⊆ prev := fun x hx => by
        by_contra hnot
        have hx' : x ∈ nb \ prev := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
        simp [hempty] at hx'
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hw
    have hw_S : w ∈ S := (Finset.mem_filter.mp hw.1).1
    have hw_adj : H.Adj last w := (Finset.mem_filter.mp hw.1).2
    have hw_ne_last : w ≠ last := (H.ne_of_adj hw_adj).symm
    have hw_not_img : ∀ i : Fin (t + 1), f i ≠ w := fun i hi =>
      hw.2 (Finset.mem_erase.mpr ⟨hw_ne_last, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩⟩)
    let f' : Fin (t + 2) → V := fun i =>
      if hi : i.val < t + 1 then f ⟨i.val, hi⟩ else w
    refine ⟨f', ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [f'] at hab
      have ha := a.isLt
      have hb := b.isLt
      by_cases ha' : a.val < t + 1 <;> by_cases hb' : b.val < t + 1
      · rw [dif_pos ha', dif_pos hb'] at hab
        exact Fin.ext (congrArg (fun z : Fin (t + 1) => z.val) (hf_inj hab))
      · rw [dif_pos ha', dif_neg hb'] at hab
        exact absurd hab (hw_not_img _)
      · rw [dif_neg ha', dif_pos hb'] at hab
        exact absurd hab.symm (hw_not_img _)
      · exact Fin.ext (by omega)
    · intro i
      dsimp only [f']
      split_ifs with hi
      · exact hf_mem _
      · exact hw_S
    · intro i hi
      dsimp only [f']
      by_cases hit : i + 1 < t + 1
      · rw [dif_pos (show i < t + 1 by omega), dif_pos hit]
        exact hf_adj i hit
      · have hit_eq : i = t := by omega
        rw [dif_pos (show i < t + 1 by omega), dif_neg hit]
        have heq_f : f ⟨i, by omega⟩ = last := congrArg f (Fin.ext hit_eq)
        rw [heq_f]
        exact hw_adj

private lemma erdos554_sum_deg_erase {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) {v₀ : V} (hv₀ : v₀ ∈ S) :
    ∑ v ∈ S, (S.filter (H.Adj v)).card =
      (∑ v ∈ S.erase v₀, ((S.erase v₀).filter (H.Adj v)).card) +
        2 * (S.filter (H.Adj v₀)).card := by
  rw [← Finset.add_sum_erase S _ hv₀]
  have hterm : ∀ v ∈ S.erase v₀,
      (S.filter (H.Adj v)).card =
        ((S.erase v₀).filter (H.Adj v)).card + if H.Adj v₀ v then 1 else 0 := by
    intro v _
    have hfeq : (S.erase v₀).filter (H.Adj v) = (S.filter (H.Adj v)).erase v₀ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfeq]
    by_cases hadj : H.Adj v₀ v
    · rw [if_pos hadj]
      have hmem : v₀ ∈ S.filter (H.Adj v) := Finset.mem_filter.mpr ⟨hv₀, hadj.symm⟩
      have := Finset.card_erase_add_one hmem
      omega
    · rw [if_neg hadj, add_zero]
      have hnmem : v₀ ∉ S.filter (H.Adj v) := fun h => hadj (Finset.mem_filter.mp h).2.symm
      rw [Finset.erase_eq_of_notMem hnmem]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hcnt : ∑ v ∈ S.erase v₀, (if H.Adj v₀ v then 1 else 0) = (S.filter (H.Adj v₀)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hwS⟩, ha⟩ => ⟨hwS, ha⟩,
      fun ⟨hwS, ha⟩ => ⟨⟨(H.ne_of_adj ha).symm, hwS⟩, ha⟩⟩
  rw [hcnt]
  omega

private lemma erdos554_sum_deg_le_of_no_path {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (S : Finset V), S.card = m → ¬ Erdos554HasPath H S (2 * n) →
      ∑ v ∈ S, (S.filter (H.Adj v)).card ≤ 4 * (n - 1) * S.card := by
  intro m
  induction m with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ m ih =>
    intro S hcard hno
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hex_low : ∃ v₀ ∈ S, (S.filter (H.Adj v₀)).card ≤ 2 * n - 2 := by
      by_contra hall
      push Not at hall
      have hmin : ∀ v ∈ S, 2 * n - 1 ≤ (S.filter (H.Adj v)).card := fun v hv => by
        have := hall v hv; omega
      have hp := erdos554_greedy_path H S (2 * n - 1) hne hmin (2 * n - 1) le_rfl
      rw [show 2 * n - 1 + 1 = 2 * n by omega] at hp
      exact hno hp
    obtain ⟨v₀, hv₀, hv₀_deg⟩ := hex_low
    have hcard' : (S.erase v₀).card = m := by
      have := Finset.card_erase_of_mem hv₀; omega
    have hno' : ¬ Erdos554HasPath H (S.erase v₀) (2 * n) := fun ⟨f, hi, hm, ha⟩ =>
      hno ⟨f, hi, fun i => Finset.mem_of_mem_erase (hm i), ha⟩
    have hih := ih (S.erase v₀) hcard' hno'
    rw [hcard'] at hih
    rw [erdos554_sum_deg_erase H S hv₀, hcard]
    have hmul2 : 2 * (2 * n - 2) = 4 * (n - 1) := by omega
    calc (∑ v ∈ S.erase v₀, ((S.erase v₀).filter (H.Adj v)).card) +
          2 * (S.filter (H.Adj v₀)).card
        ≤ 4 * (n - 1) * m + 2 * (2 * n - 2) := by omega
      _ = 4 * (n - 1) * m + 4 * (n - 1) := by rw [hmul2]
      _ = 4 * (n - 1) * (m + 1) := by ring

private lemma erdos554_cycle_of_nb_path {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (v : V) {p : ℕ}
    (hp : Erdos554HasPath H (S.filter (H.Adj v)) (2 * (p + 1))) :
    (cycleGraph (2 * (p + 1) + 1)).IsContained H := by
  obtain ⟨f, hf_inj, hf_mem, hf_adj⟩ := hp
  have hf_nb : ∀ i : Fin (2 * (p + 1)), H.Adj v (f i) := fun i =>
    (Finset.mem_filter.mp (hf_mem i)).2
  let φ : Fin (2 * (p + 1) + 1) → V := fun a =>
    if ha : a.val = 0 then v else f ⟨a.val - 1, by have := a.isLt; omega⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    dsimp only [φ] at hab
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha0, dif_neg hb0] at hab
      exact absurd hab (H.ne_of_adj (hf_nb _))
    · rw [dif_neg ha0, dif_pos hb0] at hab
      exact absurd hab.symm (H.ne_of_adj (hf_nb _))
    · rw [dif_neg ha0, dif_neg hb0] at hab
      have hval : a.val - 1 = b.val - 1 :=
        congrArg (fun z : Fin (2 * (p + 1)) => z.val) (hf_inj hab)
      exact Fin.ext (by omega)
  have hstep : ∀ a b : Fin (2 * (p + 1) + 1), a - b = 1 → H.Adj (φ b) (φ a) := by
    intro a b hsub
    have hab : a = b + 1 := (eq_add_of_sub_eq hsub).trans (add_comm 1 b)
    have hone : (1 : Fin (2 * (p + 1) + 1)).val = 1 := by
      change 1 % (2 * (p + 1) + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hval : a.val = (b.val + 1) % (2 * (p + 1) + 1) := by
      rw [hab, Fin.val_add, hone]
    have hb_lt := b.isLt
    dsimp only [φ]
    by_cases hb0 : b.val = 0
    · have ha1 : a.val = 1 := by
        rw [hval, hb0, Nat.mod_eq_of_lt (by omega)]
      rw [dif_pos hb0, dif_neg (by omega : a.val ≠ 0)]
      exact hf_nb _
    · by_cases hblast : b.val = 2 * (p + 1)
      · have ha0 : a.val = 0 := by
          rw [hval, hblast, Nat.mod_self]
        rw [dif_neg hb0, dif_pos ha0]
        exact (hf_nb _).symm
      · have ha_eq : a.val = b.val + 1 := by
          rw [hval, Nat.mod_eq_of_lt (by omega)]
        rw [dif_neg hb0, dif_neg (by omega : a.val ≠ 0)]
        have hidx : (⟨a.val - 1, by have := a.isLt; omega⟩ : Fin (2 * (p + 1))) =
            ⟨(b.val - 1) + 1, by omega⟩ := Fin.ext (by change a.val - 1 = (b.val - 1) + 1; omega)
        rw [hidx]
        exact hf_adj (b.val - 1) (by omega)
  refine ⟨SimpleGraph.Copy.mk ⟨φ, fun {a b} hab => ?_⟩ hφ_inj⟩
  have hcyc : a - b = 1 ∨ b - a = 1 := by
    change (cycleGraph ((2 * p + 1) + 2)).Adj a b at hab
    exact cycleGraph_adj.mp hab
  rcases hcyc with h1 | h2
  · exact (hstep a b h1).symm
  · exact hstep b a h2

/- ### Section 2: Inductive colour-exhaustion bound -/

private def erdos554_b (n k s : ℕ) : ℕ :=
  Nat.rec (4 * k * (n - 1) + 1)
    (fun t acc => (t + 1) * acc + 4 * (k - (t + 1)) * (n - 1) + 1) s

private lemma erdos554_b_zero (n k : ℕ) : erdos554_b n k 0 = 4 * k * (n - 1) + 1 := rfl

private lemma erdos554_b_succ (n k t : ℕ) :
    erdos554_b n k (t + 1) = (t + 1) * erdos554_b n k t + 4 * (k - (t + 1)) * (n - 1) + 1 := rfl

private lemma erdos554_sum_color_deg {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (C : TopEdgeLabeling V (Fin k)) [∀ c : Fin k, DecidableRel (C.labelGraph c).Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    ∑ c : Fin k, (S.filter ((C.labelGraph c).Adj v)).card = S.card - 1 := by
  let c₀ : Fin k := ⟨0, hk⟩
  let g : V → Fin k := fun w => if h : v = w then c₀ else C.get v w h
  have hfib : ∀ c : Fin k,
      S.filter ((C.labelGraph c).Adj v) = (S.erase v).filter (fun w => g w = c) := by
    intro c
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, TopEdgeLabeling.labelGraph_adj]
    constructor
    · rintro ⟨hwS, hne, hget⟩
      refine ⟨⟨hne.symm, hwS⟩, ?_⟩
      dsimp only [g]
      rwa [dif_neg hne]
    · rintro ⟨⟨hne, hwS⟩, hgw⟩
      dsimp only [g] at hgw
      rw [dif_neg hne.symm] at hgw
      exact ⟨hwS, hne.symm, hgw⟩
  simp_rw [hfib]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
    Finset.card_erase_of_mem hv]

private lemma erdos554_card_le_b {V : Type*} [DecidableEq V] {p k : ℕ} (hk : 1 ≤ k)
    (C : TopEdgeLabeling V (Fin k))
    (hfree : ∀ c : Fin k, ¬ (cycleGraph (2 * (p + 1) + 1)).IsContained (C.labelGraph c)) :
    ∀ (s : ℕ) (U : Finset (Fin k)) (S : Finset V),
      U.card + s = k →
      (∀ c ∈ U, ¬ Erdos554HasPath (C.labelGraph c) S (2 * (p + 1))) →
      S.card ≤ erdos554_b (p + 1) k s := by
  classical
  intro s
  induction s with
  | zero =>
    intro U S hUk hno
    have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U (by rw [Fintype.card_fin]; omega)
    rw [erdos554_b_zero]
    by_cases hS0 : S.card = 0
    · omega
    · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
      have htot : S.card * (S.card - 1) =
          ∑ c : Fin k, ∑ v ∈ S, (S.filter ((C.labelGraph c).Adj v)).card := by
        rw [Finset.sum_comm]
        calc S.card * (S.card - 1)
            = ∑ _v ∈ S, (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ v ∈ S, ∑ c : Fin k, (S.filter ((C.labelGraph c).Adj v)).card :=
              Finset.sum_congr rfl fun v hv => (erdos554_sum_color_deg hk C S hv).symm
      have hbound : ∑ c : Fin k, ∑ v ∈ S, (S.filter ((C.labelGraph c).Adj v)).card ≤
          S.card * (4 * k * (p + 1 - 1)) := by
        calc ∑ c : Fin k, ∑ v ∈ S, (S.filter ((C.labelGraph c).Adj v)).card
            ≤ ∑ _c : Fin k, (4 * (p + 1 - 1) * S.card) :=
              Finset.sum_le_sum fun c _ =>
                erdos554_sum_deg_le_of_no_path (C.labelGraph c) (by omega) S.card S rfl
                  (hno c (by rw [hU_univ]; exact Finset.mem_univ c))
          _ = k * (4 * (p + 1 - 1) * S.card) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = S.card * (4 * k * (p + 1 - 1)) := by ring
      have hsub : S.card - 1 ≤ 4 * k * (p + 1 - 1) :=
        Nat.le_of_mul_le_mul_left (htot.symm ▸ hbound) hSpos
      omega
  | succ s ih =>
    intro U S hUk hno
    rw [erdos554_b_succ]
    by_cases hS0 : S.card = 0
    · omega
    · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      let usedDeg : V → ℕ := fun v => ∑ c ∈ U, (S.filter ((C.labelGraph c).Adj v)).card
      obtain ⟨v, hvS, hv_min⟩ := Finset.exists_min_image S usedDeg hSne
      have hsum_used : ∑ x ∈ S, usedDeg x ≤ S.card * (4 * U.card * (p + 1 - 1)) := by
        dsimp only [usedDeg]
        rw [Finset.sum_comm]
        calc ∑ c ∈ U, ∑ x ∈ S, (S.filter ((C.labelGraph c).Adj x)).card
            ≤ ∑ _c ∈ U, (4 * (p + 1 - 1) * S.card) :=
              Finset.sum_le_sum fun c hc =>
                erdos554_sum_deg_le_of_no_path (C.labelGraph c) (by omega) S.card S rfl (hno c hc)
          _ = U.card * (4 * (p + 1 - 1) * S.card) := by rw [Finset.sum_const, smul_eq_mul]
          _ = S.card * (4 * U.card * (p + 1 - 1)) := by ring
      have hv_mul : S.card * usedDeg v ≤ S.card * (4 * U.card * (p + 1 - 1)) := by
        calc S.card * usedDeg v
            = ∑ _x ∈ S, usedDeg v := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ S, usedDeg x := Finset.sum_le_sum fun x hx => hv_min x hx
          _ ≤ S.card * (4 * U.card * (p + 1 - 1)) := hsum_used
      have hv_used : usedDeg v ≤ 4 * U.card * (p + 1 - 1) :=
        Nat.le_of_mul_le_mul_left hv_mul (Finset.card_pos.mpr hSne)
      let rem : Finset (Fin k) := Finset.univ \ U
      have hdisj : Disjoint U rem := by
        rw [Finset.disjoint_left]
        intro c hcU hcrem
        exact (Finset.mem_sdiff.mp hcrem).2 hcU
      have hunion : U ∪ rem = Finset.univ := by
        ext c
        simp only [rem, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
        exact em (c ∈ U)
      have hrem_card : rem.card = s + 1 := by
        have h := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at h
        omega
      have hsplit : S.card - 1 =
          usedDeg v + ∑ c ∈ rem, (S.filter ((C.labelGraph c).Adj v)).card := by
        rw [← erdos554_sum_color_deg hk C S hvS, ← hunion, Finset.sum_union hdisj]
      have hrem_le : ∑ c ∈ rem, (S.filter ((C.labelGraph c).Adj v)).card ≤
          (s + 1) * erdos554_b (p + 1) k s := by
        calc ∑ c ∈ rem, (S.filter ((C.labelGraph c).Adj v)).card
            ≤ ∑ _c ∈ rem, erdos554_b (p + 1) k s := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hcU : c ∉ U := (Finset.mem_sdiff.mp hc).2
              refine ih (insert c U) (S.filter ((C.labelGraph c).Adj v)) ?_ ?_
              · rw [Finset.card_insert_of_notMem hcU]; omega
              · intro c' hc'
                rcases Finset.mem_insert.mp hc' with heqc | hc'U
                · rw [heqc]
                  exact fun hpath => hfree c (erdos554_cycle_of_nb_path (C.labelGraph c) S v hpath)
                · exact fun ⟨f, hi, hm, ha⟩ =>
                    hno c' hc'U ⟨f, hi, fun i => (Finset.mem_filter.mp (hm i)).1, ha⟩
          _ = rem.card * erdos554_b (p + 1) k s := by rw [Finset.sum_const, smul_eq_mul]
          _ = (s + 1) * erdos554_b (p + 1) k s := by rw [hrem_card]
      have hUeq : U.card = k - (s + 1) := by omega
      rw [hUeq] at hv_used
      omega

/- ### Section 3: Explicit factorial upper bound -/

private lemma erdos554_b_lt_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    erdos554_b n k k < 2 * n * (k + 2).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases k with _ | _ | _ | k'
  · omega
  · change erdos554_b (m + 1) 1 1 < 2 * (m + 1) * (3 : ℕ).factorial
    simp only [erdos554_b_succ, erdos554_b_zero, show (3 : ℕ).factorial = 6 by decide]
    omega
  · change erdos554_b (m + 1) 2 2 < 2 * (m + 1) * (4 : ℕ).factorial
    simp only [erdos554_b_succ, erdos554_b_zero, show (4 : ℕ).factorial = 24 by decide]
    omega
  · set k := k' + 3
    have hstep : ∀ s : ℕ, 3 ≤ s → s ≤ k →
        erdos554_b (m + 1) k s ≤ (14 * s - 8) * (s - 1).factorial * k * (m + 1) := by
      intro s
      induction s with
      | zero => intro h; omega
      | succ s ih =>
        intro hs3 hsk
        by_cases heq3 : s = 2
        · subst heq3
          change erdos554_b (m + 1) k 3 ≤ (14 * 3 - 8) * (2 : ℕ).factorial * k * (m + 1)
          simp only [erdos554_b_succ, erdos554_b_zero, show m + 1 - 1 = m by omega,
            show (2 : ℕ).factorial = 2 by decide]
          have h1 : k - 1 = k' + 2 := by omega
          have h2 : k - 2 = k' + 1 := by omega
          have h3 : k - 3 = k' := by omega
          rw [h1, h2, h3]
          dsimp only [k]
          nlinarith
        · have hs3' : 3 ≤ s := by omega
          have hih := ih hs3' (by omega)
          rw [erdos554_b_succ, show m + 1 - 1 = m by omega, show s + 1 - 1 = s by omega]
          have hF : 2 ≤ (s - 1).factorial := by
            have := Nat.factorial_le (show 2 ≤ s - 1 by omega)
            simpa using this
          have hfac : s.factorial = s * (s - 1).factorial := by
            have he : s = (s - 1) + 1 := by omega
            conv_lhs => rw [he, Nat.factorial_succ, ← he]
          have hrem : 4 * (k - (s + 1)) * m + 1 ≤ 8 * (s - 1).factorial * k * (m + 1) := by
            have hkm : (k - (s + 1)) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
            have hkn : 1 ≤ k * (m + 1) := Nat.mul_pos (by omega) (by omega)
            have h16 : 16 * (k * (m + 1)) ≤ 8 * (s - 1).factorial * k * (m + 1) := by
              calc 16 * (k * (m + 1))
                  = (8 * 2) * (k * (m + 1)) := by ring
                _ ≤ (8 * (s - 1).factorial) * (k * (m + 1)) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hF)
                _ = 8 * (s - 1).factorial * k * (m + 1) := by ring
            nlinarith
          have hid : (s + 1) * (14 * s - 8) + 8 = (14 * (s + 1) - 8) * s := by
            zify [show 8 ≤ 14 * s by omega, show 8 ≤ 14 * (s + 1) by omega]
            ring
          calc (s + 1) * erdos554_b (m + 1) k s + 4 * (k - (s + 1)) * m + 1
              ≤ (s + 1) * ((14 * s - 8) * (s - 1).factorial * k * (m + 1)) +
                  8 * (s - 1).factorial * k * (m + 1) := by
                have := Nat.mul_le_mul_left (s + 1) hih
                omega
            _ = ((s + 1) * (14 * s - 8) + 8) * (s - 1).factorial * k * (m + 1) := by ring
            _ = (14 * (s + 1) - 8) * (s * (s - 1).factorial) * k * (m + 1) := by rw [hid]; ring
            _ = (14 * (s + 1) - 8) * s.factorial * k * (m + 1) := by rw [← hfac]
    have hbk := hstep k (by omega) le_rfl
    have hkfac : k.factorial = k * (k - 1).factorial := by
      have he : k = (k - 1) + 1 := by omega
      conv_lhs => rw [he, Nat.factorial_succ, ← he]
    have hk2fac : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; ring
    have hcoef : 14 * k - 8 < 2 * (k + 2) * (k + 1) := by
      zify [show 8 ≤ 14 * k by omega]
      nlinarith [sq_nonneg ((k : ℤ) - 2)]
    have hpos : 0 < k.factorial * (m + 1) := Nat.mul_pos (Nat.factorial_pos k) (by omega)
    calc erdos554_b (m + 1) k k
        ≤ (14 * k - 8) * (k - 1).factorial * k * (m + 1) := hbk
      _ = (14 * k - 8) * ((k * (k - 1).factorial) * (m + 1)) := by ring
      _ = (14 * k - 8) * (k.factorial * (m + 1)) := by rw [← hkfac]
      _ < (2 * (k + 2) * (k + 1)) * (k.factorial * (m + 1)) :=
          Nat.mul_lt_mul_of_pos_right hcoef hpos
      _ = 2 * (m + 1) * ((k + 2) * (k + 1) * k.factorial) := by ring
      _ = 2 * (m + 1) * (k + 2).factorial := by rw [← hk2fac]

/- ### Section 4: Main theorem -/

theorem erdos_554.variants.upper_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ 2 * n * (k + 2).factorial := by
  intro n hn k hk
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold multicolourGraphRamsey
  apply Nat.sInf_le
  intro C
  by_contra hno
  have hfree : ∀ c : Fin k, ¬ (cycleGraph (2 * (p + 1) + 1)).IsContained (C.labelGraph c) :=
    fun c hc => hno ⟨c, hc⟩
  have hle := erdos554_card_le_b hk C hfree k ∅ Finset.univ
    (by simp) (fun c hc => by simp at hc)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hlt := erdos554_b_lt_bound (n := p + 1) (k := k) (by omega) hk
  change 2 * (p + 1) * (k + 2).factorial ≤ erdos554_b (p + 1) k k at hle
  omega

end OpenProofs.Erdos554
