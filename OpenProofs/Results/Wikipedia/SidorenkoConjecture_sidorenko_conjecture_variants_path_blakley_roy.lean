import FormalConjectures.Wikipedia.SidorenkoConjecture

/-!
# `SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy`

Upstream: `SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy` (category research solved), `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` line 813.
Proof idea: For `n ≤ 1`, `pathGraph n` has `0` edges and every map `Fin n → W` is a homomorphism, so both sides equal `1`. For `n = m + 2 ≥ 2`, `pathGraph (m + 2)` has `m + 1` edges and its homomorphisms into `G` correspond to `(m + 1)`-step walks `w : Fin (m + 2) → W`. If `M := ∑ x : W, G.degree x = 0`, the left-hand side is `0`. Otherwise, put the Markov random-walk probability distribution `P(w) = (1 / M) * ∏_{r=0}^{m-1} (1 / deg(w_{r+1}))` on walks. Induction on walk length shows that forward random-walk weights starting from any positive-degree vertex sum to `1`, which implies `∑_w P(w) = 1` and every internal marginal satisfies `∑_{w : w_{r+1} = x} P(w) = deg(x) / M`. Two applications of `Real.log t ≤ t - 1` give `log M + m * log(M / N) ≤ ∑_w P(w) * log(1 / P(w)) ≤ log H`, where `H = homCount (pathGraph (m + 2)) G` and `N = Fintype.card W`. Exponentiating yields `M^(m + 1) / N^m ≤ H`, which rearranges directly to `(M / N^2)^(m + 1) ≤ H / N^(m + 2)`.
-/

open Finset SimpleGraph
open LimitObjects
open SidorenkoConjecture

namespace OpenProofs.SidorenkoConjecture

section PathBlakleyRoyHelpers

private lemma card_edgeFinset_pathGraph (n : ℕ) [DecidableRel (pathGraph n).Adj] :
    (pathGraph n).edgeFinset.card = n - 1 := by
  cases n with
  | zero =>
    have hempty : (pathGraph 0).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v => exact Fin.elim0 u
    simp [hempty]
  | succ m =>
    let f : Fin m → Sym2 (Fin (m + 1)) := fun i => s(i.castSucc, i.succ)
    have hinj : Function.Injective f := by
      intro i j hij
      simp only [f, Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective _ h1
      · have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
        omega
    have heq : (pathGraph (m + 1)).edgeFinset = Finset.univ.image f := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_image, Finset.mem_univ,
          true_and, f]
        constructor
        · rintro (h | h)
          · refine ⟨⟨u.val, by omega⟩, ?_⟩
            have hu : (⟨u.val, by omega⟩ : Fin m).castSucc = u := Fin.ext rfl
            have hv : (⟨u.val, by omega⟩ : Fin m).succ = v := Fin.ext h
            rw [hu, hv]
          · refine ⟨⟨v.val, by omega⟩, ?_⟩
            have hv : (⟨v.val, by omega⟩ : Fin m).castSucc = v := Fin.ext rfl
            have hu : (⟨v.val, by omega⟩ : Fin m).succ = u := Fin.ext h
            rw [hv, hu, Sym2.eq_swap]
        · rintro ⟨i, hi⟩
          rw [Sym2.eq_iff] at hi
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have h1' := congrArg Fin.val h1
            have h2' := congrArg Fin.val h2
            simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
            omega
          · right
            have h1' := congrArg Fin.val h1
            have h2' := congrArg Fin.val h2
            simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
            omega
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega

private def IsPathWalk {W : Type*} (G : SimpleGraph W) {k : ℕ} (w : Fin (k + 1) → W) : Prop :=
  ∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)

private instance instDecidableIsPathWalk {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    {k : ℕ} (w : Fin (k + 1) → W) : Decidable (IsPathWalk G w) :=
  Fintype.decidableForallFintype

private def pathWalks {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) :
    Finset (Fin (k + 1) → W) :=
  Finset.univ.filter (IsPathWalk G)

private lemma homCount_pathGraph_succ {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ)
    [DecidableRel (pathGraph (k + 1)).Adj] :
    homCount (pathGraph (k + 1)) G = (pathWalks G k).card := by
  change Fintype.card (pathGraph (k + 1) →g G) = (pathWalks G k).card
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun φ => ⟨fun i => φ i, ?_⟩
      invFun := fun w =>
        { toFun := w.1
          map_rel' := ?_ }
      left_inv := fun φ => by ext i; rfl
      right_inv := fun w => by ext i; rfl }
  · simp only [pathWalks, Finset.mem_filter, Finset.mem_univ, true_and, IsPathWalk]
    intro i
    exact φ.map_adj (by simp [pathGraph_adj])
  · rintro u v huv
    have hw := w.2
    simp only [pathWalks, Finset.mem_filter, Finset.mem_univ, true_and, IsPathWalk] at hw
    rw [pathGraph_adj] at huv
    rcases huv with h | h
    · have hi := hw ⟨u.val, by omega⟩
      have hu : (⟨u.val, by omega⟩ : Fin k).castSucc = u := Fin.ext rfl
      have hv : (⟨u.val, by omega⟩ : Fin k).succ = v := Fin.ext h
      rwa [hu, hv] at hi
    · have hi := hw ⟨v.val, by omega⟩
      have hv : (⟨v.val, by omega⟩ : Fin k).castSucc = v := Fin.ext rfl
      have hu : (⟨v.val, by omega⟩ : Fin k).succ = u := Fin.ext h
      rw [hv, hu] at hi
      exact hi.symm

private lemma degree_pos_of_mem_pathWalks {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ}
    {w : Fin (m + 2) → W} (hw : w ∈ pathWalks G (m + 1)) (k : Fin (m + 2)) :
    0 < G.degree (w k) := by
  simp only [pathWalks, Finset.mem_filter, Finset.mem_univ, true_and, IsPathWalk] at hw
  rw [← card_neighborFinset_eq_degree, Finset.card_pos]
  by_cases hk : k.val = 0
  · have h0 : k = 0 := Fin.ext hk
    rw [h0]
    refine ⟨w (0 : Fin (m + 1)).succ, ?_⟩
    rw [mem_neighborFinset]
    simpa [Fin.castSucc_zero] using hw 0
  · let i : Fin (m + 1) := ⟨k.val - 1, by omega⟩
    have hi : i.succ = k := Fin.ext (by simp [i]; omega)
    refine ⟨w i.castSucc, ?_⟩
    rw [mem_neighborFinset, ← hi]
    exact (hw i).symm

private noncomputable def fwdWeight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {k : ℕ} (w : Fin (k + 1) → W) : ℝ :=
  ∏ i : Fin k, (1 / (G.degree (w i.castSucc) : ℝ))

private lemma fwdWeight_cons {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {k : ℕ} (x : W) (u : Fin (k + 1) → W) :
    fwdWeight G (Fin.cons x u) = (1 / (G.degree x : ℝ)) * fwdWeight G u := by
  unfold fwdWeight
  rw [Fin.prod_univ_succ]
  rfl

private lemma sum_fwdWeight_eq_one {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (x : W), 0 < G.degree x →
      ∑ w ∈ (pathWalks G k).filter (fun w => w 0 = x), fwdWeight G w = 1 := by
  intro k
  induction k with
  | zero =>
    intro x _
    have hset : (pathWalks G 0).filter (fun w => w 0 = x) = {fun _ => x} := by
      ext w
      simp only [Finset.mem_filter, pathWalks, Finset.mem_univ, true_and, IsPathWalk,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hw0⟩
        ext i
        rw [Fin.eq_zero i]
        exact hw0
      · rintro rfl
        exact ⟨fun i => Fin.elim0 i, rfl⟩
    rw [hset, Finset.sum_singleton]
    simp [fwdWeight]
  | succ k ih =>
    intro x hx
    have hmaps : ∀ w ∈ (pathWalks G (k + 1)).filter (fun w => w 0 = x),
        w (0 : Fin (k + 1)).succ ∈ G.neighborFinset x := by
      intro w hw
      simp only [Finset.mem_filter, pathWalks, Finset.mem_univ, true_and, IsPathWalk] at hw
      rw [mem_neighborFinset, ← hw.2]
      simpa [Fin.castSucc_zero] using hw.1 0
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hinner : ∀ y ∈ G.neighborFinset x,
        ∑ w ∈ ((pathWalks G (k + 1)).filter (fun w => w 0 = x)).filter
            (fun w => w (0 : Fin (k + 1)).succ = y), fwdWeight G w =
          1 / (G.degree x : ℝ) := by
      intro y hy
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hypos : 0 < G.degree y := by
        rw [← card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩
      let consX : (Fin (k + 1) → W) → (Fin (k + 2) → W) := fun u => Fin.cons x u
      have hset :
          ((pathWalks G (k + 1)).filter (fun w => w 0 = x)).filter
              (fun w => w (0 : Fin (k + 1)).succ = y) =
            ((pathWalks G k).filter (fun u => u 0 = y)).image consX := by
        ext w
        simp only [Finset.mem_filter, pathWalks, Finset.mem_univ, true_and, IsPathWalk,
          Finset.mem_image, consX]
        constructor
        · rintro ⟨⟨hw, hw0⟩, hw1⟩
          refine ⟨fun j => w j.succ, ⟨?_, ?_⟩, ?_⟩
          · intro j
            have h1 : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
            have hj := hw j.succ
            rwa [h1] at hj
          · exact hw1
          · ext j
            refine Fin.cases ?_ ?_ j
            · simpa using hw0.symm
            · intro i; simp
        · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
          refine ⟨⟨?_, by simp⟩, ?_⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · simpa [Fin.castSucc_zero, hu0] using hxy
            · intro j
              have h1 : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
              rw [h1, Fin.cons_succ, Fin.cons_succ]
              exact hu j
          · simp [hu0]
      have hinj : Function.Injective consX := by
        intro u₁ u₂ h
        ext j
        have hj := congrFun h j.succ
        simpa [consX] using hj
      rw [hset, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp_rw [consX, fwdWeight_cons]
      rw [← Finset.mul_sum, ih y hypos, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
      card_neighborFinset_eq_degree]
    have hdx : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp [hdx]

private noncomputable def pathWeight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ) (M : ℝ)
    (w : Fin (m + 2) → W) : ℝ :=
  (1 / M) * ∏ r : Fin m, (1 / (G.degree (w r.succ.castSucc) : ℝ))

private lemma pathWeight_eq_mul_fwdWeight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} {M : ℝ}
    {w : Fin (m + 2) → W} (hw : w ∈ pathWalks G (m + 1)) :
    pathWeight G m M w = ((G.degree (w 0) : ℝ) / M) * fwdWeight G w := by
  have hd0 : (G.degree (w 0) : ℝ) ≠ 0 := by
    exact_mod_cast (degree_pos_of_mem_pathWalks G hw 0).ne'
  unfold pathWeight fwdWeight
  rw [Fin.prod_univ_succ]
  change (1 / M) * ∏ r : Fin m, (1 / (G.degree (w r.succ.castSucc) : ℝ)) =
    ((G.degree (w 0) : ℝ) / M) *
      ((1 / (G.degree (w 0) : ℝ)) * ∏ r : Fin m, (1 / (G.degree (w r.succ.castSucc) : ℝ)))
  rw [← mul_assoc, div_mul_div_comm, mul_comm M, mul_div_mul_left 1 M hd0]

private lemma sum_pathWeight_eq_one {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ)
    (hMpos : 0 < ∑ x : W, (G.degree x : ℝ)) :
    ∑ w ∈ pathWalks G (m + 1), pathWeight G m (∑ x : W, (G.degree x : ℝ)) w = 1 := by
  set M : ℝ := ∑ x : W, (G.degree x : ℝ)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ x : W,
      ∑ w ∈ (pathWalks G (m + 1)).filter (fun w => w 0 = x), pathWeight G m M w =
        (G.degree x : ℝ) / M := by
    intro x
    by_cases hx : 0 < G.degree x
    · calc ∑ w ∈ (pathWalks G (m + 1)).filter (fun w => w 0 = x), pathWeight G m M w
          = ∑ w ∈ (pathWalks G (m + 1)).filter (fun w => w 0 = x),
              ((G.degree x : ℝ) / M) * fwdWeight G w := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have hw' := Finset.mem_filter.mp hw
            rw [pathWeight_eq_mul_fwdWeight G hw'.1, hw'.2]
        _ = ((G.degree x : ℝ) / M) *
              ∑ w ∈ (pathWalks G (m + 1)).filter (fun w => w 0 = x), fwdWeight G w := by
            rw [← Finset.mul_sum]
        _ = (G.degree x : ℝ) / M := by
            rw [sum_fwdWeight_eq_one G (m + 1) x hx, mul_one]
    · have hdx : G.degree x = 0 := by omega
      have hempty : (pathWalks G (m + 1)).filter (fun w => w 0 = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hw hw0
        have hpos := degree_pos_of_mem_pathWalks G hw 0
        rw [hw0] at hpos
        omega
      rw [hempty, Finset.sum_empty, hdx]
      simp
  simp_rw [hfiber, ← Finset.sum_div]
  exact div_self hMpos.ne'

private lemma sum_pathWeight_filter_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ) (M : ℝ) (r : Fin m) (x : W) :
    ∑ w ∈ (pathWalks G (m + 1)).filter (fun w => w r.succ.castSucc = x),
        pathWeight G m M w = (G.degree x : ℝ) / M := by
  by_cases hx : 0 < G.degree x
  · let a : ℕ := r.val + 1
    let b : ℕ := m - r.val
    have hab : a + b = m + 1 := by omega
    have hrb : r.val + b = m := by omega
    have hdx : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    let S₁ := (pathWalks G a).filter (fun u => u 0 = x)
    let S₂ := (pathWalks G b).filter (fun v => v 0 = x)
    let stitch : (Fin (a + 1) → W) × (Fin (b + 1) → W) → (Fin (m + 2) → W) :=
      fun p k =>
        if h : k.val ≤ a then p.1 ⟨a - k.val, by omega⟩
        else p.2 ⟨k.val - a, by omega⟩
    have hstitch_at_a : ∀ p : (Fin (a + 1) → W) × (Fin (b + 1) → W),
        stitch p r.succ.castSucc = p.1 0 := by
      intro p
      have hle : r.succ.castSucc.val ≤ a := by simp [a]
      simp only [stitch, hle, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by simp [a]))
    have hstitch_left : ∀ (p : (Fin (a + 1) → W) × (Fin (b + 1) → W)) (t : Fin (a + 1)),
        stitch p ⟨a - t.val, by omega⟩ = p.1 t := by
      intro p t
      have hle : a - t.val ≤ a := Nat.sub_le _ _
      simp only [stitch, hle, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by simp only; omega))
    have hstitch_right : ∀ (p : (Fin (a + 1) → W) × (Fin (b + 1) → W)),
        p.1 0 = p.2 0 → ∀ t : Fin (b + 1),
        stitch p ⟨a + t.val, by omega⟩ = p.2 t := by
      intro p hp0 t
      by_cases ht : t.val = 0
      · have hle : a + t.val ≤ a := by omega
        simp only [stitch, hle, ↓reduceDIte]
        have h0 : (⟨a - (a + t.val), by omega⟩ : Fin (a + 1)) = 0 := Fin.ext (by simp)
        have ht0 : t = 0 := Fin.ext ht
        rw [h0, ht0, hp0]
      · have hgt : ¬ (a + t.val ≤ a) := by omega
        simp only [stitch, hgt, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by simp only; omega))
    have hset :
        (pathWalks G (m + 1)).filter (fun w => w r.succ.castSucc = x) =
          (S₁ ×ˢ S₂).image stitch := by
      ext w
      simp only [Finset.mem_filter, pathWalks, Finset.mem_univ, true_and, IsPathWalk,
        Finset.mem_image, Finset.mem_product, S₁, S₂]
      constructor
      · rintro ⟨hw, hwx⟩
        let u : Fin (a + 1) → W := fun t => w ⟨a - t.val, by omega⟩
        let v : Fin (b + 1) → W := fun t => w ⟨a + t.val, by omega⟩
        have ha : (⟨a, by omega⟩ : Fin (m + 2)) = r.succ.castSucc := Fin.ext (by simp [a])
        refine ⟨(u, v), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
        · intro t
          let idx : Fin (m + 1) := ⟨a - 1 - t.val, by omega⟩
          have h1 : idx.castSucc = ⟨a - t.succ.val, by omega⟩ := Fin.ext (by simp [idx]; omega)
          have h2 : idx.succ = ⟨a - t.castSucc.val, by omega⟩ := Fin.ext (by simp [idx]; omega)
          simpa [u, h1, h2] using (hw idx).symm
        · change w ⟨a - 0, by omega⟩ = x
          simp only [Nat.sub_zero, ha, hwx]
        · intro t
          let idx : Fin (m + 1) := ⟨a + t.val, by omega⟩
          have h1 : idx.castSucc = ⟨a + t.castSucc.val, by omega⟩ := Fin.ext (by simp [idx])
          have h2 : idx.succ = ⟨a + t.succ.val, by omega⟩ := Fin.ext (by simp [idx]; omega)
          simpa [v, h1, h2] using hw idx
        · change w ⟨a + 0, by omega⟩ = x
          simp only [Nat.add_zero, ha, hwx]
        · ext k
          by_cases hk : k.val ≤ a
          · simp only [stitch, hk, ↓reduceDIte, u]
            exact congrArg w (Fin.ext (by simp only; omega))
          · simp only [stitch, hk, ↓reduceDIte, v]
            exact congrArg w (Fin.ext (by simp only; omega))
      · rintro ⟨⟨u, v⟩, ⟨⟨hu, hu0⟩, ⟨hv, hv0⟩⟩, rfl⟩
        dsimp only at hu hu0 hv hv0
        refine ⟨?_, ?_⟩
        · intro i
          by_cases hi : i.val < a
          · have h1 : i.castSucc.val ≤ a := by simp; omega
            have h2 : i.succ.val ≤ a := by simp; omega
            simp only [stitch, h1, h2, ↓reduceDIte]
            let t : Fin a := ⟨a - 1 - i.val, by omega⟩
            have ht1 : t.castSucc = ⟨a - i.succ.val, by omega⟩ := Fin.ext (by simp [t]; omega)
            have ht2 : t.succ = ⟨a - i.castSucc.val, by omega⟩ := Fin.ext (by simp [t]; omega)
            rw [← ht1, ← ht2]
            exact (hu t).symm
          · by_cases hieq : i.val = a
            · have h1 : i.castSucc.val ≤ a := by simp; omega
              have h2 : ¬ (i.succ.val ≤ a) := by simp; omega
              simp only [stitch, h1, h2, ↓reduceDIte]
              have h0 : (⟨a - i.castSucc.val, by omega⟩ : Fin (a + 1)) = 0 :=
                Fin.ext (by simp; omega)
              rw [h0, hu0, ← hv0]
              let t0 : Fin b := ⟨0, by omega⟩
              have ht0c : t0.castSucc = 0 := Fin.ext rfl
              have ht0s : t0.succ = ⟨i.succ.val - a, by omega⟩ := Fin.ext (by simp [t0]; omega)
              rw [← ht0c, ← ht0s]
              exact hv t0
            · have h1 : ¬ (i.castSucc.val ≤ a) := by simp; omega
              have h2 : ¬ (i.succ.val ≤ a) := by simp; omega
              simp only [stitch, h1, h2, ↓reduceDIte]
              let t : Fin b := ⟨i.val - a, by omega⟩
              have ht1 : t.castSucc = ⟨i.castSucc.val - a, by omega⟩ := Fin.ext (by simp [t])
              have ht2 : t.succ = ⟨i.succ.val - a, by omega⟩ := Fin.ext (by simp [t]; omega)
              rw [← ht1, ← ht2]
              exact hv t
        · rw [hstitch_at_a]
          exact hu0
    have hinj : ∀ p₁ ∈ S₁ ×ˢ S₂, ∀ p₂ ∈ S₁ ×ˢ S₂, stitch p₁ = stitch p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have hp₁' := Finset.mem_product.mp hp₁
      have hp₂' := Finset.mem_product.mp hp₂
      have hu₁ : p₁.1 0 = x := (Finset.mem_filter.mp hp₁'.1).2
      have hv₁ : p₁.2 0 = x := (Finset.mem_filter.mp hp₁'.2).2
      have hu₂ : p₂.1 0 = x := (Finset.mem_filter.mp hp₂'.1).2
      have hv₂ : p₂.2 0 = x := (Finset.mem_filter.mp hp₂'.2).2
      ext t
      · have h := congrFun hEq ⟨a - t.val, by omega⟩
        rwa [hstitch_left p₁ t, hstitch_left p₂ t] at h
      · have h := congrFun hEq ⟨a + t.val, by omega⟩
        rwa [hstitch_right p₁ (hu₁.trans hv₁.symm) t,
          hstitch_right p₂ (hu₂.trans hv₂.symm) t] at h
    have hweight : ∀ p ∈ S₁ ×ˢ S₂,
        pathWeight G m M (stitch p) =
          ((G.degree x : ℝ) / M) * (fwdWeight G p.1 * fwdWeight G p.2) := by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      have hu0 : p.1 0 = x := (Finset.mem_filter.mp hp'.1).2
      have hv0 : p.2 0 = x := (Finset.mem_filter.mp hp'.2).2
      let g : Fin (m + 2) → ℝ := fun k => 1 / (G.degree (stitch p k) : ℝ)
      have hfwd1 :
          fwdWeight G p.1 =
            (1 / (G.degree x : ℝ)) * ∏ t : Fin r.val, g ⟨t.val + 1, by omega⟩ := by
        unfold fwdWeight
        change ∏ t : Fin (r.val + 1), (1 / (G.degree (p.1 t.castSucc) : ℝ)) = _
        rw [Fin.prod_univ_succ]
        congr 1
        · rw [Fin.castSucc_zero]
          exact congrArg (fun z => 1 / (G.degree z : ℝ)) hu0
        · rw [← Fintype.prod_equiv Fin.revPerm
            (fun t : Fin r.val => 1 / (G.degree (p.1 t.succ.castSucc) : ℝ))
            (fun t : Fin r.val => g ⟨t.val + 1, by omega⟩)]
          intro t
          have h1 : p.1 t.succ.castSucc = stitch p ⟨a - t.succ.castSucc.val, by omega⟩ :=
            (hstitch_left p t.succ.castSucc).symm
          rw [h1]
          exact congrArg g (Fin.ext (by
            simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ, a]
            omega))
      have hfwd2 :
          fwdWeight G p.2 = ∏ t : Fin b, g ⟨r.val + t.val + 1, by omega⟩ := by
        unfold fwdWeight
        refine Finset.prod_congr rfl fun t _ => ?_
        have h1 : p.2 t.castSucc = stitch p ⟨a + t.castSucc.val, by omega⟩ :=
          (hstitch_right p (hu0.trans hv0.symm) t.castSucc).symm
        rw [h1]
        exact congrArg g (Fin.ext (by simp only [Fin.val_castSucc, a]; omega))
      have hprod_split :
          (∏ i : Fin m, g i.succ.castSucc) =
            (∏ t : Fin r.val, g ⟨t.val + 1, by omega⟩) *
              (∏ t : Fin b, g ⟨r.val + t.val + 1, by omega⟩) := by
        let e : Fin r.val ⊕ Fin b ≃ Fin m := finSumFinEquiv.trans (finCongr hrb)
        rw [Fintype.prod_equiv e.symm (fun i : Fin m => g i.succ.castSucc)
          (fun s : Fin r.val ⊕ Fin b => match s with
            | Sum.inl t => g ⟨t.val + 1, by omega⟩
            | Sum.inr t => g ⟨r.val + t.val + 1, by omega⟩)]
        · rw [Fintype.prod_sum_type]
        · intro i
          obtain ⟨s, rfl⟩ := e.surjective i
          rw [Equiv.symm_apply_apply]
          cases s with
          | inl t =>
            exact congrArg g (Fin.ext (by simp [e, finSumFinEquiv_apply_left]))
          | inr t =>
            exact congrArg g (Fin.ext (by simp [e, finSumFinEquiv_apply_right]))
      have hpw : pathWeight G m M (stitch p) = (1 / M) * ∏ i : Fin m, g i.succ.castSucc := rfl
      rw [hpw, hprod_split, hfwd1, hfwd2]
      have hcancel : ((G.degree x : ℝ) / M) * (1 / (G.degree x : ℝ)) = 1 / M := by
        rw [div_mul_div_comm, mul_comm M, mul_div_mul_left 1 M hdx]
      calc (1 / M) * ((∏ t : Fin r.val, g ⟨t.val + 1, by omega⟩) *
              ∏ t : Fin b, g ⟨r.val + t.val + 1, by omega⟩)
          = (((G.degree x : ℝ) / M) * (1 / (G.degree x : ℝ))) *
              ((∏ t : Fin r.val, g ⟨t.val + 1, by omega⟩) *
                ∏ t : Fin b, g ⟨r.val + t.val + 1, by omega⟩) := by rw [hcancel]
        _ = ((G.degree x : ℝ) / M) *
              ((1 / (G.degree x : ℝ) * ∏ t : Fin r.val, g ⟨t.val + 1, by omega⟩) *
                ∏ t : Fin b, g ⟨r.val + t.val + 1, by omega⟩) := by ring
    rw [hset, Finset.sum_image hinj, Finset.sum_congr rfl hweight, ← Finset.mul_sum,
      Finset.sum_product]
    have hprod_sum :
        ∑ u ∈ S₁, ∑ v ∈ S₂, fwdWeight G u * fwdWeight G v =
          (∑ u ∈ S₁, fwdWeight G u) * (∑ v ∈ S₂, fwdWeight G v) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod_sum, sum_fwdWeight_eq_one G a x hx, sum_fwdWeight_eq_one G b x hx, mul_one, mul_one]
  · have hdx : G.degree x = 0 := by omega
    have hempty : (pathWalks G (m + 1)).filter (fun w => w r.succ.castSucc = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw hwx
      have hpos := degree_pos_of_mem_pathWalks G hw r.succ.castSucc
      rw [hwx] at hpos
      omega
    rw [hempty, Finset.sum_empty, hdx]
    simp

end PathBlakleyRoyHelpers

variable {V W : Type*}

theorem sidorenko_conjecture.variants.path_blakley_roy (n : ℕ)
    [DecidableRel (pathGraph n).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^ ((pathGraph n).edgeFinset.card) ≤
      homDensity (pathGraph n) G := by
  change ((homCount (completeGraph (Fin 2)) G : ℝ) /
      (Fintype.card W : ℝ) ^ (Fintype.card (Fin 2))) ^ ((pathGraph n).edgeFinset.card) ≤
    (homCount (pathGraph n) G : ℝ) /
      (Fintype.card W : ℝ) ^ (Fintype.card (Fin n))
  rw [card_edgeFinset_pathGraph]
  set N : ℕ := Fintype.card W with hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases n with _ | _ | m
  · rw [Nat.zero_sub, pow_zero]
    have hcard : homCount (pathGraph 0) G = 1 := by
      change Fintype.card (pathGraph 0 →g G) = 1
      refine Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun φ => ?_⟩
      ext a
      exact Fin.elim0 a
    rw [hcard]
    simp
  · rw [Nat.sub_self, pow_zero, homCount_pathGraph_succ G 0]
    have hwalks0 : pathWalks G 0 = Finset.univ := by
      ext w
      simp [pathWalks, IsPathWalk]
    rw [hwalks0, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← hN]
    simp
  · have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    set Mnat : ℕ := ∑ x : W, G.degree x with hMnat
    set M : ℝ := (Mnat : ℝ) with hM
    have hM_eq : M = ∑ x : W, (G.degree x : ℝ) := by
      rw [hM, hMnat]
      push_cast
      rfl
    have hLbase : (homCount (completeGraph (Fin 2)) G : ℝ) /
        (Fintype.card W : ℝ) ^ (Fintype.card (Fin 2)) = M / (N : ℝ) ^ 2 := by
      rw [homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
        ← G.sum_degrees_eq_twice_card_edges]
      simp only [Fintype.card_fin, ← hN, ← hMnat, ← hM]
    rcases Nat.eq_zero_or_pos Mnat with hM0 | hMnat_pos
    · rw [hLbase, hM, hM0, Nat.cast_zero, zero_div, zero_pow (Nat.succ_ne_zero m)]
      positivity
    have hMpos : 0 < M := by rw [hM]; exact_mod_cast hMnat_pos
    have hMsum_pos : 0 < ∑ x : W, (G.degree x : ℝ) := by rwa [← hM_eq]
    set S := pathWalks G (m + 1) with hS
    set H : ℕ := S.card with hH
    let P : (Fin (m + 2) → W) → ℝ := pathWeight G m M
    have hP_pos : ∀ w ∈ S, 0 < P w := by
      intro w hw
      simp only [P, pathWeight]
      refine mul_pos (by positivity) ?_
      refine Finset.prod_pos fun r _ => ?_
      have hd : 0 < G.degree (w r.succ.castSucc) :=
        degree_pos_of_mem_pathWalks G hw r.succ.castSucc
      have hdR : (0 : ℝ) < (G.degree (w r.succ.castSucc) : ℝ) := by exact_mod_cast hd
      positivity
    have hsumP : ∑ w ∈ S, P w = 1 := by
      simpa only [P, hM_eq] using sum_pathWeight_eq_one G m hMsum_pos
    have hHpos : 0 < (H : ℝ) := by
      have hne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsumP
        norm_num at hsumP
      exact_mod_cast hne.card_pos
    -- Inequality 1: ∑_{w ∈ S} P(w) * log(1 / P(w)) ≤ log H
    have hIneq1 : ∑ w ∈ S, P w * Real.log (1 / P w) ≤ Real.log (H : ℝ) := by
      have hpt : ∀ w ∈ S,
          P w * Real.log (1 / P w) - P w * Real.log (H : ℝ) ≤ 1 / (H : ℝ) - P w := by
        intro w hw
        have hPw : 0 < P w := hP_pos w hw
        have ht : 0 < (1 / P w) / (H : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos ht
        have hmul := mul_le_mul_of_nonneg_left hlog hPw.le
        rw [Real.log_div (by positivity) hHpos.ne'] at hmul
        have hEqL : P w * (Real.log (1 / P w) - Real.log (H : ℝ)) =
            P w * Real.log (1 / P w) - P w * Real.log (H : ℝ) := by ring
        have hEqR : P w * ((1 / P w) / (H : ℝ) - 1) = 1 / (H : ℝ) - P w := by
          field_simp [hPw.ne', hHpos.ne']
        linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumP, one_mul,
        Finset.sum_const, nsmul_eq_mul, ← hH] at hsum
      have hHcancel : (H : ℝ) * (1 / (H : ℝ)) = 1 := by field_simp [hHpos.ne']
      linarith
    -- Expand ∑_{w ∈ S} P(w) * log(1 / P(w)) using the internal marginals.
    have hExpand :
        ∑ w ∈ S, P w * Real.log (1 / P w) =
          Real.log M +
            (m : ℝ) * ∑ x : W, ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) := by
      have hlog_inv : ∀ w ∈ S,
          Real.log (1 / P w) =
            Real.log M + ∑ r : Fin m, Real.log (G.degree (w r.succ.castSucc) : ℝ) := by
        intro w hw
        have hd_ne : ∀ r : Fin m, (G.degree (w r.succ.castSucc) : ℝ) ≠ 0 := fun r => by
          exact_mod_cast (degree_pos_of_mem_pathWalks G hw r.succ.castSucc).ne'
        have hinv : 1 / P w = M * ∏ r : Fin m, (G.degree (w r.succ.castSucc) : ℝ) := by
          simp only [P, pathWeight, one_div, Finset.prod_inv_distrib, mul_inv, inv_inv]
        rw [hinv, Real.log_mul hMpos.ne' (Finset.prod_ne_zero_iff.mpr fun r _ => hd_ne r),
          Real.log_prod (fun r _ => hd_ne r)]
      calc ∑ w ∈ S, P w * Real.log (1 / P w)
          = ∑ w ∈ S, (P w * Real.log M +
              ∑ r : Fin m, P w * Real.log (G.degree (w r.succ.castSucc) : ℝ)) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [hlog_inv w hw, mul_add, Finset.mul_sum]
        _ = (∑ w ∈ S, P w) * Real.log M +
              ∑ r : Fin m, ∑ w ∈ S, P w * Real.log (G.degree (w r.succ.castSucc) : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
        _ = Real.log M +
              ∑ r : Fin m, ∑ x : W, ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) := by
            rw [hsumP, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w r.succ.castSucc)
              (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun x _ => ?_
            calc ∑ w ∈ S.filter (fun w => w r.succ.castSucc = x),
                    P w * Real.log (G.degree (w r.succ.castSucc) : ℝ)
                = ∑ w ∈ S.filter (fun w => w r.succ.castSucc = x),
                    P w * Real.log (G.degree x : ℝ) := by
                  refine Finset.sum_congr rfl fun w hw => ?_
                  rw [(Finset.mem_filter.mp hw).2]
              _ = (∑ w ∈ S.filter (fun w => w r.succ.castSucc = x), P w) *
                    Real.log (G.degree x : ℝ) := by
                  rw [← Finset.sum_mul]
              _ = ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) := by
                  rw [sum_pathWeight_filter_eq G m M r x]
        _ = Real.log M +
              (m : ℝ) * ∑ x : W, ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Inequality 2: log(M / N) ≤ ∑_{x : W} (deg(x) / M) * log(deg(x))
    have hIneq2 :
        Real.log (M / (N : ℝ)) ≤
          ∑ x : W, ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) := by
      have hpt : ∀ x ∈ (Finset.univ : Finset W),
          ((G.degree x : ℝ) / M) * Real.log (M / (N : ℝ)) -
            ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) ≤
          1 / (N : ℝ) - (G.degree x : ℝ) / M := by
        intro x _
        by_cases hx : 0 < G.degree x
        · have hdx : (0 : ℝ) < (G.degree x : ℝ) := by exact_mod_cast hx
          have hq : 0 < (M / (N : ℝ)) / (G.degree x : ℝ) := by positivity
          have hlog := Real.log_le_sub_one_of_pos hq
          have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (G.degree x : ℝ) / M)
          rw [Real.log_div (by positivity) hdx.ne'] at hmul
          have hEqL : ((G.degree x : ℝ) / M) * (Real.log (M / (N : ℝ)) - Real.log (G.degree x : ℝ)) =
              ((G.degree x : ℝ) / M) * Real.log (M / (N : ℝ)) -
                ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) := by ring
          have hEqR : ((G.degree x : ℝ) / M) * ((M / (N : ℝ)) / (G.degree x : ℝ) - 1) =
              1 / (N : ℝ) - (G.degree x : ℝ) / M := by
            field_simp [hdx.ne', hMpos.ne', hNpos.ne']
          linarith
        · have hdx : G.degree x = 0 := by omega
          simp only [hdx, Nat.cast_zero, zero_div, zero_mul, sub_zero]
          positivity
      have hsum := Finset.sum_le_sum hpt
      have hsum_deg_div : ∑ x : W, (G.degree x : ℝ) / M = 1 := by
        rw [← Finset.sum_div, ← hM_eq, div_self hMpos.ne']
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_deg_div, one_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN] at hsum
      have hNcancel : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hNpos.ne']
      linarith
    -- Combine the log inequalities and exponentiate.
    have hLogBound : Real.log (M ^ (m + 1) / (N : ℝ) ^ m) ≤ Real.log (H : ℝ) := by
      have hlog_lhs :
          Real.log (M ^ (m + 1) / (N : ℝ) ^ m) = Real.log M + (m : ℝ) * Real.log (M / (N : ℝ)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_div hMpos.ne' hNpos.ne']
        push_cast
        ring
      rw [hlog_lhs]
      calc Real.log M + (m : ℝ) * Real.log (M / (N : ℝ))
          ≤ Real.log M +
              (m : ℝ) * ∑ x : W, ((G.degree x : ℝ) / M) * Real.log (G.degree x : ℝ) := by
            gcongr
        _ = ∑ w ∈ S, P w * Real.log (1 / P w) := hExpand.symm
        _ ≤ Real.log (H : ℝ) := hIneq1
    have hMain : M ^ (m + 1) / (N : ℝ) ^ m ≤ (H : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hLogBound
      rwa [Real.exp_log (by positivity), Real.exp_log hHpos] at hexp
    have hMain' : M ^ (m + 1) ≤ (H : ℝ) * (N : ℝ) ^ m :=
      (div_le_iff₀ (by positivity)).mp hMain
    -- Convert to the homomorphism density inequality.
    have hR : (homCount (pathGraph (m + 2)) G : ℝ) /
        (Fintype.card W : ℝ) ^ (Fintype.card (Fin (m + 2))) = (H : ℝ) / (N : ℝ) ^ (m + 2) := by
      rw [homCount_pathGraph_succ G (m + 1), Fintype.card_fin, ← hN, ← hS, ← hH]
    rw [hLbase, hR, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hexpN : (N : ℝ) ^ m * (N : ℝ) ^ (m + 2) = ((N : ℝ) ^ 2) ^ (m + 1) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    calc M ^ (m + 1) * (N : ℝ) ^ (m + 2)
        ≤ ((H : ℝ) * (N : ℝ) ^ m) * (N : ℝ) ^ (m + 2) :=
          mul_le_mul_of_nonneg_right hMain' (by positivity)
      _ = (H : ℝ) * ((N : ℝ) ^ m * (N : ℝ) ^ (m + 2)) := by ring
      _ = (H : ℝ) * ((N : ℝ) ^ 2) ^ (m + 1) := by rw [hexpN]

end OpenProofs.SidorenkoConjecture
