import FormalConjectures.Wikipedia.SidorenkoConjecture

/-!
# `SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite`

Upstream: `SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite` (category research solved), `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` line 775.
Proof idea: For `K_{s,t} = completeBipartiteGraph (Fin s) (Fin t)`, the edge count is `s * t`, and a graph homomorphism `K_{s,t} →g G` is determined by a tuple `f : Fin s → W` together with `t` vertices in the common neighborhood `commonNbr f`, giving `homCount K_{s,t} G = ∑ f : Fin s → W, (commonNbr f).card ^ t`. Swapping summation shows `∑ f, (commonNbr f).card = ∑ w : W, (G.degree w) ^ s`. When `s = 0` or `t = 0`, both sides equal `1`. For `s, t ≥ 1`, two applications of the power-mean inequality `pow_sum_div_card_le_sum_pow` (first on `W` with exponent `s`, then on `Fin s → W` with exponent `t`) yield `(∑ w, d(w))^(s*t) * N^(s+t) ≤ (N^2)^(s*t) * homCount K_{s,t} G`, which is `t(K_2, G)^(s*t) ≤ t(K_{s,t}, G)`.
-/

open Finset SimpleGraph
open LimitObjects
open SidorenkoConjecture

namespace OpenProofs.SidorenkoConjecture

section CompleteBipartiteHelpers

private lemma card_edgeFinset_completeBipartite (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj] :
    (completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card = s * t := by
  let H := completeBipartiteGraph (Fin s) (Fin t)
  have hdeg_inl : ∀ i : Fin s, H.degree (Sum.inl i) = t := by
    intro i
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have heq : Finset.univ.filter (fun w => H.Adj (Sum.inl i) w) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w
      cases w <;> simp [H, completeBipartiteGraph]
    rw [heq]
    simp
  have hdeg_inr : ∀ j : Fin t, H.degree (Sum.inr j) = s := by
    intro j
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have heq : Finset.univ.filter (fun w => H.Adj (Sum.inr j) w) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w
      cases w <;> simp [H, completeBipartiteGraph]
    rw [heq]
    simp
  have hsum : ∑ v : Fin s ⊕ Fin t, H.degree v = 2 * (s * t) := by
    rw [Fintype.sum_sum_type]
    simp only [hdeg_inl, hdeg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h := H.sum_degrees_eq_twice_card_edges
  rw [hsum] at h
  change H.edgeFinset.card = s * t
  omega

private lemma homCount_completeBipartite (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homCount (completeBipartiteGraph (Fin s) (Fin t)) G =
      ∑ f : Fin s → W,
        (Finset.univ.filter (fun w : W => ∀ i : Fin s, G.Adj (f i) w)).card ^ t := by
  unfold homCount
  let H := completeBipartiteGraph (Fin s) (Fin t)
  have hEquiv : (H →g G) ≃
      Σ f : Fin s → W,
        (Fin t → {w : W // w ∈ Finset.univ.filter (fun w : W => ∀ i : Fin s, G.Adj (f i) w)}) := by
    refine
      { toFun := fun φ =>
          ⟨fun i => φ (Sum.inl i), fun j => ⟨φ (Sum.inr j), ?_⟩⟩
        invFun := fun x =>
          { toFun := fun v => match v with
              | Sum.inl i => x.1 i
              | Sum.inr j => (x.2 j).val
            map_rel' := ?_ }
        left_inv := ?_
        right_inv := ?_ }
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      exact φ.map_adj (by simp [H, completeBipartiteGraph])
    · rintro a b hab
      rcases x with ⟨f, g⟩
      cases a with
      | inl i =>
        cases b with
        | inl k => simp [H, completeBipartiteGraph] at hab
        | inr j =>
          have hj := (g j).property
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj i
      | inr j =>
        cases b with
        | inl i =>
          have hj := (g j).property
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (hj i).symm
        | inr k => simp [H, completeBipartiteGraph] at hab
    · intro φ
      ext v
      cases v <;> rfl
    · rintro ⟨f, g⟩
      rfl
  rw [Fintype.card_congr hEquiv, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private lemma sum_commonNbr_eq_sum_degree_pow (s : ℕ)
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∑ f : Fin s → W,
        (Finset.univ.filter (fun w : W => ∀ i : Fin s, G.Adj (f i) w)).card =
      ∑ w : W, (G.degree w) ^ s := by
  have h1 :
      ∑ f : Fin s → W,
          (Finset.univ.filter (fun w : W => ∀ i : Fin s, G.Adj (f i) w)).card =
        ∑ w : W,
          (Finset.univ.filter (fun f : Fin s → W => ∀ i : Fin s, G.Adj (f i) w)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Fintype.card_coe]
  have hEquiv :
      {f : Fin s → W // f ∈ Finset.univ.filter (fun f : Fin s → W => ∀ i : Fin s, G.Adj (f i) w)} ≃
        (Fin s → {u : W // u ∈ G.neighborFinset w}) := by
    refine
      { toFun := fun f i => ⟨f.1 i, ?_⟩
        invFun := fun g => ⟨fun i => (g i).1, ?_⟩
        left_inv := fun f => by ext i; rfl
        right_inv := fun g => by ext i; rfl }
    · have hf := f.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [mem_neighborFinset]
      exact (hf i).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hi := (g i).2
      rw [mem_neighborFinset] at hi
      exact hi.symm
  rw [Fintype.card_congr hEquiv, Fintype.card_fun, Fintype.card_coe,
    card_neighborFinset_eq_degree, Fintype.card_fin]

end CompleteBipartiteHelpers

variable {V W : Type*}

theorem sidorenko_conjecture.variants.complete_bipartite (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card) ≤
      homDensity (completeBipartiteGraph (Fin s) (Fin t)) G := by
  change ((homCount (completeGraph (Fin 2)) G : ℝ) /
      (Fintype.card W : ℝ) ^ (Fintype.card (Fin 2))) ^
        ((completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card) ≤
      (homCount (completeBipartiteGraph (Fin s) (Fin t)) G : ℝ) /
        (Fintype.card W : ℝ) ^ (Fintype.card (Fin s ⊕ Fin t))
  rw [card_edgeFinset_completeBipartite]
  set N : ℕ := Fintype.card W with hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardV : Fintype.card (Fin s ⊕ Fin t) = s + t := by simp
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [zero_mul, pow_zero]
    rw [homCount_completeBipartite, hcardV]
    have hsum :
        ∑ f : Fin 0 → W,
            (Finset.univ.filter (fun w : W => ∀ i : Fin 0, G.Adj (f i) w)).card ^ t = N ^ t := by
      have huniq : ∀ f : Fin 0 → W,
          (Finset.univ.filter (fun w : W => ∀ i : Fin 0, G.Adj (f i) w)).card = N := by
        intro f
        simp [hN]
      simp_rw [huniq]
      simp [Finset.sum_const]
    rw [hsum, zero_add]
    push_cast
    rw [div_self (by positivity)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [mul_zero, pow_zero]
    rw [homCount_completeBipartite, hcardV]
    have hsum :
        ∑ f : Fin s → W,
            (Finset.univ.filter (fun w : W => ∀ i : Fin s, G.Adj (f i) w)).card ^ 0 = N ^ s := by
      simp [Finset.sum_const, hN]
    rw [hsum, add_zero]
    push_cast
    rw [div_self (by positivity)]
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hLbase : (homCount (completeGraph (Fin 2)) G : ℝ) /
      (N : ℝ) ^ (Fintype.card (Fin 2)) =
      (∑ w : W, (G.degree w : ℝ)) / (N : ℝ) ^ 2 := by
    rw [homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
      ← G.sum_degrees_eq_twice_card_edges]
    simp only [Fintype.card_fin]
    push_cast
    ring
  set c : (Fin (s' + 1) → W) → ℝ :=
    fun f => ((Finset.univ.filter (fun w : W => ∀ i : Fin (s' + 1), G.Adj (f i) w)).card : ℝ)
  have hR : (homCount (completeBipartiteGraph (Fin (s' + 1)) (Fin (t' + 1))) G : ℝ) /
      (N : ℝ) ^ (Fintype.card (Fin (s' + 1) ⊕ Fin (t' + 1))) =
      (∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) / (N : ℝ) ^ (s' + 1 + (t' + 1)) := by
    rw [homCount_completeBipartite, hcardV]
    push_cast
    rfl
  have hsum_c : ∑ f : Fin (s' + 1) → W, c f = ∑ w : W, (G.degree w : ℝ) ^ (s' + 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (sum_commonNbr_eq_sum_degree_pow (s' + 1) G)
    push_cast at h
    exact h
  have hJ1 : (∑ w : W, (G.degree w : ℝ)) ^ (s' + 1) ≤
      (∑ w : W, (G.degree w : ℝ) ^ (s' + 1)) * (N : ℝ) ^ s' := by
    have h := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset W))
      (f := fun w => (G.degree w : ℝ)) (fun _ _ => by positivity) s'
    rw [Finset.card_univ, ← hN, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ s')] at h
    exact h
  have hJ2 : (∑ f : Fin (s' + 1) → W, c f) ^ (t' + 1) ≤
      (∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) * ((N : ℝ) ^ (s' + 1)) ^ t' := by
    have h := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin (s' + 1) → W)))
      (f := c) (fun _ _ => by positivity) t'
    have hcardF : ((Finset.univ : Finset (Fin (s' + 1) → W)).card : ℝ) = (N : ℝ) ^ (s' + 1) := by
      simp [Finset.card_univ, hN]
    rw [hcardF, div_le_iff₀ (by positivity)] at h
    exact h
  have hJ1_pow :
      ((∑ w : W, (G.degree w : ℝ)) ^ (s' + 1)) ^ (t' + 1) ≤
        ((∑ f : Fin (s' + 1) → W, c f) * (N : ℝ) ^ s') ^ (t' + 1) := by
    rw [hsum_c]
    exact pow_le_pow_left₀ (by positivity) hJ1 (t' + 1)
  have hmain :
      (∑ w : W, (G.degree w : ℝ)) ^ ((s' + 1) * (t' + 1)) ≤
        (∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) *
          ((N : ℝ) ^ (s' + 1)) ^ t' * ((N : ℝ) ^ s') ^ (t' + 1) := by
    calc (∑ w : W, (G.degree w : ℝ)) ^ ((s' + 1) * (t' + 1))
        = ((∑ w : W, (G.degree w : ℝ)) ^ (s' + 1)) ^ (t' + 1) := pow_mul _ _ _
      _ ≤ ((∑ f : Fin (s' + 1) → W, c f) * (N : ℝ) ^ s') ^ (t' + 1) := hJ1_pow
      _ = (∑ f : Fin (s' + 1) → W, c f) ^ (t' + 1) * ((N : ℝ) ^ s') ^ (t' + 1) := mul_pow _ _ _
      _ ≤ ((∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) * ((N : ℝ) ^ (s' + 1)) ^ t') *
            ((N : ℝ) ^ s') ^ (t' + 1) :=
          mul_le_mul_of_nonneg_right hJ2 (by positivity)
      _ = (∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) *
            ((N : ℝ) ^ (s' + 1)) ^ t' * ((N : ℝ) ^ s') ^ (t' + 1) := by ring
  rw [hLbase, hR, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hexp :
      ((N : ℝ) ^ (s' + 1)) ^ t' * ((N : ℝ) ^ s') ^ (t' + 1) * (N : ℝ) ^ (s' + 1 + (t' + 1)) =
        ((N : ℝ) ^ 2) ^ ((s' + 1) * (t' + 1)) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  calc (∑ w : W, (G.degree w : ℝ)) ^ ((s' + 1) * (t' + 1)) * (N : ℝ) ^ (s' + 1 + (t' + 1))
      ≤ ((∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) *
          ((N : ℝ) ^ (s' + 1)) ^ t' * ((N : ℝ) ^ s') ^ (t' + 1)) *
          (N : ℝ) ^ (s' + 1 + (t' + 1)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = (∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) *
          (((N : ℝ) ^ (s' + 1)) ^ t' * ((N : ℝ) ^ s') ^ (t' + 1) *
            (N : ℝ) ^ (s' + 1 + (t' + 1))) := by ring
    _ = (∑ f : Fin (s' + 1) → W, c f ^ (t' + 1)) *
          ((N : ℝ) ^ 2) ^ ((s' + 1) * (t' + 1)) := by rw [hexp]

end OpenProofs.SidorenkoConjecture
