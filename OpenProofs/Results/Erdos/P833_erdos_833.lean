import FormalConjectures.ErdosProblems.«833»

/-!
# `Erdos833.erdos_833`

Upstream: `Erdos833.erdos_833` (category research solved),
`FormalConjectures/ErdosProblems/833.lean` line 43.

Proof idea (Erdős–Lovász, 1975):
We prove the symmetric Lovász Local Lemma in pure finite counting over `Fin n → Bool`:
for an `r`-uniform hypergraph `H` (`r ≥ 2`) in which every edge meets at most `d` other edges,
if `4 * d ≤ 2 ^ (r - 1)` then `H` admits a proper 2-coloring. The induction on `|S|` maintains
`0 < |Avoid(S)|` and `2 ^ (r - 1) * |Bad(e) ∩ Avoid(S)| ≤ 2 * |Avoid(S)|` using only a single
union bound over `S₁ = S ∩ Γ(e)` and the exact independence identity
`2 ^ (r - 1) * |Bad(e) ∩ Avoid(T)| = |Avoid(T)|` (for `T` disjoint from `e`), proved by a direct
`Finset.card_bij` flipping subsets of `e \ {v₀}`.

Hence any `r`-uniform `3`-chromatic hypergraph has a vertex of degree `D` satisfying
`2 ^ (r - 1) < 4 * r * (D - 1)`, which implies `(1 + 1 / 10) ^ r ≤ D` for all `r ≥ 2`.
-/

open Erdos833

namespace OpenProofs.Erdos833

private def bad (n : ℕ) (e : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun c => ∀ x ∈ e, ∀ y ∈ e, c x = c y

private def avoid (n : ℕ) (S : Finset (Finset (Fin n))) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun c => ∀ e ∈ S, c ∉ bad n e

private lemma mem_bad {n : ℕ} {e : Finset (Fin n)} {c : Fin n → Bool} :
    c ∈ bad n e ↔ ∀ x ∈ e, ∀ y ∈ e, c x = c y := by
  simp [bad]

private lemma mem_avoid {n : ℕ} {S : Finset (Finset (Fin n))} {c : Fin n → Bool} :
    c ∈ avoid n S ↔ ∀ e ∈ S, c ∉ bad n e := by
  simp [avoid]

private lemma card_avoid_empty (n : ℕ) : (avoid n ∅).card = 2 ^ n := by
  have huniv : avoid n ∅ = Finset.univ := by
    ext c
    simp [avoid]
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma avoid_anti {n : ℕ} {S T : Finset (Finset (Fin n))} (hST : S ⊆ T) :
    avoid n T ⊆ avoid n S := by
  intro c hc
  rw [mem_avoid] at hc ⊢
  exact fun e he => hc e (hST he)

private lemma card_avoid_erase {n : ℕ} {S : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    (he : e ∈ S) :
    (avoid n (S.erase e)).card = (avoid n S).card + (bad n e ∩ avoid n (S.erase e)).card := by
  have hunion : avoid n (S.erase e) = avoid n S ∪ (bad n e ∩ avoid n (S.erase e)) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_inter, mem_avoid]
    constructor
    · intro hc
      by_cases hbe : c ∈ bad n e
      · exact Or.inr ⟨hbe, hc⟩
      · refine Or.inl fun f hf => ?_
        by_cases hfe : f = e
        · rwa [hfe]
        · exact hc f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
    · rintro (hc | ⟨_, hc⟩)
      · exact fun f hf => hc f (Finset.mem_of_mem_erase hf)
      · exact hc
  have hdisj : Disjoint (avoid n S) (bad n e ∩ avoid n (S.erase e)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact (mem_avoid.mp hc1 e he) (Finset.mem_inter.mp hc2).1
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj]

private lemma card_avoid_sdiff_le {n : ℕ} (S S₁ : Finset (Finset (Fin n))) :
    (avoid n (S \ S₁)).card ≤
      (avoid n S).card + ∑ f ∈ S₁, (bad n f ∩ avoid n (S \ S₁)).card := by
  have hsub :
      avoid n (S \ S₁) ⊆ avoid n S ∪ S₁.biUnion (fun f => bad n f ∩ avoid n (S \ S₁)) := by
    intro c hc
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hcS : c ∈ avoid n S
    · exact Or.inl hcS
    · right
      rw [mem_avoid] at hcS
      push_neg at hcS
      obtain ⟨f, hfS, hfbad⟩ := hcS
      have hfS₁ : f ∈ S₁ := by
        by_contra hnot
        exact (mem_avoid.mp hc f (Finset.mem_sdiff.mpr ⟨hfS, hnot⟩)) hfbad
      exact ⟨f, hfS₁, Finset.mem_inter.mpr ⟨hfbad, hc⟩⟩
  calc
    (avoid n (S \ S₁)).card
        ≤ (avoid n S ∪ S₁.biUnion (fun f => bad n f ∩ avoid n (S \ S₁))).card :=
          Finset.card_le_card hsub
    _ ≤ (avoid n S).card + (S₁.biUnion (fun f => bad n f ∩ avoid n (S \ S₁))).card :=
          Finset.card_union_le _ _
    _ ≤ (avoid n S).card + ∑ f ∈ S₁, (bad n f ∩ avoid n (S \ S₁)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _

private def flipColor {n : ℕ} (c : Fin n → Bool) (A : Finset (Fin n)) : Fin n → Bool :=
  fun x => if x ∈ A then !(c x) else c x

private lemma pow_mul_card_bad_inter_avoid {n r : ℕ} (hr : 1 ≤ r)
    {e : Finset (Fin n)} (he : e.card = r)
    {T : Finset (Finset (Fin n))} (hdisj : ∀ f ∈ T, Disjoint e f) :
    2 ^ (r - 1) * (bad n e ∩ avoid n T).card = (avoid n T).card := by
  have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := he_ne
  let e' : Finset (Fin n) := e.erase v₀
  have he'_sub : e' ⊆ e := Finset.erase_subset v₀ e
  have hv₀_not : v₀ ∉ e' := Finset.notMem_erase v₀ e
  have hcard : ((bad n e ∩ avoid n T) ×ˢ e'.powerset).card = (avoid n T).card := by
    refine Finset.card_bij (fun p _ => flipColor p.1 p.2) ?_ ?_ ?_
    · rintro ⟨c, A⟩ hp
      simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_powerset] at hp
      obtain ⟨⟨_, hcT⟩, hAe'⟩ := hp
      rw [mem_avoid] at hcT ⊢
      intro f hfT hbad
      apply hcT f hfT
      rw [mem_bad] at hbad ⊢
      intro x hx y hy
      have hxe : x ∉ e := Finset.disjoint_right.mp (hdisj f hfT) hx
      have hye : y ∉ e := Finset.disjoint_right.mp (hdisj f hfT) hy
      have hxA : x ∉ A := fun h => hxe (he'_sub (hAe' h))
      have hyA : y ∉ A := fun h => hye (he'_sub (hAe' h))
      simpa [flipColor, hxA, hyA] using hbad x hx y hy
    · rintro ⟨c₁, A₁⟩ hp₁ ⟨c₂, A₂⟩ hp₂ hEq
      simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_powerset] at hp₁ hp₂
      obtain ⟨⟨hc₁, _⟩, hA₁⟩ := hp₁
      obtain ⟨⟨hc₂, _⟩, hA₂⟩ := hp₂
      have hv₀_eq : c₁ v₀ = c₂ v₀ := by
        have h1 : v₀ ∉ A₁ := fun h => hv₀_not (hA₁ h)
        have h2 : v₀ ∉ A₂ := fun h => hv₀_not (hA₂ h)
        simpa [flipColor, h1, h2] using congrFun hEq v₀
      have hc_eq : c₁ = c₂ := by
        funext x
        by_cases hxe : x ∈ e
        · rw [mem_bad.mp hc₁ x hxe v₀ hv₀, hv₀_eq, ← mem_bad.mp hc₂ x hxe v₀ hv₀]
        · have h1 : x ∉ A₁ := fun h => hxe (he'_sub (hA₁ h))
          have h2 : x ∉ A₂ := fun h => hxe (he'_sub (hA₂ h))
          simpa [flipColor, h1, h2] using congrFun hEq x
      subst hc_eq
      have hA_eq : A₁ = A₂ := by
        ext x
        have hx := congrFun hEq x
        simp only [flipColor] at hx
        by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte] at hx
          cases hb : c₁ x <;> simp [hb] at hx
        · simp only [h1, h2, ↓reduceIte] at hx
          cases hb : c₁ x <;> simp [hb] at hx
        · simp [h1, h2]
      exact Prod.ext rfl hA_eq
    · intro c' hc'
      let c : Fin n → Bool := fun x => if x ∈ e then c' v₀ else c' x
      let A : Finset (Fin n) := e'.filter fun x => c' x ≠ c' v₀
      have hc_bad : c ∈ bad n e := by
        rw [mem_bad]
        intro x hx y hy
        simp [c, hx, hy]
      have hc_avoid : c ∈ avoid n T := by
        rw [mem_avoid] at hc' ⊢
        intro f hfT hbad
        apply hc' f hfT
        rw [mem_bad] at hbad ⊢
        intro x hx y hy
        have hxe : x ∉ e := Finset.disjoint_right.mp (hdisj f hfT) hx
        have hye : y ∉ e := Finset.disjoint_right.mp (hdisj f hfT) hy
        simpa [c, hxe, hye] using hbad x hx y hy
      have hA_mem : A ∈ e'.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      refine ⟨(c, A), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hc_bad, hc_avoid⟩, hA_mem⟩, ?_⟩
      funext x
      simp only [flipColor]
      by_cases hxe : x ∈ e
      · by_cases hxv : x = v₀
        · subst hxv
          have hxA : x ∉ A := fun h => hv₀_not (Finset.mem_filter.mp h).1
          simp [hxA, c, hv₀]
        · have hxe' : x ∈ e' := Finset.mem_erase.mpr ⟨hxv, hxe⟩
          by_cases hcx : c' x = c' v₀
          · have hxA : x ∉ A := by simp [A, hcx]
            simp [hxA, c, hxe, hcx]
          · have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hxe', hcx⟩
            simp only [hxA, ↓reduceIte, c, hxe]
            cases h1 : c' x <;> cases h2 : c' v₀ <;> simp_all
      · have hxA : x ∉ A := fun h => hxe (he'_sub (Finset.mem_filter.mp h).1)
        simp [hxA, c, hxe]
  rw [Finset.card_product, Finset.card_powerset, Finset.card_erase_of_mem hv₀, he, mul_comm] at hcard
  exact hcard

private def dep {n : ℕ} (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  H.filter fun f => f ≠ e ∧ ¬ Disjoint e f

private lemma card_dep_le {n r D : ℕ} {H : Finset (Finset (Fin n))}
    (hUnif : H.IsUniform r) (hdeg : ∀ v : Fin n, H.hypergraphDegree v ≤ D)
    {e : Finset (Fin n)} (he : e ∈ H) :
    (dep H e).card ≤ r * (D - 1) := by
  have hsub : dep H e ⊆ e.biUnion fun v => (H.filter fun f => v ∈ f).erase e := by
    intro f hf
    simp only [dep, Finset.mem_filter] at hf
    obtain ⟨hfH, hne, hnd⟩ := hf
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hve, hvf⟩ := hnd
    rw [Finset.mem_biUnion]
    exact ⟨v, hve, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hfH, hvf⟩⟩⟩
  calc
    (dep H e).card
        ≤ (e.biUnion fun v => (H.filter fun f => v ∈ f).erase e).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ v ∈ e, ((H.filter fun f => v ∈ f).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ e, (D - 1) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have he_mem : e ∈ H.filter fun f => v ∈ f := Finset.mem_filter.mpr ⟨he, hv⟩
          rw [Finset.card_erase_of_mem he_mem]
          exact Nat.sub_le_sub_right (hdeg v) 1
    _ = r * (D - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hUnif e he]

private lemma lll_avoid_pos {n r d : ℕ} (hr : 2 ≤ r) {H : Finset (Finset (Fin n))}
    (hUnif : H.IsUniform r) (hdep : ∀ e ∈ H, (dep H e).card ≤ d)
    (hlll : 4 * d ≤ 2 ^ (r - 1)) :
    ∀ S : Finset (Finset (Fin n)), S ⊆ H →
      0 < (avoid n S).card ∧
        ∀ e ∈ H, e ∉ S → 2 ^ (r - 1) * (bad n e ∩ avoid n S).card ≤ 2 * (avoid n S).card := by
  set M : ℕ := 2 ^ (r - 1)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  intro S
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro hSH
    have hpos : 0 < (avoid n S).card := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
      · rw [card_avoid_empty]
        positivity
      · let S' : Finset (Finset (Fin n)) := S.erase e₀
        have hS'_sub : S' ⊆ H := (Finset.erase_subset e₀ S).trans hSH
        have hS'_lt : S'.card < k := by
          rw [← hk]
          exact Finset.card_erase_lt_of_mem he₀
        obtain ⟨hA', hB'⟩ := ih S'.card hS'_lt S' rfl hS'_sub
        have hsplit := card_avoid_erase he₀
        by_cases hr3 : 3 ≤ r
        · have hM4 : 4 ≤ M := by
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hb := hB' e₀ (hSH he₀) (Finset.notMem_erase e₀ S)
          have h4b : 4 * (bad n e₀ ∩ avoid n S').card ≤ 2 * (avoid n S').card :=
            (Nat.mul_le_mul_right _ hM4).trans hb
          dsimp only [S'] at hsplit hA' h4b
          omega
        · have hr2 : r = 2 := by omega
          have hM2 : M = 2 := by simp [M, hr2]
          have hd0 : d = 0 := by omega
          have hdisj : ∀ f ∈ S', Disjoint e₀ f := by
            intro f hf
            by_contra hnd
            have hfdep : f ∈ dep H e₀ :=
              Finset.mem_filter.mpr ⟨hS'_sub hf, (Finset.mem_erase.mp hf).1, hnd⟩
            have hle0 := (Finset.card_pos.mpr ⟨f, hfdep⟩).trans_le (hdep e₀ (hSH he₀))
            omega
          have hind := pow_mul_card_bad_inter_avoid (by omega) (hUnif e₀ (hSH he₀)) hdisj
          rw [hr2] at hind
          dsimp only [S'] at hsplit hA' hind
          omega
    refine ⟨hpos, fun e heH heS => ?_⟩
    let S₁ : Finset (Finset (Fin n)) := S ∩ dep H e
    let S₂ : Finset (Finset (Fin n)) := S \ S₁
    have hS₂_disj : ∀ f ∈ S₂, Disjoint e f := by
      intro f hf
      obtain ⟨hfS, hfnot⟩ := Finset.mem_sdiff.mp hf
      by_contra hnd
      have hne : f ≠ e := fun h => heS (h ▸ hfS)
      have hfdep : f ∈ dep H e := Finset.mem_filter.mpr ⟨hSH hfS, hne, hnd⟩
      exact hfnot (Finset.mem_inter.mpr ⟨hfS, hfdep⟩)
    have hind : M * (bad n e ∩ avoid n S₂).card = (avoid n S₂).card :=
      pow_mul_card_bad_inter_avoid (by omega) (hUnif e heH) hS₂_disj
    have hmono : (bad n e ∩ avoid n S).card ≤ (bad n e ∩ avoid n S₂).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left (avoid_anti Finset.sdiff_subset))
    have hnum : M * (bad n e ∩ avoid n S).card ≤ (avoid n S₂).card := by
      calc
        M * (bad n e ∩ avoid n S).card ≤ M * (bad n e ∩ avoid n S₂).card :=
          Nat.mul_le_mul_left M hmono
        _ = (avoid n S₂).card := hind
    rcases S₁.eq_empty_or_nonempty with hS₁_empty | hS₁_ne
    · have hS₂_eq : S₂ = S := by simp [S₂, hS₁_empty]
      rw [hS₂_eq] at hnum
      omega
    · have hS₂_lt : S₂.card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨Finset.sdiff_subset, ?_⟩
        intro hsub
        obtain ⟨f, hf⟩ := hS₁_ne
        have hfS : f ∈ S := (Finset.mem_inter.mp hf).1
        exact (Finset.mem_sdiff.mp (hsub hfS)).2 hf
      have hS₂_sub : S₂ ⊆ H := Finset.sdiff_subset.trans hSH
      obtain ⟨_, hB₂⟩ := ih S₂.card hS₂_lt S₂ rfl hS₂_sub
      have hS₁_card : S₁.card ≤ d :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hdep e heH)
      have hunion := card_avoid_sdiff_le S S₁
      have hmul :
          M * (avoid n S₂).card ≤
            M * (avoid n S).card + ∑ f ∈ S₁, M * (bad n f ∩ avoid n S₂).card := by
        calc
          M * (avoid n S₂).card
              ≤ M * ((avoid n S).card + ∑ f ∈ S₁, (bad n f ∩ avoid n S₂).card) :=
                Nat.mul_le_mul_left M hunion
          _ = M * (avoid n S).card + ∑ f ∈ S₁, M * (bad n f ∩ avoid n S₂).card := by
                rw [mul_add, Finset.mul_sum]
      have hsum :
          ∑ f ∈ S₁, M * (bad n f ∩ avoid n S₂).card ≤ 2 * d * (avoid n S₂).card := by
        calc
          ∑ f ∈ S₁, M * (bad n f ∩ avoid n S₂).card
              ≤ ∑ _f ∈ S₁, 2 * (avoid n S₂).card := by
                refine Finset.sum_le_sum fun f hf => ?_
                have hfS : f ∈ S := (Finset.mem_inter.mp hf).1
                have hfnot : f ∉ S₂ := fun h => (Finset.mem_sdiff.mp h).2 hf
                exact hB₂ f (hSH hfS) hfnot
          _ = S₁.card * (2 * (avoid n S₂).card) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ d * (2 * (avoid n S₂).card) := Nat.mul_le_mul_right _ hS₁_card
          _ = 2 * d * (avoid n S₂).card := by ring
      have h2mul :
          2 * (M * (avoid n S₂).card) ≤
            2 * (M * (avoid n S).card) + M * (avoid n S₂).card := by
        calc
          2 * (M * (avoid n S₂).card)
              ≤ 2 * (M * (avoid n S).card + 2 * d * (avoid n S₂).card) :=
                Nat.mul_le_mul_left 2 (hmul.trans (Nat.add_le_add_left hsum _))
          _ = 2 * (M * (avoid n S).card) + (4 * d) * (avoid n S₂).card := by ring
          _ ≤ 2 * (M * (avoid n S).card) + M * (avoid n S₂).card :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hlll) _
      have hcancel : M * (avoid n S₂).card ≤ M * (2 * (avoid n S).card) := by
        have h1 : M * (avoid n S₂).card ≤ 2 * (M * (avoid n S).card) := by omega
        linarith
      have hden : (avoid n S₂).card ≤ 2 * (avoid n S).card :=
        Nat.le_of_mul_le_mul_left hcancel hM_pos
      exact hnum.trans hden

private lemma hypergraphColorable_two_of_avoid_pos {n : ℕ} {H : Finset (Finset (Fin n))}
    (hpos : 0 < (avoid n H).card) : H.HypergraphColorable 2 := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  let col : Fin n → Fin 2 := fun v => if c v then 1 else 0
  refine ⟨col, fun e he => ?_⟩
  have hnbad : c ∉ bad n e := (mem_avoid.mp hc) e he
  rw [mem_bad] at hnbad
  push_neg at hnbad
  obtain ⟨x, hx, y, hy, hne⟩ := hnbad
  refine ⟨x, hx, y, hy, ?_⟩
  dsimp only [col]
  cases hcx : c x <;> cases hcy : c y <;> simp_all

private lemma nat_bound_11_10 : ∀ r : ℕ, 7 ≤ r → 4 * r * 11 ^ r ≤ 2 ^ (r - 1) * 10 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    have hstep : (k + 1) * 11 ≤ 20 * k := by omega
    calc
      4 * (k + 1) * 11 ^ (k + 1)
          = 4 * ((k + 1) * 11) * 11 ^ k := by ring
      _ ≤ 4 * (20 * k) * 11 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hstep)
      _ = 20 * (4 * k * 11 ^ k) := by ring
      _ ≤ 20 * (2 ^ (k - 1) * 10 ^ k) := Nat.mul_le_mul_left 20 ih
      _ = 2 ^ ((k - 1) + 1) * 10 ^ (k + 1) := by ring
      _ = 2 ^ (k + 1 - 1) * 10 ^ (k + 1) := by rw [hsub]

private lemma real_bound_of_gt {r D : ℕ} (hr : 2 ≤ r)
    (hgt : 2 ^ (r - 1) < 4 * (r * (D - 1))) :
    ((1 : ℝ) + 1 / 10) ^ r ≤ (D : ℝ) := by
  have h11 : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
  rw [h11]
  by_cases hr7 : 7 ≤ r
  · have hnat : 4 * r * 11 ^ r ≤ 4 * r * (D * 10 ^ r) := by
      calc
        4 * r * 11 ^ r ≤ 2 ^ (r - 1) * 10 ^ r := nat_bound_11_10 r hr7
        _ ≤ (4 * (r * (D - 1))) * 10 ^ r := Nat.mul_le_mul_right _ (Nat.le_of_lt hgt)
        _ ≤ (4 * (r * D)) * 10 ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left r (Nat.sub_le D 1)))
        _ = 4 * r * (D * 10 ^ r) := by ring
    have h11_le : 11 ^ r ≤ D * 10 ^ r :=
      Nat.le_of_mul_le_mul_left hnat (by omega)
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast h11_le
  · have hD2 : 2 ≤ D := by
      have hpow_pos : 0 < 2 ^ (r - 1) := by positivity
      have hD1 : 1 ≤ D - 1 := by
        by_contra h0
        have : D - 1 = 0 := by omega
        rw [this, mul_zero, mul_zero] at hgt
        omega
      omega
    have hD2_real : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
    have hpow_le : (11 / 10 : ℝ) ^ r ≤ 2 := by
      interval_cases r <;> norm_num
    exact hpow_le.trans hD2_real

theorem erdos_833 :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      H.IsUniform r → H.HasHypergraphChromaticNumber 3 →
        ∃ v : Fin n, (1 + c) ^ r ≤ (H.hypergraphDegree v : ℝ) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro r hr n H hUnif hchrom
  have hnot2 : ¬ H.HypergraphColorable 2 := hchrom.2 2 (by omega)
  have hH_ne : H.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hnot2
    refine ⟨fun _ => 0, fun e he => ?_⟩
    rw [hempty] at he
    exact absurd he (Finset.notMem_empty e)
  obtain ⟨e₀, he₀⟩ := hH_ne
  have hv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [hUnif e₀ he₀]; omega : 0 < e₀.card)
    exact ⟨v₀, Finset.mem_univ v₀⟩
  obtain ⟨D, hD_eq⟩ : ∃ D : ℕ, D = Finset.univ.sup fun v : Fin n => H.hypergraphDegree v := ⟨_, rfl⟩
  obtain ⟨v, _, hv_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hv_ne (fun v : Fin n => H.hypergraphDegree v)
  have hdeg_le : ∀ w : Fin n, H.hypergraphDegree w ≤ D := fun w => by
    rw [hD_eq]
    exact Finset.le_sup (f := fun u : Fin n => H.hypergraphDegree u) (Finset.mem_univ w)
  have hgt : 2 ^ (r - 1) < 4 * (r * (D - 1)) := by
    by_contra hle
    rw [not_lt] at hle
    have hpos := (lll_avoid_pos hr hUnif (fun e he => card_dep_le hUnif hdeg_le he) hle H
      Finset.Subset.rfl).1
    exact hnot2 (hypergraphColorable_two_of_avoid_pos hpos)
  refine ⟨v, ?_⟩
  have hvD : H.hypergraphDegree v = D := by rw [hD_eq, ← hv_eq]
  rw [hvD]
  exact real_bound_of_gt hr hgt

end OpenProofs.Erdos833
