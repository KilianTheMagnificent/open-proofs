import FormalConjectures.Paper.PartitionParity

/-!
# `PartitionParity.kolberg`

Upstream: `PartitionParity.kolberg` (category research solved), `FormalConjectures/Paper/PartitionParity.lean` line 68.
Proof idea: Purely combinatorial proof of Kolberg's theorem (1959) via two involutions mod 2
(no power series or topology needed). First, on pairs `(d, q)` of a distinct-parts partition `d`
and an unrestricted partition `q` summing to `n ≥ 1`, moving the smallest overall part `m`
between `d` and `q` is a fixed-point-free involution, giving `∑_{k ≤ n} |D(k)| p(n - k) ≡ 0 (mod 2)`.
Second, Franklin's involution on `D(k)` (erasing `s` and `M - s + 1` and inserting `M + 1`, paired
with erasing `M` and inserting `M - t` and `t`) has a unique fixed point `{t, ..., 2t - 1}` when
`k = t(3t - 1)/2` (`t ≥ 1`) or `{t + 1, ..., 2t}` when `k = t(3t + 1)/2` (`t ≥ 1`), and none
otherwise, yielding Euler's pentagonal recurrence mod 2: `∑_{ω ≤ n} p(n - ω) ≡ 0 (mod 2)`.
For infinitely many odd values: if `a` is the largest index with `p(a)` odd, setting
`n = a + P(a + 1)` leaves `p(a)` as the sole odd term. For infinitely many even values: if `p(m)`
is odd for all `m > a`, setting `n = Q(a + 1) + a + 1` yields a sum of `2(a + 1) + 1` odd terms.
-/

open Nat Real Filter Topology Asymptotics Polynomial
open PartitionParity

namespace OpenProofs.PartitionParity

section Aux

private lemma kp_card_mod2_eq_fixed {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) :
    S.card % 2 = (S.filter (fun x => f x = x)).card % 2 := by
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hall : ∀ x ∈ S, f x = x
    · rw [Finset.filter_true_of_mem hall, hN]
    · push Not at hall
      obtain ⟨x, hxS, hfx_ne⟩ := hall
      have hfxS : f x ∈ S := hmem x hxS
      let S' : Finset α := (S.erase x).erase (f x)
      have hfx_in : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfxS⟩
      have hcard' : S.card = S'.card + 2 := by
        have h1 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
        have h2 : S'.card = (S.erase x).card - 1 := Finset.card_erase_of_mem hfx_in
        have hpos1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
        have hpos2 : 1 ≤ (S.erase x).card := Finset.card_pos.mpr ⟨f x, hfx_in⟩
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hmem y hy.2.2⟩
        · intro hfy; apply hy.2.1
          have := congrArg f hfy; rwa [hinv y hy.2.2, hinv x hxS] at this
        · intro hfy; apply hy.1
          have := congrArg f hfy; rwa [hinv y hy.2.2] at this
      have hinv' : ∀ y ∈ S', f (f y) = y := fun y hy =>
        hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hfilt : S'.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
        ext y
        simp only [Finset.mem_filter, S', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hyS⟩, hfy⟩; exact ⟨hyS, hfy⟩
        · rintro ⟨hyS, hfy⟩
          refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
          · rintro rfl; rw [hinv x hxS] at hfy; exact hfx_ne hfy.symm
          · rintro rfl; exact hfx_ne hfy
      have hih := ih S'.card (by omega) S' hmem' hinv' rfl
      rw [hfilt] at hih
      omega

private def kpDist (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 k).powerset.filter (fun d => d.sum id = k)

private lemma kp_mem_dist {k : ℕ} {d : Finset ℕ} :
    d ∈ kpDist k ↔ (∀ x ∈ d, 1 ≤ x) ∧ d.sum id = k := by
  simp only [kpDist, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨hsub, hsum⟩; exact ⟨fun x hx => (hsub hx).1, hsum⟩
  · rintro ⟨hpos, hsum⟩
    refine ⟨fun x hx => ⟨hpos x hx, ?_⟩, hsum⟩
    rw [← hsum]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

private lemma kp_conv_even {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), (kpDist k).card * partitionNumber (n - k)) % 2 = 0 := by
  let T : Finset (Σ k : ℕ, Finset ℕ × Nat.Partition (n - k)) :=
    (Finset.range (n + 1)).sigma fun k =>
      kpDist k ×ˢ (Finset.univ : Finset (Nat.Partition (n - k)))
  let emb : (Σ k : ℕ, Finset ℕ × Nat.Partition (n - k)) → Finset ℕ × Multiset ℕ :=
    fun ⟨_, d, q⟩ => (d, q.parts)
  have hinj : Set.InjOn emb (T : Set _) := by
    rintro ⟨k₁, d₁, q₁⟩ h₁ ⟨k₂, d₂, q₂⟩ h₂ heq
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_univ, and_true, kp_mem_dist] at h₁ h₂
    have hd : d₁ = d₂ := congrArg Prod.fst heq
    have hq : q₁.parts = q₂.parts := congrArg Prod.snd heq
    have hk : k₁ = k₂ := by rw [← h₁.2.2, ← h₂.2.2, hd]
    subst hk; subst hd
    exact congrArg (fun q => (⟨k₁, d₁, q⟩ : Σ k : ℕ, Finset ℕ × Nat.Partition (n - k)))
      (Nat.Partition.ext hq)
  let S : Finset (Finset ℕ × Multiset ℕ) := T.image emb
  have hScard : S.card = ∑ k ∈ Finset.range (n + 1), (kpDist k).card * partitionNumber (n - k) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_product, Finset.card_univ, partitionNumber]
  have hmemS : ∀ p : Finset ℕ × Multiset ℕ,
      p ∈ S ↔ (∀ a ∈ p.1, 1 ≤ a) ∧ (∀ a ∈ p.2, 1 ≤ a) ∧ p.1.sum id + p.2.sum = n := by
    intro ⟨d, q⟩
    simp only [S, Finset.mem_image, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_univ, and_true, kp_mem_dist, emb, Prod.mk.injEq, Sigma.exists]
    constructor
    · rintro ⟨k, ⟨d', q'⟩, ⟨hk, hpos, hsum⟩, rfl, rfl⟩
      exact ⟨hpos, fun a ha => q'.parts_pos ha, by rw [hsum, q'.parts_sum]; omega⟩
    · rintro ⟨hd, hq, hsum⟩
      let k := d.sum id
      refine ⟨k, (d, ⟨q, fun {_} ha => hq _ ha, by omega⟩), ⟨by omega, hd, rfl⟩, rfl, rfl⟩
  let U : Finset ℕ × Multiset ℕ → Finset ℕ := fun p => p.1 ∪ p.2.toFinset
  let τ : Finset ℕ × Multiset ℕ → Finset ℕ × Multiset ℕ := fun p =>
    if h : (U p).Nonempty then
      let m := (U p).min' h
      if m ∈ p.1 then (p.1.erase m, m ::ₘ p.2) else (insert m p.1, p.2.erase m)
    else p
  have hUne : ∀ p ∈ S, (U p).Nonempty := by
    rintro ⟨d, q⟩ hp
    obtain ⟨_, _, hsum⟩ := (hmemS _).mp hp
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨hd0, hq0'⟩ := Finset.union_eq_empty.mp hemp
    have hq0 : q = 0 := Multiset.toFinset_eq_empty.mp hq0'
    rw [hd0, hq0] at hsum; simp at hsum; omega
  have hmin_eq : ∀ (p : Finset ℕ × Multiset ℕ) (hp : (U p).Nonempty),
      ∃ hp' : (U (τ p)).Nonempty, (U (τ p)).min' hp' = (U p).min' hp := by
    rintro ⟨d, q⟩ hp
    set m := (U (d, q)).min' hp
    have hm_mem : m ∈ U (d, q) := Finset.min'_mem _ hp
    have hm_le : ∀ a ∈ U (d, q), m ≤ a := fun a ha => Finset.min'_le _ a ha
    by_cases hmd : m ∈ d
    · have hτ : τ (d, q) = (d.erase m, m ::ₘ q) := by simp only [τ, dif_pos hp, m, if_pos hmd]
      have hm' : m ∈ U (τ (d, q)) := by
        rw [hτ]; exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _))
      refine ⟨⟨m, hm'⟩, le_antisymm (Finset.min'_le _ m hm') (Finset.le_min' _ _ m fun a ha => ?_)⟩
      rw [hτ] at ha
      rcases Finset.mem_union.mp ha with had | haq
      · exact hm_le a (Finset.mem_union_left _ (Finset.erase_subset _ _ had))
      · rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp haq) with rfl | haq'
        · exact le_rfl
        · exact hm_le a (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr haq'))
    · have hτ : τ (d, q) = (insert m d, q.erase m) := by simp only [τ, dif_pos hp, m, if_neg hmd]
      have hm' : m ∈ U (τ (d, q)) := by
        rw [hτ]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      refine ⟨⟨m, hm'⟩, le_antisymm (Finset.min'_le _ m hm') (Finset.le_min' _ _ m fun a ha => ?_)⟩
      rw [hτ] at ha
      rcases Finset.mem_union.mp ha with had | haq
      · rcases Finset.mem_insert.mp had with rfl | had'
        · exact le_rfl
        · exact hm_le a (Finset.mem_union_left _ had')
      · exact hm_le a (Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr (Multiset.erase_subset _ _ (Multiset.mem_toFinset.mp haq))))
  have hτ_mem : ∀ p ∈ S, τ p ∈ S := by
    intro p hp
    rcases p with ⟨d, q⟩
    obtain ⟨hd, hq, hsum⟩ := (hmemS _).mp hp
    have hU := hUne _ hp
    set m := (U (d, q)).min' hU
    have hm_pos : 1 ≤ m := by
      rcases Finset.mem_union.mp (Finset.min'_mem _ hU) with h1 | h2
      · exact hd m h1
      · exact hq m (Multiset.mem_toFinset.mp h2)
    rw [hmemS]
    by_cases hmd : m ∈ d
    · simp only [τ, dif_pos hU, m, if_pos hmd]
      refine ⟨fun a ha => hd a (Finset.erase_subset _ _ ha), fun a ha => ?_, ?_⟩
      · rcases Multiset.mem_cons.mp ha with rfl | ha'
        · exact hm_pos
        · exact hq a ha'
      · have hs : ∑ x ∈ d.erase m, x + m = ∑ x ∈ d, x := by
          simpa using Finset.sum_erase_add d id hmd
        have hsum' : ∑ x ∈ d, x + q.sum = n := hsum
        change ∑ x ∈ d.erase m, x + (m ::ₘ q).sum = n
        rw [Multiset.sum_cons]; omega
    · have hmq : m ∈ q :=
        Multiset.mem_toFinset.mp ((Finset.mem_union.mp (Finset.min'_mem _ hU)).resolve_left hmd)
      simp only [τ, dif_pos hU, m, if_neg hmd]
      refine ⟨fun a ha => ?_, fun a ha => hq a (Multiset.erase_subset _ _ ha), ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hm_pos
        · exact hd a ha'
      · have hs : m + (q.erase m).sum = q.sum := by
          simpa [Multiset.sum_cons] using congrArg Multiset.sum (Multiset.cons_erase hmq)
        have hsum' : ∑ x ∈ d, x + q.sum = n := hsum
        change ∑ x ∈ insert m d, x + (q.erase m).sum = n
        rw [Finset.sum_insert hmd]; omega
  have hτ_inv : ∀ p ∈ S, τ (τ p) = p := by
    intro p hp
    have hU := hUne p hp
    obtain ⟨hU', hmeq⟩ := hmin_eq p hU
    rcases p with ⟨d, q⟩
    set m := (U (d, q)).min' hU
    by_cases hmd : m ∈ d
    · have h1 : τ (d, q) = (d.erase m, m ::ₘ q) := by simp only [τ, dif_pos hU, m, if_pos hmd]
      have h2 : τ (τ (d, q)) =
          if m ∈ (τ (d, q)).1 then ((τ (d, q)).1.erase m, m ::ₘ (τ (d, q)).2)
          else (insert m (τ (d, q)).1, (τ (d, q)).2.erase m) := by
        simp only [τ, dif_pos hU', hmeq, m]
      rw [h2, h1, if_neg (Finset.notMem_erase m d), Finset.insert_erase hmd,
        Multiset.erase_cons_head]
    · have hmq : m ∈ q :=
        Multiset.mem_toFinset.mp ((Finset.mem_union.mp (Finset.min'_mem _ hU)).resolve_left hmd)
      have h1 : τ (d, q) = (insert m d, q.erase m) := by simp only [τ, dif_pos hU, m, if_neg hmd]
      have h2 : τ (τ (d, q)) =
          if m ∈ (τ (d, q)).1 then ((τ (d, q)).1.erase m, m ::ₘ (τ (d, q)).2)
          else (insert m (τ (d, q)).1, (τ (d, q)).2.erase m) := by
        simp only [τ, dif_pos hU', hmeq, m]
      rw [h2, h1, if_pos (Finset.mem_insert_self m d), Finset.erase_insert hmd,
        Multiset.cons_erase hmq]
  have hτ_ne : ∀ p ∈ S, τ p ≠ p := by
    intro p hp heq
    have hU := hUne p hp
    rcases p with ⟨d, q⟩
    set m := (U (d, q)).min' hU
    by_cases hmd : m ∈ d
    · have h1 : (τ (d, q)).1 = d.erase m := by simp only [τ, dif_pos hU, m, if_pos hmd]
      have : m ∈ d.erase m := by rw [← h1, congrArg Prod.fst heq]; exact hmd
      exact Finset.notMem_erase m d this
    · have h1 : (τ (d, q)).1 = insert m d := by simp only [τ, dif_pos hU, m, if_neg hmd]
      have hfst : (τ (d, q)).1 = d := congrArg Prod.fst heq
      have : m ∈ d := by rw [← hfst, h1]; exact Finset.mem_insert_self m d
      exact hmd this
  rw [← hScard, kp_card_mod2_eq_fixed S τ hτ_mem hτ_inv]
  rw [Finset.filter_false_of_mem hτ_ne, Finset.card_empty]

private def kpP (t : ℕ) : ℕ := t * (3 * t - 1) / 2
private def kpQ (t : ℕ) : ℕ := t * (3 * t + 1) / 2

private lemma kp_two_mul_P (t : ℕ) : 2 * kpP t = t * (3 * t - 1) := by
  unfold kpP
  have hdvd : 2 ∣ t * (3 * t - 1) := by
    rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (3 * (r + r) - 1), by ring⟩
    · refine ⟨(2 * r + 1) * (3 * r + 1), ?_⟩
      have : 3 * (2 * r + 1) - 1 = 2 * (3 * r + 1) := by omega
      rw [this]; ring
  exact Nat.mul_div_cancel' hdvd

private lemma kp_two_mul_Q (t : ℕ) : 2 * kpQ t = t * (3 * t + 1) := by
  unfold kpQ
  have hdvd : 2 ∣ t * (3 * t + 1) := by
    rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (3 * (r + r) + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
  exact Nat.mul_div_cancel' hdvd

private lemma kpQ_eq_kpP_add (t : ℕ) (ht : 1 ≤ t) : kpQ t = kpP t + t := by
  have h1 := kp_two_mul_P t
  have h2 := kp_two_mul_Q t
  have h3 : t * (3 * t - 1) + 2 * t = t * (3 * t + 1) := by
    zify [show 1 ≤ 3 * t by omega]; ring
  omega

private lemma kpP_succ_eq_kpQ_add (t : ℕ) : kpP (t + 1) = kpQ t + (2 * t + 1) := by
  have h1 := kp_two_mul_P (t + 1)
  have h2 := kp_two_mul_Q t
  have h3 : (t + 1) * (3 * (t + 1) - 1) = t * (3 * t + 1) + 2 * (2 * t + 1) := by
    have : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
    rw [this]; ring
  omega

private lemma kpP_strictMono : StrictMono kpP :=
  strictMono_nat_of_lt_succ fun t => by
    rw [kpP_succ_eq_kpQ_add]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [kpP, kpQ]
    · rw [kpQ_eq_kpP_add t ht]; omega

private lemma kpQ_strictMono : StrictMono kpQ :=
  strictMono_nat_of_lt_succ fun t => by
    rw [kpQ_eq_kpP_add (t + 1) (by omega), kpP_succ_eq_kpQ_add]; omega

private lemma kpP_ne_kpQ (s t : ℕ) (ht : 1 ≤ t) : kpP s ≠ kpQ t := by
  rcases le_or_gt s t with hle | hgt
  · have h1 : kpP s ≤ kpP t := kpP_strictMono.monotone hle
    rw [kpQ_eq_kpP_add t ht]; omega
  · have h1 : kpP (t + 1) ≤ kpP s := kpP_strictMono.monotone hgt
    rw [kpP_succ_eq_kpQ_add] at h1; omega

private lemma kp_sum_Icc_P (t : ℕ) (ht : 1 ≤ t) :
    (Finset.Icc t (2 * t - 1)).sum id = kpP t := by
  induction t with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have heq : Finset.Icc (k + 1) (2 * (k + 1) - 1) =
          insert (2 * k + 1) (insert (2 * k) ((Finset.Icc k (2 * k - 1)).erase k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase]; omega
      have h1 : 2 * k + 1 ∉ insert (2 * k) ((Finset.Icc k (2 * k - 1)).erase k) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega
      have h2 : 2 * k ∉ (Finset.Icc k (2 * k - 1)).erase k := by
        simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      have hk_in : k ∈ Finset.Icc k (2 * k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [heq, Finset.sum_insert h1, Finset.sum_insert h2]
      have hs := Finset.sum_erase_add (Finset.Icc k (2 * k - 1)) id hk_in
      rw [ih hk] at hs
      have hstep : kpP (k + 1) = kpP k + 3 * k + 1 := by
        rw [kpP_succ_eq_kpQ_add, kpQ_eq_kpP_add k hk]; omega
      dsimp only [id] at hs ⊢; omega

private lemma kp_sum_Icc_Q (t : ℕ) (ht : 1 ≤ t) :
    (Finset.Icc (t + 1) (2 * t)).sum id = kpQ t := by
  have heq : Finset.Icc (t + 1) (2 * t) = insert (2 * t) ((Finset.Icc t (2 * t - 1)).erase t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase]; omega
  have h1 : 2 * t ∉ (Finset.Icc t (2 * t - 1)).erase t := by
    simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have ht_in : t ∈ Finset.Icc t (2 * t - 1) := by simp only [Finset.mem_Icc]; omega
  rw [heq, Finset.sum_insert h1]
  have hs := Finset.sum_erase_add (Finset.Icc t (2 * t - 1)) id ht_in
  rw [kp_sum_Icc_P t ht] at hs
  rw [kpQ_eq_kpP_add t ht]; dsimp only [id] at hs ⊢; omega

private def kpIsPent (k : ℕ) : Prop :=
  (∃ t : ℕ, k = kpP t) ∨ (∃ t : ℕ, 1 ≤ t ∧ k = kpQ t)

private def kpTop (d : Finset ℕ) (M : ℕ) : ℕ :=
  Nat.find (⟨M, Or.inl rfl⟩ : ∃ r, r = M ∨ M - r ∉ d)

private lemma kpTop_spec {d : Finset ℕ} {M : ℕ} (h0 : 0 ∉ d) (hM : M ∈ d) :
    1 ≤ kpTop d M ∧ kpTop d M ≤ M ∧ (∀ i < kpTop d M, M - i ∈ d) ∧ M - kpTop d M ∉ d := by
  have hsp : kpTop d M = M ∨ M - kpTop d M ∉ d :=
    Nat.find_spec (⟨M, Or.inl rfl⟩ : ∃ r, r = M ∨ M - r ∉ d)
  have hle : kpTop d M ≤ M := Nat.find_min' _ (Or.inl rfl)
  have hpos : 1 ≤ kpTop d M := by
    by_contra hlt
    have hz : kpTop d M = 0 := by omega
    rw [hz] at hsp
    rcases hsp with rfl | hnot
    · exact h0 hM
    · exact hnot (by simpa using hM)
  have hmem : ∀ i < kpTop d M, M - i ∈ d := fun i hi => by
    have hn := Nat.find_min (⟨M, Or.inl rfl⟩ : ∃ r, r = M ∨ M - r ∉ d) hi
    push Not at hn; exact hn.2
  have hnot : M - kpTop d M ∉ d := by
    rcases hsp with heq | hn
    · rw [heq, Nat.sub_self]; exact h0
    · exact hn
  exact ⟨hpos, hle, hmem, hnot⟩

private lemma kpTop_eq {d : Finset ℕ} {M r : ℕ} (h0 : 0 ∉ d) (hM : M ∈ d)
    (hmem : ∀ i < r, M - i ∈ d) (hnot : M - r ∉ d) : kpTop d M = r := by
  have hle : kpTop d M ≤ r := Nat.find_min' _ (Or.inr hnot)
  have hge : r ≤ kpTop d M := by
    by_contra hlt
    exact (kpTop_spec h0 hM).2.2.2 (hmem (kpTop d M) (by omega))
  omega

private lemma kp_Icc_sub {d : Finset ℕ} (hne : d.Nonempty) (hpos : ∀ x ∈ d, 1 ≤ x) :
    Finset.Icc (d.max' hne - kpTop d (d.max' hne) + 1) (d.max' hne) ⊆ d := by
  have h0 : 0 ∉ d := fun h => by have := hpos 0 h; omega
  obtain ⟨ht1, htM, htmem, _⟩ := kpTop_spec h0 (Finset.max'_mem d hne)
  intro x hx
  simp only [Finset.mem_Icc] at hx
  have h1 := htmem (d.max' hne - x) (by omega)
  rwa [show d.max' hne - (d.max' hne - x) = x by omega] at h1

private lemma kp_eq_Icc_of_card {d : Finset ℕ} (hne : d.Nonempty) (hpos : ∀ x ∈ d, 1 ≤ x)
    (hcard : d.card = kpTop d (d.max' hne)) :
    d = Finset.Icc (d.max' hne - kpTop d (d.max' hne) + 1) (d.max' hne) := by
  have h0 : 0 ∉ d := fun h => by have := hpos 0 h; omega
  obtain ⟨ht1, htM, _, _⟩ := kpTop_spec h0 (Finset.max'_mem d hne)
  refine (Finset.eq_of_subset_of_card_le (kp_Icc_sub hne hpos) ?_).symm
  rw [Nat.card_Icc]; omega

private def kpFrank (d : Finset ℕ) : Finset ℕ :=
  if h : d.Nonempty then
    let s := d.min' h
    let M := d.max' h
    let t := kpTop d M
    if s ≤ t then
      if d.card = t ∧ s = t then d
      else insert (M + 1) ((d.erase s).erase (M - s + 1))
    else
      if d.card = t ∧ s = t + 1 then d
      else insert t (insert (M - t) (d.erase M))
  else d

private lemma kp_moveA {d : Finset ℕ} (hne : d.Nonempty) (hpos : ∀ x ∈ d, 1 ≤ x)
    (hle : d.min' hne ≤ kpTop d (d.max' hne))
    (hnfix : ¬ (d.card = kpTop d (d.max' hne) ∧ d.min' hne = kpTop d (d.max' hne))) :
    (∀ x ∈ kpFrank d, 1 ≤ x) ∧ (kpFrank d).sum id = d.sum id ∧
      kpFrank (kpFrank d) = d ∧ kpFrank d ≠ d := by
  set s := d.min' hne
  set M := d.max' hne
  set t := kpTop d M
  have h0 : 0 ∉ d := fun h => by have := hpos 0 h; omega
  have hs_mem : s ∈ d := Finset.min'_mem d hne
  have hM_mem : M ∈ d := Finset.max'_mem d hne
  have hs1 : 1 ≤ s := hpos s hs_mem
  obtain ⟨ht1, htM, htmem, htnot⟩ := kpTop_spec h0 hM_mem
  have hsub := kp_Icc_sub hne hpos
  have htle_card : t ≤ d.card := by
    have hsub' : Finset.Icc (M - t + 1) M ⊆ d := hsub
    have := Finset.card_le_card hsub'; rw [Nat.card_Icc] at this; omega
  have hs_lt : s < M - s + 1 := by
    by_cases hc : d.card = t
    · have hdI := kp_eq_Icc_of_card hne hpos hc
      have h1 : M - t + 1 ≤ s := by
        have : s ∈ Finset.Icc (M - t + 1) M := hdI ▸ hs_mem
        exact (Finset.mem_Icc.mp this).1
      have h2 : s ≤ M - t + 1 := Finset.min'_le d _ (hdI.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hst : s < t := by omega
      omega
    · have hnsub : ¬ d ⊆ Finset.Icc (M - t + 1) M := fun hs' => by
        have := Finset.card_le_card hs'; rw [Nat.card_Icc] at this; omega
      rw [Finset.not_subset] at hnsub
      obtain ⟨x, hx, hxnot⟩ := hnsub
      have hxM : x ≤ M := Finset.le_max' d x hx
      have hsx : s ≤ x := Finset.min'_le d x hx
      have hxlt : x < M - t + 1 := by
        simp only [Finset.mem_Icc] at hxnot; omega
      have hxne : x ≠ M - t := fun he => htnot (he ▸ hx)
      omega
  have hMs_in_d : M - s + 1 ∈ d := by
    have h1 := htmem (s - 1) (by omega)
    rwa [show M - (s - 1) = M - s + 1 by omega] at h1
  have hMs_in : M - s + 1 ∈ d.erase s := Finset.mem_erase.mpr ⟨by omega, hMs_in_d⟩
  have hM1_not : M + 1 ∉ (d.erase s).erase (M - s + 1) := fun h => by
    have := Finset.le_max' d (M + 1) (Finset.erase_subset _ _ (Finset.erase_subset _ _ h)); omega
  let d' : Finset ℕ := insert (M + 1) ((d.erase s).erase (M - s + 1))
  have hfd : kpFrank d = d' := by
    simp only [kpFrank, dif_pos hne, s, M, t, if_pos hle, if_neg hnfix, d']
  rw [hfd]
  have hne' : d'.Nonempty := ⟨M + 1, Finset.mem_insert_self _ _⟩
  have hpos' : ∀ x ∈ d', 1 ≤ x := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · omega
    · exact hpos x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx'))
  have h0' : 0 ∉ d' := fun h => by have := hpos' 0 h; omega
  have hsum' : d'.sum id = d.sum id := by
    rw [show d' = insert (M + 1) ((d.erase s).erase (M - s + 1)) from rfl,
      Finset.sum_insert hM1_not]
    have h1 := Finset.sum_erase_add d id hs_mem
    have h2 := Finset.sum_erase_add (d.erase s) id hMs_in
    dsimp only [id] at h1 h2
    change (M + 1) + ∑ x ∈ (d.erase s).erase (M - s + 1), x = ∑ x ∈ d, x
    omega
  have hcard' : d'.card = d.card - 1 := by
    have h2 : 1 ≤ (d.erase s).card := Finset.card_pos.mpr ⟨M - s + 1, hMs_in⟩
    have h1 : (d.erase s).card = d.card - 1 := Finset.card_erase_of_mem hs_mem
    rw [show d' = insert (M + 1) ((d.erase s).erase (M - s + 1)) from rfl,
      Finset.card_insert_of_notMem hM1_not, Finset.card_erase_of_mem hMs_in]
    omega
  have hmax' : d'.max' hne' = M + 1 :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · have := Finset.le_max' d x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx')); omega)
      (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  have htop' : kpTop d' (M + 1) = s := by
    refine kpTop_eq h0' (Finset.mem_insert_self _ _) (fun i hi => ?_) ?_
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨by omega, by omega, ?_⟩
        have h1 := htmem (i - 1) (by omega)
        rwa [show M - (i - 1) = M + 1 - i by omega] at h1
    · rw [show M + 1 - s = M - s + 1 by omega]
      simp only [d', Finset.mem_insert, Finset.mem_erase]; omega
  have hmin_gt : s < d'.min' hne' := by
    have : ∀ x ∈ d', s + 1 ≤ x := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · omega
      · rw [Finset.mem_erase, Finset.mem_erase] at hx'
        have := Finset.min'_le d x hx'.2.2; omega
    have := Finset.le_min' d' hne' (s + 1) this; omega
  have hnfix' : ¬ (d'.card = s ∧ d'.min' hne' = s + 1) := by
    rintro ⟨hc', hm'⟩
    have hd'I := kp_eq_Icc_of_card hne' hpos' (by rw [hmax', htop']; exact hc')
    rw [hmax', htop'] at hd'I
    have hmem_min : d'.min' hne' ∈ Finset.Icc (M + 1 - s + 1) (M + 1) :=
      hd'I ▸ Finset.min'_mem d' hne'
    simp only [Finset.mem_Icc] at hmem_min; omega
  have hinv' : kpFrank d' = d := by
    simp only [kpFrank, dif_pos hne', hmax', htop', if_neg (by omega : ¬ d'.min' hne' ≤ s),
      if_neg hnfix']
    rw [show M + 1 - s = M - s + 1 by omega,
      show d'.erase (M + 1) = (d.erase s).erase (M - s + 1) from Finset.erase_insert hM1_not,
      Finset.insert_erase hMs_in, Finset.insert_erase hs_mem]
  have hne_d : d' ≠ d := fun h => by
    have := congrArg Finset.card h
    have hpos_c : 1 ≤ d.card := Finset.card_pos.mpr hne
    omega
  exact ⟨hpos', hsum', hinv', hne_d⟩

private lemma kp_moveB {d : Finset ℕ} (hne : d.Nonempty) (hpos : ∀ x ∈ d, 1 ≤ x)
    (hgt : kpTop d (d.max' hne) < d.min' hne)
    (hnfix : ¬ (d.card = kpTop d (d.max' hne) ∧ d.min' hne = kpTop d (d.max' hne) + 1)) :
    (∀ x ∈ kpFrank d, 1 ≤ x) ∧ (kpFrank d).sum id = d.sum id ∧
      kpFrank (kpFrank d) = d ∧ kpFrank d ≠ d := by
  set s := d.min' hne
  set M := d.max' hne
  set t := kpTop d M
  have h0 : 0 ∉ d := fun h => by have := hpos 0 h; omega
  have hM_mem : M ∈ d := Finset.max'_mem d hne
  obtain ⟨ht1, htM, htmem, htnot⟩ := kpTop_spec h0 hM_mem
  have hsub := kp_Icc_sub hne hpos
  have htle_card : t ≤ d.card := by
    have hsub' : Finset.Icc (M - t + 1) M ⊆ d := hsub
    have := Finset.card_le_card hsub'; rw [Nat.card_Icc] at this; omega
  have ht_lt : t < M - t := by
    by_contra hle
    have hbot : M - t + 1 ∈ d := by
      have h1 := htmem (t - 1) (by omega)
      rwa [show M - (t - 1) = M - t + 1 by omega] at h1
    have hs_le : s ≤ M - t + 1 := Finset.min'_le d _ hbot
    have hs_eq : s = t + 1 := by omega
    have hsub' : d ⊆ Finset.Icc (M - t + 1) M := fun x hx =>
      Finset.mem_Icc.mpr ⟨by have := Finset.min'_le d x hx; omega, Finset.le_max' d x hx⟩
    have hc_le : d.card ≤ t := by
      have := Finset.card_le_card hsub'; rw [Nat.card_Icc] at this; omega
    exact hnfix ⟨by omega, hs_eq⟩
  have hMt_not : M - t ∉ d.erase M := fun h => htnot (Finset.erase_subset _ _ h)
  have ht_not : t ∉ insert (M - t) (d.erase M) := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro (he | ⟨_, htd⟩)
    · omega
    · have := Finset.min'_le d t htd; omega
  let d' : Finset ℕ := insert t (insert (M - t) (d.erase M))
  have hfd : kpFrank d = d' := by
    simp only [kpFrank, dif_pos hne, s, M, t, if_neg (by omega : ¬ s ≤ t), if_neg hnfix, d']
  rw [hfd]
  have hne' : d'.Nonempty := ⟨t, Finset.mem_insert_self _ _⟩
  have hpos' : ∀ x ∈ d', 1 ≤ x := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · omega
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · omega
      · exact hpos x (Finset.erase_subset _ _ hx2)
  have h0' : 0 ∉ d' := fun h => by have := hpos' 0 h; omega
  have hsum' : d'.sum id = d.sum id := by
    rw [show d' = insert t (insert (M - t) (d.erase M)) from rfl,
      Finset.sum_insert ht_not, Finset.sum_insert hMt_not]
    have h1 := Finset.sum_erase_add d id hM_mem
    dsimp only [id] at h1
    change t + ((M - t) + ∑ x ∈ d.erase M, x) = ∑ x ∈ d, x
    omega
  have hcard' : d'.card = d.card + 1 := by
    have h1 : 1 ≤ d.card := Finset.card_pos.mpr hne
    rw [show d' = insert t (insert (M - t) (d.erase M)) from rfl,
      Finset.card_insert_of_notMem ht_not, Finset.card_insert_of_notMem hMt_not,
      Finset.card_erase_of_mem hM_mem]
    omega
  have hmin' : d'.min' hne' = t :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      (Finset.le_min' _ _ _ fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact le_rfl
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · omega
          · have := Finset.min'_le d x (Finset.erase_subset _ _ hx2); omega)
  have hM1_in : M - 1 ∈ d' := by
    by_cases ht1' : t = 1
    · rw [← ht1']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨by omega, htmem 1 (by omega)⟩
  have hmax' : d'.max' hne' = M - 1 :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · omega
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · omega
        · rw [Finset.mem_erase] at hx2
          have := Finset.le_max' d x hx2.2; omega)
      (Finset.le_max' _ _ hM1_in)
  have htop_ge : t ≤ kpTop d' (M - 1) := by
    by_contra hlt
    have hnot' := (kpTop_spec h0' hM1_in).2.2.2
    apply hnot'
    set r := kpTop d' (M - 1)
    by_cases hr : r = t - 1
    · rw [show M - 1 - r = M - t by omega]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
      refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
      have h1 := htmem (r + 1) (by omega)
      rwa [show M - (r + 1) = M - 1 - r by omega] at h1
  have hnfix' : ¬ (d'.card = kpTop d' (M - 1) ∧ t = kpTop d' (M - 1)) := by
    rintro ⟨hc', ht'⟩; omega
  have hinv' : kpFrank d' = d := by
    simp only [kpFrank, dif_pos hne', hmin', hmax', if_pos htop_ge, if_neg hnfix']
    rw [show M - 1 + 1 = M by omega, show M - 1 - t + 1 = M - t by omega,
      show d'.erase t = insert (M - t) (d.erase M) from Finset.erase_insert ht_not,
      Finset.erase_insert hMt_not, Finset.insert_erase hM_mem]
  have hne_d : d' ≠ d := fun h => by have := congrArg Finset.card h; omega
  exact ⟨hpos', hsum', hinv', hne_d⟩

private lemma kp_frank_Icc_P (t : ℕ) (ht : 1 ≤ t) :
    kpFrank (Finset.Icc t (2 * t - 1)) = Finset.Icc t (2 * t - 1) := by
  set d := Finset.Icc t (2 * t - 1)
  have hne : d.Nonempty := ⟨t, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have h0 : 0 ∉ d := by simp only [d, Finset.mem_Icc]; omega
  have hs : d.min' hne = t := le_antisymm
    (Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    (Finset.le_min' _ _ _ fun x hx => (Finset.mem_Icc.mp hx).1)
  have hM : d.max' hne = 2 * t - 1 := le_antisymm
    (Finset.max'_le _ _ _ fun x hx => (Finset.mem_Icc.mp hx).2)
    (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have htop : kpTop d (2 * t - 1) = t := kpTop_eq h0
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by simp only [d, Finset.mem_Icc]; omega)
  have hcard : d.card = t := by rw [Nat.card_Icc]; omega
  simp only [kpFrank, dif_pos hne, hs, hM, htop, le_rfl, ↓reduceIte, hcard, and_self]

private lemma kp_frank_Icc_Q (t : ℕ) (ht : 1 ≤ t) :
    kpFrank (Finset.Icc (t + 1) (2 * t)) = Finset.Icc (t + 1) (2 * t) := by
  set d := Finset.Icc (t + 1) (2 * t)
  have hne : d.Nonempty := ⟨t + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have h0 : 0 ∉ d := by simp only [d, Finset.mem_Icc]; omega
  have hs : d.min' hne = t + 1 := le_antisymm
    (Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    (Finset.le_min' _ _ _ fun x hx => (Finset.mem_Icc.mp hx).1)
  have hM : d.max' hne = 2 * t := le_antisymm
    (Finset.max'_le _ _ _ fun x hx => (Finset.mem_Icc.mp hx).2)
    (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have htop : kpTop d (2 * t) = t := kpTop_eq h0
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by simp only [d, Finset.mem_Icc]; omega)
  have hcard : d.card = t := by rw [Nat.card_Icc]; omega
  simp only [kpFrank, dif_pos hne, hs, hM, htop, show ¬ t + 1 ≤ t by omega, ↓reduceIte,
    hcard, and_self]

private lemma kp_dist_card_mod2 (k : ℕ) [Decidable (kpIsPent k)] :
    (kpDist k).card % 2 = if kpIsPent k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : kpDist 0 = {∅} := by
      ext d; simp only [kp_mem_dist, Finset.mem_singleton]
      constructor
      · rintro ⟨hpos, hsum⟩
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have h1 := hpos x hx
        have h2 : x ≤ d.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        omega
      · rintro rfl; simp
    have hp0 : kpIsPent 0 := Or.inl ⟨0, by simp [kpP]⟩
    rw [h0, Finset.card_singleton, if_pos hp0]
  · have hmem : ∀ d ∈ kpDist k, kpFrank d ∈ kpDist k := fun d hd => by
      obtain ⟨hpos, hsum⟩ := kp_mem_dist.mp hd
      have hne : d.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        rw [h] at hsum; simp at hsum; omega
      rw [kp_mem_dist]
      by_cases hle : d.min' hne ≤ kpTop d (d.max' hne)
      · by_cases hfix : d.card = kpTop d (d.max' hne) ∧ d.min' hne = kpTop d (d.max' hne)
        · simp only [kpFrank, dif_pos hne, if_pos hle, if_pos hfix]; exact ⟨hpos, hsum⟩
        · obtain ⟨h1, h2, _, _⟩ := kp_moveA hne hpos hle hfix; exact ⟨h1, h2.trans hsum⟩
      · by_cases hfix : d.card = kpTop d (d.max' hne) ∧ d.min' hne = kpTop d (d.max' hne) + 1
        · simp only [kpFrank, dif_pos hne, if_neg hle, if_pos hfix]; exact ⟨hpos, hsum⟩
        · obtain ⟨h1, h2, _, _⟩ := kp_moveB hne hpos (by omega) hfix; exact ⟨h1, h2.trans hsum⟩
    have hinv : ∀ d ∈ kpDist k, kpFrank (kpFrank d) = d := fun d hd => by
      obtain ⟨hpos, hsum⟩ := kp_mem_dist.mp hd
      have hne : d.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        rw [h] at hsum; simp at hsum; omega
      by_cases hle : d.min' hne ≤ kpTop d (d.max' hne)
      · by_cases hfix : d.card = kpTop d (d.max' hne) ∧ d.min' hne = kpTop d (d.max' hne)
        · have heq : kpFrank d = d := by simp only [kpFrank, dif_pos hne, if_pos hle, if_pos hfix]
          rw [heq, heq]
        · exact (kp_moveA hne hpos hle hfix).2.2.1
      · by_cases hfix : d.card = kpTop d (d.max' hne) ∧ d.min' hne = kpTop d (d.max' hne) + 1
        · have heq : kpFrank d = d := by simp only [kpFrank, dif_pos hne, if_neg hle, if_pos hfix]
          rw [heq, heq]
        · exact (kp_moveB hne hpos (by omega) hfix).2.2.1
    rw [kp_card_mod2_eq_fixed (kpDist k) kpFrank hmem hinv]
    have hfix_char : ∀ d ∈ kpDist k, kpFrank d = d →
        (∃ t, 1 ≤ t ∧ k = kpP t ∧ d = Finset.Icc t (2 * t - 1)) ∨
        (∃ t, 1 ≤ t ∧ k = kpQ t ∧ d = Finset.Icc (t + 1) (2 * t)) := by
      intro d hd hfd
      obtain ⟨hpos, hsum⟩ := kp_mem_dist.mp hd
      have hne : d.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        rw [h] at hsum; simp at hsum; omega
      have h0 : 0 ∉ d := fun h => by have := hpos 0 h; omega
      set s := d.min' hne; set M := d.max' hne; set t := kpTop d M
      obtain ⟨ht1, htM, _, _⟩ := kpTop_spec h0 (Finset.max'_mem d hne)
      by_cases hle : s ≤ t
      · by_cases hfix : d.card = t ∧ s = t
        · have hdI : d = Finset.Icc (M - t + 1) M := kp_eq_Icc_of_card hne hpos hfix.1
          have hs_in : s ∈ Finset.Icc (M - t + 1) M := by rw [← hdI]; exact Finset.min'_mem d hne
          have h1 : M - t + 1 ≤ s := (Finset.mem_Icc.mp hs_in).1
          have h2 : s ≤ M - t + 1 := Finset.min'_le d _
            (hdI.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          have hMeq : M = 2 * t - 1 := by omega
          have hd_eq : d = Finset.Icc t (2 * t - 1) := by
            rw [hdI, show M - t + 1 = t by omega, hMeq]
          exact Or.inl ⟨t, ht1, by rw [← hsum, hd_eq, kp_sum_Icc_P t ht1], hd_eq⟩
        · exact absurd hfd (kp_moveA hne hpos hle hfix).2.2.2
      · by_cases hfix : d.card = t ∧ s = t + 1
        · have hdI : d = Finset.Icc (M - t + 1) M := kp_eq_Icc_of_card hne hpos hfix.1
          have hs_in : s ∈ Finset.Icc (M - t + 1) M := by rw [← hdI]; exact Finset.min'_mem d hne
          have h1 : M - t + 1 ≤ s := (Finset.mem_Icc.mp hs_in).1
          have h2 : s ≤ M - t + 1 := Finset.min'_le d _
            (hdI.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          have hMeq : M = 2 * t := by omega
          have hd_eq : d = Finset.Icc (t + 1) (2 * t) := by
            rw [hdI, show M - t + 1 = t + 1 by omega, hMeq]
          exact Or.inr ⟨t, ht1, by rw [← hsum, hd_eq, kp_sum_Icc_Q t ht1], hd_eq⟩
        · exact absurd hfd (kp_moveB hne hpos (show t < s by omega) hfix).2.2.2
    by_cases hp : kpIsPent k
    · rw [if_pos hp]
      rcases hp with ⟨t, rfl⟩ | ⟨t, ht1, rfl⟩
      · have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · simp [kpP] at hk
          · exact h
        have hfilt : (kpDist (kpP t)).filter (fun d => kpFrank d = d) =
            {Finset.Icc t (2 * t - 1)} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hd, hfd⟩
            rcases hfix_char d hd hfd with ⟨s, _, heq, rfl⟩ | ⟨s, hs1, heq, _⟩
            · rw [kpP_strictMono.injective heq]
            · exact absurd heq (kpP_ne_kpQ t s hs1)
          · rintro rfl
            exact ⟨kp_mem_dist.mpr ⟨fun x hx => by simp only [Finset.mem_Icc] at hx; omega,
              kp_sum_Icc_P t ht1⟩, kp_frank_Icc_P t ht1⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : (kpDist (kpQ t)).filter (fun d => kpFrank d = d) =
            {Finset.Icc (t + 1) (2 * t)} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hd, hfd⟩
            rcases hfix_char d hd hfd with ⟨s, _, heq, _⟩ | ⟨s, _, heq, rfl⟩
            · exact absurd heq.symm (kpP_ne_kpQ s t ht1)
            · rw [kpQ_strictMono.injective heq]
          · rintro rfl
            exact ⟨kp_mem_dist.mpr ⟨fun x hx => by simp only [Finset.mem_Icc] at hx; omega,
              kp_sum_Icc_Q t ht1⟩, kp_frank_Icc_Q t ht1⟩
        rw [hfilt, Finset.card_singleton]
    · rw [if_neg hp]
      have hfilt : (kpDist k).filter (fun d => kpFrank d = d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hfd
        rcases hfix_char d hd hfd with ⟨t, _, heq, _⟩ | ⟨t, ht1, heq, _⟩
        · exact hp (Or.inl ⟨t, heq⟩)
        · exact hp (Or.inr ⟨t, ht1, heq⟩)
      rw [hfilt, Finset.card_empty]

private lemma kp_pent_rec_mod2 {n : ℕ} (hn : 1 ≤ n) [DecidablePred kpIsPent] :
    (∑ k ∈ (Finset.range (n + 1)).filter kpIsPent, partitionNumber (n - k)) % 2 = 0 := by
  have h1 := kp_conv_even hn
  rw [Finset.sum_nat_mod] at h1
  have h2 : ∑ k ∈ Finset.range (n + 1), ((kpDist k).card * partitionNumber (n - k)) % 2 =
      ∑ k ∈ Finset.range (n + 1),
        (if kpIsPent k then partitionNumber (n - k) % 2 else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.mul_mod, kp_dist_card_mod2 k]
    split_ifs <;> simp
  rw [h2, ← Finset.sum_filter, ← Finset.sum_nat_mod] at h1
  exact h1

end Aux

theorem kolberg :
    {n : ℕ | Even (partitionNumber n)}.Infinite ∧ {n : ℕ | Odd (partitionNumber n)}.Infinite := by
  classical
  constructor
  · by_contra hfin
    rw [Set.not_infinite] at hfin
    let a : ℕ := hfin.toFinset.sup id
    have hodd_gt : ∀ m, a < m → partitionNumber m % 2 = 1 := fun m hm => by
      have hnot : m ∉ hfin.toFinset := fun h => by
        have := Finset.le_sup (f := id) h; dsimp only [id] at this; omega
      rw [hfin.mem_toFinset] at hnot
      simp only [Set.mem_ofPred_eq, Nat.even_iff] at hnot
      omega
    let t : ℕ := a + 1
    have ht1 : 1 ≤ t := by omega
    let n : ℕ := kpQ t + a + 1
    have hn1 : 1 ≤ n := by omega
    let F : Finset ℕ := (Finset.range (n + 1)).filter kpIsPent
    have hlt_next : n < kpP (t + 1) := by rw [kpP_succ_eq_kpQ_add]; omega
    have hF_eq : F = (Finset.range (t + 1)).image kpP ∪ (Finset.Icc 1 t).image kpQ := by
      ext k
      simp only [F, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hk, ⟨s, rfl⟩ | ⟨s, hs1, rfl⟩⟩
        · left
          refine ⟨s, ?_, rfl⟩
          by_contra hge
          have : kpP (t + 1) ≤ kpP s := kpP_strictMono.monotone (by omega)
          omega
        · right
          refine ⟨s, ⟨hs1, ?_⟩, rfl⟩
          by_contra hge
          have h1 : kpQ (t + 1) ≤ kpQ s := kpQ_strictMono.monotone (by omega)
          rw [kpQ_eq_kpP_add (t + 1) (by omega)] at h1; omega
      · rintro (⟨s, hs, rfl⟩ | ⟨s, ⟨hs1, hst⟩, rfl⟩)
        · have h1 : kpP s ≤ kpP t := kpP_strictMono.monotone (by omega)
          have hQ : kpQ t = kpP t + t := kpQ_eq_kpP_add t ht1
          exact ⟨by omega, Or.inl ⟨s, rfl⟩⟩
        · have h1 : kpQ s ≤ kpQ t := kpQ_strictMono.monotone hst
          exact ⟨by omega, Or.inr ⟨s, hs1, rfl⟩⟩
    have hdisj : Disjoint ((Finset.range (t + 1)).image kpP) ((Finset.Icc 1 t).image kpQ) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hx2
      exact kpP_ne_kpQ s r (Finset.mem_Icc.mp hr).1 heq.symm
    have hF_card : F.card = 2 * t + 1 := by
      rw [hF_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ kpP_strictMono.injective,
        Finset.card_image_of_injective _ kpQ_strictMono.injective,
        Finset.card_range, Nat.card_Icc]
      omega
    have hrec := kp_pent_rec_mod2 hn1
    change (∑ k ∈ F, partitionNumber (n - k)) % 2 = 0 at hrec
    rw [Finset.sum_nat_mod] at hrec
    have hall1 : ∀ k ∈ F, partitionNumber (n - k) % 2 = 1 := fun k hk => by
      rw [hF_eq, Finset.mem_union] at hk
      have hkle : k ≤ kpQ t := by
        rcases hk with h1 | h2
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
          have := kpP_strictMono.monotone (show s ≤ t by
            rw [Finset.mem_range] at hs; omega)
          rw [kpQ_eq_kpP_add t ht1]; omega
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
          exact kpQ_strictMono.monotone (Finset.mem_Icc.mp hs).2
      exact hodd_gt (n - k) (by omega)
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one, hF_card] at hrec
    omega
  · by_contra hfin
    rw [Set.not_infinite] at hfin
    have h0_mem : 0 ∈ hfin.toFinset := by
      rw [hfin.mem_toFinset]
      change Odd (partitionNumber 0)
      rw [Nat.partitionNumber_zero]; exact odd_one
    let a : ℕ := hfin.toFinset.max' ⟨0, h0_mem⟩
    have ha_odd : partitionNumber a % 2 = 1 := by
      have hm := hfin.mem_toFinset.mp (Finset.max'_mem _ ⟨0, h0_mem⟩)
      exact Nat.odd_iff.mp hm
    have heven_gt : ∀ m, a < m → partitionNumber m % 2 = 0 := fun m hm => by
      have hnot : m ∉ hfin.toFinset := fun h => by
        have := Finset.le_max' _ m h; omega
      rw [hfin.mem_toFinset] at hnot
      change ¬ Odd (partitionNumber m) at hnot
      rw [Nat.odd_iff] at hnot; omega
    let t : ℕ := a + 1
    have ht1 : 1 ≤ t := by omega
    let n : ℕ := a + kpP t
    have hPt_pos : 1 ≤ kpP t := by
      have := kpP_strictMono.monotone ht1
      have : kpP 1 = 1 := by decide
      omega
    have hn1 : 1 ≤ n := by omega
    let F : Finset ℕ := (Finset.range (n + 1)).filter kpIsPent
    have hPt_in : kpP t ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Or.inl ⟨t, rfl⟩⟩
    have hrec := kp_pent_rec_mod2 hn1
    change (∑ k ∈ F, partitionNumber (n - k)) % 2 = 0 at hrec
    rw [← Finset.add_sum_erase _ _ hPt_in, show n - kpP t = a by omega,
      Nat.add_mod, Finset.sum_nat_mod] at hrec
    have hall0 : ∀ k ∈ F.erase (kpP t), partitionNumber (n - k) % 2 = 0 := fun k hk => by
      rw [Finset.mem_erase] at hk
      have hkF := hk.2
      simp only [F, Finset.mem_filter, Finset.mem_range] at hkF
      have hklt : k < kpP t := by
        by_contra hge
        have hkgt : kpP t < k := by omega
        rcases hkF.2 with ⟨s, rfl⟩ | ⟨s, hs1, rfl⟩
        · have hst : t + 1 ≤ s := by
            by_contra h; have := kpP_strictMono.monotone (show s ≤ t by omega); omega
          have h1 : kpP (t + 1) ≤ kpP s := kpP_strictMono.monotone hst
          rw [kpP_succ_eq_kpQ_add, kpQ_eq_kpP_add t ht1] at h1; omega
        · have hst : t ≤ s := by
            by_contra h
            have h1 : kpP (s + 1) ≤ kpP t := kpP_strictMono.monotone (by omega)
            rw [kpP_succ_eq_kpQ_add] at h1; omega
          have h1 : kpQ t ≤ kpQ s := kpQ_strictMono.monotone hst
          rw [kpQ_eq_kpP_add t ht1] at h1; omega
      exact heven_gt (n - k) (by omega)
    rw [Finset.sum_congr rfl hall0, Finset.sum_const_zero, Nat.zero_mod, add_zero,
      Nat.mod_mod, ha_odd] at hrec
    omega

end OpenProofs.PartitionParity
