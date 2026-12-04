import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.k_eq_2_card_pow_two`

Upstream: `Erdos494.erdos_494.variants.k_eq_2_card_pow_two` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 69.
Proof idea: By induction on `l`, we build distinct finite sets `A, B ⊆ ℕ` of size `2 ^ l` with the same
multiset of 2-element subset sums. For `l = 0`, `{0}` and `{1}` have empty 2-sum multisets. Given
`A, B` of size `2 ^ l`, choose `M > max (A ∪ B)` and set `A' = A ∪ (B + M)` and `B' = B ∪ (A + M)`.
Because `A` and `B + M` are disjoint (as are `B` and `A + M`), the 2-sums of `A'` split into
`S₂(A) + S₂(B + M) + (A + B + M)`, which matches `S₂(B) + S₂(A + M) + (B + A + M) = S₂(B')` by the
induction hypothesis, while `A' ≠ B'` since their elements below `M` are `A` and `B`. Embedding into
`ℂ` via `Nat.cast` yields the desired counterexample.
-/

open Filter Finset
open Erdos494

namespace OpenProofs.Erdos494

private def natSum2 (A : Finset ℕ) : Multiset ℕ :=
  (A.powersetCard 2).val.map fun s => s.sum id

private lemma natSum2_image_add (A : Finset ℕ) (M : ℕ) :
    natSum2 (A.image (· + M)) = (natSum2 A).map (· + 2 * M) := by
  unfold natSum2
  have hinj_add : Function.Injective (· + M) := fun a b h => by dsimp only at h; omega
  let g : Finset ℕ → Finset ℕ := fun s => s.image (· + M)
  have hg_inj : Set.InjOn g (A.powersetCard 2 : Set (Finset ℕ)) := by
    intro s₁ _ s₂ _ heq
    ext x
    have hiff : x + M ∈ g s₁ ↔ x + M ∈ g s₂ := by rw [heq]
    simp only [g, Finset.mem_image] at hiff
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hiff.mp ⟨x, hx, rfl⟩
      have : y = x := by omega
      rwa [← this]
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hiff.mpr ⟨x, hx, rfl⟩
      have : y = x := by omega
      rwa [← this]
  have hpc : (A.image (· + M)).powersetCard 2 = (A.powersetCard 2).image g := by
    ext t
    simp only [Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨ht_sub, ht_card⟩
      let s : Finset ℕ := A.filter (fun x => x + M ∈ t)
      have hs_sub : s ⊆ A := Finset.filter_subset _ _
      have hgs : g s = t := by
        ext y
        simp only [g, s, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hy
          have hy' := ht_sub hy
          rw [Finset.mem_image] at hy'
          obtain ⟨x, hxA, rfl⟩ := hy'
          exact ⟨x, ⟨hxA, hy⟩, rfl⟩
      have hs_card : s.card = 2 := by
        have h1 : (g s).card = s.card := Finset.card_image_of_injective s hinj_add
        rw [hgs, ht_card] at h1
        exact h1.symm
      exact ⟨s, ⟨hs_sub, hs_card⟩, hgs⟩
    · rintro ⟨s, ⟨hs_sub, hs_card⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [g, Finset.mem_image] at hy ⊢
        obtain ⟨x, hxs, rfl⟩ := hy
        exact ⟨x, hs_sub hxs, rfl⟩
      · dsimp only [g]
        rw [Finset.card_image_of_injective s hinj_add, hs_card]
  rw [hpc, Finset.image_val_of_injOn hg_inj, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun s hs => ?_
  rw [Finset.mem_val, Finset.mem_powersetCard] at hs
  dsimp only [Function.comp_apply, g]
  rw [Finset.sum_image (fun a _ b _ h => hinj_add h)]
  simp only [id_eq, Finset.sum_add_distrib, Finset.sum_const, hs.2, smul_eq_mul]

private lemma natSum2_union_disjoint {X Y : Finset ℕ} (hdisj : Disjoint X Y) :
    natSum2 (X ∪ Y) = natSum2 X + natSum2 Y + (X ×ˢ Y).val.map (fun p => p.1 + p.2) := by
  unfold natSum2
  let cross : Finset (Finset ℕ) := (X ×ˢ Y).image (fun p => ({p.1, p.2} : Finset ℕ))
  have hcross_inj : Set.InjOn (fun p : ℕ × ℕ => ({p.1, p.2} : Finset ℕ)) (↑(X ×ˢ Y) : Set (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    dsimp only at heq
    have hx1 : x₁ ∈ ({x₂, y₂} : Finset ℕ) := by rw [← heq]; simp
    have hy1 : y₁ ∈ ({x₂, y₂} : Finset ℕ) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
    have hx_eq : x₁ = x₂ := by
      rcases hx1 with rfl | rfl
      · rfl
      · exact (Finset.disjoint_left.mp hdisj h₁.1 h₂.2).elim
    have hy_eq : y₁ = y₂ := by
      rcases hy1 with rfl | rfl
      · exact (Finset.disjoint_right.mp hdisj h₁.2 h₂.1).elim
      · rfl
    rw [hx_eq, hy_eq]
  have hpc : (X ∪ Y).powersetCard 2 = X.powersetCard 2 ∪ Y.powersetCard 2 ∪ cross := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.mem_union, cross, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hs_sub, hs_card⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs_card
      have ha : a ∈ X ∨ a ∈ Y := Finset.mem_union.mp (hs_sub (by simp))
      have hb : b ∈ X ∨ b ∈ Y := Finset.mem_union.mp (hs_sub (by simp))
      rcases ha with haX | haY <;> rcases hb with hbX | hbY
      · left; left
        refine ⟨?_, Finset.card_pair hab⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · right; exact ⟨(a, b), ⟨haX, hbY⟩, rfl⟩
      · right; refine ⟨(b, a), ⟨hbX, haY⟩, ?_⟩; ext z; simp [or_comm]
      · left; right
        refine ⟨?_, Finset.card_pair hab⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
    · rintro ((⟨hsX, hsc⟩ | ⟨hsY, hsc⟩) | ⟨⟨a, b⟩, ⟨haX, hbY⟩, rfl⟩)
      · exact ⟨hsX.trans Finset.subset_union_left, hsc⟩
      · exact ⟨hsY.trans Finset.subset_union_right, hsc⟩
      · have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haX (h ▸ hbY)
        refine ⟨?_, Finset.card_pair hab⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_union_left Y haX
        · exact Finset.mem_union_right X hbY
  have hdXY : Disjoint (X.powersetCard 2) (Y.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro s hsX hsY
    rw [Finset.mem_powersetCard] at hsX hsY
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact Finset.disjoint_left.mp hdisj (hsX.1 ha) (hsY.1 ha)
  have hdC : Disjoint (X.powersetCard 2 ∪ Y.powersetCard 2) cross := by
    rw [Finset.disjoint_left]
    intro s hs hsc
    simp only [cross, Finset.mem_image, Finset.mem_product] at hsc
    obtain ⟨⟨a, b⟩, ⟨haX, hbY⟩, rfl⟩ := hsc
    simp only [Finset.mem_union, Finset.mem_powersetCard] at hs
    rcases hs with ⟨hsub, _⟩ | ⟨hsub, _⟩
    · exact Finset.disjoint_left.mp hdisj (hsub (by simp)) hbY
    · exact Finset.disjoint_left.mp hdisj haX (hsub (by simp))
  have hval_union : ∀ {S T : Finset (Finset ℕ)}, Disjoint S T → (S ∪ T).val = S.val + T.val := by
    intro S T hd
    rw [← Finset.disjUnion_eq_union S T hd]
    rfl
  rw [hpc, hval_union hdC, hval_union hdXY, Multiset.map_add, Multiset.map_add]
  congr 1
  dsimp only [cross]
  rw [Finset.image_val_of_injOn hcross_inj, Multiset.map_map]
  refine Multiset.map_congr rfl fun p hp => ?_
  rw [Finset.mem_val, Finset.mem_product] at hp
  have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hdisj hp.1 (h ▸ hp.2)
  simp [Finset.sum_pair hne]

private lemma exists_nat_pair_pow_two (l : ℕ) :
    ∃ A B : Finset ℕ, A.card = 2 ^ l ∧ B.card = 2 ^ l ∧ natSum2 A = natSum2 B ∧ A ≠ B := by
  induction l with
  | zero =>
    refine ⟨{0}, {1}, by simp, by simp, ?_, ?_⟩
    · unfold natSum2; decide
    · intro h
      have h0 : (0 : ℕ) ∈ ({0} : Finset ℕ) := by simp
      rw [h] at h0; simp at h0
  | succ l ih =>
    obtain ⟨A, B, hA, hB, hsum, hne⟩ := ih
    let M : ℕ := (A ∪ B).sup id + 1
    have hltM_A : ∀ a ∈ A, a < M := fun a ha =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left B ha))
    have hltM_B : ∀ b ∈ B, b < M := fun b hb =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right A hb))
    let A' : Finset ℕ := A ∪ B.image (· + M)
    let B' : Finset ℕ := B ∪ A.image (· + M)
    have hdisjA : Disjoint A (B.image (· + M)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxBM
      rw [Finset.mem_image] at hxBM
      obtain ⟨b, _, rfl⟩ := hxBM
      have := hltM_A (b + M) hxA
      omega
    have hdisjB : Disjoint B (A.image (· + M)) := by
      rw [Finset.disjoint_left]
      intro x hxB hxAM
      rw [Finset.mem_image] at hxAM
      obtain ⟨a, _, rfl⟩ := hxAM
      have := hltM_B (a + M) hxB
      omega
    have hinjM : Function.Injective (· + M) := fun a b h => by dsimp only at h; omega
    have hA'_card : A'.card = 2 ^ (l + 1) := by
      rw [Finset.card_union_of_disjoint hdisjA, Finset.card_image_of_injective B hinjM, hA, hB,
        pow_succ]
      omega
    have hB'_card : B'.card = 2 ^ (l + 1) := by
      rw [Finset.card_union_of_disjoint hdisjB, Finset.card_image_of_injective A hinjM, hA, hB,
        pow_succ]
      omega
    have hcross_eq :
        (A ×ˢ B.image (· + M)).val.map (fun p => p.1 + p.2) =
        (B ×ˢ A.image (· + M)).val.map (fun p => p.1 + p.2) := by
      let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + M)
      let ψ : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 + M)
      have hφ_inj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp only [φ, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
      have hψ_inj : Function.Injective ψ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp only [ψ, Prod.mk.injEq] at h; exact Prod.ext (by omega) h.1
      have h1 : A ×ˢ B.image (· + M) = (A ×ˢ B).image φ := by
        ext ⟨x, y⟩; simp only [φ, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, b, hb, rfl⟩; exact ⟨(x, b), ⟨hx, hb⟩, rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩; exact ⟨ha, b, hb, rfl⟩
      have h2 : B ×ˢ A.image (· + M) = (A ×ˢ B).image ψ := by
        ext ⟨x, y⟩; simp only [ψ, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, a, ha, rfl⟩; exact ⟨(a, x), ⟨ha, hx⟩, rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩; exact ⟨hb, a, ha, rfl⟩
      rw [h1, h2, Finset.image_val_of_injOn hφ_inj.injOn, Finset.image_val_of_injOn hψ_inj.injOn,
        Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun p _ => ?_
      dsimp only [Function.comp_apply, φ, ψ]; omega
    have hsum' : natSum2 A' = natSum2 B' := by
      rw [natSum2_union_disjoint hdisjA, natSum2_union_disjoint hdisjB,
        natSum2_image_add B M, natSum2_image_add A M, hsum, hcross_eq]
    have hne' : A' ≠ B' := by
      intro heq
      apply hne
      ext x
      constructor
      · intro hxA
        have hxA' : x ∈ A' := Finset.mem_union_left _ hxA
        rw [heq] at hxA'
        rcases Finset.mem_union.mp hxA' with hxB | hxAM
        · exact hxB
        · rw [Finset.mem_image] at hxAM
          obtain ⟨a, _, rfl⟩ := hxAM
          have := hltM_A (a + M) hxA
          omega
      · intro hxB
        have hxB' : x ∈ B' := Finset.mem_union_left _ hxB
        rw [← heq] at hxB'
        rcases Finset.mem_union.mp hxB' with hxA | hxBM
        · exact hxA
        · rw [Finset.mem_image] at hxBM
          obtain ⟨b, _, rfl⟩ := hxBM
          have := hltM_B (b + M) hxB
          omega
    exact ⟨A', B', hA'_card, hB'_card, hsum', hne'⟩

theorem erdos_494.variants.k_eq_2_card_pow_two :
    ∀ card : ℕ, (∃ l : ℕ, card = 2 ^ l) → ¬Erdos494Unique 2 card := by
  rintro card ⟨l, rfl⟩ huniq
  obtain ⟨A, B, hA, hB, hsum, hne⟩ := exists_nat_pair_pow_two l
  let AC : Finset ℂ := A.image (fun n : ℕ => (n : ℂ))
  let BC : Finset ℂ := B.image (fun n : ℕ => (n : ℂ))
  have hAC_card : AC.card = 2 ^ l := by
    rw [Finset.card_image_of_injective A Nat.cast_injective, hA]
  have hBC_card : BC.card = 2 ^ l := by
    rw [Finset.card_image_of_injective B Nat.cast_injective, hB]
  have hcast_sum : ∀ X : Finset ℕ,
      sumMultiset (X.image (fun n : ℕ => (n : ℂ))) 2 = (natSum2 X).map (fun n : ℕ => (n : ℂ)) := by
    intro X
    unfold sumMultiset natSum2
    let g : Finset ℕ → Finset ℂ := fun s => s.image (fun n : ℕ => (n : ℂ))
    have hg_inj : Set.InjOn g (X.powersetCard 2 : Set (Finset ℕ)) := by
      intro s₁ _ s₂ _ heq
      ext x
      have hiff : (x : ℂ) ∈ g s₁ ↔ (x : ℂ) ∈ g s₂ := by rw [heq]
      simp only [g, Finset.mem_image, Nat.cast_inj, exists_eq_right] at hiff
      exact hiff
    have hpc : (X.image (fun n : ℕ => (n : ℂ))).powersetCard 2 = (X.powersetCard 2).image g := by
      ext t
      simp only [Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨ht_sub, ht_card⟩
        let s : Finset ℕ := X.filter (fun n => (n : ℂ) ∈ t)
        have hgs : g s = t := by
          ext z
          simp only [g, s, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨n, ⟨_, hn⟩, rfl⟩; exact hn
          · intro hz
            obtain ⟨n, hnX, rfl⟩ := Finset.mem_image.mp (ht_sub hz)
            exact ⟨n, ⟨hnX, hz⟩, rfl⟩
        have hs_card : s.card = 2 := by
          have h1 := Finset.card_image_of_injective s Nat.cast_injective (f := fun n : ℕ => (n : ℂ))
          change (g s).card = s.card at h1
          rw [hgs, ht_card] at h1
          exact h1.symm
        exact ⟨s, ⟨Finset.filter_subset _ _, hs_card⟩, hgs⟩
      · rintro ⟨s, ⟨hs_sub, hs_card⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro z hz
          simp only [g, Finset.mem_image] at hz ⊢
          obtain ⟨n, hns, rfl⟩ := hz
          exact ⟨n, hs_sub hns, rfl⟩
        · dsimp only [g]
          rw [Finset.card_image_of_injective s Nat.cast_injective, hs_card]
    rw [hpc, Finset.image_val_of_injOn hg_inj, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun s _ => ?_
    dsimp only [Function.comp_apply, g]
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
    simp [Nat.cast_sum]
  have hmult : sumMultiset AC 2 = sumMultiset BC 2 := by
    rw [hcast_sum A, hcast_sum B, hsum]
  have hEq : AC = BC := huniq AC BC hAC_card hBC_card hmult
  apply hne
  ext x
  have hiff : (x : ℂ) ∈ AC ↔ (x : ℂ) ∈ BC := by rw [hEq]
  simp only [AC, BC, Finset.mem_image, Nat.cast_inj, exists_eq_right] at hiff
  exact hiff

end OpenProofs.Erdos494
