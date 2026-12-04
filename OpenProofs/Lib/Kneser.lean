import Mathlib

/-!
# Kneser's Addition Theorem for finite abelian groups

Self-contained proof of Kneser's Addition Theorem (`OpenProofs.Lib.kneser`) via DeVos's
minimal-stabilizer convergent induction.
-/

open Finset
open scoped Pointwise

namespace OpenProofs.Lib

lemma mem_vadd_finset_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {g x : G} {S : Finset G} : x ∈ g +ᵥ S ↔ ∃ s ∈ S, g + s = x := by
  simp only [Finset.mem_vadd_finset, vadd_eq_add]

lemma add_mem_vadd_finset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : G) {s : G} {S : Finset G} (hs : s ∈ S) : g + s ∈ g +ᵥ S :=
  mem_vadd_finset_iff.mpr ⟨s, hs, rfl⟩

def kneserStab {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    AddSubgroup G where
  carrier := {g : G | g +ᵥ A = A}
  zero_mem' := zero_vadd G A
  add_mem' := by
    intro a b ha hb
    change (a + b) +ᵥ A = A
    rw [add_vadd, hb, ha]
  neg_mem' := by
    intro a ha
    change (-a) +ᵥ A = A
    calc (-a) +ᵥ A = (-a) +ᵥ (a +ᵥ A) := by rw [ha]
      _ = A := neg_vadd_vadd a A

lemma mem_kneserStab {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {g : G} : g ∈ kneserStab A ↔ g +ᵥ A = A :=
  Iff.rfl

lemma kneserStab_of_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {g : G} (h : g +ᵥ A ⊆ A) : g ∈ kneserStab A :=
  Finset.eq_of_subset_of_card_le h (by rw [Finset.card_vadd_finset])

lemma kneserStab_vadd {G : Type*} [AddCommGroup G] [DecidableEq G]
    (e : G) (A : Finset G) : kneserStab (e +ᵥ A) = kneserStab A := by
  ext g
  simp only [mem_kneserStab]
  constructor
  · intro h
    have h1 : e +ᵥ (g +ᵥ A) = e +ᵥ A := by
      rw [← add_vadd, add_comm e g, add_vadd, h]
    calc g +ᵥ A = (-e) +ᵥ (e +ᵥ (g +ᵥ A)) := (neg_vadd_vadd e _).symm
      _ = (-e) +ᵥ (e +ᵥ A) := by rw [h1]
      _ = A := neg_vadd_vadd e A
  · intro h
    rw [← add_vadd, add_comm g e, add_vadd, h]

lemma kneserStab_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : kneserStab B ≤ kneserStab (A + B) := by
  intro g hg
  rw [mem_kneserStab] at hg ⊢
  rw [add_comm A B, ← vadd_add_assoc, hg, add_comm]

noncomputable def subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : Finset G :=
  @Finset.filter G (· ∈ H) (fun g => Classical.propDecidable (g ∈ H)) Finset.univ

lemma mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} {g : G} : g ∈ subgroupFinset H ↔ g ∈ H := by
  simp [subgroupFinset]

lemma subgroupFinset_card_pos {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : 0 < (subgroupFinset H).card :=
  Finset.card_pos.mpr ⟨0, mem_subgroupFinset.mpr H.zero_mem⟩

lemma subgroupFinset_mono {G : Type*} [AddCommGroup G] [Fintype G]
    {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) : subgroupFinset H₁ ⊆ subgroupFinset H₂ :=
  fun _ hg => mem_subgroupFinset.mpr (h (mem_subgroupFinset.mp hg))

lemma subgroupFinset_card_eq_one_iff {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : (subgroupFinset H).card = 1 ↔ H = ⊥ := by
  constructor
  · intro h1
    ext g
    simp only [AddSubgroup.mem_bot]
    constructor
    · intro hg
      have hsub : ({0} : Finset G) ⊆ subgroupFinset H :=
        Finset.singleton_subset_iff.mpr (mem_subgroupFinset.mpr H.zero_mem)
      have heq : ({0} : Finset G) = subgroupFinset H :=
        Finset.eq_of_subset_of_card_le hsub (by simp [h1])
      exact Finset.mem_singleton.mp (heq ▸ mem_subgroupFinset.mpr hg)
    · rintro rfl; exact H.zero_mem
  · rintro rfl
    have heq : subgroupFinset (⊥ : AddSubgroup G) = {0} := by
      ext g; simp [mem_subgroupFinset]
    rw [heq, Finset.card_singleton]

lemma subgroupFinset_card_lt_of_lt {G : Type*} [AddCommGroup G] [Fintype G]
    {H₁ H₂ : AddSubgroup G} (h : H₁ < H₂) :
    (subgroupFinset H₁).card < (subgroupFinset H₂).card := by
  refine Finset.card_lt_card ⟨subgroupFinset_mono h.le, ?_⟩
  intro hsub
  apply h.ne
  ext g
  exact ⟨fun hg => h.le hg, fun hg => mem_subgroupFinset.mp (hsub (mem_subgroupFinset.mpr hg))⟩

noncomputable def addSubgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : Finset G :=
  A + subgroupFinset H

lemma mem_addSubgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {H : AddSubgroup G} {x : G} :
    x ∈ addSubgroupFinset A H ↔ ∃ a ∈ A, x - a ∈ H := by
  simp only [addSubgroupFinset, Finset.mem_add, mem_subgroupFinset]
  constructor
  · rintro ⟨a, ha, h, hh, rfl⟩
    exact ⟨a, ha, by rw [add_sub_cancel_left]; exact hh⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨a, ha, x - a, hx, add_sub_cancel a x⟩

lemma subset_addSubgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : A ⊆ addSubgroupFinset A H :=
  fun a ha => mem_addSubgroupFinset.mpr ⟨a, ha, by rw [sub_self]; exact H.zero_mem⟩

lemma addSubgroupFinset_inv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    ∀ h ∈ H, h +ᵥ addSubgroupFinset A H = addSubgroupFinset A H := by
  intro h hh
  refine kneserStab_of_subset ?_
  intro x hx
  rcases mem_vadd_finset_iff.mp hx with ⟨y, hy, rfl⟩
  rcases mem_addSubgroupFinset.mp hy with ⟨a, ha, hya⟩
  refine mem_addSubgroupFinset.mpr ⟨a, ha, ?_⟩
  have heq : h + y - a = h + (y - a) := by abel
  rw [heq]
  exact H.add_mem hh hya

lemma addSubgroupFinset_eq_self_of_inv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} {H : AddSubgroup G} (hinv : ∀ h ∈ H, h +ᵥ S = S) :
    addSubgroupFinset S H = S := by
  refine Finset.Subset.antisymm ?_ (subset_addSubgroupFinset S H)
  intro x hx
  rcases mem_addSubgroupFinset.mp hx with ⟨a, ha, hxa⟩
  have hmem := add_mem_vadd_finset (x - a) ha
  rw [hinv (x - a) hxa, sub_add_cancel] at hmem
  exact hmem

lemma addSubgroupFinset_bot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) : addSubgroupFinset A ⊥ = A := by
  ext x
  simp [mem_addSubgroupFinset, sub_eq_zero]

private lemma addSubgroupFinset_union {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Finset G) (H : AddSubgroup G) :
    addSubgroupFinset (S ∪ T) H = addSubgroupFinset S H ∪ addSubgroupFinset T H := by
  ext z
  simp only [mem_addSubgroupFinset, Finset.mem_union]
  constructor
  · rintro ⟨u, h1 | h2, hzu⟩
    · exact Or.inl ⟨u, h1, hzu⟩
    · exact Or.inr ⟨u, h2, hzu⟩
  · rintro (⟨u, h1, hzu⟩ | ⟨u, h2, hzu⟩)
    · exact ⟨u, Or.inl h1, hzu⟩
    · exact ⟨u, Or.inr h2, hzu⟩

private lemma card_eq_image_mul_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (H : AddSubgroup G) [DecidableEq (G ⧸ H)]
    {S : Finset G} (hinv : ∀ h ∈ H, h +ᵥ S = S) :
    S.card = (S.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  have hfib : ∀ q ∈ S.image (QuotientAddGroup.mk' H),
      (S.filter (fun x => QuotientAddGroup.mk' H x = q)).card = (subgroupFinset H).card := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨s₀, hs₀, rfl⟩
    have heq : S.filter (fun x => QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H s₀) =
        s₀ +ᵥ subgroupFinset H := by
      ext x
      simp only [Finset.mem_filter, mem_vadd_finset_iff, mem_subgroupFinset]
      constructor
      · rintro ⟨_, hmk⟩
        have hdiff : x - s₀ ∈ H := by
          have : QuotientAddGroup.mk' H (x - s₀) = 0 := by rw [map_sub, hmk, sub_self]
          exact (QuotientAddGroup.eq_zero_iff (x - s₀)).mp this
        exact ⟨x - s₀, hdiff, add_sub_cancel s₀ x⟩
      · rintro ⟨h, hh, rfl⟩
        refine ⟨?_, ?_⟩
        · have hmem := add_mem_vadd_finset h hs₀
          rw [hinv h hh, add_comm] at hmem
          exact hmem
        · have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
          rw [map_add, h0, add_zero]
    rw [heq, Finset.card_vadd_finset]
  rw [Finset.card_eq_sum_card_image (QuotientAddGroup.mk' H) S,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma addSubgroupFinset_image_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    (addSubgroupFinset A H).image (QuotientAddGroup.mk' H) =
      A.image (QuotientAddGroup.mk' H) := by
  ext q
  simp only [Finset.mem_image, mem_addSubgroupFinset]
  constructor
  · rintro ⟨x, ⟨a, ha, hxa⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    have h0 : QuotientAddGroup.mk' H (x - a) = 0 := (QuotientAddGroup.eq_zero_iff (x - a)).mpr hxa
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨a, ha, by rw [sub_self]; exact H.zero_mem⟩, rfl⟩

private lemma card_addSubgroupFinset_eq_image_mul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    (addSubgroupFinset A H).card =
      (A.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  rw [card_eq_image_mul_subgroupFinset H (addSubgroupFinset_inv A H), addSubgroupFinset_image_eq]

private lemma kneserStab_image_eq_bot {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) [DecidableEq (G ⧸ kneserStab S)] :
    kneserStab (S.image (QuotientAddGroup.mk' (kneserStab S))) = ⊥ := by
  ext q
  simp only [mem_kneserStab, AddSubgroup.mem_bot]
  constructor
  · intro hq
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective (kneserStab S) q
    have hg : g ∈ kneserStab S := by
      refine kneserStab_of_subset ?_
      intro x hx
      rcases mem_vadd_finset_iff.mp hx with ⟨s, hs, rfl⟩
      have hmem : QuotientAddGroup.mk' (kneserStab S) (g + s) ∈
          QuotientAddGroup.mk' (kneserStab S) g +ᵥ
            S.image (QuotientAddGroup.mk' (kneserStab S)) := by
        rw [map_add]
        exact add_mem_vadd_finset _ (Finset.mem_image_of_mem _ hs)
      rw [hq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      have hdiff : (g + s) - t ∈ kneserStab S := by
        have : QuotientAddGroup.mk' (kneserStab S) ((g + s) - t) = 0 := by
          rw [map_sub, hteq, sub_self]
        exact (QuotientAddGroup.eq_zero_iff _).mp this
      have hmem2 := add_mem_vadd_finset ((g + s) - t) ht
      rw [mem_kneserStab.mp hdiff, sub_add_cancel] at hmem2
      exact hmem2
    exact (QuotientAddGroup.eq_zero_iff g).mpr hg
  · rintro rfl
    exact zero_vadd _ _

private lemma kneser_stab_union_coset_part {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {C D : Finset G} {H : AddSubgroup G} {x : G}
    (hH : H = kneserStab C)
    (hDne : D.Nonempty) (hDsub : D ⊆ x +ᵥ subgroupFinset H)
    (hDlt : D.card < (subgroupFinset H).card) (hdisj : Disjoint C D) :
    kneserStab (C ∪ D) = kneserStab D ∧ kneserStab D < H := by
  have hDle : kneserStab D ≤ H := by
    intro g hg
    obtain ⟨d, hd⟩ := hDne
    have hgd : g + d ∈ D := by
      have hmem := add_mem_vadd_finset g hd
      rwa [mem_kneserStab.mp hg] at hmem
    rcases mem_vadd_finset_iff.mp (hDsub hd) with ⟨h₁, hh₁, rfl⟩
    rcases mem_vadd_finset_iff.mp (hDsub hgd) with ⟨h₂, hh₂, heq⟩
    have hg_eq : g = h₂ - h₁ := by
      calc g = (g + (x + h₁)) - (x + h₁) := by abel
        _ = (x + h₂) - (x + h₁) := by rw [← heq]
        _ = h₂ - h₁ := by abel
    rw [hg_eq]
    exact H.sub_mem (mem_subgroupFinset.mp hh₂) (mem_subgroupFinset.mp hh₁)
  have hDltH : kneserStab D < H := by
    refine lt_of_le_of_ne hDle fun heq => ?_
    obtain ⟨d, hd⟩ := hDne
    rcases mem_vadd_finset_iff.mp (hDsub hd) with ⟨h₁, hh₁, rfl⟩
    have hsub : x +ᵥ subgroupFinset H ⊆ D := by
      intro y hy
      rcases mem_vadd_finset_iff.mp hy with ⟨h₂, hh₂, rfl⟩
      have hmemH : h₂ - h₁ ∈ kneserStab D := by
        rw [heq]
        exact H.sub_mem (mem_subgroupFinset.mp hh₂) (mem_subgroupFinset.mp hh₁)
      have hmem := add_mem_vadd_finset (h₂ - h₁) hd
      rw [mem_kneserStab.mp hmemH] at hmem
      have : h₂ - h₁ + (x + h₁) = x + h₂ := by abel
      rwa [this] at hmem
    have hc := Finset.card_le_card hsub
    rw [Finset.card_vadd_finset] at hc
    omega
  refine ⟨?_, hDltH⟩
  ext g
  simp only [mem_kneserStab]
  constructor
  · intro hg
    have hgH : g ∈ H := by
      by_contra hgnotH
      set cos := (g + x) +ᵥ subgroupFinset H
      set E := (C ∪ D) ∩ cos
      have hcos_disj : Disjoint (x +ᵥ subgroupFinset H) cos := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases mem_vadd_finset_iff.mp hy1 with ⟨h₁, hh₁, rfl⟩
        rcases mem_vadd_finset_iff.mp hy2 with ⟨h₂, hh₂, heq⟩
        have hg_eq : g = h₁ - h₂ := by
          calc g = ((g + x) + h₂) - (x + h₂) := by abel
            _ = (x + h₁) - (x + h₂) := by rw [heq]
            _ = h₁ - h₂ := by abel
        exact hgnotH (hg_eq ▸ H.sub_mem (mem_subgroupFinset.mp hh₁) (mem_subgroupFinset.mp hh₂))
      have hE_eq_gD : E = g +ᵥ D := by
        ext y
        simp only [E, cos, Finset.mem_inter, Finset.mem_union, mem_vadd_finset_iff]
        constructor
        · rintro ⟨hyCD, ⟨h, hh, rfl⟩⟩
          have hy' : (-g) + ((g + x) + h) ∈ C ∪ D := by
            have hmem := add_mem_vadd_finset (-g) (Finset.mem_union.mpr hyCD)
            have hneg : (-g) +ᵥ (C ∪ D) = C ∪ D :=
              mem_kneserStab.mp ((kneserStab (C ∪ D)).neg_mem (mem_kneserStab.mpr hg))
            rwa [hneg] at hmem
          have hsimp : (-g) + ((g + x) + h) = x + h := by abel
          rw [hsimp] at hy'
          rcases Finset.mem_union.mp hy' with hC | hD
          · exfalso
            obtain ⟨d, hd⟩ := hDne
            rcases mem_vadd_finset_iff.mp (hDsub hd) with ⟨hd', hhd', rfl⟩
            have hdiff : hd' - h ∈ kneserStab C := by
              rw [← hH]
              exact H.sub_mem (mem_subgroupFinset.mp hhd') (mem_subgroupFinset.mp hh)
            have hmemC := add_mem_vadd_finset (hd' - h) hC
            rw [mem_kneserStab.mp hdiff] at hmemC
            have : hd' - h + (x + h) = x + hd' := by abel
            rw [this] at hmemC
            exact Finset.disjoint_left.mp hdisj hmemC hd
          · exact ⟨x + h, hD, by abel⟩
        · rintro ⟨d, hd, rfl⟩
          refine ⟨?_, ?_⟩
          · have hmem := add_mem_vadd_finset g (Finset.mem_union_right C hd)
            rw [hg] at hmem
            exact Finset.mem_union.mp hmem
          · rcases mem_vadd_finset_iff.mp (hDsub hd) with ⟨h, hh, rfl⟩
            exact ⟨h, hh, by abel⟩
      have hE_eq_C : E = C ∩ cos := by
        ext y
        simp only [E, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hC | hD, hycos⟩
          · exact ⟨hC, hycos⟩
          · exact absurd hycos (Finset.disjoint_left.mp hcos_disj (hDsub hD))
        · rintro ⟨hC, hycos⟩
          exact ⟨Or.inl hC, hycos⟩
      obtain ⟨y, hyE⟩ := hE_eq_gD ▸ hDne.vadd_finset
      have hyC : y ∈ C := (Finset.mem_inter.mp (hE_eq_C ▸ hyE)).1
      have hycos : y ∈ cos := (Finset.mem_inter.mp (hE_eq_C ▸ hyE)).2
      rcases mem_vadd_finset_iff.mp hycos with ⟨hyh, hhyh, rfl⟩
      have hcos_sub_C : cos ⊆ C := by
        intro z hz
        rcases mem_vadd_finset_iff.mp hz with ⟨zh, hzh, rfl⟩
        have hdiff : zh - hyh ∈ kneserStab C := by
          rw [← hH]
          exact H.sub_mem (mem_subgroupFinset.mp hzh) (mem_subgroupFinset.mp hhyh)
        have hmem := add_mem_vadd_finset (zh - hyh) hyC
        rw [mem_kneserStab.mp hdiff] at hmem
        have : zh - hyh + ((g + x) + hyh) = (g + x) + zh := by abel
        rwa [this] at hmem
      have hcos_sub_E : cos ⊆ E := by
        rw [hE_eq_C]
        exact Finset.subset_inter hcos_sub_C Finset.Subset.rfl
      have hcard_le := Finset.card_le_card hcos_sub_E
      rw [hE_eq_gD, Finset.card_vadd_finset, Finset.card_vadd_finset] at hcard_le
      omega
    refine kneserStab_of_subset ?_
    intro y hy
    rcases mem_vadd_finset_iff.mp hy with ⟨d, hd, rfl⟩
    have hmemCD : g + d ∈ C ∪ D := by
      have hmem := add_mem_vadd_finset g (Finset.mem_union_right C hd)
      rwa [hg] at hmem
    rcases Finset.mem_union.mp hmemCD with hC | hD
    · exfalso
      have hneg : -g ∈ kneserStab C := by rw [← hH]; exact H.neg_mem hgH
      have hmemC := add_mem_vadd_finset (-g) hC
      rw [mem_kneserStab.mp hneg] at hmemC
      have : -g + (g + d) = d := by abel
      rw [this] at hmemC
      exact Finset.disjoint_left.mp hdisj hmemC hd
    · exact hD
  · intro hg
    have hgC : g +ᵥ C = C := mem_kneserStab.mp (hH ▸ hDle (mem_kneserStab.mpr hg))
    rw [Finset.vadd_finset_union, hgC, hg]

private lemma kneser_fiber_card_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K L : AddSubgroup G} (hKL : K ≤ L) [DecidableEq (G ⧸ L)] [DecidableEq (G ⧸ K)]
    {E : Finset G} (hinv : ∀ k ∈ K, k +ᵥ E = E) (z : G ⧸ L) :
    (E.filter (fun x => QuotientAddGroup.mk' L x = z)).card =
      ((E.filter (fun x => QuotientAddGroup.mk' L x = z)).card / (subgroupFinset K).card) *
        (subgroupFinset K).card := by
  have hinvz : ∀ k ∈ K, k +ᵥ E.filter (fun x => QuotientAddGroup.mk' L x = z) =
      E.filter (fun x => QuotientAddGroup.mk' L x = z) := by
    intro k hk
    refine kneserStab_of_subset ?_
    intro x hx
    rcases mem_vadd_finset_iff.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_filter.mp hy with ⟨hyE, hyz⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hmem := add_mem_vadd_finset k hyE
      rwa [hinv k hk] at hmem
    · have h0 : QuotientAddGroup.mk' L k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr (hKL hk)
      rw [map_add, h0, zero_add, hyz]
  have hmul := card_eq_image_mul_subgroupFinset K hinvz
  rw [hmul, Nat.mul_div_cancel _ (subgroupFinset_card_pos K)]

private lemma kneser_fiber_div_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {L : AddSubgroup G} [DecidableEq (G ⧸ L)] {E : Finset G} {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hLcard : (subgroupFinset L).card = k₁ * k₂) (z : G ⧸ L)
    (hcard : (E.filter (fun x => QuotientAddGroup.mk' L x = z)).card =
      ((E.filter (fun x => QuotientAddGroup.mk' L x = z)).card / k₁) * k₁) :
    (E.filter (fun x => QuotientAddGroup.mk' L x = z)).card / k₁ ≤ k₂ := by
  set Ez := E.filter (fun x => QuotientAddGroup.mk' L x = z)
  by_cases hne : Ez.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : Ez ⊆ x₀ +ᵥ subgroupFinset L := by
      intro x hx
      have hmk : QuotientAddGroup.mk' L x = QuotientAddGroup.mk' L x₀ :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm
      have hdiff : x - x₀ ∈ L := by
        have : QuotientAddGroup.mk' L (x - x₀) = 0 := by rw [map_sub, hmk, sub_self]
        exact (QuotientAddGroup.eq_zero_iff (x - x₀)).mp this
      exact mem_vadd_finset_iff.mpr ⟨x - x₀, mem_subgroupFinset.mpr hdiff, add_sub_cancel x₀ x⟩
    have hc := Finset.card_le_card hsub
    rw [hcard, Finset.card_vadd_finset, hLcard] at hc
    exact Nat.le_of_mul_le_mul_right (by linarith) hk₁
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.zero_div]
    exact Nat.zero_le k₂

private lemma kneser_card_ge_of_inv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : AddSubgroup G} {E : Finset G} (hEne : E.Nonempty)
    (hinv : ∀ k ∈ K, k +ᵥ E = E) : (subgroupFinset K).card ≤ E.card := by
  obtain ⟨x₀, hx₀⟩ := hEne
  have hsub : x₀ +ᵥ subgroupFinset K ⊆ E := by
    intro x hx
    rcases mem_vadd_finset_iff.mp hx with ⟨a, ha, rfl⟩
    have hmem := add_mem_vadd_finset a hx₀
    rw [hinv a (mem_subgroupFinset.mp ha), add_comm] at hmem
    exact hmem
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_vadd_finset] at hc

private lemma kneser_inter_inv_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Q K₁ K₂ : AddSubgroup G} (hK₁ : K₁ ≤ Q) (hK₂ : K₂ ≤ Q) (hinf : K₁ ⊓ K₂ = ⊥)
    {E₁ E₂ : Finset G} (hE₁ne : E₁.Nonempty) (hE₂ne : E₂.Nonempty)
    (hE₁sub : E₁ ⊆ subgroupFinset Q) (hE₂sub : E₂ ⊆ subgroupFinset Q)
    (hE₁inv : ∀ k ∈ K₁, k +ᵥ E₁ = E₁) (hE₂inv : ∀ k ∈ K₂, k +ᵥ E₂ = E₂) :
    (E₁ ∩ E₂).card + (subgroupFinset K₁).card + (subgroupFinset K₂).card ≤
      E₁.card + E₂.card + 1 := by
  let k₁ : ℕ := (subgroupFinset K₁).card
  let k₂ : ℕ := (subgroupFinset K₂).card
  have hk₁_pos : 0 < k₁ := subgroupFinset_card_pos K₁
  have hk₂_pos : 0 < k₂ := subgroupFinset_card_pos K₂
  let L : AddSubgroup G :=
    { carrier := {x : G | ∃ a ∈ K₁, ∃ b ∈ K₂, a + b = x}
      zero_mem' := ⟨0, K₁.zero_mem, 0, K₂.zero_mem, zero_add 0⟩
      add_mem' := by
        rintro x y ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, K₁.add_mem ha₁ ha₂, b₁ + b₂, K₂.add_mem hb₁ hb₂, by abel⟩
      neg_mem' := by
        rintro x ⟨a, ha, b, hb, rfl⟩
        exact ⟨-a, K₁.neg_mem ha, -b, K₂.neg_mem hb, by abel⟩ }
  have hK₁L : K₁ ≤ L := fun a ha => ⟨a, ha, 0, K₂.zero_mem, add_zero a⟩
  have hK₂L : K₂ ≤ L := fun b hb => ⟨0, K₁.zero_mem, b, hb, zero_add b⟩
  have hLcard : (subgroupFinset L).card = k₁ * k₂ := by
    have hbij : (subgroupFinset K₁ ×ˢ subgroupFinset K₂).card = (subgroupFinset L).card := by
      refine Finset.card_bij (fun ab _ => ab.1 + ab.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact mem_subgroupFinset.mpr
          ⟨a, mem_subgroupFinset.mp ha, b, mem_subgroupFinset.mp hb, rfl⟩
      · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        rcases Finset.mem_product.mp h1 with ⟨ha₁, hb₁⟩
        rcases Finset.mem_product.mp h2 with ⟨ha₂, hb₂⟩
        have hdiff1 : a₁ - a₂ ∈ K₁ :=
          K₁.sub_mem (mem_subgroupFinset.mp ha₁) (mem_subgroupFinset.mp ha₂)
        have hdiff2 : a₁ - a₂ ∈ K₂ := by
          have : a₁ - a₂ = b₂ - b₁ := by
            calc a₁ - a₂ = (a₁ + b₁) - (a₂ + b₁) := by abel
              _ = (a₂ + b₂) - (a₂ + b₁) := by rw [heq]
              _ = b₂ - b₁ := by abel
          rw [this]
          exact K₂.sub_mem (mem_subgroupFinset.mp hb₂) (mem_subgroupFinset.mp hb₁)
        have ha : a₁ = a₂ := by
          have hmem : a₁ - a₂ ∈ K₁ ⊓ K₂ := ⟨hdiff1, hdiff2⟩
          rw [hinf, AddSubgroup.mem_bot] at hmem
          exact sub_eq_zero.mp hmem
        have hb : b₁ = b₂ := by rw [ha] at heq; exact add_left_cancel heq
        exact Prod.ext ha hb
      · intro x hx
        rcases mem_subgroupFinset.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact ⟨(a, b), Finset.mem_product.mpr
          ⟨mem_subgroupFinset.mpr ha, mem_subgroupFinset.mpr hb⟩, rfl⟩
    rw [← hbij, Finset.card_product]
  have hfinL : Finite (G ⧸ L) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective L)
  have : Fintype (G ⧸ L) := Fintype.ofFinite (G ⧸ L)
  have : DecidableEq (G ⧸ L) := Classical.decEq (G ⧸ L)
  have : DecidableEq (G ⧸ K₁) := Classical.decEq (G ⧸ K₁)
  have : DecidableEq (G ⧸ K₂) := Classical.decEq (G ⧸ K₂)
  let πL := QuotientAddGroup.mk' L
  let SL : Finset (G ⧸ L) := (subgroupFinset Q).image πL
  let E₁z : (G ⧸ L) → Finset G := fun z => E₁.filter (fun x => πL x = z)
  let E₂z : (G ⧸ L) → Finset G := fun z => E₂.filter (fun x => πL x = z)
  let u : (G ⧸ L) → ℕ := fun z => (E₁z z).card / k₁
  let v : (G ⧸ L) → ℕ := fun z => (E₂z z).card / k₂
  have hE₁z_card : ∀ z, (E₁z z).card = u z * k₁ := fun z => kneser_fiber_card_mul hK₁L hE₁inv z
  have hE₂z_card : ∀ z, (E₂z z).card = v z * k₂ := fun z => kneser_fiber_card_mul hK₂L hE₂inv z
  have hu_le : ∀ z, u z ≤ k₂ := fun z => kneser_fiber_div_le hk₁_pos hLcard z (hE₁z_card z)
  have hv_le : ∀ z, v z ≤ k₁ :=
    fun z => kneser_fiber_div_le hk₂_pos (hLcard.trans (mul_comm k₁ k₂)) z (hE₂z_card z)
  have hinter_z : ∀ z, (E₁z z ∩ E₂z z).card ≤ u z * v z := by
    intro z
    let dom := (E₁z z ∩ E₂z z) ×ˢ (subgroupFinset K₁ ×ˢ subgroupFinset K₂)
    let cod := E₁z z ×ˢ E₂z z
    have hinj : dom.card ≤ cod.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1 + p.2.1, p.1 + p.2.2)) ?_ ?_
      · rintro ⟨x, a, b⟩ hp
        dsimp only
        rcases Finset.mem_product.mp hp with ⟨hx, hab⟩
        dsimp only at hx hab
        rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        dsimp only at ha hb
        have haK : a ∈ K₁ := mem_subgroupFinset.mp ha
        have hbK : b ∈ K₂ := mem_subgroupFinset.mp hb
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rcases Finset.mem_filter.mp hx1 with ⟨hxE, hxz⟩
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · have hmem := add_mem_vadd_finset a hxE
            rw [hE₁inv a haK, add_comm] at hmem
            exact hmem
          · have h0 : πL a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr (hK₁L haK)
            rw [map_add, hxz, h0, add_zero]
        · rcases Finset.mem_filter.mp hx2 with ⟨hxE, hxz⟩
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · have hmem := add_mem_vadd_finset b hxE
            rw [hE₂inv b hbK, add_comm] at hmem
            exact hmem
          · have h0 : πL b = 0 := (QuotientAddGroup.eq_zero_iff b).mpr (hK₂L hbK)
            rw [map_add, hxz, h0, add_zero]
      · rintro ⟨x₁, a₁, b₁⟩ hp1 ⟨x₂, a₂, b₂⟩ hp2 heq
        rcases Finset.mem_product.mp hp1 with ⟨_, hab1⟩
        rcases Finset.mem_product.mp hp2 with ⟨_, hab2⟩
        rcases Finset.mem_product.mp hab1 with ⟨ha₁, hb₁⟩
        rcases Finset.mem_product.mp hab2 with ⟨ha₂, hb₂⟩
        have heq1 : x₁ + a₁ = x₂ + a₂ := congrArg Prod.fst heq
        have heq2 : x₁ + b₁ = x₂ + b₂ := congrArg Prod.snd heq
        have hdiff1 : x₁ - x₂ ∈ K₁ := by
          have : x₁ - x₂ = a₂ - a₁ := by
            calc x₁ - x₂ = (x₁ + a₁) - (x₂ + a₁) := by abel
              _ = (x₂ + a₂) - (x₂ + a₁) := by rw [heq1]
              _ = a₂ - a₁ := by abel
          rw [this]
          exact K₁.sub_mem (mem_subgroupFinset.mp ha₂) (mem_subgroupFinset.mp ha₁)
        have hdiff2 : x₁ - x₂ ∈ K₂ := by
          have : x₁ - x₂ = b₂ - b₁ := by
            calc x₁ - x₂ = (x₁ + b₁) - (x₂ + b₁) := by abel
              _ = (x₂ + b₂) - (x₂ + b₁) := by rw [heq2]
              _ = b₂ - b₁ := by abel
          rw [this]
          exact K₂.sub_mem (mem_subgroupFinset.mp hb₂) (mem_subgroupFinset.mp hb₁)
        have hx_eq : x₁ = x₂ := by
          have hmem : x₁ - x₂ ∈ K₁ ⊓ K₂ := ⟨hdiff1, hdiff2⟩
          rw [hinf, AddSubgroup.mem_bot] at hmem
          exact sub_eq_zero.mp hmem
        subst hx_eq
        exact Prod.ext rfl (Prod.ext (add_left_cancel heq1) (add_left_cancel heq2))
    have hmul : (E₁z z ∩ E₂z z).card * (k₁ * k₂) ≤ (u z * v z) * (k₁ * k₂) := by
      have hdom : dom.card = (E₁z z ∩ E₂z z).card * (k₁ * k₂) := by
        simp [dom, k₁, k₂, Finset.card_product]
      have hcod : cod.card = (u z * v z) * (k₁ * k₂) := by
        rw [Finset.card_product, hE₁z_card z, hE₂z_card z]; ring
      rw [← hdom, ← hcod]
      exact hinj
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hk₁_pos hk₂_pos)
  have hsum_E₁ : ∑ z ∈ SL, u z * k₁ = E₁.card := by
    calc ∑ z ∈ SL, u z * k₁
        = ∑ z ∈ SL, (E₁z z).card := Finset.sum_congr rfl fun z _ => (hE₁z_card z).symm
      _ = E₁.card := (Finset.card_eq_sum_card_fiberwise fun x hx =>
            Finset.mem_image_of_mem πL (hE₁sub hx)).symm
  have hsum_E₂ : ∑ z ∈ SL, v z * k₂ = E₂.card := by
    calc ∑ z ∈ SL, v z * k₂
        = ∑ z ∈ SL, (E₂z z).card := Finset.sum_congr rfl fun z _ => (hE₂z_card z).symm
      _ = E₂.card := (Finset.card_eq_sum_card_fiberwise fun x hx =>
            Finset.mem_image_of_mem πL (hE₂sub hx)).symm
  have hsum_inter : (E₁ ∩ E₂).card = ∑ z ∈ SL, (E₁z z ∩ E₂z z).card := by
    have hfib : (E₁ ∩ E₂).card = ∑ z ∈ SL, ((E₁ ∩ E₂).filter (fun x => πL x = z)).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx =>
        Finset.mem_image_of_mem πL (hE₁sub (Finset.mem_inter.mp hx).1)
    rw [hfib]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    ext x
    simp only [E₁z, E₂z, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hE₁_ge_k₁ : k₁ ≤ E₁.card := kneser_card_ge_of_inv hE₁ne hE₁inv
  have hE₂_ge_k₂ : k₂ ≤ E₂.card := kneser_card_ge_of_inv hE₂ne hE₂inv
  by_cases hex : ∃ z₀ ∈ SL, 1 ≤ u z₀ ∧ 1 ≤ v z₀
  · obtain ⟨z₀, hz₀, hu0, hv0⟩ := hex
    have h0 : u z₀ * v z₀ + k₁ + k₂ ≤ u z₀ * k₁ + v z₀ * k₂ + 1 := by
      have hu0' : u z₀ ≤ k₂ := hu_le z₀
      have hv0' : v z₀ ≤ k₁ := hv_le z₀
      zify; nlinarith
    have hrest : ∑ z ∈ SL.erase z₀, u z * v z ≤
        ∑ z ∈ SL.erase z₀, (u z * k₁ + v z * k₂) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have h1 : u z * v z ≤ u z * k₁ := Nat.mul_le_mul_left (u z) (hv_le z)
      omega
    have htot : (∑ z ∈ SL, u z * v z) + k₁ + k₂ ≤
        (∑ z ∈ SL, (u z * k₁ + v z * k₂)) + 1 := by
      rw [← Finset.add_sum_erase SL (fun z => u z * v z) hz₀,
        ← Finset.add_sum_erase SL (fun z => u z * k₁ + v z * k₂) hz₀]
      omega
    rw [Finset.sum_add_distrib, hsum_E₁, hsum_E₂] at htot
    have hle : (E₁ ∩ E₂).card ≤ ∑ z ∈ SL, u z * v z := by
      rw [hsum_inter]
      exact Finset.sum_le_sum fun z _ => hinter_z z
    omega
  · push Not at hex
    have hzero : (E₁ ∩ E₂).card = 0 := by
      rw [hsum_inter]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hle := hinter_z z
      by_cases hu : u z = 0
      · rw [hu, zero_mul] at hle; omega
      · have hv : v z = 0 := by have := hex z hz (by omega); omega
        rw [hv, mul_zero] at hle; omega
    omega

private lemma kneser_coset_inter_addSub {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H H' : AddSubgroup G} (hH' : H' ≤ H) (z₀ : G) (U : Finset G) :
    addSubgroupFinset U H' ∩ (z₀ +ᵥ subgroupFinset H) =
      addSubgroupFinset (U ∩ (z₀ +ᵥ subgroupFinset H)) H' := by
  ext z
  simp only [Finset.mem_inter, mem_addSubgroupFinset, mem_vadd_finset_iff, mem_subgroupFinset]
  constructor
  · rintro ⟨⟨u, hu, hzu⟩, ⟨h, hh, rfl⟩⟩
    refine ⟨u, ⟨hu, ?_⟩, hzu⟩
    refine ⟨u - z₀, ?_, add_sub_cancel z₀ u⟩
    have heq : u - z₀ = h - (z₀ + h - u) := by abel
    rw [heq]
    exact H.sub_mem hh (hH' hzu)
  · rintro ⟨u, ⟨hu, ⟨h, hh, rfl⟩⟩, hzu⟩
    refine ⟨⟨z₀ + h, hu, hzu⟩, ?_⟩
    refine ⟨h + (z - (z₀ + h)), H.add_mem hh (hH' hzu), by abel⟩

private lemma kneser_stab_le_of_shift_sub {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Q : AddSubgroup G} {S : Finset G} {x₀ : G}
    (hSne : S.Nonempty) (hsub : (-x₀) +ᵥ S ⊆ subgroupFinset Q) :
    kneserStab S ≤ Q := by
  intro g hg
  obtain ⟨d, hd⟩ := hSne
  have hd_s : (-x₀) + d ∈ (-x₀) +ᵥ S := add_mem_vadd_finset (-x₀) hd
  have hgd : g + ((-x₀) + d) ∈ (-x₀) +ᵥ S := by
    have hst : g ∈ kneserStab ((-x₀) +ᵥ S) := by rwa [kneserStab_vadd]
    have hmem := add_mem_vadd_finset g hd_s
    rwa [mem_kneserStab.mp hst] at hmem
  have h1 : (-x₀) + d ∈ Q := mem_subgroupFinset.mp (hsub hd_s)
  have h2 : g + ((-x₀) + d) ∈ Q := mem_subgroupFinset.mp (hsub hgd)
  have : g = (g + ((-x₀) + d)) - ((-x₀) + d) := by abel
  exact this ▸ Q.sub_mem h2 h1

private lemma kneser_sdiff_inv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Q K : AddSubgroup G} (hKQ : K ≤ Q) {S : Finset G} (hKinv : ∀ k ∈ K, k +ᵥ S = S) :
    ∀ k ∈ K, k +ᵥ (subgroupFinset Q \ S) = subgroupFinset Q \ S := by
  intro k hk
  refine kneserStab_of_subset ?_
  intro z hz
  rcases mem_vadd_finset_iff.mp hz with ⟨y, hy, rfl⟩
  rcases Finset.mem_sdiff.mp hy with ⟨hyQ, hynot⟩
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · exact mem_subgroupFinset.mpr (Q.add_mem (hKQ hk) (mem_subgroupFinset.mp hyQ))
  · intro hmem
    have hmem2 := add_mem_vadd_finset (-k) hmem
    rw [hKinv (-k) (K.neg_mem hk)] at hmem2
    have hsimp : -k + (k + y) = y := by abel
    rw [hsimp] at hmem2
    exact hynot hmem2

private lemma kneser_aux : ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G), A.Nonempty → B.Nonempty →
    (A + B).card + A.card ≤ n →
    (addSubgroupFinset A (kneserStab (A + B))).card +
      (addSubgroupFinset B (kneserStab (A + B))).card ≤
      (A + B).card + (subgroupFinset (kneserStab (A + B))).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ A B hA hB hmeas
    set K : AddSubgroup G := kneserStab (A + B)
    by_cases hKbot : K = ⊥
    · rw [hKbot, addSubgroupFinset_bot, addSubgroupFinset_bot,
        (subgroupFinset_card_eq_one_iff ⊥).mpr rfl]
      by_cases hA1 : A.card = 1
      · rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
        have : ({a} + B).card = B.card := by
          rw [Finset.singleton_add, Finset.card_vadd_finset]
        omega
      · have hA2 : 2 ≤ A.card := by have := hA.card_pos; omega
        have hex_shift : ∃ e : G, (A ∩ (e +ᵥ B)).Nonempty ∧ (A ∩ (e +ᵥ B)).card < A.card := by
          by_contra hno
          push Not at hno
          obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
          have hBinv : (a₂ - a₁) +ᵥ B ⊆ B := by
            intro x hx
            rcases mem_vadd_finset_iff.mp hx with ⟨b, hb, rfl⟩
            have hne_inter : (A ∩ ((a₁ - b) +ᵥ B)).Nonempty :=
              ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, mem_vadd_finset_iff.mpr ⟨b, hb, by abel⟩⟩⟩
            have hge := hno (a₁ - b) hne_inter
            have hsubA : A ⊆ (a₁ - b) +ᵥ B := by
              have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hge
              rw [← heq]
              exact Finset.inter_subset_right
            rcases mem_vadd_finset_iff.mp (hsubA ha₂) with ⟨b', hb', heq⟩
            have hbb' : (a₂ - a₁) + b = b' := by
              calc (a₂ - a₁) + b = ((a₁ - b) + b') - a₁ + b := by rw [heq]
                _ = b' := by abel
            exact hbb' ▸ hb'
          have hmemK : a₂ - a₁ ∈ K := kneserStab_add_le A B (kneserStab_of_subset hBinv)
          rw [hKbot, AddSubgroup.mem_bot, sub_eq_zero] at hmemK
          exact hne hmemK.symm
        obtain ⟨e, hAB_ne, hAB_lt⟩ := hex_shift
        set B' : Finset G := e +ᵥ B
        have hB'_card : B'.card = B.card := Finset.card_vadd_finset e B
        have hAB'_eq : A + B' = e +ᵥ (A + B) := by
          calc A + B' = (e +ᵥ B) + A := add_comm A B'
            _ = e +ᵥ (B + A) := vadd_add_assoc e B A
            _ = e +ᵥ (A + B) := by rw [add_comm B A]
        have hAB'_card : (A + B').card = (A + B).card := by
          rw [hAB'_eq, Finset.card_vadd_finset]
        have hK'_bot : kneserStab (A + B') = ⊥ := by
          rw [hAB'_eq, kneserStab_vadd]; exact hKbot
        suffices hgoal : A.card + B'.card ≤ (A + B').card + 1 by omega
        let IsConv : Finset G → Prop := fun C =>
          C ⊆ A + B' ∧ C.Nonempty ∧
            (A ∩ B').card + (addSubgroupFinset (A ∪ B') (kneserStab C)).card ≤
              C.card + (subgroupFinset (kneserStab C)).card
        have hC₀_conv : IsConv ((A ∩ B') + (A ∪ B')) := by
          set C₀ := (A ∩ B') + (A ∪ B')
          have hsub : C₀ ⊆ A + B' := by
            intro x hx
            rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
            rcases Finset.mem_inter.mp hu with ⟨huA, huB⟩
            rcases Finset.mem_union.mp hv with hvA | hvB
            · rw [add_comm u v]; exact Finset.add_mem_add hvA huB
            · exact Finset.add_mem_add huA hvB
          have hne_u : (A ∪ B').Nonempty := hA.mono Finset.subset_union_left
          have hC₀_ne : C₀.Nonempty := hAB_ne.add hne_u
          have hmeas0 : C₀.card + (A ∩ B').card < n := by
            have := Finset.card_le_card hsub; omega
          have hih0' : (addSubgroupFinset (A ∩ B') (kneserStab C₀)).card +
              (addSubgroupFinset (A ∪ B') (kneserStab C₀)).card ≤
              C₀.card + (subgroupFinset (kneserStab C₀)).card :=
            ih (C₀.card + (A ∩ B').card) hmeas0 G (A ∩ B') (A ∪ B') hAB_ne hne_u le_rfl
          have hle1 : (A ∩ B').card ≤ (addSubgroupFinset (A ∩ B') (kneserStab C₀)).card :=
            Finset.card_le_card (subset_addSubgroupFinset _ _)
          refine ⟨hsub, hC₀_ne, ?_⟩
          change (A ∩ B').card + (addSubgroupFinset (A ∪ B') (kneserStab C₀)).card ≤
            C₀.card + (subgroupFinset (kneserStab C₀)).card
          omega
        have hex_min : ∃ C : Finset G, IsConv C ∧ ∀ C' : Finset G, IsConv C' →
            (subgroupFinset (kneserStab C)).card ≤ (subgroupFinset (kneserStab C')).card := by
          classical
          have hex : ∃ m : ℕ, ∃ C : Finset G,
              IsConv C ∧ (subgroupFinset (kneserStab C)).card = m :=
            ⟨(subgroupFinset (kneserStab ((A ∩ B') + (A ∪ B')))).card,
              (A ∩ B') + (A ∪ B'), hC₀_conv, rfl⟩
          obtain ⟨C, hC, hCm⟩ := Nat.find_spec hex
          refine ⟨C, hC, fun C' hC' => ?_⟩
          rw [hCm]
          exact Nat.find_min' hex ⟨C', hC', rfl⟩
        obtain ⟨C, ⟨hCsub, hCne, hCineq⟩, hCmin⟩ := hex_min
        set H : AddSubgroup G := kneserStab C
        by_cases hHbot : H = ⊥
        · rw [hHbot, addSubgroupFinset_bot, (subgroupFinset_card_eq_one_iff ⊥).mpr rfl] at hCineq
          have hCU : (A ∩ B').card + (A ∪ B').card = A.card + B'.card := by
            rw [add_comm, Finset.card_union_add_card_inter]
          have hCle : C.card ≤ (A + B').card := Finset.card_le_card hCsub
          omega
        · exfalso
          have hex_ab : ∃ a ∈ A, ∃ b ∈ B', ¬ ((a + b) +ᵥ subgroupFinset H ⊆ A + B') := by
            by_contra hall
            push Not at hall
            have hH_le : H ≤ kneserStab (A + B') := by
              intro h hh
              refine kneserStab_of_subset ?_
              intro y hy
              rcases mem_vadd_finset_iff.mp hy with ⟨z, hz, rfl⟩
              rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
              have hmem := add_mem_vadd_finset (a + b) (mem_subgroupFinset.mpr hh)
              rw [add_comm h (a + b)]
              exact hall a ha b hb hmem
            apply hHbot
            rw [eq_bot_iff, ← hK'_bot]
            exact hH_le
          obtain ⟨a, ha, b, hb, hnot_sub⟩ := hex_ab
          have hdisj_cos : Disjoint C ((a + b) +ᵥ subgroupFinset H) := by
            rw [Finset.disjoint_left]
            intro y hyC hycos
            rcases mem_vadd_finset_iff.mp hycos with ⟨h₁, hh₁, rfl⟩
            apply hnot_sub
            intro z hz
            rcases mem_vadd_finset_iff.mp hz with ⟨h₂, hh₂, rfl⟩
            have hdiff : h₂ - h₁ ∈ kneserStab C :=
              H.sub_mem (mem_subgroupFinset.mp hh₂) (mem_subgroupFinset.mp hh₁)
            have hmemC := add_mem_vadd_finset (h₂ - h₁) hyC
            rw [mem_kneserStab.mp hdiff] at hmemC
            have : h₂ - h₁ + ((a + b) + h₁) = (a + b) + h₂ := by abel
            rw [this] at hmemC
            exact hCsub hmemC
          set X : Finset G := a +ᵥ subgroupFinset H
          set Y : Finset G := b +ᵥ subgroupFinset H
          set A₁ : Finset G := A ∩ X
          set B₁ : Finset G := B' ∩ Y
          set A₂ : Finset G := A ∩ Y
          set B₂ : Finset G := B' ∩ X
          have hA₁ne : A₁.Nonempty :=
            ⟨a, Finset.mem_inter.mpr ⟨ha, mem_vadd_finset_iff.mpr
              ⟨0, mem_subgroupFinset.mpr H.zero_mem, add_zero a⟩⟩⟩
          have hB₁ne : B₁.Nonempty :=
            ⟨b, Finset.mem_inter.mpr ⟨hb, mem_vadd_finset_iff.mpr
              ⟨0, mem_subgroupFinset.mpr H.zero_mem, add_zero b⟩⟩⟩
          have hD₁_sub_cos : A₁ + B₁ ⊆ (a + b) +ᵥ subgroupFinset H := by
            intro y hy
            rcases Finset.mem_add.mp hy with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
            rcases mem_vadd_finset_iff.mp (Finset.mem_inter.mp hx₁).2 with ⟨h₁, hh₁, rfl⟩
            rcases mem_vadd_finset_iff.mp (Finset.mem_inter.mp hy₁).2 with ⟨h₂, hh₂, rfl⟩
            exact mem_vadd_finset_iff.mpr
              ⟨h₁ + h₂, mem_subgroupFinset.mpr
                (H.add_mem (mem_subgroupFinset.mp hh₁) (mem_subgroupFinset.mp hh₂)), by abel⟩
          have hD₁_sub_AB : A₁ + B₁ ⊆ A + B' :=
            Finset.add_subset_add Finset.inter_subset_left Finset.inter_subset_left
          have hD₁_lt : (A₁ + B₁).card < (subgroupFinset H).card := by
            have hss : A₁ + B₁ ⊂ (a + b) +ᵥ subgroupFinset H :=
              ⟨hD₁_sub_cos, fun h => hnot_sub (h.trans hD₁_sub_AB)⟩
            have hc := Finset.card_lt_card hss
            rwa [Finset.card_vadd_finset] at hc
          have hX_sub_U : X ⊆ addSubgroupFinset (A ∪ B') H := by
            intro z hz
            rcases mem_vadd_finset_iff.mp hz with ⟨h, hh, rfl⟩
            exact mem_addSubgroupFinset.mpr
              ⟨a, Finset.mem_union_left B' ha, by rw [add_sub_cancel_left]; exact mem_subgroupFinset.mp hh⟩
          have hY_sub_U : Y ⊆ addSubgroupFinset (A ∪ B') H := by
            intro z hz
            rcases mem_vadd_finset_iff.mp hz with ⟨h, hh, rfl⟩
            exact mem_addSubgroupFinset.mpr
              ⟨b, Finset.mem_union_right A hb, by rw [add_sub_cancel_left]; exact mem_subgroupFinset.mp hh⟩
          by_cases hcase : X = Y ∨ ¬ A₂.Nonempty ∨ ¬ B₂.Nonempty
          · set C₁ := C ∪ (A₁ + B₁)
            set H₁ := kneserStab (A₁ + B₁)
            have hdisj1 : Disjoint C (A₁ + B₁) := hdisj_cos.mono_right hD₁_sub_cos
            obtain ⟨hstab1, hH₁lt⟩ := kneser_stab_union_coset_part (H := H) rfl
              (hA₁ne.add hB₁ne) hD₁_sub_cos hD₁_lt hdisj1
            have hstab1' : kneserStab C₁ = H₁ := hstab1
            have hH₁lt' : H₁ < H := hH₁lt
            have hmeas1 : (A₁ + B₁).card + A₁.card < n := by
              have hc1 : (A₁ + B₁).card < (A + B').card := by
                have hle : C.card + (A₁ + B₁).card ≤ (A + B').card := by
                  rw [← Finset.card_union_of_disjoint hdisj1]
                  exact Finset.card_le_card (Finset.union_subset hCsub hD₁_sub_AB)
                have := hCne.card_pos; omega
              have hc2 : A₁.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              omega
            have hih1' : (addSubgroupFinset A₁ H₁).card + (addSubgroupFinset B₁ H₁).card ≤
                (A₁ + B₁).card + (subgroupFinset H₁).card :=
              ih ((A₁ + B₁).card + A₁.card) hmeas1 G A₁ B₁ hA₁ne hB₁ne le_rfl
            have hU_sub : addSubgroupFinset (A ∪ B') H₁ ⊆ addSubgroupFinset (A ∪ B') H := by
              intro z hz
              rcases mem_addSubgroupFinset.mp hz with ⟨u, hu, hzu⟩
              exact mem_addSubgroupFinset.mpr ⟨u, hu, hH₁lt'.le hzu⟩
            have hdrop : (addSubgroupFinset (A ∪ B') H₁).card + (subgroupFinset H).card ≤
                (addSubgroupFinset (A ∪ B') H).card +
                  (addSubgroupFinset A₁ H₁).card + (addSubgroupFinset B₁ H₁).card := by
              have hsplit_cos : ∀ (Z : Finset G), Z ⊆ addSubgroupFinset (A ∪ B') H →
                  Z.card = (subgroupFinset H).card →
                  (addSubgroupFinset (A ∪ B') H₁).card + (subgroupFinset H).card ≤
                    (addSubgroupFinset (A ∪ B') H).card +
                      (addSubgroupFinset (A ∪ B') H₁ ∩ Z).card := by
                intro Z hZsub hZcard
                have hs1 := Finset.card_sdiff_add_card_inter (addSubgroupFinset (A ∪ B') H₁) Z
                have hs2 := Finset.card_sdiff_add_card_eq_card hZsub
                have hle : (addSubgroupFinset (A ∪ B') H₁ \ Z).card ≤
                    (addSubgroupFinset (A ∪ B') H \ Z).card :=
                  Finset.card_le_card (Finset.sdiff_subset_sdiff hU_sub Finset.Subset.rfl)
                omega
              rcases hcase with hXY | hA₂e | hB₂e
              · have hsp := hsplit_cos X hX_sub_U (Finset.card_vadd_finset a _)
                have hB'X : B' ∩ X = B₁ := by simp only [B₁, ← hXY]
                have hint : addSubgroupFinset (A ∪ B') H₁ ∩ X =
                    addSubgroupFinset A₁ H₁ ∪ addSubgroupFinset B₁ H₁ := by
                  rw [kneser_coset_inter_addSub hH₁lt'.le a (A ∪ B'),
                    Finset.union_inter_distrib_right, addSubgroupFinset_union]
                  change addSubgroupFinset A₁ H₁ ∪ addSubgroupFinset (B' ∩ X) H₁ = _
                  rw [hB'X]
                have hule : (addSubgroupFinset (A ∪ B') H₁ ∩ X).card ≤
                    (addSubgroupFinset A₁ H₁).card + (addSubgroupFinset B₁ H₁).card := by
                  rw [hint]; exact Finset.card_union_le _ _
                omega
              · have hA₂_eq : A₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA₂e
                have hsp := hsplit_cos Y hY_sub_U (Finset.card_vadd_finset b _)
                have hint : addSubgroupFinset (A ∪ B') H₁ ∩ Y = addSubgroupFinset B₁ H₁ := by
                  rw [kneser_coset_inter_addSub hH₁lt'.le b (A ∪ B'),
                    Finset.union_inter_distrib_right]
                  change addSubgroupFinset (A₂ ∪ B₁) H₁ = addSubgroupFinset B₁ H₁
                  rw [hA₂_eq, Finset.empty_union]
                rw [hint] at hsp; omega
              · have hB₂_eq : B₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB₂e
                have hsp := hsplit_cos X hX_sub_U (Finset.card_vadd_finset a _)
                have hint : addSubgroupFinset (A ∪ B') H₁ ∩ X = addSubgroupFinset A₁ H₁ := by
                  rw [kneser_coset_inter_addSub hH₁lt'.le a (A ∪ B'),
                    Finset.union_inter_distrib_right]
                  change addSubgroupFinset (A₁ ∪ B₂) H₁ = addSubgroupFinset A₁ H₁
                  rw [hB₂_eq, Finset.union_empty]
                rw [hint] at hsp; omega
            have hC₁_conv : IsConv C₁ := by
              refine ⟨Finset.union_subset hCsub hD₁_sub_AB, hCne.mono Finset.subset_union_left, ?_⟩
              change (A ∩ B').card + (addSubgroupFinset (A ∪ B') (kneserStab C₁)).card ≤
                C₁.card + (subgroupFinset (kneserStab C₁)).card
              rw [hstab1', Finset.card_union_of_disjoint hdisj1]
              omega
            have hle : (subgroupFinset H).card ≤ (subgroupFinset H₁).card := by
              have h0 := hCmin C₁ hC₁_conv; rwa [hstab1'] at h0
            have hlt : (subgroupFinset H₁).card < (subgroupFinset H).card :=
              subgroupFinset_card_lt_of_lt hH₁lt'
            omega
          · push Not at hcase
            obtain ⟨hXneY, hA₂ne, hB₂ne⟩ := hcase
            have hXY_disj : Disjoint X Y := by
              rw [Finset.disjoint_left]
              intro z hzX hzY
              rcases mem_vadd_finset_iff.mp hzX with ⟨h₁, hh₁, rfl⟩
              rcases mem_vadd_finset_iff.mp hzY with ⟨h₂, hh₂, heq⟩
              apply hXneY
              ext w
              simp only [X, Y, mem_vadd_finset_iff, mem_subgroupFinset]
              constructor
              · rintro ⟨h, hh, rfl⟩
                refine ⟨h + (h₂ - h₁),
                  H.add_mem hh (H.sub_mem (mem_subgroupFinset.mp hh₂) (mem_subgroupFinset.mp hh₁)),
                  ?_⟩
                have : a = b + h₂ - h₁ := by
                  calc a = (a + h₁) - h₁ := by abel
                    _ = (b + h₂) - h₁ := by rw [← heq]
                rw [this]; abel
              · rintro ⟨h, hh, rfl⟩
                refine ⟨h + (h₁ - h₂),
                  H.add_mem hh (H.sub_mem (mem_subgroupFinset.mp hh₁) (mem_subgroupFinset.mp hh₂)),
                  ?_⟩
                have : b = a + h₁ - h₂ := by
                  calc b = (b + h₂) - h₂ := by abel
                    _ = (a + h₁) - h₂ := by rw [heq]
                rw [this]; abel
            have hD₂_sub_cos : A₂ + B₂ ⊆ (a + b) +ᵥ subgroupFinset H := by
              intro y hy
              rcases Finset.mem_add.mp hy with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
              rcases mem_vadd_finset_iff.mp (Finset.mem_inter.mp hx₂).2 with ⟨h₁, hh₁, rfl⟩
              rcases mem_vadd_finset_iff.mp (Finset.mem_inter.mp hy₂).2 with ⟨h₂, hh₂, rfl⟩
              exact mem_vadd_finset_iff.mpr
                ⟨h₁ + h₂, mem_subgroupFinset.mpr
                  (H.add_mem (mem_subgroupFinset.mp hh₁) (mem_subgroupFinset.mp hh₂)), by abel⟩
            have hD₂_sub_AB : A₂ + B₂ ⊆ A + B' :=
              Finset.add_subset_add Finset.inter_subset_left Finset.inter_subset_left
            set D : Finset G := (A₁ + B₁) ∪ (A₂ + B₂)
            have hDne : D.Nonempty := (hA₁ne.add hB₁ne).mono Finset.subset_union_left
            have hD_sub_cos : D ⊆ (a + b) +ᵥ subgroupFinset H :=
              Finset.union_subset hD₁_sub_cos hD₂_sub_cos
            have hD_sub_AB : D ⊆ A + B' := Finset.union_subset hD₁_sub_AB hD₂_sub_AB
            have hD_lt : D.card < (subgroupFinset H).card := by
              have hss : D ⊂ (a + b) +ᵥ subgroupFinset H :=
                ⟨hD_sub_cos, fun h => hnot_sub (h.trans hD_sub_AB)⟩
              have hc := Finset.card_lt_card hss
              rwa [Finset.card_vadd_finset] at hc
            have hdisjD : Disjoint C D := hdisj_cos.mono_right hD_sub_cos
            set C' : Finset G := C ∪ D
            set H' : AddSubgroup G := kneserStab D
            obtain ⟨hstab', hH'lt⟩ := kneser_stab_union_coset_part (H := H) rfl
              hDne hD_sub_cos hD_lt hdisjD
            have hstab'' : kneserStab C' = H' := hstab'
            have hH'lt' : H' < H := hH'lt
            have hfinQ : Finite (G ⧸ H') := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective H')
            have : Fintype (G ⧸ H') := Fintype.ofFinite (G ⧸ H')
            have : DecidableEq (G ⧸ H') := Classical.decEq (G ⧸ H')
            let π := QuotientAddGroup.mk' H'
            let Q : AddSubgroup (G ⧸ H') := H.map π
            have hsubQ_eq : subgroupFinset Q = (subgroupFinset H).image π := by
              ext z
              simp only [mem_subgroupFinset, Finset.mem_image, Q, AddSubgroup.mem_map]
            have hH_inv_H' : ∀ h ∈ H', h +ᵥ subgroupFinset H = subgroupFinset H := by
              intro h hh
              refine kneserStab_of_subset ?_
              intro y hy
              rcases mem_vadd_finset_iff.mp hy with ⟨z, hz, rfl⟩
              exact mem_subgroupFinset.mpr (H.add_mem (hH'lt'.le hh) (mem_subgroupFinset.mp hz))
            have hQ_card : (subgroupFinset H).card =
                (subgroupFinset Q).card * (subgroupFinset H').card := by
              rw [hsubQ_eq]
              exact card_eq_image_mul_subgroupFinset H' hH_inv_H'
            have hD_card : D.card = (D.image π).card * (subgroupFinset H').card :=
              card_eq_image_mul_subgroupFinset H' fun _ hh => mem_kneserStab.mp hh
            let x₀ : G ⧸ H' := π (a + b)
            let pA₁ := A₁.image π
            let pB₁ := B₁.image π
            let pA₂ := A₂.image π
            let pB₂ := B₂.image π
            let pD₁ := pA₁ + pB₁
            let pD₂ := pA₂ + pB₂
            have hpD₁_eq : pD₁ = (A₁ + B₁).image π := (Finset.image_add π).symm
            have hpD₂_eq : pD₂ = (A₂ + B₂).image π := (Finset.image_add π).symm
            have hpD_union : D.image π = pD₁ ∪ pD₂ := by
              rw [Finset.image_union, hpD₁_eq, hpD₂_eq]
            have hD_lt_AB : D.card < (A + B').card := by
              have hle : C.card + D.card ≤ (A + B').card := by
                rw [← Finset.card_union_of_disjoint hdisjD]
                exact Finset.card_le_card (Finset.union_subset hCsub hD_sub_AB)
              have := hCne.card_pos; omega
            have hD₁_meas : pD₁.card + pA₁.card < n := by
              have h1 : pD₁.card ≤ (A₁ + B₁).card := hpD₁_eq ▸ Finset.card_image_le
              have h2 : (A₁ + B₁).card ≤ D.card := Finset.card_le_card Finset.subset_union_left
              have h4 : pA₁.card ≤ A₁.card := Finset.card_image_le
              have h5 : A₁.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              omega
            have hD₂_meas : pD₂.card + pA₂.card < n := by
              have h1 : pD₂.card ≤ (A₂ + B₂).card := hpD₂_eq ▸ Finset.card_image_le
              have h2 : (A₂ + B₂).card ≤ D.card := Finset.card_le_card Finset.subset_union_right
              have h4 : pA₂.card ≤ A₂.card := Finset.card_image_le
              have h5 : A₂.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              omega
            set K₁ : AddSubgroup (G ⧸ H') := kneserStab pD₁
            set K₂ : AddSubgroup (G ⧸ H') := kneserStab pD₂
            have hih1' : (addSubgroupFinset pA₁ K₁).card + (addSubgroupFinset pB₁ K₁).card ≤
                pD₁.card + (subgroupFinset K₁).card :=
              ih (pD₁.card + pA₁.card) hD₁_meas (G ⧸ H') pA₁ pB₁
                (hA₁ne.image π) (hB₁ne.image π) le_rfl
            have hih2' : (addSubgroupFinset pA₂ K₂).card + (addSubgroupFinset pB₂ K₂).card ≤
                pD₂.card + (subgroupFinset K₂).card :=
              ih (pD₂.card + pA₂.card) hD₂_meas (G ⧸ H') pA₂ pB₂
                (hA₂ne.image π) (hB₂ne.image π) le_rfl
            have hpD₁_le : pA₁.card + pB₁.card ≤ pD₁.card + (subgroupFinset K₁).card := by
              have h1 : pA₁.card ≤ (addSubgroupFinset pA₁ K₁).card :=
                Finset.card_le_card (subset_addSubgroupFinset _ _)
              have h2 : pB₁.card ≤ (addSubgroupFinset pB₁ K₁).card :=
                Finset.card_le_card (subset_addSubgroupFinset _ _)
              omega
            have hpD₂_le : pA₂.card + pB₂.card ≤ pD₂.card + (subgroupFinset K₂).card := by
              have h1 : pA₂.card ≤ (addSubgroupFinset pA₂ K₂).card :=
                Finset.card_le_card (subset_addSubgroupFinset _ _)
              have h2 : pB₂.card ≤ (addSubgroupFinset pB₂ K₂).card :=
                Finset.card_le_card (subset_addSubgroupFinset _ _)
              omega
            let sD₁ : Finset (G ⧸ H') := (-x₀) +ᵥ pD₁
            let sD₂ : Finset (G ⧸ H') := (-x₀) +ᵥ pD₂
            let sD : Finset (G ⧸ H') := (-x₀) +ᵥ (D.image π)
            have hsD_union : sD = sD₁ ∪ sD₂ := by
              dsimp only [sD, sD₁, sD₂]
              rw [hpD_union, Finset.vadd_finset_union]
            have hsD_sub_Q : sD ⊆ subgroupFinset Q := by
              intro z hz
              rcases mem_vadd_finset_iff.mp hz with ⟨w, hw, rfl⟩
              rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
              rcases mem_vadd_finset_iff.mp (hD_sub_cos hd) with ⟨h, hh, rfl⟩
              rw [hsubQ_eq]
              refine Finset.mem_image.mpr ⟨h, hh, ?_⟩
              simp only [x₀, map_add]
              abel
            have hsD₁_sub_Q : sD₁ ⊆ subgroupFinset Q :=
              (hsD_union ▸ Finset.subset_union_left).trans hsD_sub_Q
            have hsD₂_sub_Q : sD₂ ⊆ subgroupFinset Q :=
              (hsD_union ▸ Finset.subset_union_right).trans hsD_sub_Q
            have hK₁_le_Q : K₁ ≤ Q :=
              kneser_stab_le_of_shift_sub (hpD₁_eq ▸ (hA₁ne.add hB₁ne).image π) hsD₁_sub_Q
            have hK₂_le_Q : K₂ ≤ Q :=
              kneser_stab_le_of_shift_sub (hpD₂_eq ▸ (hA₂ne.add hB₂ne).image π) hsD₂_sub_Q
            have hK₁K₂_inf : K₁ ⊓ K₂ = ⊥ := by
              rw [eq_bot_iff]
              intro g hg
              have hgD : g ∈ kneserStab (D.image π) := by
                rw [mem_kneserStab, hpD_union, Finset.vadd_finset_union,
                  mem_kneserStab.mp hg.1, mem_kneserStab.mp hg.2]
              have hbot := kneserStab_image_eq_bot D
              rwa [← hbot]
            let E₁ : Finset (G ⧸ H') := subgroupFinset Q \ sD₁
            let E₂ : Finset (G ⧸ H') := subgroupFinset Q \ sD₂
            have hD_lt_Q : sD.card < (subgroupFinset Q).card := by
              have h1 : sD.card = (D.image π).card := Finset.card_vadd_finset (-x₀) _
              rw [hD_card, hQ_card] at hD_lt
              have := Nat.lt_of_mul_lt_mul_right hD_lt
              omega
            have hE₁ne : E₁.Nonempty := by
              rw [← Finset.card_pos]
              have h1 : E₁.card + sD₁.card = (subgroupFinset Q).card :=
                Finset.card_sdiff_add_card_eq_card hsD₁_sub_Q
              have h2 : sD₁.card ≤ sD.card :=
                Finset.card_le_card (hsD_union ▸ Finset.subset_union_left)
              omega
            have hE₂ne : E₂.Nonempty := by
              rw [← Finset.card_pos]
              have h1 : E₂.card + sD₂.card = (subgroupFinset Q).card :=
                Finset.card_sdiff_add_card_eq_card hsD₂_sub_Q
              have h2 : sD₂.card ≤ sD.card :=
                Finset.card_le_card (hsD_union ▸ Finset.subset_union_right)
              omega
            have hE₁inv : ∀ k ∈ K₁, k +ᵥ E₁ = E₁ :=
              kneser_sdiff_inv hK₁_le_Q fun _ hk =>
                mem_kneserStab.mp ((kneserStab_vadd (-x₀) pD₁).symm ▸ hk)
            have hE₂inv : ∀ k ∈ K₂, k +ᵥ E₂ = E₂ :=
              kneser_sdiff_inv hK₂_le_Q fun _ hk =>
                mem_kneserStab.mp ((kneserStab_vadd (-x₀) pD₂).symm ▸ hk)
            have hEinter := kneser_inter_inv_le hK₁_le_Q hK₂_le_Q hK₁K₂_inf hE₁ne hE₂ne
              Finset.sdiff_subset Finset.sdiff_subset hE₁inv hE₂inv
            have hEinter_eq : E₁ ∩ E₂ = subgroupFinset Q \ sD := by
              ext z
              simp only [E₁, E₂, hsD_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
              tauto
            have hQ1 : E₁.card + sD₁.card = (subgroupFinset Q).card :=
              Finset.card_sdiff_add_card_eq_card hsD₁_sub_Q
            have hQ2 : E₂.card + sD₂.card = (subgroupFinset Q).card :=
              Finset.card_sdiff_add_card_eq_card hsD₂_sub_Q
            have hQD : (E₁ ∩ E₂).card + sD.card = (subgroupFinset Q).card := by
              rw [hEinter_eq]; exact Finset.card_sdiff_add_card_eq_card hsD_sub_Q
            have hsD₁c : sD₁.card = pD₁.card := Finset.card_vadd_finset (-x₀) pD₁
            have hsD₂c : sD₂.card = pD₂.card := Finset.card_vadd_finset (-x₀) pD₂
            have hsDc : sD.card = (D.image π).card := Finset.card_vadd_finset (-x₀) (D.image π)
            have hq_bound : pA₁.card + pB₁.card + pA₂.card + pB₂.card ≤
                (D.image π).card + (subgroupFinset Q).card + 1 := by omega
            have hmul_bound :
                (addSubgroupFinset A₁ H').card + (addSubgroupFinset B₁ H').card +
                  (addSubgroupFinset A₂ H').card + (addSubgroupFinset B₂ H').card ≤
                  D.card + (subgroupFinset H).card + (subgroupFinset H').card := by
              have h1 := Nat.mul_le_mul_right (subgroupFinset H').card hq_bound
              rw [card_addSubgroupFinset_eq_image_mul A₁ H',
                card_addSubgroupFinset_eq_image_mul B₁ H',
                card_addSubgroupFinset_eq_image_mul A₂ H',
                card_addSubgroupFinset_eq_image_mul B₂ H', hD_card, hQ_card]
              dsimp only [pA₁, pB₁, pA₂, pB₂] at h1
              linarith
            have hU_sub : addSubgroupFinset (A ∪ B') H' ⊆ addSubgroupFinset (A ∪ B') H := by
              intro z hz
              rcases mem_addSubgroupFinset.mp hz with ⟨u, hu, hzu⟩
              exact mem_addSubgroupFinset.mpr ⟨u, hu, hH'lt'.le hzu⟩
            have hXY_sub_U : X ∪ Y ⊆ addSubgroupFinset (A ∪ B') H :=
              Finset.union_subset hX_sub_U hY_sub_U
            have hXY_card : (X ∪ Y).card = 2 * (subgroupFinset H).card := by
              rw [Finset.card_union_of_disjoint hXY_disj, Finset.card_vadd_finset,
                Finset.card_vadd_finset, two_mul]
            have hintX : addSubgroupFinset (A ∪ B') H' ∩ X =
                addSubgroupFinset A₁ H' ∪ addSubgroupFinset B₂ H' := by
              rw [kneser_coset_inter_addSub hH'lt'.le a (A ∪ B'),
                Finset.union_inter_distrib_right, addSubgroupFinset_union]
            have hintY : addSubgroupFinset (A ∪ B') H' ∩ Y =
                addSubgroupFinset A₂ H' ∪ addSubgroupFinset B₁ H' := by
              rw [kneser_coset_inter_addSub hH'lt'.le b (A ∪ B'),
                Finset.union_inter_distrib_right, addSubgroupFinset_union]
            have hdrop2 : (addSubgroupFinset (A ∪ B') H').card + 2 * (subgroupFinset H).card ≤
                (addSubgroupFinset (A ∪ B') H).card +
                  (addSubgroupFinset A₁ H').card + (addSubgroupFinset B₂ H').card +
                  (addSubgroupFinset A₂ H').card + (addSubgroupFinset B₁ H').card := by
              have hs1 := Finset.card_sdiff_add_card_inter (addSubgroupFinset (A ∪ B') H') (X ∪ Y)
              have hs2 := Finset.card_sdiff_add_card_eq_card hXY_sub_U
              have hle : (addSubgroupFinset (A ∪ B') H' \ (X ∪ Y)).card ≤
                  (addSubgroupFinset (A ∪ B') H \ (X ∪ Y)).card :=
                Finset.card_le_card (Finset.sdiff_subset_sdiff hU_sub Finset.Subset.rfl)
              have hinter_le : (addSubgroupFinset (A ∪ B') H' ∩ (X ∪ Y)).card ≤
                  (addSubgroupFinset A₁ H').card + (addSubgroupFinset B₂ H').card +
                    (addSubgroupFinset A₂ H').card + (addSubgroupFinset B₁ H').card := by
                rw [Finset.inter_union_distrib_left, hintX, hintY]
                have h1 := Finset.card_union_le
                  (addSubgroupFinset A₁ H' ∪ addSubgroupFinset B₂ H')
                  (addSubgroupFinset A₂ H' ∪ addSubgroupFinset B₁ H')
                have h2 := Finset.card_union_le (addSubgroupFinset A₁ H') (addSubgroupFinset B₂ H')
                have h3 := Finset.card_union_le (addSubgroupFinset A₂ H') (addSubgroupFinset B₁ H')
                omega
              omega
            have hC'_conv : IsConv C' := by
              refine ⟨Finset.union_subset hCsub hD_sub_AB, hCne.mono Finset.subset_union_left, ?_⟩
              change (A ∩ B').card + (addSubgroupFinset (A ∪ B') (kneserStab C')).card ≤
                C'.card + (subgroupFinset (kneserStab C')).card
              rw [hstab'', Finset.card_union_of_disjoint hdisjD]
              omega
            have hle : (subgroupFinset H).card ≤ (subgroupFinset H').card := by
              have h0 := hCmin C' hC'_conv; rwa [hstab''] at h0
            have hlt : (subgroupFinset H').card < (subgroupFinset H).card :=
              subgroupFinset_card_lt_of_lt hH'lt'
            omega
    · have hfinQ : Finite (G ⧸ K) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective K)
      have : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
      have : DecidableEq (G ⧸ K) := Classical.decEq (G ⧸ K)
      let π := QuotientAddGroup.mk' K
      let pA := A.image π
      let pB := B.image π
      have hpAB : pA + pB = (A + B).image π := (Finset.image_add π).symm
      have hAB_card : (A + B).card = (pA + pB).card * (subgroupFinset K).card := by
        rw [hpAB]
        exact card_eq_image_mul_subgroupFinset K fun _ hh => mem_kneserStab.mp hh
      have hK_ge2 : 2 ≤ (subgroupFinset K).card := by
        have hpos := subgroupFinset_card_pos K
        have hne1 : (subgroupFinset K).card ≠ 1 :=
          fun h => hKbot ((subgroupFinset_card_eq_one_iff K).mp h)
        omega
      have hmeasQ : (pA + pB).card + pA.card < n := by
        have hpAB_pos : 0 < (pA + pB).card := ((hA.image π).add (hB.image π)).card_pos
        have hpA_le : pA.card ≤ A.card := Finset.card_image_le
        have hmul_le : (pA + pB).card * 2 ≤ (A + B).card := by
          rw [hAB_card]; exact Nat.mul_le_mul_left _ hK_ge2
        omega
      have hihQ := ih ((pA + pB).card + pA.card) hmeasQ (G ⧸ K) pA pB
        (hA.image π) (hB.image π) le_rfl
      have hstabQ : kneserStab (pA + pB) = ⊥ := by
        rw [hpAB]; exact kneserStab_image_eq_bot (A + B)
      rw [hstabQ, addSubgroupFinset_bot, addSubgroupFinset_bot,
        (subgroupFinset_card_eq_one_iff ⊥).mpr rfl] at hihQ
      have hmul := Nat.mul_le_mul_right (subgroupFinset K).card hihQ
      rw [card_addSubgroupFinset_eq_image_mul A K,
        card_addSubgroupFinset_eq_image_mul B K, hAB_card]
      dsimp only [pA, pB] at hmul
      linarith

theorem kneser {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (addSubgroupFinset A (kneserStab (A + B))).card +
      (addSubgroupFinset B (kneserStab (A + B))).card ≤
      (A + B).card + (subgroupFinset (kneserStab (A + B))).card :=
  kneser_aux ((A + B).card + A.card) G A B hA hB le_rfl

end OpenProofs.Lib
