import FormalConjectures.ErdosProblems.«593»

/-!
# `Erdos593.erdos_593.variants.common_pair_not_obligatory`

Upstream: `Erdos593.erdos_593.variants.common_pair_not_obligatory` (category research solved), `FormalConjectures/ErdosProblems/593.lean` line 118.
Proof idea: Construct the linear 3-uniform triangle hypergraph `H` on `Finset (Set ℝ)` whose edges
are the triples `{{x, y}, {y, z}, {x, z}}` for pairwise distinct `x, y, z : Set ℝ` (so `|Set ℝ| = 2^𝔠`).
Any two distinct pairs in such a triple have union `{x, y, z}`, which uniquely determines the triple
as all 2-element subsets of `{x, y, z}`; thus `H` is linear and `commonPair` cannot appear in `H`.
To show `ℵ₀ < H.chromaticCardinal`, we prove the Erdős–Rado triangle relation `2^𝔠 → (3)^2_{ℵ₀}`
directly: slice `WellOrderingRel` on `ℝ` at the least element with an uncountable initial segment to
obtain an uncountable well-order `(I, r)` of size `≤ 𝔠` with countable proper initial segments; build
an elementary closure `U = ⋃ α : I, M α` of size `≤ 𝔠` by `WellFounded.fix`, pick `z ∉ U`, build a
transfinite sequence `seq : I → U` matching `c (seq β) z` on all earlier indices, and apply
pigeonhole to `α ↦ c (seq α) z : I → ℕ` to obtain a monochromatic triangle `{seq α, seq β, z}`.
-/

open Cardinal Set SimpleGraph
open scoped Cardinal
open Erdos593

namespace OpenProofs.Erdos593

private lemma e593_exists_omega1 :
    ∃ (I : Type) (r : I → I → Prop),
      WellFounded r ∧ (∀ x y : I, r x y ∨ x = y ∨ r y x) ∧
      (¬ Countable I) ∧ #I ≤ 𝔠 ∧ ∀ a : I, Countable {b : I // r b a} := by
  let r : ℝ → ℝ → Prop := WellOrderingRel
  have hwf : WellFounded r := IsWellFounded.wf
  have htri : ∀ x y : ℝ, r x y ∨ x = y ∨ r y x := fun x y => trichotomous_of WellOrderingRel x y
  let S : Set ℝ := {a : ℝ | ¬ Countable {b : ℝ // r b a}}
  by_cases hS : S.Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := hwf.has_min S hS
    let I : Type := {b : ℝ // r b m}
    let r' : I → I → Prop := fun x y => r x.1 y.1
    refine ⟨I, r', InvImage.wf Subtype.val hwf, fun x y => ?_, hm_mem, ?_, fun a => ?_⟩
    · rcases htri x.1 y.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
    · exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_real
    · have hcnt : Countable {b : ℝ // r b a.1} := by
        by_contra hnc
        exact hm_min a.1 hnc a.2
      have hinj : Function.Injective (fun b : {b : I // r' b a} =>
          (⟨b.1.1, b.2⟩ : {b : ℝ // r b a.1})) := fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (fun c : {b : ℝ // r b a.1} => c.1) h))
      exact hinj.countable
  · have hR_unc : ¬ Countable ℝ := by
      intro hcnt
      obtain ⟨g, hg⟩ := Countable.exists_injective_nat ℝ
      have hle : #ℝ ≤ ℵ₀ := (Cardinal.mk_le_of_injective hg).trans_eq Cardinal.mk_nat
      rw [Cardinal.mk_real] at hle
      exact Cardinal.aleph0_lt_continuum.not_ge hle
    refine ⟨ℝ, r, hwf, htri, hR_unc, Cardinal.mk_real.le, fun a => ?_⟩
    by_contra hnc
    exact hS ⟨a, hnc⟩

private lemma e593_mk_iUnion_le_mul_c {X α : Type} (f : α → Set X) (hf : ∀ i : α, #(f i) ≤ 𝔠) :
    #↥(⋃ i : α, f i) ≤ #α * 𝔠 := by
  have he : ∀ i : α, Nonempty (f i ↪ ℝ) := fun i =>
    (Cardinal.le_def (f i) ℝ).mp ((hf i).trans_eq Cardinal.mk_real.symm)
  let emb : ∀ i : α, f i ↪ ℝ := fun i => Classical.choice (he i)
  let Φ : ↥(⋃ i : α, f i) → α × ℝ := fun x =>
    let i := Classical.choose (Set.mem_iUnion.mp x.2)
    (i, emb i ⟨x.1, Classical.choose_spec (Set.mem_iUnion.mp x.2)⟩)
  have hΦ : Function.Injective Φ := by
    intro x y hxy
    have hi : Classical.choose (Set.mem_iUnion.mp x.2) =
        Classical.choose (Set.mem_iUnion.mp y.2) := congrArg Prod.fst hxy
    have hsnd : emb (Classical.choose (Set.mem_iUnion.mp x.2))
          ⟨x.1, Classical.choose_spec (Set.mem_iUnion.mp x.2)⟩ =
        emb (Classical.choose (Set.mem_iUnion.mp y.2))
          ⟨y.1, Classical.choose_spec (Set.mem_iUnion.mp y.2)⟩ := congrArg Prod.snd hxy
    have heq : ∀ {a b : α} (hab : a = b) (ha : x.1 ∈ f a) (hb : y.1 ∈ f b),
        emb a ⟨x.1, ha⟩ = emb b ⟨y.1, hb⟩ → x.1 = y.1 := by
      rintro a _ rfl ha hb h
      exact congrArg (fun c : f a => c.1) ((emb a).injective h)
    exact Subtype.ext (heq hi _ _ hsnd)
  have hle := Cardinal.mk_le_of_injective hΦ
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real] at hle
  exact hle

private lemma e593_erdos_rado_triangle (c : Set ℝ → Set ℝ → ℕ) :
    ∃ x y z : Set ℝ, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ c x y = c x z ∧ c y z = c x z := by
  classical
  let X := Set ℝ
  let x₀ : X := ∅
  obtain ⟨I, r, hwf, htri, hI_unc, hI_le, hcnt⟩ := e593_exists_omega1
  let step : Set X → Set X := fun S =>
    S ∪ Set.range fun p : (ℕ → S) × (ℕ → ℕ) =>
      if h : ∃ y : X, (∀ n, y ≠ (p.1 n).1) ∧ ∀ n, c (p.1 n).1 y = p.2 n
      then h.choose else x₀
  have hstep_card : ∀ S : Set X, #S ≤ 𝔠 → #(step S) ≤ 𝔠 := by
    intro S hS
    obtain ⟨e⟩ := (Cardinal.le_def S ℝ).mp (hS.trans_eq Cardinal.mk_real.symm)
    have h1 : #(ℕ → S) ≤ 𝔠 := by
      have hinj : Function.Injective (fun g : ℕ → S => fun n => e (g n)) := fun g₁ g₂ h =>
        funext fun n => e.injective (congrFun h n)
      calc #(ℕ → S) ≤ #(ℕ → ℝ) := Cardinal.mk_le_of_injective hinj
        _ = #ℝ ^ #ℕ := (Cardinal.power_def ℝ ℕ).symm
        _ = 𝔠 ^ ℵ₀ := by rw [Cardinal.mk_real, Cardinal.mk_nat]
        _ = 𝔠 := Cardinal.continuum_power_aleph0
    have h2 : #(ℕ → ℕ) = 𝔠 := by
      rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
    have hprod : #((ℕ → S) × (ℕ → ℕ)) ≤ 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, h2]
      calc #(ℕ → S) * 𝔠 ≤ 𝔠 * 𝔠 := mul_le_mul' h1 le_rfl
        _ = 𝔠 := Cardinal.continuum_mul_self
    calc #(step S) ≤ #S + #(Set.range _) := Cardinal.mk_union_le _ _
      _ ≤ 𝔠 + #((ℕ → S) × (ℕ → ℕ)) := add_le_add hS Cardinal.mk_range_le
      _ ≤ 𝔠 + 𝔠 := add_le_add le_rfl hprod
      _ = 𝔠 := Cardinal.continuum_add_self
  let M : I → Set X := hwf.fix fun α prev =>
    step ({x₀} ∪ ⋃ β : {b : I // r b α}, prev β.1 β.2)
  have hM_eq : ∀ α : I, M α = step ({x₀} ∪ ⋃ β : {b : I // r b α}, M β.1) := fun α =>
    WellFounded.fix_eq hwf _ α
  have hM_card : ∀ α : I, #(M α) ≤ 𝔠 := fun α =>
    @WellFounded.induction I r hwf (fun β => #↥(M β) ≤ 𝔠) α fun α ih => by
      rw [hM_eq α]
      refine hstep_card _ ?_
      have hcnt_le : #{b : I // r b α} ≤ ℵ₀ := by
        have _ : Countable {b : I // r b α} := hcnt α
        obtain ⟨g, hg⟩ := Countable.exists_injective_nat {b : I // r b α}
        exact (Cardinal.mk_le_of_injective hg).trans_eq Cardinal.mk_nat
      have hu : #↥(⋃ β : {b : I // r b α}, M β.1) ≤ 𝔠 := by
        calc #↥(⋃ β : {b : I // r b α}, M β.1)
            ≤ #{b : I // r b α} * 𝔠 := e593_mk_iUnion_le_mul_c _ (fun β => ih β.1 β.2)
          _ ≤ ℵ₀ * 𝔠 := mul_le_mul' hcnt_le le_rfl
          _ = 𝔠 := Cardinal.aleph0_mul_continuum
      calc #↥({x₀} ∪ ⋃ β : {b : I // r b α}, M β.1)
          ≤ #↥({x₀} : Set X) + #↥(⋃ β : {b : I // r b α}, M β.1) := Cardinal.mk_union_le _ _
        _ ≤ 1 + 𝔠 := by rw [Cardinal.mk_singleton]; exact add_le_add le_rfl hu
        _ = 𝔠 := by simpa using Cardinal.nat_add_continuum 1
  let U : Set X := ⋃ α : I, M α
  have hU_card : #U ≤ 𝔠 := by
    calc #U ≤ #I * 𝔠 := e593_mk_iUnion_le_mul_c M hM_card
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' hI_le le_rfl
      _ = 𝔠 := Cardinal.continuum_mul_self
  have hnot_univ : ∃ z : X, z ∉ U := by
    by_contra hall
    push Not at hall
    have hX_le : #X ≤ 𝔠 := by
      have hinj : Function.Injective (fun x : X => (⟨x, hall x⟩ : U)) := fun _ _ h =>
        congrArg Subtype.val h
      exact (Cardinal.mk_le_of_injective hinj).trans hU_card
    have hX_eq : #X = 2 ^ 𝔠 := by
      show #(Set ℝ) = 2 ^ 𝔠
      rw [Cardinal.mk_set, Cardinal.mk_real]
    rw [hX_eq] at hX_le
    exact (Cardinal.cantor 𝔠).not_ge hX_le
  obtain ⟨z, hz⟩ := hnot_univ
  have hI_cof : ∀ f : ℕ → I, ∃ γ : I, ∀ n : ℕ, r (f n) γ := by
    intro f
    by_contra hncof
    push Not at hncof
    have hcov : (Set.univ : Set I) ⊆ ⋃ n : ℕ, ({f n} ∪ {γ : I | r γ (f n)}) := by
      intro γ _
      obtain ⟨n, hn⟩ := hncof γ
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rcases htri (f n) γ with h | h | h
      · exact (hn h).elim
      · exact Or.inl h.symm
      · exact Or.inr h
    have hcnt_u : (⋃ n : ℕ, ({f n} ∪ {γ : I | r γ (f n)}) : Set I).Countable :=
      Set.countable_iUnion fun n =>
        (Set.countable_singleton _).union (Set.countable_coe_iff.mp (hcnt (f n)))
    exact hI_unc (Set.countable_univ_iff.mp (hcnt_u.mono hcov))
  have hU_closed : ∀ (g : ℕ → U) (f : ℕ → ℕ),
      (∃ y : X, (∀ n, y ≠ (g n).1) ∧ ∀ n, c (g n).1 y = f n) →
      ∃ y : X, y ∈ U ∧ (∀ n, y ≠ (g n).1) ∧ ∀ n, c (g n).1 y = f n := by
    intro g f hex
    let α : ℕ → I := fun n => Classical.choose (Set.mem_iUnion.mp (g n).2)
    have hα : ∀ n, (g n).1 ∈ M (α n) := fun n => Classical.choose_spec (Set.mem_iUnion.mp (g n).2)
    obtain ⟨γ, hγ⟩ := hI_cof α
    let T : Set X := {x₀} ∪ ⋃ β : {b : I // r b γ}, M β.1
    let g' : ℕ → T := fun n => ⟨(g n).1, Or.inr (Set.mem_iUnion.mpr ⟨⟨α n, hγ n⟩, hα n⟩)⟩
    have hex' : ∃ y : X, (∀ n, y ≠ (g' n).1) ∧ ∀ n, c (g' n).1 y = f n := hex
    refine ⟨hex'.choose, ?_, hex'.choose_spec⟩
    refine Set.mem_iUnion.mpr ⟨γ, ?_⟩
    rw [hM_eq γ]
    refine Or.inr ⟨(g', f), ?_⟩
    dsimp only
    rw [dif_pos hex']
  have hI_ne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hI_unc inferInstance
  have hx₀U : x₀ ∈ U := by
    obtain ⟨α₀⟩ := hI_ne
    refine Set.mem_iUnion.mpr ⟨α₀, ?_⟩
    rw [hM_eq α₀]
    exact Or.inl (Or.inl rfl)
  let seqFun : ∀ (α : I), (∀ β : I, r β α → U) → U := fun α prev =>
    if hne : Nonempty {b : I // r b α} then
      let e := Classical.choose (@exists_surjective_nat {b : I // r b α} hne (hcnt α))
      let g : ℕ → U := fun n => prev (e n).1 (e n).2
      let hwit := hU_closed g (fun n => c (g n).1 z)
        ⟨z, fun n heq => hz (heq ▸ (g n).2), fun _ => rfl⟩
      ⟨hwit.choose, hwit.choose_spec.1⟩
    else ⟨x₀, hx₀U⟩
  let seq : I → U := hwf.fix seqFun
  have hseq_step : ∀ {β α : I}, r β α →
      (seq α).1 ≠ (seq β).1 ∧ c (seq β).1 (seq α).1 = c (seq β).1 z := by
    intro β α hβα
    have hne : Nonempty {b : I // r b α} := ⟨⟨β, hβα⟩⟩
    have hfix : (seq α).1 = (seqFun α (fun b _ => seq b)).1 :=
      congrArg Subtype.val (WellFounded.fix_eq hwf seqFun α)
    dsimp only [seqFun] at hfix
    rw [dif_pos hne] at hfix
    let e := Classical.choose (@exists_surjective_nat {b : I // r b α} hne (hcnt α))
    have he_surj : Function.Surjective e :=
      Classical.choose_spec (@exists_surjective_nat {b : I // r b α} hne (hcnt α))
    obtain ⟨n, hn⟩ := he_surj ⟨β, hβα⟩
    have hspec := (hU_closed (fun k => seq (e k).1) (fun k => c (seq (e k).1).1 z)
      ⟨z, fun k heq => hz (heq ▸ (seq (e k).1).2), fun _ => rfl⟩).choose_spec.2
    rw [hfix]
    have h1 := hspec.1 n
    have h2 := hspec.2 n
    rw [hn] at h1 h2
    exact ⟨h1, h2⟩
  have hnot_inj : ¬ Function.Injective (fun α : I => c (seq α).1 z) := fun hinj =>
    hI_unc hinj.countable
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨α, β, hcol, hne⟩ := hnot_inj
  rcases htri α β with h | h | h
  · obtain ⟨hba_ne, hba_col⟩ := hseq_step h
    exact ⟨(seq α).1, (seq β).1, z, hba_ne.symm, fun heq => hz (heq ▸ (seq β).2),
      fun heq => hz (heq ▸ (seq α).2), hba_col, hcol.symm⟩
  · exact (hne h).elim
  · obtain ⟨hab_ne, hab_col⟩ := hseq_step h
    exact ⟨(seq β).1, (seq α).1, z, hab_ne.symm, fun heq => hz (heq ▸ (seq α).2),
      fun heq => hz (heq ▸ (seq β).2), hab_col, hcol⟩

private lemma e593_tri_union {X : Type*} [DecidableEq X] {x y z : X}
    {u v : Finset X}
    (hu : u ∈ ({({x, y} : Finset X), {y, z}, {x, z}} : Set (Finset X)))
    (hv : v ∈ ({({x, y} : Finset X), {y, z}, {x, z}} : Set (Finset X)))
    (huv : u ≠ v) :
    u ∪ v = {x, y, z} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact (huv rfl).elim
  · ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact (huv rfl).elim

private lemma e593_tri_eq_pairs {X : Type*} [DecidableEq X] {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ({({x, y} : Finset X), {y, z}, {x, z}} : Set (Finset X)) =
      {p : Finset X | p ⊆ {x, y, z} ∧ p.card = 2} := by
  ext p
  change (p = {x, y} ∨ p = {y, z} ∨ p = {x, z}) ↔ p ⊆ {x, y, z} ∧ p.card = 2
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto,
        Finset.card_pair hxy⟩
    · exact ⟨fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto,
        Finset.card_pair hyz⟩
    · exact ⟨fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto,
        Finset.card_pair hxz⟩
  · rintro ⟨hsub, hcard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a = x ∨ a = y ∨ a = z := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        hsub (Finset.mem_insert_self a {b})
    have hb : b = x ∨ b = y ∨ b = z := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact (hab rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact (hab rfl).elim

open scoped Classical in
private noncomputable def e593_H : UniformHypergraph (Finset (Set ℝ)) 3 where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := {E : Set (Finset (Set ℝ)) |
        ∃ x y z : Set ℝ, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
          E = ({({x, y} : Finset (Set ℝ)), {y, z}, {x, z}} : Set (Finset (Set ℝ)))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
  vertexSet_eq_univ := rfl
  uniform := by
    rintro E ⟨x, y, z, hxy, hyz, hxz, rfl⟩
    have h12 : ({x, y} : Finset (Set ℝ)) ≠ {y, z} := fun h => by
      have hx : x ∈ ({y, z} : Finset (Set ℝ)) := h ▸ Finset.mem_insert_self x {y}
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> contradiction
    have h13 : ({x, y} : Finset (Set ℝ)) ≠ {x, z} := fun h => by
      have hy : y ∈ ({x, z} : Finset (Set ℝ)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hyz rfl
    have h23 : ({y, z} : Finset (Set ℝ)) ≠ {x, z} := fun h => by
      have hy : y ∈ ({x, z} : Finset (Set ℝ)) := h ▸ Finset.mem_insert_self y {z}
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hyz rfl
    let F : Finset (Finset (Set ℝ)) := {{x, y}, {y, z}, {x, z}}
    have hFE : (F : Set (Finset (Set ℝ))) = {{x, y}, {y, z}, {x, z}} := by
      simp only [F, Finset.coe_insert, Finset.coe_singleton]
    have hcard : F.card = 3 := by
      dsimp only [F]
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
            · exact h12 h
            · exact h13 h),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]; exact h23),
          Finset.card_singleton]
    rw [← hFE, Set.encard_coe_eq_coe_finsetCard, hcard]

open scoped Classical in
theorem erdos_593.variants.common_pair_not_obligatory : ¬ commonPair.IsObligatory := by
  intro hobl
  have hχ : ℵ₀ < e593_H.chromaticCardinal := by
    by_contra hle
    push Not at hle
    let S : Set Cardinal.{0} :=
      {κ | ∃ (C : Type), #C = κ ∧ ∃ f : Finset (Set ℝ) → C, e593_H.IsProperColoring f}
    have hSne : S.Nonempty :=
      ⟨#(Finset (Set ℝ)), Finset (Set ℝ), rfl, id,
        e593_H.isProperColoring_of_injective (by decide) Function.injective_id⟩
    obtain ⟨C, hCcard, f, hf⟩ := csInf_mem hSne
    have hCle : #C ≤ #ℕ := by
      rw [Cardinal.mk_nat]
      exact hCcard.le.trans hle
    obtain ⟨g⟩ := (Cardinal.le_def C ℕ).mp hCle
    obtain ⟨x, y, z, hxy, hyz, hxz, h1, h2⟩ := e593_erdos_rado_triangle (fun a b => g (f {a, b}))
    have hfx : f {x, y} = f {x, z} := g.injective h1
    have hfy : f {y, z} = f {x, z} := g.injective h2
    obtain ⟨u, hu, v, hv, huv⟩ := hf {{x, y}, {y, z}, {x, z}} ⟨x, y, z, hxy, hyz, hxz, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact huv rfl
    · exact huv (hfx.trans hfy.symm)
    · exact huv hfx
    · exact huv (hfy.trans hfx.symm)
    · exact huv rfl
    · exact huv hfy
    · exact huv hfx.symm
    · exact huv hfy.symm
    · exact huv rfl
  obtain ⟨φ, hφ_inj, hφ_sub⟩ := hobl (Finset (Set ℝ)) e593_H hχ
  have hE1 : φ '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∈ e593_H.edgeSet :=
    hφ_sub ⟨_, UniformHypergraph.mem_edgeSet_ofFinset.mpr (by decide), rfl⟩
  have hE2 : φ '' (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∈ e593_H.edgeSet :=
    hφ_sub ⟨_, UniformHypergraph.mem_edgeSet_ofFinset.mpr (by decide), rfl⟩
  obtain ⟨x₁, y₁, z₁, hxy₁, hyz₁, hxz₁, heq₁⟩ := hE1
  obtain ⟨x₂, y₂, z₂, hxy₂, hyz₂, hxz₂, heq₂⟩ := hE2
  have h01 : φ 0 ≠ φ 1 := fun h => by have := hφ_inj h; exact (by decide : (0 : Fin 4) ≠ 1) this
  have h0_1 : φ 0 ∈ ({{x₁, y₁}, {y₁, z₁}, {x₁, z₁}} : Set (Finset (Set ℝ))) :=
    heq₁ ▸ ⟨0, Finset.mem_coe.mpr (by decide), rfl⟩
  have h1_1 : φ 1 ∈ ({{x₁, y₁}, {y₁, z₁}, {x₁, z₁}} : Set (Finset (Set ℝ))) :=
    heq₁ ▸ ⟨1, Finset.mem_coe.mpr (by decide), rfl⟩
  have h0_2 : φ 0 ∈ ({{x₂, y₂}, {y₂, z₂}, {x₂, z₂}} : Set (Finset (Set ℝ))) :=
    heq₂ ▸ ⟨0, Finset.mem_coe.mpr (by decide), rfl⟩
  have h1_2 : φ 1 ∈ ({{x₂, y₂}, {y₂, z₂}, {x₂, z₂}} : Set (Finset (Set ℝ))) :=
    heq₂ ▸ ⟨1, Finset.mem_coe.mpr (by decide), rfl⟩
  have htri_eq : ({x₁, y₁, z₁} : Finset (Set ℝ)) = {x₂, y₂, z₂} :=
    (e593_tri_union h0_1 h1_1 h01).symm.trans (e593_tri_union h0_2 h1_2 h01)
  have himg_eq : φ '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) =
      φ '' (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [heq₁, heq₂, e593_tri_eq_pairs hxy₁ hyz₁ hxz₁, e593_tri_eq_pairs hxy₂ hyz₂ hxz₂, htri_eq]
  have h3_mem : φ 3 ∈ φ '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
    himg_eq ▸ ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩
  obtain ⟨i, hi, hi3⟩ := h3_mem
  have : i = 3 := hφ_inj hi3
  subst this
  exact (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) (Finset.mem_coe.mp hi)

end OpenProofs.Erdos593
