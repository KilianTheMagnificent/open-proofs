import FormalConjectures.ErdosProblems.«1098»

/-!
# `Erdos1098.erdos_1098.variants.center_finiteIndex`

Upstream: `Erdos1098.erdos_1098.variants.center_finiteIndex` (category research solved), `FormalConjectures/ErdosProblems/1098.lean` line 66.
Proof idea: B. H. Neumann's 1976 theorem. In the backward direction, if the center has finite index,
the quotient map to `G ⧸ Subgroup.center G` is injective on any clique of the non-commuting graph,
so every clique is finite. In the forward direction, we first prove Neumann's 1954 coset-covering
lemma (a group is never a finite union of cosets of infinite-index subgroups), then define the
FC-center `fcCenter G` of elements with finite-index centralizer. Assuming every clique is finite,
applying Neumann's lemma in `G` shows `fcCenter G` has finite index, applying it in `fcCenter G`
shows `fcCenter G = ⊤`, and finally assuming the center has infinite index allows building an
infinite sequence of pairwise commuting non-commuting pairs `(a n, b n)` whose prefix products
`pref n * b n` form an infinite clique.
-/

open Erdos1098

namespace OpenProofs.Erdos1098

/-- Centralizer of a single element `g` in `G`. -/
private def cent {G : Type*} [Group G] (g : G) : Subgroup G :=
  Subgroup.centralizer ({g} : Set G)

private lemma mem_cent_iff {G : Type*} [Group G] {g x : G} :
    x ∈ cent g ↔ g * x = x * g := by
  simp [cent, Subgroup.mem_centralizer_iff]

private lemma cent_one {G : Type*} [Group G] : cent (1 : G) = ⊤ := by
  ext x
  simp [mem_cent_iff]

private lemma cent_inf_le_cent_mul {G : Type*} [Group G] (g h : G) :
    cent g ⊓ cent h ≤ cent (g * h) := by
  intro x hx
  rw [Subgroup.mem_inf, mem_cent_iff, mem_cent_iff] at hx
  rw [mem_cent_iff]
  calc
    g * h * x = g * (h * x) := mul_assoc g h x
    _ = g * (x * h) := by rw [hx.2]
    _ = g * x * h := (mul_assoc g x h).symm
    _ = x * g * h := by rw [hx.1]
    _ = x * (g * h) := mul_assoc x g h

private lemma cent_le_cent_inv {G : Type*} [Group G] (g : G) :
    cent g ≤ cent g⁻¹ := by
  intro x hx
  rw [mem_cent_iff] at hx ⊢
  calc
    g⁻¹ * x = g⁻¹ * (x * g) * g⁻¹ := by simp [mul_assoc]
    _ = g⁻¹ * (g * x) * g⁻¹ := by rw [← hx]
    _ = x * g⁻¹ := by simp

/-- The FC-center of `G`: elements whose centralizer has finite index. -/
private def fcCenter (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | (cent g).FiniteIndex}
  one_mem' := by
    change (cent (1 : G)).FiniteIndex
    rw [cent_one]
    infer_instance
  mul_mem' := by
    intro g h hg hh
    change (cent g).FiniteIndex at hg
    change (cent h).FiniteIndex at hh
    change (cent (g * h)).FiniteIndex
    have : (cent g).FiniteIndex := hg
    have : (cent h).FiniteIndex := hh
    exact Subgroup.finiteIndex_of_le (cent_inf_le_cent_mul g h)
  inv_mem' := by
    intro g hg
    change (cent g).FiniteIndex at hg
    change (cent g⁻¹).FiniteIndex
    have : (cent g).FiniteIndex := hg
    exact Subgroup.finiteIndex_of_le (cent_le_cent_inv g)

private lemma mem_fcCenter_iff {G : Type*} [Group G] {g : G} :
    g ∈ fcCenter G ↔ (cent g).FiniteIndex := Iff.rfl

/-- B. H. Neumann's 1954 coset-covering lemma: a group cannot be covered by finitely many left
cosets of infinite-index subgroups. -/
private lemma neumann_coset_cover {H : Type*} [Group H]
    (S : Finset (Subgroup H)) (hinf : ∀ K ∈ S, ¬ K.FiniteIndex)
    (A : Subgroup H → Finset H) :
    ∃ h : H, ∀ K ∈ S, ∀ a ∈ A K, a⁻¹ * h ∉ K := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    exact ⟨1, fun K hK => (Finset.notMem_empty K hK).elim⟩
  | @insert K S' hK ih =>
    by_contra hnone
    push Not at hnone
    have hKinf : ¬ K.FiniteIndex := hinf K (Finset.mem_insert_self K S')
    have hS'inf : ∀ L ∈ S', ¬ L.FiniteIndex :=
      fun L hL => hinf L (Finset.mem_insert_of_mem hL)
    have : Infinite (H ⧸ K) := not_finite_iff_infinite.mp
      (mt Subgroup.finiteIndex_iff_finite_quotient.mpr hKinf)
    have hfin_im : (QuotientGroup.mk '' (A K : Set H) : Set (H ⧸ K)).Finite :=
      (A K).finite_toSet.image _
    obtain ⟨q, hq_mem⟩ := (Set.infinite_univ.sdiff hfin_im).nonempty
    have hq : q ∉ QuotientGroup.mk '' (A K : Set H) := hq_mem.2
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    have hbk : ∀ k ∈ K, ∃ L ∈ S', ∃ c ∈ A L, c⁻¹ * (b * k) ∈ L := by
      intro k hk
      obtain ⟨L, hL, c, hc, hmem⟩ := hnone (b * k)
      rcases Finset.mem_insert.mp hL with hLK | hLS'
      · exfalso
        rw [hLK] at hc hmem
        have hba : c⁻¹ * b ∈ K := by
          have h1 : (c⁻¹ * (b * k)) * k⁻¹ ∈ K := K.mul_mem hmem (K.inv_mem hk)
          simpa [mul_assoc] using h1
        have heq : (QuotientGroup.mk c : H ⧸ K) = QuotientGroup.mk b :=
          QuotientGroup.eq.mpr hba
        exact hq ⟨c, hc, heq⟩
      · exact ⟨L, hLS', c, hc, hmem⟩
    let A' : Subgroup H → Finset H := fun L =>
      A L ∪ (A K).biUnion (fun a => (A L).image (fun c => a * b⁻¹ * c))
    obtain ⟨h, hh⟩ := ih hS'inf A'
    obtain ⟨L, hL, a, ha, hmem⟩ := hnone h
    rcases Finset.mem_insert.mp hL with hLK | hLS'
    · rw [hLK] at ha hmem
      obtain ⟨M, hMS', c, hc, hMmem⟩ := hbk (a⁻¹ * h) hmem
      have hd : a * b⁻¹ * c ∈ A' M := by
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
      have hbad : (a * b⁻¹ * c)⁻¹ * h ∈ M := by
        simpa [mul_assoc] using hMmem
      exact hh M hMS' (a * b⁻¹ * c) hd hbad
    · exact hh L hLS' a (Finset.mem_union_left _ ha) hmem

/-- Generic course-of-values sequence constructor using `Nat.rec`. -/
private lemma exists_seq_of_step {α : Type*} (P : α → Prop) (R : α → α → Prop)
    (hstep : ∀ (n : ℕ) (f : Fin n → α), (∀ i, P (f i)) →
      ∃ a : α, P a ∧ ∀ i, R (f i) a) :
    ∃ x : ℕ → α, (∀ n, P (x n)) ∧ (∀ i j, i < j → R (x i) (x j)) := by
  let S : ℕ → Type _ := fun n => {f : Fin n → α // ∀ i, P (f i)}
  let build : ∀ n, S n :=
    Nat.rec
      ⟨Fin.elim0, fun i => i.elim0⟩
      (fun n prev =>
        let h := hstep n prev.1 prev.2
        ⟨Fin.snoc (α := fun _ => α) prev.1 (Classical.choose h),
          fun i => Fin.lastCases
            (by simpa using (Classical.choose_spec h).1)
            (fun j => by simpa using prev.2 j) i⟩)
  let x : ℕ → α := fun n => (build (n + 1)).1 (Fin.last n)
  have hcast : ∀ (n : ℕ) (i : Fin n), (build (n + 1)).1 i.castSucc = (build n).1 i := by
    intro n i
    exact Fin.snoc_castSucc (α := fun _ => α)
      (Classical.choose (hstep n (build n).1 (build n).2)) (build n).1 i
  have hprefix : ∀ (i n : ℕ) (h : i < n), (build n).1 ⟨i, h⟩ = x i := by
    intro i n
    induction n with
    | zero =>
      intro h
      exact (Nat.not_lt_zero i h).elim
    | succ n ih =>
      intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact (hcast n ⟨i, hlt⟩).trans (ih hlt)
      · rfl
  refine ⟨x, ?_, ?_⟩
  · intro n
    exact (build (n + 1)).2 (Fin.last n)
  · intro i j hij
    have hx_j : x j = Classical.choose (hstep j (build j).1 (build j).2) :=
      Fin.snoc_last (α := fun _ => α)
        (Classical.choose (hstep j (build j).1 (build j).2)) (build j).1
    have hxi : (build j).1 ⟨i, hij⟩ = x i := hprefix i j hij
    rw [← hxi, hx_j]
    exact (Classical.choose_spec (hstep j (build j).1 (build j).2)).2 ⟨i, hij⟩

/-- An infinite sequence of pairwise non-commuting elements contradicts finiteness of cliques. -/
private lemma not_exists_seq_noncomm {G : Type*} [Group G]
    (hfin : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (x : ℕ → G) (hnc : ∀ i j : ℕ, i < j → x i * x j ≠ x j * x i) : False := by
  have hinj : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hnc i j h (by rw [hij])).elim
    · exact h
    · exact (hnc j i h (by rw [hij])).elim
  have hclique : (nonCommutingGraph G).IsClique (Set.range x) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rw [nonCommutingGraph_adj]
    rcases lt_trichotomy i j with h | rfl | h
    · exact hnc i j h
    · exact (hne rfl).elim
    · exact (hnc j i h).symm
  exact Set.infinite_range_of_injective hinj (hfin (Set.range x) hclique)

/-- Step A: if every clique of the non-commuting graph is finite, the FC-center has finite index. -/
private lemma fcCenter_finiteIndex {G : Type*} [Group G]
    (hfin : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    (fcCenter G).FiniteIndex := by
  classical
  by_contra hnot
  obtain ⟨x, -, hnc⟩ := exists_seq_of_step
    (P := fun g : G => g ∉ fcCenter G)
    (R := fun g h : G => g * h ≠ h * g)
    (fun n f hf => by
      let S : Finset (Subgroup G) :=
        insert (fcCenter G) (Finset.univ.image (fun i : Fin n => cent (f i)))
      have hinf : ∀ K ∈ S, ¬ K.FiniteIndex := by
        intro K hK
        rcases Finset.mem_insert.mp hK with rfl | hmem
        · exact hnot
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hmem
          exact hf i
      obtain ⟨a, ha⟩ := neumann_coset_cover S hinf (fun _ => {1})
      refine ⟨a, ?_, ?_⟩
      · have h1 := ha (fcCenter G) (Finset.mem_insert_self _ _) 1 (Finset.mem_singleton_self 1)
        simpa using h1
      · intro i
        have h1 := ha (cent (f i))
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
          1 (Finset.mem_singleton_self 1)
        rw [inv_one, one_mul, mem_cent_iff] at h1
        exact h1)
  exact not_exists_seq_noncomm hfin x hnc

/-- Step B: if every clique is finite, every element lies in the FC-center. -/
private lemma fcCenter_eq_top {G : Type*} [Group G]
    (hfin : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    [hFC : (fcCenter G).FiniteIndex] :
    ∀ g : G, (cent g).FiniteIndex := by
  classical
  intro g
  by_contra hg
  have hsub_inf : ∀ x : G, x ∉ fcCenter G →
      ¬ ((cent x).subgroupOf (fcCenter G)).FiniteIndex := by
    intro x hx hsub
    have hrel_ne : (cent x ⊓ fcCenter G).relIndex (fcCenter G) ≠ 0 := by
      rw [Subgroup.inf_relIndex_right]
      exact hsub.index_ne_zero
    have hinf_ne : (cent x ⊓ fcCenter G).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : cent x ⊓ fcCenter G ≤ fcCenter G)]
      exact mul_ne_zero hrel_ne hFC.index_ne_zero
    have : (cent x ⊓ fcCenter G).FiniteIndex := ⟨hinf_ne⟩
    exact hx (Subgroup.finiteIndex_of_le (inf_le_left : cent x ⊓ fcCenter G ≤ cent x))
  obtain ⟨u, -, hnc⟩ := exists_seq_of_step
    (P := fun _ : fcCenter G => True)
    (R := fun u v : fcCenter G =>
      (g * (u : G)) * (g * (v : G)) ≠ (g * (v : G)) * (g * (u : G)))
    (fun n f _ => by
      let K : Fin n → Subgroup (fcCenter G) :=
        fun i => (cent (g * (f i : G))).subgroupOf (fcCenter G)
      let S : Finset (Subgroup (fcCenter G)) := Finset.univ.image K
      have hinf : ∀ L ∈ S, ¬ L.FiniteIndex := by
        intro L hL
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL
        apply hsub_inf (g * (f i : G))
        intro hmem
        have hg' : g ∈ fcCenter G := by
          have := (fcCenter G).mul_mem hmem ((fcCenter G).inv_mem (f i).2)
          simpa [mul_assoc] using this
        exact hg hg'
      let rep : Fin n → Finset (fcCenter G) := fun i =>
        if h : ∃ u₀ : fcCenter G, g * (u₀ : G) ∈ cent (g * (f i : G)) then
          {Classical.choose h}
        else ∅
      let A : Subgroup (fcCenter G) → Finset (fcCenter G) := fun L =>
        (Finset.univ.filter (fun i : Fin n => K i = L)).biUnion rep
      obtain ⟨v, hv⟩ := neumann_coset_cover S hinf A
      refine ⟨v, trivial, ?_⟩
      intro i hcomm
      have hv_mem : g * (v : G) ∈ cent (g * (f i : G)) := mem_cent_iff.mpr hcomm
      have hex : ∃ u₀ : fcCenter G, g * (u₀ : G) ∈ cent (g * (f i : G)) := ⟨v, hv_mem⟩
      let u₀ : fcCenter G := Classical.choose hex
      have hu₀_mem : g * (u₀ : G) ∈ cent (g * (f i : G)) := Classical.choose_spec hex
      have hu₀_A : u₀ ∈ A (K i) := by
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, ?_⟩
        dsimp only [rep, u₀]
        rw [dif_pos hex]
        exact Finset.mem_singleton_self _
      have hnot_mem : u₀⁻¹ * v ∉ K i :=
        hv (K i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) u₀ hu₀_A
      have hmem : u₀⁻¹ * v ∈ K i := by
        change ((u₀⁻¹ * v : fcCenter G) : G) ∈ cent (g * (f i : G))
        have heq : ((u₀⁻¹ * v : fcCenter G) : G) = (g * (u₀ : G))⁻¹ * (g * (v : G)) := by
          simp [mul_assoc]
        rw [heq]
        exact (cent (g * (f i : G))).mul_mem ((cent (g * (f i : G))).inv_mem hu₀_mem) hv_mem
      exact hnot_mem hmem)
  exact not_exists_seq_noncomm hfin (fun n => g * (u n : G)) hnc

/-- Sublemma for Step C: if every element has finite-index centralizer and the center has
infinite index, then every finite-index subgroup is non-abelian. -/
private lemma exists_noncomm_in_finiteIndex {G : Type*} [Group G]
    (hFC : ∀ g : G, (cent g).FiniteIndex)
    (hnotZ : ¬ (Subgroup.center G).FiniteIndex)
    (H : Subgroup G) [hH : H.FiniteIndex] :
    ∃ a ∈ H, ∃ b ∈ H, a * b ≠ b * a := by
  by_contra hab
  push Not at hab
  let rep : G ⧸ H → G := fun q => Classical.choose (QuotientGroup.mk_surjective q)
  have hrep : ∀ q : G ⧸ H, (QuotientGroup.mk (rep q) : G ⧸ H) = q :=
    fun q => Classical.choose_spec (QuotientGroup.mk_surjective q)
  let Z₀ : Subgroup G := H ⊓ ⨅ q : G ⧸ H, cent (rep q)
  have : (⨅ q : G ⧸ H, cent (rep q)).FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun q => hFC (rep q))
  have : Z₀.FiniteIndex := inferInstance
  have hle : Z₀ ≤ Subgroup.center G := by
    intro z hz
    rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hz
    rw [Subgroup.mem_center_iff]
    intro g
    let q : G ⧸ H := QuotientGroup.mk g
    have hk : (rep q)⁻¹ * g ∈ H := QuotientGroup.eq.mp (hrep q)
    have hrz : rep q * z = z * rep q := mem_cent_iff.mp (hz.2 q)
    have hkz : ((rep q)⁻¹ * g) * z = z * ((rep q)⁻¹ * g) := hab _ hk _ hz.1
    have hg_eq : g = rep q * ((rep q)⁻¹ * g) := by simp
    calc
      g * z = rep q * ((rep q)⁻¹ * g) * z := by rw [← hg_eq]
      _ = rep q * (((rep q)⁻¹ * g) * z) := mul_assoc _ _ _
      _ = rep q * (z * ((rep q)⁻¹ * g)) := by rw [hkz]
      _ = (rep q * z) * ((rep q)⁻¹ * g) := (mul_assoc _ _ _).symm
      _ = (z * rep q) * ((rep q)⁻¹ * g) := by rw [hrz]
      _ = z * (rep q * ((rep q)⁻¹ * g)) := mul_assoc _ _ _
      _ = z * g := by rw [← hg_eq]
  exact hnotZ (Subgroup.finiteIndex_of_le hle)

/-- Step C: if every element has finite-index centralizer and every clique is finite,
the center has finite index. -/
private lemma center_finiteIndex_of_fc {G : Type*} [Group G]
    (hfin : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (hFC : ∀ g : G, (cent g).FiniteIndex) :
    (Subgroup.center G).FiniteIndex := by
  by_contra hnotZ
  obtain ⟨p, hp_nc, hp_comm⟩ := exists_seq_of_step
    (P := fun pair : G × G => pair.1 * pair.2 ≠ pair.2 * pair.1)
    (R := fun pair₁ pair₂ : G × G =>
      pair₂.1 ∈ cent pair₁.1 ⊓ cent pair₁.2 ∧ pair₂.2 ∈ cent pair₁.1 ⊓ cent pair₁.2)
    (fun n f _ => by
      let H : Subgroup G := ⨅ i : Fin n, (cent (f i).1 ⊓ cent (f i).2)
      have : H.FiniteIndex := Subgroup.finiteIndex_iInf (fun i => by
        have := hFC (f i).1
        have := hFC (f i).2
        infer_instance)
      obtain ⟨a, ha, b, hb, hab⟩ := exists_noncomm_in_finiteIndex hFC hnotZ H
      refine ⟨(a, b), hab, fun i => ⟨Subgroup.mem_iInf.mp ha i, Subgroup.mem_iInf.mp hb i⟩⟩)
  let a : ℕ → G := fun n => (p n).1
  let b : ℕ → G := fun n => (p n).2
  have haa : ∀ i j, i < j → a i * a j = a j * a i := fun i j hij =>
    mem_cent_iff.mp (hp_comm i j hij).1.1
  have hba : ∀ i j, i < j → b i * a j = a j * b i := fun i j hij =>
    mem_cent_iff.mp (hp_comm i j hij).1.2
  have hab : ∀ i j, i < j → a i * b j = b j * a i := fun i j hij =>
    mem_cent_iff.mp (hp_comm i j hij).2.1
  have hbb : ∀ i j, i < j → b i * b j = b j * b i := fun i j hij =>
    mem_cent_iff.mp (hp_comm i j hij).2.2
  let pref : ℕ → G := Nat.rec 1 (fun i acc => acc * a i)
  have hpref_comm : ∀ (k : ℕ) (x : G), (∀ i < k, a i * x = x * a i) →
      pref k * x = x * pref k := by
    intro k x hx
    induction k with
    | zero => simp [pref]
    | succ k ih =>
      have hk : pref k * x = x * pref k := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
      have hak : a k * x = x * a k := hx k (Nat.lt_succ_self k)
      change (pref k * a k) * x = x * (pref k * a k)
      calc
        (pref k * a k) * x = pref k * (a k * x) := mul_assoc _ _ _
        _ = pref k * (x * a k) := by rw [hak]
        _ = (pref k * x) * a k := (mul_assoc _ _ _).symm
        _ = (x * pref k) * a k := by rw [hk]
        _ = x * (pref k * a k) := mul_assoc _ _ _
  have hsplit : ∀ (m n : ℕ), m < n →
      ∃ t : G, pref n = pref m * a m * t ∧
        (∀ x : G, (∀ i, m < i → i < n → a i * x = x * a i) → t * x = x * t) := by
    intro m n
    induction n with
    | zero => intro h; exact (Nat.not_lt_zero m h).elim
    | succ n ih =>
      intro hmn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · obtain ⟨t, hteq, htcomm⟩ := ih hlt
        refine ⟨t * a n, ?_, ?_⟩
        · change pref n * a n = pref m * a m * (t * a n)
          rw [hteq, mul_assoc]
        · intro x hx
          have htx : t * x = x * t :=
            htcomm x (fun i h1 h2 => hx i h1 (Nat.lt_succ_of_lt h2))
          have hanx : a n * x = x * a n := hx n hlt (Nat.lt_succ_self n)
          calc
            (t * a n) * x = t * (a n * x) := mul_assoc _ _ _
            _ = t * (x * a n) := by rw [hanx]
            _ = (t * x) * a n := (mul_assoc _ _ _).symm
            _ = (x * t) * a n := by rw [htx]
            _ = x * (t * a n) := mul_assoc _ _ _
      · exact ⟨1, by change pref m * a m = pref m * a m * 1; simp, fun x _ => by simp⟩
  let y : ℕ → G := fun n => pref n * b n
  apply not_exists_seq_noncomm hfin y
  intro m n hmn hcomm
  obtain ⟨t, hteq, htcomm⟩ := hsplit m n hmn
  have hAP : a m * pref m = pref m * a m :=
    (hpref_comm m (a m) (fun i hi => haa i m hi)).symm
  have hBP : b m * pref m = pref m * b m :=
    (hpref_comm m (b m) (fun i hi => hab i m hi)).symm
  have hNP : b n * pref m = pref m * b n :=
    (hpref_comm m (b n) (fun i hi => hab i n (lt_trans hi hmn))).symm
  have hTP : t * pref m = pref m * t :=
    htcomm (pref m) (fun i hmi _ =>
      (hpref_comm m (a i) (fun j hjm => haa j i (lt_trans hjm hmi))).symm)
  have hTB : t * b m = b m * t :=
    htcomm (b m) (fun i hmi _ => (hba m i hmi).symm)
  have hNB : b n * b m = b m * b n := (hbb m n hmn).symm
  have hL : y m * y n = (pref m * pref m) * (b m * a m) * (t * b n) := by
    change (pref m * b m) * (pref n * b n) = _
    rw [hteq]
    calc
      (pref m * b m) * (pref m * a m * t * b n)
          = pref m * (b m * pref m) * a m * (t * b n) := by simp only [mul_assoc]
      _ = pref m * (pref m * b m) * a m * (t * b n) := by rw [hBP]
      _ = (pref m * pref m) * (b m * a m) * (t * b n) := by simp only [mul_assoc]
  have hR : y n * y m = (pref m * pref m) * (a m * b m) * (t * b n) := by
    change (pref n * b n) * (pref m * b m) = _
    rw [hteq]
    calc
      (pref m * a m * t * b n) * (pref m * b m)
          = (pref m * a m * t) * (b n * pref m) * b m := by simp only [mul_assoc]
      _ = (pref m * a m * t) * (pref m * b n) * b m := by rw [hNP]
      _ = (pref m * a m) * (t * pref m) * (b n * b m) := by simp only [mul_assoc]
      _ = (pref m * a m) * (pref m * t) * (b m * b n) := by rw [hTP, hNB]
      _ = pref m * (a m * pref m) * (t * b m) * b n := by simp only [mul_assoc]
      _ = pref m * (pref m * a m) * (b m * t) * b n := by rw [hAP, hTB]
      _ = (pref m * pref m) * (a m * b m) * (t * b n) := by simp only [mul_assoc]
  rw [hL, hR] at hcomm
  have hmid : b m * a m = a m * b m :=
    mul_left_cancel (mul_right_cancel hcomm)
  exact hp_nc m hmid.symm

theorem erdos_1098.variants.center_finiteIndex (G : Type*) [Group G] :
    (∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) ↔
      (Subgroup.center G).FiniteIndex := by
  constructor
  · intro hfin
    have : (fcCenter G).FiniteIndex := fcCenter_finiteIndex hfin
    have hFC : ∀ g : G, (cent g).FiniteIndex := fcCenter_eq_top hfin
    exact center_finiteIndex_of_fc hfin hFC
  · intro hZ s hs
    have hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ Subgroup.center G) s := by
      intro x hx y hy hxy
      by_contra hne
      have hnc : x * y ≠ y * x := (nonCommutingGraph_adj x y).mp (hs hx hy hne)
      have hz : x⁻¹ * y ∈ Subgroup.center G := QuotientGroup.eq.mp hxy
      have hcomm : x * (x⁻¹ * y) = (x⁻¹ * y) * x :=
        Subgroup.mem_center_iff.mp hz x
      have hy_eq : y = x⁻¹ * y * x := by
        simpa [mul_assoc] using hcomm
      have hxy_comm : x * y = y * x := by
        calc
          x * y = x * (x⁻¹ * y * x) := by rw [← hy_eq]
          _ = y * x := by simp [mul_assoc]
      exact hnc hxy_comm
    exact Set.Finite.of_finite_image (Set.toFinite _) hinj

end OpenProofs.Erdos1098
