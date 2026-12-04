import FormalConjectures.ErdosProblems.«1085»

/-!
# `Erdos1085.erdos_1085.variants.lower_d4_lenz`

Upstream: `Erdos1085.erdos_1085.variants.lower_d4_lenz` (category research solved), `FormalConjectures/ErdosProblems/1085.lean` line 69.
Proof idea: Lenz's orthogonal-circles construction in `ℝ^d` for `p = d / 2 ≥ 2`.
Place `n` points `g i` across `p` mutually orthogonal circles of radius `1 / √2` in coordinate
pairs `(2 * (i % p), 2 * (i % p) + 1)`, using `t i = i / (2 * n + 2) ∈ [0, 1 / 2)` and
`s i = √(1 / 2 - (t i)²) > 0`. The map `g` is injective (`s i > 0` separates circles and `t`
separates points within a circle), and any two points on distinct circles have Euclidean
distance `√(1 / 2 + 1 / 2) = 1`. Each residue class `c < p` has size `q` or `q + 1` where
`q = n / p` and `r = n % p`, so the count `E` of cross-circle unordered pairs satisfies
`2 * p * E = p * (n² - ∑ n_c²) = (p - 1) * n² - r * (p - r) ≥ (p - 1) * n² - 2 * p²`,
giving `((p - 1) / (2 * p)) * n² - p ≤ E ≤ unitDistNum S ≤ f d n`.
-/

open Filter Real
open scoped EuclideanGeometry Topology
open Erdos1085

namespace OpenProofs.Erdos1085

variable {d : ℕ}

private lemma e1085_card_le_unitDistNum {X : Type*} [MetricSpace X]
    (s : Finset X) (T : Finset (Sym2 X))
    (hT : ∀ p ∈ T, p ∈ s.sym2 ∧ dist p.out.1 p.out.2 = 1) :
    T.card ≤ unitDistNum s := by
  rw [unitDistNum]
  exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr (hT p hp)

private lemma e1085_unitDistNum_le_f (d n : ℕ) (s : Finset (ℝ^ d)) (hs : s.card = n) :
    unitDistNum s ≤ Erdos1085.f d n := by
  have hbdd : BddAbove (Set.range fun t : Finset (ℝ^ d) => ⨆ (_ : t.card = n), unitDistNum t) := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    change (⨆ (_ : t.card = n), unitDistNum t) ≤ n.choose 2
    by_cases ht : t.card = n
    · rw [ciSup_pos ht, ← ht]
      exact unitDistNum_le_choose_two t
    · classical
      rw [ciSup_neg ht, Nat.sSup_def ⟨0, fun _ h => h.elim⟩]
      exact Nat.find_min' _ fun _ h => h.elim
  exact le_trans (by rw [ciSup_pos hs]) (le_ciSup hbdd s)

private lemma e1085_dist_out_mk {X : Type*} [MetricSpace X] {x y : X} (h : dist x y = 1) :
    dist (s(x, y) : Sym2 X).out.1 (s(x, y) : Sym2 X).out.2 = 1 := by
  have heq : s((s(x, y) : Sym2 X).out.1, (s(x, y) : Sym2 X).out.2) = s(x, y) :=
    Quot.out_eq s(x, y)
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact h
  · rw [h1, h2, dist_comm]; exact h

private lemma e1085_main {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    ∃ S : Finset (ℝ^ d), S.card = n ∧
      ∃ T : Finset (Sym2 (ℝ^ d)),
        (∀ q ∈ T, q ∈ S.sym2 ∧ dist q.out.1 q.out.2 = 1) ∧
        ↑(d / 2 - 1) / (2 * ↑(d / 2)) * (n : ℝ) ^ 2 - ↑(d / 2) ≤ (T.card : ℝ) := by
  classical
  set p : ℕ := d / 2
  have hp2 : 2 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  have h2p_le : 2 * p ≤ d := by omega
  let denom : ℝ := 2 * (n : ℝ) + 2
  have hdenom : 0 < denom := by positivity
  let t : Fin n → ℝ := fun i => (i.val : ℝ) / denom
  have ht_inj : Function.Injective t := fun i j hij => by
    have hnum : (i.val : ℝ) = (j.val : ℝ) := (div_left_inj' hdenom.ne').mp hij
    exact Fin.ext (by exact_mod_cast hnum)
  have hrad_pos : ∀ i : Fin n, 0 < 1 / 2 - (t i) ^ 2 := fun i => by
    have hi_lt : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
    have ht0 : 0 ≤ t i := by positivity
    have ht_lt : t i < 1 / 2 := by
      dsimp only [t, denom]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  let s : Fin n → ℝ := fun i => Real.sqrt (1 / 2 - (t i) ^ 2)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i => Real.sqrt_pos.mpr (hrad_pos i)
  have hts_sq : ∀ i : Fin n, (t i) ^ 2 + (s i) ^ 2 = 1 / 2 := fun i => by
    dsimp only [s]
    rw [Real.sq_sqrt (hrad_pos i).le]
    ring
  let g : Fin n → ℝ^ d := fun i =>
    WithLp.toLp 2 fun k : Fin d =>
      if k.val = 2 * (i.val % p) then t i
      else if k.val = 2 * (i.val % p) + 1 then s i
      else 0
  have hg_t : ∀ (i : Fin n) (k : Fin d), k.val = 2 * (i.val % p) → g i k = t i :=
    fun i k hk => by
      change (if k.val = 2 * (i.val % p) then t i
        else if k.val = 2 * (i.val % p) + 1 then s i else 0) = t i
      rw [if_pos hk]
  have hg_s : ∀ (i : Fin n) (k : Fin d), k.val = 2 * (i.val % p) + 1 → g i k = s i :=
    fun i k hk => by
      change (if k.val = 2 * (i.val % p) then t i
        else if k.val = 2 * (i.val % p) + 1 then s i else 0) = s i
      rw [if_neg (by omega), if_pos hk]
  have hg_z : ∀ (i : Fin n) (k : Fin d),
      k.val ≠ 2 * (i.val % p) → k.val ≠ 2 * (i.val % p) + 1 → g i k = 0 :=
    fun i k h1 h2 => by
      change (if k.val = 2 * (i.val % p) then t i
        else if k.val = 2 * (i.val % p) + 1 then s i else 0) = 0
      rw [if_neg h1, if_neg h2]
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hi_mod : i.val % p < p := Nat.mod_lt _ hp_pos
    have hmod_eq : i.val % p = j.val % p := by
      by_contra hne
      let k₁ : Fin d := ⟨2 * (i.val % p) + 1, by omega⟩
      have hev : g i k₁ = g j k₁ := congrArg (fun v => v k₁) hij
      have hL : g i k₁ = s i := hg_s i k₁ rfl
      have hR : g j k₁ = 0 := hg_z j k₁ (by dsimp only [k₁]; omega) (by dsimp only [k₁]; omega)
      linarith [hs_pos i]
    let k₀ : Fin d := ⟨2 * (i.val % p), by omega⟩
    have hev : g i k₀ = g j k₀ := congrArg (fun v => v k₀) hij
    have hL : g i k₀ = t i := hg_t i k₀ rfl
    have hR : g j k₀ = t j := hg_t j k₀ (by dsimp only [k₀]; omega)
    exact ht_inj (by linarith)
  have hdist : ∀ i j : Fin n, i.val % p ≠ j.val % p → dist (g i) (g j) = 1 := by
    intro i j hne
    have hi_mod : i.val % p < p := Nat.mod_lt _ hp_pos
    have hj_mod : j.val % p < p := Nat.mod_lt _ hp_pos
    let a₀ : Fin d := ⟨2 * (i.val % p), by omega⟩
    let a₁ : Fin d := ⟨2 * (i.val % p) + 1, by omega⟩
    let b₀ : Fin d := ⟨2 * (j.val % p), by omega⟩
    let b₁ : Fin d := ⟨2 * (j.val % p) + 1, by omega⟩
    let F : Finset (Fin d) := {a₀, a₁, b₀, b₁}
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin d)), k ∉ F →
        dist (g i k) (g j k) ^ 2 = 0 := by
      intro k _ hk
      simp only [F, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or,
        a₀, a₁, b₀, b₁] at hk
      rw [hg_z i k hk.1 hk.2.1, hg_z j k hk.2.2.1 hk.2.2.2, dist_self, zero_pow (by decide)]
    have ha0_not : a₀ ∉ ({a₁, b₀, b₁} : Finset (Fin d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a₀, a₁, b₀, b₁]
      omega
    have ha1_not : a₁ ∉ ({b₀, b₁} : Finset (Fin d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a₁, b₀, b₁]
      omega
    have hb0_not : b₀ ∉ ({b₁} : Finset (Fin d)) := by
      simp only [Finset.mem_singleton, Fin.ext_iff, b₀, b₁]
      omega
    have hgi_a0 : g i a₀ = t i := hg_t i a₀ rfl
    have hgi_a1 : g i a₁ = s i := hg_s i a₁ rfl
    have hgi_b0 : g i b₀ = 0 := hg_z i b₀ (by dsimp only [b₀]; omega) (by dsimp only [b₀]; omega)
    have hgi_b1 : g i b₁ = 0 := hg_z i b₁ (by dsimp only [b₁]; omega) (by dsimp only [b₁]; omega)
    have hgj_a0 : g j a₀ = 0 := hg_z j a₀ (by dsimp only [a₀]; omega) (by dsimp only [a₀]; omega)
    have hgj_a1 : g j a₁ = 0 := hg_z j a₁ (by dsimp only [a₁]; omega) (by dsimp only [a₁]; omega)
    have hgj_b0 : g j b₀ = t j := hg_t j b₀ rfl
    have hgj_b1 : g j b₁ = s j := hg_s j b₁ rfl
    rw [EuclideanSpace.dist_eq, ← Finset.sum_subset (Finset.subset_univ F) hzero]
    dsimp only [F]
    rw [Finset.sum_insert ha0_not, Finset.sum_insert ha1_not, Finset.sum_insert hb0_not,
      Finset.sum_singleton, hgi_a0, hgi_a1, hgi_b0, hgi_b1, hgj_a0, hgj_a1, hgj_b0, hgj_b1]
    simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg, sq_abs]
    have hsum : t i ^ 2 + (s i ^ 2 + (t j ^ 2 + s j ^ 2)) = 1 := by
      linarith [hts_sq i, hts_sq j]
    rw [hsum, Real.sqrt_one]
  let S : Finset (ℝ^ d) := Finset.univ.image g
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  let U : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  let E : Finset (Fin n × Fin n) :=
    U.filter fun ij => ij.1.val < ij.2.val ∧ ij.1.val % p ≠ ij.2.val % p
  let φ : Fin n × Fin n → Sym2 (ℝ^ d) := fun ij => s(g ij.1, g ij.2)
  have hφ_inj : Set.InjOn φ (E : Set (Fin n × Fin n)) := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hg_inj h1) (hg_inj h2)
    · have := hg_inj h1; have := hg_inj h2; omega
  let T : Finset (Sym2 (ℝ^ d)) := E.image φ
  have hT_card : T.card = E.card := Finset.card_image_of_injOn hφ_inj
  have hT_mem : ∀ q ∈ T, q ∈ S.sym2 ∧ dist q.out.1 q.out.2 = 1 := by
    intro q hq
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
    have hne : i.val % p ≠ j.val % p := (Finset.mem_filter.mp hij).2.2
    refine ⟨Finset.mem_sym2_iff.mpr fun z hz => ?_, e1085_dist_out_mk (hdist i j hne)⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Finset.mem_image_of_mem g (Finset.mem_univ i)
    · exact Finset.mem_image_of_mem g (Finset.mem_univ j)
  let E_all : Finset (Fin n × Fin n) := U.filter fun ij => ij.1.val % p ≠ ij.2.val % p
  let E_same : Finset (Fin n × Fin n) := U.filter fun ij => ij.1.val % p = ij.2.val % p
  have hE_all_eq : E_all = E ∪ E.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [E_all, E, U, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · intro hne
      have hij : i.val ≠ j.val := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl ⟨h, hne⟩
      · exact Or.inr ⟨j, i, ⟨h, Ne.symm hne⟩, rfl, rfl⟩
    · rintro (⟨_, hne⟩ | ⟨a, b, ⟨_, hne⟩, rfl, rfl⟩)
      · exact hne
      · exact Ne.symm hne
  have hE_disj : Disjoint E (E.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2.1
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp h2
    have h2' := (Finset.mem_filter.mp hab).2.1
    have hbi : b = i := (Prod.mk.inj heq).1
    have haj : a = j := (Prod.mk.inj heq).2
    subst hbi; subst haj; dsimp only at h1' h2'; omega
  have hE_all_card : E_all.card = 2 * E.card := by
    rw [hE_all_eq, Finset.card_union_of_disjoint hE_disj,
      Finset.card_image_of_injective _ Prod.swap_injective]
    omega
  have hU_split : E_all.card + E_same.card = n ^ 2 := by
    have hunion : E_all ∪ E_same = U := by
      ext ij
      simp only [E_all, E_same, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint E_all E_same := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [U, sq]
  let Cls : Fin p → Finset (Fin n) := fun c => Finset.univ.filter fun i : Fin n => i.val % p = c.val
  have hE_same_eq : E_same = Finset.univ.biUnion fun c : Fin p => Cls c ×ˢ Cls c := by
    ext ⟨i, j⟩
    simp only [E_same, U, Cls, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · intro h
      exact ⟨⟨i.val % p, Nat.mod_lt _ hp_pos⟩, rfl, h.symm⟩
    · rintro ⟨c, h1, h2⟩
      exact h1.trans h2.symm
  have hE_same_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p))
      (fun c => Cls c ×ˢ Cls c) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    have hc1 : i.val % p = c₁.val := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hc2 : i.val % p = c₂.val := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    exact hne (Fin.ext (hc1.symm.trans hc2))
  have hE_same_card : E_same.card = ∑ c : Fin p, (Cls c).card ^ 2 := by
    rw [hE_same_eq, Finset.card_biUnion hE_same_disj]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.card_product, sq]
  have hCls_sum : ∑ c : Fin p, (Cls c).card = n := by
    have hunion : (Finset.univ.biUnion Cls) = (Finset.univ : Finset (Fin n)) := by
      ext i
      simp only [Cls, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨⟨i.val % p, Nat.mod_lt _ hp_pos⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) Cls := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  set q : ℕ := n / p
  set r : ℕ := n % p
  have hn_div : p * q + r = n := Nat.div_add_mod n p
  have hr_lt : r < p := Nat.mod_lt _ hp_pos
  have hCls_bounds : ∀ c : Fin p, (Cls c).card = q ∨ (Cls c).card = q + 1 := by
    intro c
    have hlo : q ≤ (Cls c).card := by
      let f_lo : Fin q → Fin n := fun k =>
        ⟨p * k.val + c.val, by
          have hk : k.val + 1 ≤ q := k.isLt
          have hc : c.val < p := c.isLt
          nlinarith⟩
      have hf_inj : Function.Injective f_lo := fun a b hab => by
        have hval : p * a.val + c.val = p * b.val + c.val := congrArg Fin.val hab
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp_pos (by omega))
      have hf_sub : Finset.univ.image f_lo ⊆ Cls c := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (p * k.val + c.val) % p = c.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      calc q = (Finset.univ.image f_lo).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (Cls c).card := Finset.card_le_card hf_sub
    have hhi : (Cls c).card ≤ q + 1 := by
      let f_hi : Fin n → Fin (q + 1) := fun i =>
        ⟨i.val / p, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
      have hf_inj : Set.InjOn f_hi (Cls c : Set (Fin n)) := by
        intro a ha b hb hab
        have hda : a.val / p = b.val / p := congrArg Fin.val hab
        have hma : a.val % p = c.val := (Finset.mem_filter.mp ha).2
        have hmb : b.val % p = c.val := (Finset.mem_filter.mp hb).2
        have ea := Nat.div_add_mod a.val p
        have eb := Nat.div_add_mod b.val p
        exact Fin.ext (by rw [← ea, ← eb, hda, hma, hmb])
      calc (Cls c).card = ((Cls c).image f_hi).card :=
            (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (Finset.univ : Finset (Fin (q + 1))).card := Finset.card_le_univ _
        _ = q + 1 := Fintype.card_fin _
    omega
  refine ⟨S, hS_card, T, hT_mem, ?_⟩
  rw [hT_card]
  let δ : Fin p → ℝ := fun c => ((Cls c).card : ℝ) - (q : ℝ)
  have hδ_sq : ∀ c : Fin p, δ c ^ 2 = δ c := fun c => by
    dsimp only [δ]
    rcases hCls_bounds c with h | h <;> rw [h] <;> push_cast <;> ring
  have hδ_sum : ∑ c : Fin p, δ c = (r : ℝ) := by
    dsimp only [δ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h1 : (∑ c : Fin p, ((Cls c).card : ℝ)) = (n : ℝ) := by exact_mod_cast hCls_sum
    have h2 : (p : ℝ) * (q : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hn_div
    linarith
  have hsq_sum : (∑ c : Fin p, ((Cls c).card : ℝ) ^ 2) =
      (p : ℝ) * (q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * (r : ℝ) := by
    have hterm : ∀ c : Fin p,
        ((Cls c).card : ℝ) ^ 2 = (q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * δ c := fun c => by
      have hsq := hδ_sq c
      have hcl : ((Cls c).card : ℝ) = (q : ℝ) + δ c := by dsimp only [δ]; ring
      rw [hcl]; nlinarith
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hδ_sum]
  have hsplitR : 2 * (E.card : ℝ) + ∑ c : Fin p, ((Cls c).card : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    have hN : 2 * E.card + ∑ c : Fin p, (Cls c).card ^ 2 = n ^ 2 := by
      rw [← hE_all_card, ← hE_same_card]; exact hU_split
    exact_mod_cast hN
  have hnR : (n : ℝ) = (p : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hn_div.symm
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 :=
    (Nat.cast_sub (show 1 ≤ p by omega)).trans (by rw [Nat.cast_one])
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hrp : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hr_lt.le
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hkey : ((p : ℝ) - 1) * (n : ℝ) ^ 2 - (2 * (p : ℝ)) * (p : ℝ) ≤
      (2 * (p : ℝ)) * (E.card : ℝ) := by
    have hid : (2 * (p : ℝ)) * (E.card : ℝ) =
        ((p : ℝ) - 1) * (n : ℝ) ^ 2 - (r : ℝ) * ((p : ℝ) - (r : ℝ)) := by
      have hE : 2 * (E.card : ℝ) =
          (n : ℝ) ^ 2 - ((p : ℝ) * (q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * (r : ℝ)) := by
        linarith
      calc (2 * (p : ℝ)) * (E.card : ℝ) = (p : ℝ) * (2 * (E.card : ℝ)) := by ring
        _ = (p : ℝ) * ((n : ℝ) ^ 2 - ((p : ℝ) * (q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * (r : ℝ))) := by
            rw [hE]
        _ = ((p : ℝ) - 1) * (n : ℝ) ^ 2 - (r : ℝ) * ((p : ℝ) - (r : ℝ)) := by
            rw [hnR]; ring
    nlinarith
  rw [hp_sub, sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem erdos_1085.variants.lower_d4_lenz (hd : 4 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, ↑(d / 2 - 1) / (2 * ↑(d / 2)) * n ^ 2 - C ≤ f d n :=
  ⟨((d / 2 : ℕ) : ℝ), fun n =>
    let ⟨S, hS, T, hT, hle⟩ := e1085_main hd n
    le_trans hle (Nat.cast_le.mpr
      (le_trans (e1085_card_le_unitDistNum S T hT) (e1085_unitDistNum_le_f d n S hS)))⟩

end OpenProofs.Erdos1085
