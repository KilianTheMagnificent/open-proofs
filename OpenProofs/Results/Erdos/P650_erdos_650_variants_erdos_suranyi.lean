import FormalConjectures.ErdosProblems.«650»

/-!
# `Erdos650.erdos_650.variants.erdos_suranyi`

Upstream: `Erdos650.erdos_650.variants.erdos_suranyi` (category research solved), `FormalConjectures/ErdosProblems/650.lean` line 93.
Proof idea: To show `Real.sqrt m ≤ f m`, we prove `⌈Real.sqrt m⌉₊ ≤ f m` by showing the defining set
for `f m` is bounded above by `m` and contains `⌈Real.sqrt m⌉₊`. The cases `m = 0` and `m = 1` are
direct. For `m ≥ 2`, given `A ⊆ Icc 1 N` with `A.card = m` and `1 ≤ x`, we take a matching `(a, b)`
of maximum size `r` between distinct elements of `A` and distinct multiples in `(x, x + 2 * N)`.
An explicit construction gives `2 ≤ r`. Every unused element `u ∈ (A \ A_used).erase N` satisfies
`1 ≤ u < N`, so its first two multiples `b₁ u < b₂ u` strictly above `x` both lie in `(x, x + 2 * N)`,
and by maximality of `r` both must belong to the used set `B_used`. Since `b₂ u - b₁ u = u`, the
map `u ↦ (b₁ u, b₂ u)` injects `U` into ordered pairs `(p, q) ∈ B_used × B_used` with `p < q`,
yielding `2 * (m - r - 1) ≤ r * (r - 1)`, hence `m ≤ r ^ 2` and `⌈Real.sqrt m⌉₊ ≤ r`.
-/

open Erdos650

namespace OpenProofs.Erdos650

private def erdos650_HasMatching (A : Finset ℕ) (N : ℕ) (x : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)

private noncomputable def erdos650_b1 (x : ℝ) (u : ℕ) : ℕ :=
  (⌊x / (u : ℝ)⌋₊ + 1) * u

private noncomputable def erdos650_b2 (x : ℝ) (u : ℕ) : ℕ :=
  (⌊x / (u : ℝ)⌋₊ + 2) * u

private lemma erdos650_b1_dvd (x : ℝ) (u : ℕ) : u ∣ erdos650_b1 x u :=
  dvd_mul_left u _

private lemma erdos650_b2_dvd (x : ℝ) (u : ℕ) : u ∣ erdos650_b2 x u :=
  dvd_mul_left u _

private lemma erdos650_b2_eq (x : ℝ) (u : ℕ) : erdos650_b2 x u = erdos650_b1 x u + u := by
  dsimp [erdos650_b1, erdos650_b2]
  ring

private lemma erdos650_b1_lt_b2 (x : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    erdos650_b1 x u < erdos650_b2 x u := by
  rw [erdos650_b2_eq]
  omega

private lemma erdos650_pair_injective (x : ℝ) :
    Function.Injective (fun u : ℕ => (erdos650_b1 x u, erdos650_b2 x u)) := by
  intro u₁ u₂ h
  have h1 : erdos650_b1 x u₁ = erdos650_b1 x u₂ := congrArg Prod.fst h
  have h2 : erdos650_b2 x u₁ = erdos650_b2 x u₂ := congrArg Prod.snd h
  rw [erdos650_b2_eq, erdos650_b2_eq, h1] at h2
  omega

private lemma erdos650_lt_b1 {x : ℝ} {u : ℕ} (hu : 1 ≤ u) :
    x < (erdos650_b1 x u : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hfl : x / (u : ℝ) < (⌊x / (u : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x / (u : ℝ))
  have hmul : (x / (u : ℝ)) * (u : ℝ) < ((⌊x / (u : ℝ)⌋₊ : ℝ) + 1) * (u : ℝ) :=
    mul_lt_mul_of_pos_right hfl hu_pos
  rw [div_mul_cancel₀ x (ne_of_gt hu_pos)] at hmul
  dsimp [erdos650_b1]
  push_cast
  exact hmul

private lemma erdos650_b1_le {x : ℝ} (hx : 0 ≤ x) {u : ℕ} (hu : 1 ≤ u) :
    (erdos650_b1 x u : ℝ) ≤ x + (u : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hdiv_nonneg : 0 ≤ x / (u : ℝ) := div_nonneg hx (le_of_lt hu_pos)
  have hfl : (⌊x / (u : ℝ)⌋₊ : ℝ) ≤ x / (u : ℝ) := Nat.floor_le hdiv_nonneg
  have hmul : ((⌊x / (u : ℝ)⌋₊ : ℝ) + 1) * (u : ℝ) ≤ (x / (u : ℝ) + 1) * (u : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hu_pos)
  have hrhs : (x / (u : ℝ) + 1) * (u : ℝ) = x + (u : ℝ) := by
    rw [add_mul, div_mul_cancel₀ x (ne_of_gt hu_pos), one_mul]
  rw [hrhs] at hmul
  dsimp [erdos650_b1]
  push_cast
  exact hmul

private lemma erdos650_b1_mem_Ioo {x : ℝ} (hx : 1 ≤ x) {u N : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ N) :
    (erdos650_b1 x u : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) := by
  constructor
  · exact erdos650_lt_b1 hu1
  · have hle : (erdos650_b1 x u : ℝ) ≤ x + (u : ℝ) := erdos650_b1_le (by linarith) hu1
    have huN' : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast huN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith

private lemma erdos650_b2_mem_Ioo {x : ℝ} (hx : 1 ≤ x) {u N : ℕ} (hu1 : 1 ≤ u) (huN : u < N) :
    (erdos650_b2 x u : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) := by
  have hlt1 : x < (erdos650_b1 x u : ℝ) := erdos650_lt_b1 hu1
  have hle1 : (erdos650_b1 x u : ℝ) ≤ x + (u : ℝ) := erdos650_b1_le (by linarith) hu1
  have hb2 : (erdos650_b2 x u : ℝ) = (erdos650_b1 x u : ℝ) + (u : ℝ) := by
    exact_mod_cast erdos650_b2_eq x u
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have huN' : (u : ℝ) < (N : ℝ) := by exact_mod_cast huN
  constructor <;> linarith

private lemma erdos650_hasMatching_mono {A : Finset ℕ} {N : ℕ} {x : ℝ} {r' r : ℕ}
    (hle : r' ≤ r) (h : erdos650_HasMatching A N x r) : erdos650_HasMatching A N x r' := by
  rcases h with ⟨a, b, ha, hb, haA, hbIoo, hdvd⟩
  refine ⟨a ∘ Fin.castLE hle, b ∘ Fin.castLE hle, ?_, ?_, ?_, ?_, ?_⟩
  · exact ha.comp (Fin.castLE_injective hle)
  · exact hb.comp (Fin.castLE_injective hle)
  · intro i; exact haA (Fin.castLE hle i)
  · intro i; exact hbIoo (Fin.castLE hle i)
  · intro i; exact hdvd (Fin.castLE hle i)

private lemma erdos650_hasMatching_le_card {A : Finset ℕ} {N : ℕ} {x : ℝ} {r : ℕ}
    (h : erdos650_HasMatching A N x r) : r ≤ A.card := by
  rcases h with ⟨a, _, ha, _, haA, _, _⟩
  have hsub : Finset.univ.image a ⊆ A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact haA i
  have hcard : (Finset.univ.image a).card = r := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
  calc
    r = (Finset.univ.image a).card := hcard.symm
    _ ≤ A.card := Finset.card_le_card hsub

private lemma erdos650_hasMatching_extend {A : Finset ℕ} {N : ℕ} {x : ℝ} {r : ℕ}
    {a b : Fin r → ℕ} (ha : Function.Injective a) (hb : Function.Injective b)
    (haA : ∀ i, a i ∈ A) (hbIoo : ∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)))
    (hdvd : ∀ i, a i ∣ b i)
    {u v : ℕ} (huA : u ∈ A) (hu_not : u ∉ Finset.univ.image a)
    (hv_not : v ∉ Finset.univ.image b) (hvIoo : (v : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)))
    (huv : u ∣ v) : erdos650_HasMatching A N x (r + 1) := by
  let a' : Fin (r + 1) → ℕ := fun i => if h : i.val < r then a ⟨i.val, h⟩ else u
  let b' : Fin (r + 1) → ℕ := fun i => if h : i.val < r then b ⟨i.val, h⟩ else v
  refine ⟨a', b', ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [a'] at hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h' := ha hij
      exact Fin.ext (Fin.mk.inj h')
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact False.elim (hu_not (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact False.elim (hu_not (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩))
    · exact Fin.ext (by omega)
  · intro i j hij
    dsimp [b'] at hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h' := hb hij
      exact Fin.ext (Fin.mk.inj h')
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact False.elim (hv_not (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact False.elim (hv_not (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩))
    · exact Fin.ext (by omega)
  · intro i
    dsimp [a']
    split_ifs with hi
    · exact haA ⟨i.val, hi⟩
    · exact huA
  · intro i
    dsimp [b']
    split_ifs with hi
    · exact hbIoo ⟨i.val, hi⟩
    · exact hvIoo
  · intro i
    dsimp [a', b']
    split_ifs with hi
    · exact hdvd ⟨i.val, hi⟩
    · exact huv

private lemma erdos650_hasMatching_two {A : Finset ℕ} {N : ℕ} {x : ℝ}
    (hA : A ⊆ Finset.Icc 1 N) (hcard : 2 ≤ A.card) (hx : 1 ≤ x) :
    erdos650_HasMatching A N x 2 := by
  have h1lt : 1 < A.card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨x1, hx1, x2, hx2, hne⟩
  have hpair : ∃ a1 a2 : ℕ, a1 ∈ A ∧ a2 ∈ A ∧ a1 < a2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x1, x2, hx1, hx2, hlt⟩
    · exact ⟨x2, x1, hx2, hx1, hgt⟩
  rcases hpair with ⟨a1, a2, ha1, ha2, ha12⟩
  have ha1_Icc := Finset.mem_Icc.mp (hA ha1)
  have ha2_Icc := Finset.mem_Icc.mp (hA ha2)
  have ha1_lt_N : a1 < N := by omega
  let c2 : ℕ := erdos650_b1 x a2
  let c1 : ℕ := if erdos650_b1 x a1 = c2 then erdos650_b2 x a1 else erdos650_b1 x a1
  have hc1_ne_c2 : c1 ≠ c2 := by
    dsimp [c1]
    split_ifs with h
    · intro heq
      have hlt := erdos650_b1_lt_b2 x ha1_Icc.1
      omega
    · exact h
  have hc1_Ioo : (c1 : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) := by
    dsimp [c1]
    split_ifs
    · exact erdos650_b2_mem_Ioo hx ha1_Icc.1 ha1_lt_N
    · exact erdos650_b1_mem_Ioo hx ha1_Icc.1 ha1_Icc.2
  have hc2_Ioo : (c2 : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) :=
    erdos650_b1_mem_Ioo hx ha2_Icc.1 ha2_Icc.2
  have hc1_dvd : a1 ∣ c1 := by
    dsimp [c1]
    split_ifs
    · exact erdos650_b2_dvd x a1
    · exact erdos650_b1_dvd x a1
  have hc2_dvd : a2 ∣ c2 := erdos650_b1_dvd x a2
  refine ⟨fun i => if i = 0 then a1 else a2, fun i => if i = 0 then c1 else c2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact ha1
    · exact ha2
  · intro i
    fin_cases i
    · exact hc1_Ioo
    · exact hc2_Ioo
  · intro i
    fin_cases i
    · exact hc1_dvd
    · exact hc2_dvd

private lemma erdos650_pair_card_bound (B : Finset ℕ) :
    2 * ((B ×ˢ B).filter (fun p => p.1 < p.2)).card + B.card ≤ B.card * B.card := by
  let P_lt := (B ×ˢ B).filter (fun p => p.1 < p.2)
  let P_gt := (B ×ˢ B).filter (fun p => p.2 < p.1)
  let D := B.image (fun y => (y, y))
  have hgt_eq : P_gt = P_lt.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, hvu⟩
      exact ⟨v, u, ⟨⟨hv, hu⟩, hvu⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hab⟩
  have hcard_gt : P_gt.card = P_lt.card := by
    rw [hgt_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hcard_D : D.card = B.card := by
    apply Finset.card_image_of_injective
    intro y₁ y₂ h
    exact congrArg Prod.fst h
  have hdisj1 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P_lt, P_gt, Finset.mem_filter] at hp1 hp2
    omega
  have hdisj2 : Disjoint (P_lt ∪ P_gt) D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨y, _, rfl⟩
    rcases Finset.mem_union.mp hp1 with hlt | hgt
    · simp only [P_lt, Finset.mem_filter] at hlt
      omega
    · simp only [P_gt, Finset.mem_filter] at hgt
      omega
  have hsub : (P_lt ∪ P_gt) ∪ D ⊆ B ×ˢ B := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases Finset.mem_union.mp h1 with hlt | hgt
      · exact (Finset.mem_filter.mp hlt).1
      · exact (Finset.mem_filter.mp hgt).1
    · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
      exact Finset.mem_product.mpr ⟨hy, hy⟩
  have hle : ((P_lt ∪ P_gt) ∪ D).card ≤ (B ×ˢ B).card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hcard_gt, hcard_D, Finset.card_product] at hle
  change 2 * P_lt.card + B.card ≤ B.card * B.card
  omega

theorem erdos_650.variants.erdos_suranyi (m : ℕ) : Real.sqrt m ≤ (f m : ℝ) := by
  classical
  have hceil : Real.sqrt (m : ℝ) ≤ (⌈Real.sqrt (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  suffices h : ⌈Real.sqrt (m : ℝ)⌉₊ ≤ f m by
    have h' : (⌈Real.sqrt (m : ℝ)⌉₊ : ℝ) ≤ (f m : ℝ) := by exact_mod_cast h
    exact le_trans hceil h'
  change ⌈Real.sqrt (m : ℝ)⌉₊ ≤
    sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}
  apply le_csSup
  · refine ⟨m, fun r hr => ?_⟩
    have hcard : (Finset.Icc 1 m).card = m := by simp
    have hm : erdos650_HasMatching (Finset.Icc 1 m) m 1 r :=
      hr m (Finset.Icc 1 m) Finset.Subset.rfl hcard 1 le_rfl
    have hle := erdos650_hasMatching_le_card hm
    rw [hcard] at hle
    exact hle
  · intro N A hA hcard x hx
    change erdos650_HasMatching A N x ⌈Real.sqrt (m : ℝ)⌉₊
    by_cases hm0 : m = 0
    · subst hm0
      have hk0 : ⌈Real.sqrt ((0 : ℕ) : ℝ)⌉₊ = 0 := by simp
      rw [hk0]
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · by_cases hm1 : m = 1
      · subst hm1
        have hk1 : ⌈Real.sqrt ((1 : ℕ) : ℝ)⌉₊ = 1 := by simp
        rw [hk1]
        have hne : A.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨a0, ha0⟩
        have ha0_Icc := Finset.mem_Icc.mp (hA ha0)
        refine ⟨fun _ => a0, fun _ => erdos650_b1 x a0,
          fun i j _ => Subsingleton.elim i j,
          fun i j _ => Subsingleton.elim i j,
          fun _ => ha0,
          fun _ => erdos650_b1_mem_Ioo hx ha0_Icc.1 ha0_Icc.2,
          fun _ => erdos650_b1_dvd x a0⟩
      · have hm2 : 2 ≤ m := by omega
        have h2 : erdos650_HasMatching A N x 2 := erdos650_hasMatching_two hA (by omega) hx
        let T := (Finset.range (m + 1)).filter (erdos650_HasMatching A N x)
        have h2T : 2 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩
        have hTne : T.Nonempty := ⟨2, h2T⟩
        let r := T.max' hTne
        have hr_mem : r ∈ T := Finset.max'_mem T hTne
        have hr_match : erdos650_HasMatching A N x r := (Finset.mem_filter.mp hr_mem).2
        have h2_le_r : 2 ≤ r := Finset.le_max' T 2 h2T
        have hr_max : ¬ erdos650_HasMatching A N x (r + 1) := by
          intro hsucc
          have hle_m : r + 1 ≤ m := by
            have := erdos650_hasMatching_le_card hsucc
            omega
          have hsuccT : r + 1 ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
          have hle_r : r + 1 ≤ r := Finset.le_max' T (r + 1) hsuccT
          omega
        rcases hr_match with ⟨a, b, ha, hb, haA, hbIoo, hdvd⟩
        let A_used := Finset.univ.image a
        let B_used := Finset.univ.image b
        let U := (A \ A_used).erase N
        have hA_used_sub : A_used ⊆ A := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact haA i
        have hA_used_card : A_used.card = r := by
          rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
        have hB_used_card : B_used.card = r := by
          rw [Finset.card_image_of_injective _ hb, Finset.card_fin]
        have hm_le_U : m ≤ U.card + r + 1 := by
          have h1 : (A \ A_used).card + A_used.card = A.card :=
            Finset.card_sdiff_add_card_eq_card hA_used_sub
          have h2sub : A \ A_used ⊆ insert N U := by
            intro y hy
            by_cases hyN : y = N
            · subst hyN; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyN, hy⟩)
          have h3 : (A \ A_used).card ≤ U.card + 1 :=
            le_trans (Finset.card_le_card h2sub) (Finset.card_insert_le N U)
          omega
        let P_lt := (B_used ×ˢ B_used).filter (fun p => p.1 < p.2)
        have hU_sub : U.image (fun u => (erdos650_b1 x u, erdos650_b2 x u)) ⊆ P_lt := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
          have hu_ne_N : u ≠ N := (Finset.mem_erase.mp hu).1
          have hu_sdiff : u ∈ A \ A_used := (Finset.mem_erase.mp hu).2
          have huA : u ∈ A := (Finset.mem_sdiff.mp hu_sdiff).1
          have hu_not : u ∉ A_used := (Finset.mem_sdiff.mp hu_sdiff).2
          have hu_Icc := Finset.mem_Icc.mp (hA huA)
          have hu_lt_N : u < N := by omega
          have hb1_Ioo := erdos650_b1_mem_Ioo hx hu_Icc.1 hu_Icc.2
          have hb2_Ioo := erdos650_b2_mem_Ioo hx hu_Icc.1 hu_lt_N
          have hb1_mem : erdos650_b1 x u ∈ B_used := by
            by_contra hb1_not
            exact hr_max (erdos650_hasMatching_extend ha hb haA hbIoo hdvd huA hu_not
              hb1_not hb1_Ioo (erdos650_b1_dvd x u))
          have hb2_mem : erdos650_b2 x u ∈ B_used := by
            by_contra hb2_not
            exact hr_max (erdos650_hasMatching_extend ha hb haA hbIoo hdvd huA hu_not
              hb2_not hb2_Ioo (erdos650_b2_dvd x u))
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb1_mem, hb2_mem⟩,
            erdos650_b1_lt_b2 x hu_Icc.1⟩
        have hU_le_P : U.card ≤ P_lt.card := by
          calc
            U.card = (U.image (fun u => (erdos650_b1 x u, erdos650_b2 x u))).card :=
              (Finset.card_image_of_injective U (erdos650_pair_injective x)).symm
            _ ≤ P_lt.card := Finset.card_le_card hU_sub
        have hP_bound : 2 * P_lt.card + r ≤ r * r := by
          have := erdos650_pair_card_bound B_used
          rwa [hB_used_card] at this
        have hm_le_sq : m ≤ r ^ 2 := by
          nlinarith
        have hsqrt_le : Real.sqrt (m : ℝ) ≤ (r : ℝ) := by
          rw [Real.sqrt_le_iff]
          exact ⟨Nat.cast_nonneg r, by exact_mod_cast hm_le_sq⟩
        have hk_le_r : ⌈Real.sqrt (m : ℝ)⌉₊ ≤ r := Nat.ceil_le.mpr hsqrt_le
        exact erdos650_hasMatching_mono hk_le_r ⟨a, b, ha, hb, haA, hbIoo, hdvd⟩

end OpenProofs.Erdos650
