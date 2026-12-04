import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-!
# `Arxiv.«0805.3777».isMaxRank_three_three_five_bounds`

Upstream: `Arxiv.«0805.3777».isMaxRank_three_three_five_bounds` (category research solved), `FormalConjectures/Arxiv/0805.3777/TensorRank.lean` line 270.
Proof idea: view a `3 × 3 × 5` tensor via its five `3 × 3` slices. Tensor rank is at most `r` iff
the span of the five slices lies in the span of `r` rank-one `3 × 3` matrices. For the lower bound
`6 ≤ R`, take the five slices forming a basis of upper-triangular `3 × 3` matrices of trace zero;
any rank-one matrix in that 5-dimensional space has zero `(0, 0)` entry, so five rank-one matrices
cannot cover it, whereas the six upper-triangular matrix units do. For the upper bound `R ≤ 7`, the
annihilator `V` of the five slices under the entrywise inner product has dimension at least `4` in
`M₃(ℂ)`, hence contains a nonzero matrix with vanishing first column (rank `1` or `2`). Putting
this matrix into normal form `E₀₀` or `E₀₂ - E₂₀` by invertible row/column operations and choosing
a second annihilator matrix from `V` vanishing on three linear functionals reduces the slice span
to five explicit two-equation subspaces, each spanned by seven explicit rank-one matrices.
-/

open Arxiv.«0805.3777»

namespace OpenProofs.Arxiv.«0805.3777»

namespace tr335

open Matrix

set_option maxHeartbeats 1200000

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/- ### Rank-one covers of `3 × 3` matrix spaces -/

def CoveredBy (S : Submodule ℂ Mat) (r : ℕ) : Prop :=
  ∃ a b : Fin r → Fin 3 → ℂ,
    S ≤ Submodule.span ℂ (Set.range fun l => vecMulVec (a l) (b l))

theorem CoveredBy.mono {S S' : Submodule ℂ Mat} {r : ℕ} (h : S' ≤ S)
    (hS : CoveredBy S r) : CoveredBy S' r := by
  obtain ⟨a, b, hab⟩ := hS
  exact ⟨a, b, h.trans hab⟩

theorem CoveredBy.mono_right {S : Submodule ℂ Mat} {r r' : ℕ} (h : r ≤ r')
    (hS : CoveredBy S r) : CoveredBy S r' := by
  obtain ⟨a, b, hab⟩ := hS
  refine ⟨fun l => if hl : l.1 < r then a ⟨l.1, hl⟩ else 0,
    fun l => if hl : l.1 < r then b ⟨l.1, hl⟩ else 0, hab.trans (Submodule.span_mono ?_)⟩
  rintro _ ⟨l, rfl⟩
  exact ⟨Fin.castLE h l, by simp⟩

theorem CoveredBy.map {S : Submodule ℂ Mat} {r : ℕ}
    (f : Mat →ₗ[ℂ] Mat)
    (hf : ∀ a b : Fin 3 → ℂ, ∃ a' b' : Fin 3 → ℂ, f (vecMulVec a b) = vecMulVec a' b')
    (hS : CoveredBy S r) : CoveredBy (S.map f) r := by
  obtain ⟨a, b, hab⟩ := hS
  choose a' b' h using hf
  refine ⟨fun l => a' (a l) (b l), fun l => b' (a l) (b l), (Submodule.map_mono hab).trans ?_⟩
  rw [Submodule.map_span, ← Set.range_comp]
  exact le_of_eq (congrArg _ (congrArg _ (funext fun l => h _ _)))

def lrMul (P Q : Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := P * X * Q
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

@[simp]
theorem lrMul_apply (P Q X : Mat) : lrMul P Q X = P * X * Q := rfl

theorem CoveredBy.map_lrMul {S : Submodule ℂ Mat} {r : ℕ} (P Q : Mat)
    (hS : CoveredBy S r) : CoveredBy (S.map (lrMul P Q)) r :=
  hS.map _ fun a b => ⟨P *ᵥ a, b ᵥ* Q, by rw [lrMul_apply, mul_vecMulVec, vecMulVec_mul]⟩

theorem CoveredBy.map_transpose {S : Submodule ℂ Mat} {r : ℕ} (hS : CoveredBy S r) :
    CoveredBy (S.map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℂ ℂ).toLinearMap) r :=
  hS.map _ fun a b => ⟨b, a, by simp⟩

/- ### Bridge between `Holor ℂ [3, 3, 5]` and slices -/

def ix (i j : Fin 3) (k : Fin 5) : HolorIndex [3, 3, 5] :=
  ⟨[i.1, j.1, k.1], .cons i.2 (.cons j.2 (.cons k.2 .nil))⟩

theorem ix_surjective (t : HolorIndex [3, 3, 5]) : ∃ i j k, t = ix i j k := by
  obtain ⟨l, h⟩ := t
  cases h with
  | cons ha h =>
    cases h with
    | cons hb h =>
      cases h with
      | cons hc h =>
        cases h
        exact ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩, rfl⟩

def ev (T : Holor ℂ [3, 3, 5]) (i j : Fin 3) (k : Fin 5) : ℂ := T (ix i j k)

theorem holor_ext {T T' : Holor ℂ [3, 3, 5]} (h : ∀ i j k, ev T i j k = ev T' i j k) :
    T = T' := by
  funext t
  obtain ⟨i, j, k, rfl⟩ := ix_surjective t
  exact h i j k

@[simp] theorem ev_zero (i j : Fin 3) (k : Fin 5) : ev 0 i j k = 0 := rfl

@[simp] theorem ev_add (T T' : Holor ℂ [3, 3, 5]) (i j : Fin 3) (k : Fin 5) :
    ev (T + T') i j k = ev T i j k + ev T' i j k := rfl

theorem ev_sum {ι : Type*} (s : Finset ι) (f : ι → Holor ℂ [3, 3, 5]) (i j : Fin 3) (k : Fin 5) :
    ev (∑ l ∈ s, f l) i j k = ∑ l ∈ s, ev (f l) i j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add, ih]

def slice (T : Holor ℂ [3, 3, 5]) (k : Fin 5) : Mat :=
  Matrix.of fun i j => ev T i j k

@[simp] theorem slice_apply (T : Holor ℂ [3, 3, 5]) (k : Fin 5) (i j : Fin 3) :
    slice T k i j = ev T i j k := rfl

def sliceSpan (T : Holor ℂ [3, 3, 5]) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range (slice T))

theorem headI_lt {d : ℕ} {ds : List ℕ} (t : HolorIndex (d :: ds)) : t.1.headI < d := by
  obtain ⟨l, h⟩ := t
  cases h with
  | cons ha _ => exact ha

theorem forall₂_tail {d : ℕ} {ds : List ℕ} (t : HolorIndex (d :: ds)) :
    List.Forall₂ (· < ·) t.1.tail ds := by
  obtain ⟨l, h⟩ := t
  cases h with
  | cons _ h => exact h

def idxHead {d : ℕ} {ds : List ℕ} (t : HolorIndex (d :: ds)) : Fin d :=
  ⟨t.1.headI, headI_lt t⟩

def idxTail {d : ℕ} {ds : List ℕ} (t : HolorIndex (d :: ds)) : HolorIndex ds :=
  ⟨t.1.tail, forall₂_tail t⟩

def ofSlices (M : Fin 5 → Mat) : Holor ℂ [3, 3, 5] := fun t =>
  M (idxHead (idxTail (idxTail t))) (idxHead t) (idxHead (idxTail t))

@[simp] theorem ev_ofSlices (M : Fin 5 → Mat) (i j : Fin 3) (k : Fin 5) :
    ev (ofSlices M) i j k = M k i j := rfl

theorem slice_ofSlices (M : Fin 5 → Mat) : slice (ofSlices M) = M := rfl

def vec {n : ℕ} (u : Fin n → ℂ) : Holor ℂ [n] := fun t => u (idxHead t)

def one0 : Holor ℂ [] := fun _ => 1

def r1 (u v : Fin 3 → ℂ) (w : Fin 5 → ℂ) : Holor ℂ [3, 3, 5] :=
  Holor.mul (vec u) (Holor.mul (vec v) (Holor.mul (vec w) one0))

@[simp] theorem ev_r1 (u v : Fin 3 → ℂ) (w : Fin 5 → ℂ) (i j : Fin 3) (k : Fin 5) :
    ev (r1 u v w) i j k = u i * v j * w k := by
  show u i * (v j * (w k * 1)) = _
  ring

theorem cprankMax1_r1 (u v : Fin 3 → ℂ) (w : Fin 5 → ℂ) : Holor.CPRankMax1 (r1 u v w) :=
  .cons _ _ (.cons _ _ (.cons _ _ (.nil _)))

theorem cprankMax1_cons {α : Type} [Mul α] {d : ℕ} {ds : List ℕ} {x : Holor α (d :: ds)}
    (h : Holor.CPRankMax1 x) :
    ∃ (u : Holor α [d]) (y : Holor α ds), Holor.CPRankMax1 y ∧ x = Holor.mul u y := by
  cases h with
  | cons u y hy => exact ⟨u, y, hy, rfl⟩

def ix1 {n : ℕ} (i : Fin n) : HolorIndex [n] := ⟨[i.1], .cons i.2 .nil⟩

theorem cprankMax1_iff {x : Holor ℂ [3, 3, 5]} :
    Holor.CPRankMax1 x ↔ ∃ u v w, x = r1 u v w := by
  constructor
  · intro h
    obtain ⟨u₁, y₁, h₁, rfl⟩ := cprankMax1_cons h
    obtain ⟨u₂, y₂, h₂, rfl⟩ := cprankMax1_cons h₁
    obtain ⟨u₃, y₃, -, rfl⟩ := cprankMax1_cons h₂
    refine ⟨fun i => u₁ (ix1 i), fun j => u₂ (ix1 j), fun k => u₃ (ix1 k) * y₃ ⟨[], .nil⟩,
      holor_ext fun i j k => ?_⟩
    rw [ev_r1]
    show u₁ (ix1 i) * (u₂ (ix1 j) * (u₃ (ix1 k) * y₃ ⟨[], .nil⟩)) = _
    ring
  · rintro ⟨u, v, w, rfl⟩
    exact cprankMax1_r1 u v w

theorem exists_sum_of_cprankMax {α : Type} [Mul α] [AddCommMonoid α] {ds : List ℕ} {n : ℕ}
    {x : Holor α ds} (h : Holor.CPRankMax n x) :
    ∃ f : Fin n → Holor α ds, (∀ l, Holor.CPRankMax1 (f l)) ∧ x = ∑ l, f l := by
  induction h with
  | zero => exact ⟨Fin.elim0, fun l => l.elim0, by simp⟩
  | succ n x y hx _ ih =>
    obtain ⟨f, hf, rfl⟩ := ih
    refine ⟨Fin.cons x f, fun l => Fin.cases hx hf l, ?_⟩
    rw [Fin.sum_univ_succ]
    rfl

theorem cprankMax_cprank {ds : List ℕ} (x : Holor ℂ ds) : Holor.CPRankMax x.cprank x :=
  @Nat.find_spec (fun n => Holor.CPRankMax n x) (Classical.decPred _)
    ⟨ds.prod, Holor.cprankMax_upper_bound x⟩

theorem cprank_le_of_cprankMax {ds : List ℕ} {x : Holor ℂ ds} {n : ℕ}
    (h : Holor.CPRankMax n x) : x.cprank ≤ n :=
  @Nat.find_min' (fun n => Holor.CPRankMax n x) (Classical.decPred _)
    ⟨ds.prod, Holor.cprankMax_upper_bound x⟩ n h

theorem cprank_le_iff (T : Holor ℂ [3, 3, 5]) (r : ℕ) :
    T.cprank ≤ r ↔ CoveredBy (sliceSpan T) r := by
  constructor
  · intro h
    obtain ⟨n, hn, hTn⟩ : ∃ n, n ≤ r ∧ Holor.CPRankMax n T := ⟨_, h, cprankMax_cprank T⟩
    obtain ⟨f, hf, rfl⟩ := exists_sum_of_cprankMax hTn
    choose u v w huvw using fun l => cprankMax1_iff.mp (hf l)
    refine CoveredBy.mono_right hn ⟨u, v, Submodule.span_le.mpr ?_⟩
    rintro _ ⟨k, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun l => w l k, ?_⟩
    ext i j
    rw [Matrix.sum_apply, slice_apply, ev_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [huvw, ev_r1, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · rintro ⟨a, b, hS⟩
    have hk : ∀ k, ∃ c : Fin r → ℂ, ∑ l, c l • vecMulVec (a l) (b l) = slice T k := fun k =>
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hS (Submodule.subset_span ⟨k, rfl⟩))
    choose c hc using hk
    have hT : T = ∑ l, r1 (a l) (b l) (fun k => c k l) := by
      refine holor_ext fun i j k => ?_
      rw [ev_sum, ← slice_apply, ← hc k, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ev_r1, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    have hr := Holor.cprankMax_sum (n := 1) Finset.univ (fun l => r1 (a l) (b l) (fun k => c k l))
      fun l _ => Holor.cprankMax_1 (cprankMax1_r1 _ _ _)
    rw [Finset.card_univ, Fintype.card_fin, mul_one, ← hT] at hr
    exact cprank_le_of_cprankMax hr

/- ### Lower bound: an explicit `3 × 3 × 5` tensor of rank `6` -/

def T₀ : Holor ℂ [3, 3, 5] :=
  ofSlices ![single 0 1 1, single 0 2 1, single 1 2 1, single 0 0 1 - single 1 1 1,
    single 1 1 1 - single 2 2 1]

theorem slice_T₀ : slice T₀ = ![single 0 1 1, single 0 2 1, single 1 2 1,
    single 0 0 1 - single 1 1 1, single 1 1 1 - single 2 2 1] :=
  slice_ofSlices _

theorem ev_T₀ (i j : Fin 3) (k : Fin 5) : ev T₀ i j k = ![single 0 1 1, single 0 2 1,
    single 1 2 1, single 0 0 1 - single 1 1 1, single 1 1 1 - single 2 2 1] k i j := rfl

theorem linearIndependent_slice_T₀ : LinearIndependent ℂ (slice T₀) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e : ∀ i j, ∑ k, g k * slice T₀ k i j = 0 := fun i j => by
    simpa [Matrix.sum_apply] using congrFun (congrFun hg i) j
  have h01 := e 0 1
  have h02 := e 0 2
  have h12 := e 1 2
  have h00 := e 0 0
  have h22 := e 2 2
  simp [Fin.sum_univ_succ, ev_T₀] at h01 h02 h12 h00 h22
  intro k
  fin_cases k <;> simp_all

theorem finrank_sliceSpan_T₀ : Module.finrank ℂ (sliceSpan T₀) = 5 := by
  rw [sliceSpan, finrank_span_eq_card linearIndependent_slice_T₀, Fintype.card_fin]

theorem upperTriangular_of_mem {X : Mat} (hX : X ∈ sliceSpan T₀) :
    X 1 0 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0 ∧ X 0 0 + X 1 1 + X 2 2 = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.sum_apply, Fin.sum_univ_succ, slice_T₀]

theorem mul_diag_eq_zero {a b : Fin 3 → ℂ} (h : vecMulVec a b ∈ sliceSpan T₀) :
    a 0 * b 0 = 0 := by
  obtain ⟨h10, h20, -, htr⟩ := upperTriangular_of_mem h
  simp only [vecMulVec_apply] at h10 h20 htr
  have : (a 0 * b 0) ^ 2 = 0 := by
    linear_combination (a 0 * b 0) * htr - (a 0 * b 1) * h10 - (a 0 * b 2) * h20
  exact (pow_eq_zero_iff two_ne_zero).mp this

theorem not_coveredBy_five : ¬ CoveredBy (sliceSpan T₀) 5 := by
  rintro ⟨a, b, hle⟩
  have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range fun l => vecMulVec (a l) (b l))) ≤
      Module.finrank ℂ (sliceSpan T₀) := by
    rw [finrank_sliceSpan_T₀]
    exact (finrank_range_le_card (R := ℂ) _).trans_eq (Fintype.card_fin 5)
  have heq := Submodule.eq_of_le_of_finrank_le hle hfin
  have h00 : ∀ l, a l 0 * b l 0 = 0 := by
    intro l
    apply mul_diag_eq_zero
    rw [heq]
    exact Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hle (Submodule.subset_span ⟨3, rfl⟩))
  have := congrFun (congrFun hc 0) 0
  simp [Matrix.sum_apply, vecMulVec_apply, h00, ev_T₀] at this

theorem six_le_cprank_T₀ : 6 ≤ T₀.cprank := by
  have h5 : ¬ T₀.cprank ≤ 5 := fun h => not_coveredBy_five ((cprank_le_iff T₀ 5).mp h)
  omega

/- ### Pairing, annihilators, and equivalences -/

def dotM (X B : Mat) : ℂ := ∑ i, ∑ j, X i j * B i j

theorem dotM_add_left (X Y B : Mat) : dotM (X + Y) B = dotM X B + dotM Y B := by
  simp [dotM, add_mul, Finset.sum_add_distrib]

theorem dotM_add_right (X B C : Mat) : dotM X (B + C) = dotM X B + dotM X C := by
  simp [dotM, mul_add, Finset.sum_add_distrib]

theorem dotM_smul_left (c : ℂ) (X B : Mat) : dotM (c • X) B = c * dotM X B := by
  simp [dotM, Finset.mul_sum, mul_assoc]

theorem dotM_smul_right (c : ℂ) (X B : Mat) : dotM X (c • B) = c * dotM X B := by
  simp [dotM, Finset.mul_sum, mul_left_comm]

@[simp] theorem dotM_zero_left (B : Mat) : dotM 0 B = 0 := by simp [dotM]
@[simp] theorem dotM_zero_right (X : Mat) : dotM X 0 = 0 := by simp [dotM]

theorem dotM_transpose (X B : Mat) : dotM Xᵀ Bᵀ = dotM X B := by
  simp only [dotM, transpose_apply]
  exact Finset.sum_comm

theorem dotM_mul_mul (P Q X B : Mat) : dotM (P * X * Q) B = dotM X (Pᵀ * B * Qᵀ) := by
  simp only [dotM, mul_apply, transpose_apply, Fin.sum_univ_three]
  ring

def dotMRight (X : Mat) : Mat →ₗ[ℂ] ℂ where
  toFun B := dotM X B
  map_add' := dotM_add_right X
  map_smul' c B := by rw [dotM_smul_right]; rfl

def annMap (A : Fin 5 → Mat) : Mat →ₗ[ℂ] (Fin 5 → ℂ) :=
  LinearMap.pi fun k => dotMRight (A k)

abbrev annA (A : Fin 5 → Mat) : Submodule ℂ Mat := LinearMap.ker (annMap A)

theorem mem_annA {A : Fin 5 → Mat} {B : Mat} : B ∈ annA A ↔ ∀ k, dotM (A k) B = 0 := by
  simp [annA, annMap, dotMRight, funext_iff]

theorem dotM_eq_zero_of_mem_span {A : Fin 5 → Mat} {B : Mat} (hB : B ∈ annA A)
    {X : Mat} (hX : X ∈ Submodule.span ℂ (Set.range A)) : dotM X B = 0 := by
  let K : Submodule ℂ Mat :=
    { carrier := {Y | dotM Y B = 0}
      add_mem' := fun {Y Z} hY hZ => by rw [Set.mem_setOf_eq, dotM_add_left, hY, hZ, add_zero]
      zero_mem' := dotM_zero_left B
      smul_mem' := fun c {Y} hY => by rw [Set.mem_setOf_eq, dotM_smul_left, hY, mul_zero] }
  have hle : Submodule.span ℂ (Set.range A) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem_annA.mp hB k
  exact hle hX

theorem four_le_finrank_annA (A : Fin 5 → Mat) : 4 ≤ Module.finrank ℂ (annA A) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (annMap A)
  have h2 : Module.finrank ℂ (LinearMap.range (annMap A)) ≤ 5 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (annMap A))
  have h3 : Module.finrank ℂ Mat = 9 := by
    simp [Mat, Module.finrank_matrix]
  change 4 ≤ Module.finrank ℂ (LinearMap.ker (annMap A))
  omega

theorem exists_ne_zero_ker_fin3 (A : Fin 5 → Mat) (f : Mat →ₗ[ℂ] (Fin 3 → ℂ)) :
    ∃ B ∈ annA A, B ≠ 0 ∧ f B = 0 := by
  let g : annA A →ₗ[ℂ] (Fin 3 → ℂ) := f.comp (annA A).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : Module.finrank ℂ (LinearMap.range g) ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range g)
  have h3 := four_le_finrank_annA A
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker g) := by omega
  have hne : LinearMap.ker g ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨⟨B, hB⟩, hker, hB0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨B, hB, ?_, ?_⟩
  · intro h; apply hB0; exact Subtype.ext h
  · exact LinearMap.mem_ker.mp hker

def spanSlices (A : Fin 5 → Mat) : Submodule ℂ Mat := Submodule.span ℂ (Set.range A)

theorem coveredBy_of_lr (A : Fin 5 → Mat) {M M' N N' : Mat}
    (hM : M' * M = 1) (hN : N * N' = 1) {r : ℕ}
    (h : CoveredBy (spanSlices fun k => M'ᵀ * A k * N'ᵀ) r) :
    CoveredBy (spanSlices A) r := by
  refine (h.map_lrMul Mᵀ Nᵀ).mono ?_
  rw [spanSlices, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  refine ⟨M'ᵀ * A k * N'ᵀ, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  simp only [lrMul_apply]
  have h1 : Mᵀ * M'ᵀ = (1 : Mat) := by rw [← transpose_mul, hM, transpose_one]
  have h2 : N'ᵀ * Nᵀ = (1 : Mat) := by rw [← transpose_mul, hN, transpose_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h2,
    Matrix.mul_one]

theorem mem_annA_lr (A : Fin 5 → Mat) {M M' N N' B : Mat}
    (hM : M' * M = 1) (hN : N * N' = 1) (hB : B ∈ annA A) :
    M * B * N ∈ annA (fun k => M'ᵀ * A k * N'ᵀ) := by
  rw [mem_annA]
  intro k
  rw [dotM_mul_mul, transpose_transpose, transpose_transpose]
  have : M' * (M * B * N) * N' = B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hM, Matrix.one_mul, Matrix.mul_assoc, hN,
      Matrix.mul_one]
  rw [this]
  exact mem_annA.mp hB k

theorem coveredBy_of_transpose_slices (A : Fin 5 → Mat) {r : ℕ}
    (h : CoveredBy (spanSlices fun k => (A k)ᵀ) r) :
    CoveredBy (spanSlices A) r := by
  refine h.map_transpose.mono ?_
  rw [spanSlices, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact ⟨(A k)ᵀ, Submodule.subset_span ⟨k, rfl⟩, by simp⟩

theorem mem_annA_transpose (A : Fin 5 → Mat) {B : Mat} (hB : B ∈ annA A) :
    Bᵀ ∈ annA (fun k => (A k)ᵀ) := by
  rw [mem_annA]
  intro k
  rw [dotM_transpose]
  exact mem_annA.mp hB k

def permMat (σ : Equiv.Perm (Fin 3)) : Mat :=
  Matrix.of fun i j => if σ i = j then 1 else 0

theorem permMat_mul_apply (σ : Equiv.Perm (Fin 3)) (B : Mat) (i j : Fin 3) :
    (permMat σ * B) i j = B (σ i) j := by
  simp [permMat, Matrix.mul_apply]

theorem mul_permMat_apply (B : Mat) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (B * permMat σ) i j = B i (σ.symm j) := by
  rw [Matrix.mul_apply]
  have : ∀ k : Fin 3, (σ k = j) ↔ (k = σ.symm j) := fun k => Equiv.apply_eq_iff_eq_symm_apply _
  simp [permMat, this]

theorem permMat_symm_mul (σ : Equiv.Perm (Fin 3)) : permMat σ.symm * permMat σ = 1 := by
  ext i j
  rw [permMat_mul_apply]
  simp [permMat, Matrix.one_apply]

theorem mul_permMat_symm (σ : Equiv.Perm (Fin 3)) : permMat σ * permMat σ.symm = 1 := by
  ext i j
  rw [permMat_mul_apply]
  simp [permMat, Matrix.one_apply]

/- ### Normal forms of a nonzero matrix with vanishing first column -/

def Jmat : Mat := single 0 2 1 - single 2 0 1

theorem exists_equiv_normal_form (B : Mat) (hB : B ≠ 0) (hc0 : ∀ i, B i 0 = 0) :
    ∃ M M' N N' : Mat, M' * M = 1 ∧ N * N' = 1 ∧
      (M * B * N = single 0 0 1 ∨ M * B * N = Jmat) := by
  have hex : ∃ i₀ j₀ : Fin 3, B i₀ j₀ ≠ 0 := by
    by_contra! hall
    exact hB (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hj₀ : j₀ ≠ 0 := fun h => hij (h ▸ hc0 i₀)
  let σ₁ := Equiv.swap (0 : Fin 3) i₀
  let τ₁ := Equiv.swap (2 : Fin 3) j₀
  let P₁ : Mat := (B i₀ j₀)⁻¹ • permMat σ₁
  let P₁' : Mat := B i₀ j₀ • permMat σ₁.symm
  let Q₁ : Mat := permMat τ₁
  let Q₁' : Mat := permMat τ₁.symm
  have hP₁ : P₁' * P₁ = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hij, one_smul]
    exact permMat_symm_mul σ₁
  have hQ₁ : Q₁ * Q₁' = 1 := mul_permMat_symm τ₁
  let B₁ : Mat := P₁ * B * Q₁
  have hB₁_02 : B₁ 0 2 = 1 := by
    simp only [B₁, P₁, Q₁, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply,
      permMat_mul_apply, smul_eq_mul]
    have hσ : σ₁ 0 = i₀ := Equiv.swap_apply_left 0 i₀
    have hτ : τ₁.symm 2 = j₀ := by simp [τ₁]
    rw [hσ, hτ, inv_mul_cancel₀ hij]
  have hB₁_c0 : ∀ i, B₁ i 0 = 0 := by
    intro i
    simp only [B₁, P₁, Q₁, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply,
      permMat_mul_apply, smul_eq_mul]
    have hτ0 : τ₁.symm 0 = 0 := by
      simp only [τ₁, Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) hj₀.symm
    rw [hτ0, hc0, mul_zero]
  let M₁ : Mat := !![1, 0, 0; -B₁ 1 2, 1, 0; -B₁ 2 2, 0, 1]
  let M₁' : Mat := !![1, 0, 0; B₁ 1 2, 1, 0; B₁ 2 2, 0, 1]
  let N₁ : Mat := !![1, 0, 0; 0, 1, 0; 0, -B₁ 0 1, 1]
  let N₁' : Mat := !![1, 0, 0; 0, 1, 0; 0, B₁ 0 1, 1]
  have hM₁ : M₁' * M₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₁', Matrix.mul_apply, Fin.sum_univ_three]
  have hN₁ : N₁ * N₁' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N₁, N₁', Matrix.mul_apply, Fin.sum_univ_three]
  let B₂ : Mat := M₁ * B₁ * N₁
  have hB₂_shape : ∀ i j, B₂ i j =
      (!![0, 0, 1; 0, B₂ 1 1, 0; 0, B₂ 2 1, 0] : Mat) i j := by
    have h00 := hB₁_c0 0
    have h10 := hB₁_c0 1
    have h20 := hB₁_c0 2
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B₂, M₁, N₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h00, h10, h20, hB₁_02] <;> ring
  by_cases hzero : B₂ 1 1 = 0 ∧ B₂ 2 1 = 0
  · let τ₂ := Equiv.swap (0 : Fin 3) 2
    refine ⟨M₁ * P₁, P₁' * M₁', Q₁ * N₁ * permMat τ₂, permMat τ₂.symm * N₁' * Q₁', ?_, ?_, .inl ?_⟩
    · calc (P₁' * M₁') * (M₁ * P₁) = P₁' * (M₁' * M₁) * P₁ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hM₁, Matrix.mul_one, hP₁]
    · calc (Q₁ * N₁ * permMat τ₂) * (permMat τ₂.symm * N₁' * Q₁')
          = Q₁ * (N₁ * ((permMat τ₂ * permMat τ₂.symm) * N₁')) * Q₁' := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [mul_permMat_symm, Matrix.one_mul, hN₁, Matrix.mul_one, hQ₁]
    · ext i j
      have hB₂ : (M₁ * P₁) * B * (Q₁ * N₁) = B₂ := by simp [B₂, B₁, Matrix.mul_assoc]
      rw [show (M₁ * P₁) * B * (Q₁ * N₁ * permMat τ₂) = B₂ * permMat τ₂ by
        rw [← hB₂]; simp [Matrix.mul_assoc]]
      rw [mul_permMat_apply, hB₂_shape, hzero.1, hzero.2]
      fin_cases i <;> fin_cases j <;> simp [τ₂, Matrix.single, Equiv.swap_apply_def]
  · push Not at hzero
    -- Ensure `(2, 1)` entry is nonzero using `σ₂`
    let σ₂ : Equiv.Perm (Fin 3) := if B₂ 2 1 = 0 then Equiv.swap 1 2 else 1
    let B₃ : Mat := permMat σ₂ * B₂
    have hB₃_21 : B₃ 2 1 ≠ 0 := by
      simp only [B₃, σ₂, permMat_mul_apply]
      split_ifs with h21
      · simp only [Equiv.swap_apply_right]
        exact fun h11 => hzero h11 h21
      · exact h21
    have hB₃_shape : ∀ i j, B₃ i j =
        (!![0, 0, 1; 0, B₃ 1 1, 0; 0, B₃ 2 1, 0] : Mat) i j := by
      intro i j
      simp only [B₃, permMat_mul_apply]
      rw [hB₂_shape (σ₂ i) j]
      by_cases h21 : B₂ 2 1 = 0 <;>
        (simp only [σ₂, h21, ↓reduceIte]; fin_cases i <;> fin_cases j <;>
          simp [Equiv.swap_apply_def, Equiv.Perm.one_def, h21])
    let γ := B₃ 1 1
    let δ := B₃ 2 1
    let M₂ : Mat := !![1, 0, 0; 0, 1, -γ * δ⁻¹; 0, 0, -δ⁻¹]
    let M₂' : Mat := !![1, 0, 0; 0, 1, -γ; 0, 0, -δ]
    have hM₂ : M₂' * M₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₂, M₂', Matrix.mul_apply, Fin.sum_univ_three]
      exact mul_inv_cancel₀ hB₃_21
    let τ₃ := Equiv.swap (0 : Fin 3) 1
    refine ⟨M₂ * permMat σ₂ * M₁ * P₁, P₁' * M₁' * permMat σ₂.symm * M₂',
      Q₁ * N₁ * permMat τ₃, permMat τ₃.symm * N₁' * Q₁', ?_, ?_, .inr ?_⟩
    · calc (P₁' * M₁' * permMat σ₂.symm * M₂') * (M₂ * permMat σ₂ * M₁ * P₁)
          = P₁' * (M₁' * (permMat σ₂.symm * ((M₂' * M₂) * permMat σ₂) * M₁)) * P₁ := by
            simp [Matrix.mul_assoc]
        _ = 1 := by
            rw [hM₂, Matrix.one_mul, permMat_symm_mul, Matrix.one_mul, hM₁, Matrix.mul_one, hP₁]
    · calc (Q₁ * N₁ * permMat τ₃) * (permMat τ₃.symm * N₁' * Q₁')
          = Q₁ * (N₁ * ((permMat τ₃ * permMat τ₃.symm) * N₁')) * Q₁' := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [mul_permMat_symm, Matrix.one_mul, hN₁, Matrix.mul_one, hQ₁]
    · ext i j
      have hB₃_eq : (permMat σ₂ * M₁ * P₁) * B * (Q₁ * N₁) = B₃ := by
        simp [B₃, B₂, B₁, Matrix.mul_assoc]
      rw [show (M₂ * permMat σ₂ * M₁ * P₁) * B * (Q₁ * N₁ * permMat τ₃) =
          (M₂ * B₃) * permMat τ₃ by
        calc (M₂ * permMat σ₂ * M₁ * P₁) * B * (Q₁ * N₁ * permMat τ₃)
            = M₂ * ((permMat σ₂ * M₁ * P₁) * B * (Q₁ * N₁)) * permMat τ₃ := by
              simp [Matrix.mul_assoc]
          _ = (M₂ * B₃) * permMat τ₃ := by rw [hB₃_eq]]
      rw [mul_permMat_apply]
      have e00 : B₃ 0 0 = 0 := hB₃_shape 0 0
      have e01 : B₃ 0 1 = 0 := hB₃_shape 0 1
      have e02 : B₃ 0 2 = 1 := hB₃_shape 0 2
      have e10 : B₃ 1 0 = 0 := hB₃_shape 1 0
      have e12 : B₃ 1 2 = 0 := hB₃_shape 1 2
      have e20 : B₃ 2 0 = 0 := hB₃_shape 2 0
      have e22 : B₃ 2 2 = 0 := hB₃_shape 2 2
      fin_cases i <;> fin_cases j <;>
        simp [M₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
          τ₃, Equiv.swap_apply_def, Jmat, Matrix.single,
          e00, e01, e02, e10, e12, e20, e22, γ, δ, hB₃_21] <;> field_simp <;> ring


/- ### Explicit 7-matrix rank-one covers for the five terminal subspaces -/

theorem dotM_expand (X B : Mat) :
    dotM X B = X 0 0 * B 0 0 + X 0 1 * B 0 1 + X 0 2 * B 0 2 +
      X 1 0 * B 1 0 + X 1 1 * B 1 1 + X 1 2 * B 1 2 +
      X 2 0 * B 2 0 + X 2 1 * B 2 1 + X 2 2 * B 2 2 := by
  simp only [dotM, Fin.sum_univ_three]
  ring

-- Terminal Case 1a: `X 0 0 = 0` and `B₂ 0 0 = 0`, `B₂ 2 2 = 1`, `dotM X B₂ = 0`.
theorem cover_case_1a {S : Submodule ℂ Mat} (B : Mat) (hb00 : B 0 0 = 0) (hb22 : B 2 2 = 1)
    (h1 : ∀ X ∈ S, X 0 0 = 0) (h2 : ∀ X ∈ S, dotM X B = 0) : CoveredBy S 7 := by
  let x01 := 1 - B 0 2
  let y01 := B 0 2 * B 2 1 - B 0 1 - B 2 1
  let x10 := 1 - B 1 2
  let y10 := B 1 2 * B 2 0 - B 1 0 - B 2 0
  let x11 := 1 - B 1 2
  let y11 := B 1 2 * B 2 1 - B 1 1 - B 2 1
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![1, 0, x01], ![0, 1, x10], ![0, 1, x11],
      ![1, 0, -B 0 2], ![0, 1, -B 1 2], ![0, 0, 1], ![0, 0, 1]]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![0, 1, y01], ![1, 0, y10], ![0, 1, y11],
      ![0, 0, 1], ![0, 0, 1], ![1, 0, -B 2 0], ![0, 1, -B 2 1]]
  refine ⟨u, v, fun X hX => (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ?_⟩
  let c : Fin 7 → ℂ :=
    ![X 0 1, X 1 0, X 1 1,
      X 0 2 - X 0 1 * y01,
      X 1 2 - X 1 0 * y10 - X 1 1 * y11,
      X 2 0 - X 1 0 * x10,
      X 2 1 - X 0 1 * x01 - X 1 1 * x11]
  refine ⟨c, ?_⟩
  have hx00 := h1 X hX
  have hdot := h2 X hX
  rw [dotM_expand, hb00, hb22] at hdot
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, u, v, c, x01, y01, x10, y10, x11, y11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
    first | (solve | ring) | linear_combination -hx00 | linear_combination -hdot

-- Terminal Case 1b: `X 0 0 = 0` and `X 0 1 * b + X 0 2 = 0`.
theorem cover_case_1b {S : Submodule ℂ Mat} (b : ℂ)
    (h1 : ∀ X ∈ S, X 0 0 = 0) (h2 : ∀ X ∈ S, X 0 1 * b + X 0 2 = 0) : CoveredBy S 7 := by
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![1, 0, 0]]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, -b]]
  refine ⟨u, v, fun X hX => (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ?_⟩
  refine ⟨![X 1 0, X 1 1, X 1 2, X 2 0, X 2 1, X 2 2, X 0 1], ?_⟩
  have hx00 := h1 X hX
  have hx02 := h2 X hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, u, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
    first | (solve | ring) | linear_combination -hx00 | linear_combination -hx02

-- Terminal Case 2a: `X 0 2 - X 2 0 = 0`, `B 0 2 = 0`, `B 2 0 = 0`, `B 2 2 = -B 0 0`, `B 1 1 = 1`.
theorem cover_case_2a {S : Submodule ℂ Mat} (B : Mat)
    (hb02 : B 0 2 = 0) (hb20 : B 2 0 = 0) (hb22 : B 2 2 = -B 0 0) (hb11 : B 1 1 = 1)
    (h1 : ∀ X ∈ S, X 0 2 - X 2 0 = 0) (h2 : ∀ X ∈ S, dotM X B = 0) : CoveredBy S 7 := by
  let α := B 0 0
  let x0 := 1 - B 0 1
  let y0 := B 0 1 * B 1 0 - α - B 1 0
  let x2 := 1 - B 2 1
  let y2 := B 2 1 * B 1 2 + α - B 1 2
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![1, 0, 1], ![1, x0, 0], ![0, x2, 1],
      ![1, -B 0 1, 0], ![0, -B 2 1, 1], ![0, 1, 0], ![0, 1, 0]]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![1, 0, 1], ![1, y0, 0], ![0, y2, 1],
      ![0, 1, 0], ![0, 1, 0], ![1, -B 1 0, 0], ![0, -B 1 2, 1]]
  refine ⟨u, v, fun X hX => (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ?_⟩
  let c : Fin 7 → ℂ :=
    ![X 0 2, X 0 0 - X 0 2, X 2 2 - X 0 2,
      X 0 1 - (X 0 0 - X 0 2) * y0,
      X 2 1 - (X 2 2 - X 0 2) * y2,
      X 1 0 - (X 0 0 - X 0 2) * x0,
      X 1 2 - (X 2 2 - X 0 2) * x2]
  refine ⟨c, ?_⟩
  have hskew := h1 X hX
  have hdot := h2 X hX
  rw [dotM_expand, hb02, hb20, hb22, hb11] at hdot
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, u, v, c, α, x0, y0, x2, y2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
    first | (solve | ring) | linear_combination -hdot | linear_combination hskew

-- Terminal Case 2b: `X 0 2 - X 2 0 = 0`, `B 0 2 = B 2 0 = B 1 1 = 0`, `B 2 2 = -B 0 0`, `B 0 1 = 1`.
theorem cover_case_2b {S : Submodule ℂ Mat} (B : Mat)
    (hb02 : B 0 2 = 0) (hb20 : B 2 0 = 0) (hb22 : B 2 2 = -B 0 0)
    (hb11 : B 1 1 = 0) (hb01 : B 0 1 = 1)
    (h1 : ∀ X ∈ S, X 0 2 - X 2 0 = 0) (h2 : ∀ X ∈ S, dotM X B = 0) : CoveredBy S 7 := by
  let α := B 0 0
  let s1 := 1 - B 2 1
  let s2 := 2 - B 2 1
  let w4 := -α * (s1 ^ 2 - 1)
  let w5 := -(1 / 2 : ℂ) * α * (s2 ^ 2 - 1)
  let w6 := -α * (s1 ^ 2 - 1) - B 1 0 * s1 - B 1 2
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![0, 1, 0], ![-B 2 1, 0, 1], ![1, 0, 0], ![1, 1, 0],
      ![s1, 0, 1], ![s2, 0, 1], ![s1, 1, 1]]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![0, 1, 0], ![0, 1, 0], ![1, -α, 0], ![1, -α - B 1 0, 0],
      ![s1, w4, 1], ![s2, w5, 1], ![s1, w6, 1]]
  refine ⟨u, v, fun X hX => (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ?_⟩
  let c6 := X 1 2
  let x02 := X 0 2 - c6 * s1
  let x22 := X 2 2 - c6
  let c4 := s2 * x22 - x02
  let c5 := x02 - s1 * x22
  let c3 := X 1 0 - c6 * s1
  let c2 := X 0 0 - c6 * s1 ^ 2 - c4 * s1 ^ 2 - c5 * s2 ^ 2 - c3
  let c1 := X 2 1 - c6 * w6 - c4 * w4 - c5 * w5
  let c0 := X 1 1 - c6 * w6 - c3 * (-α - B 1 0)
  refine ⟨![c0, c1, c2, c3, c4, c5, c6], ?_⟩
  have hskew := h1 X hX
  have hdot := h2 X hX
  rw [dotM_expand, hb02, hb20, hb22, hb11, hb01] at hdot
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, u, v,
      c0, c1, c2, c3, c4, c5, c6, x02, x22, α, s1, s2, w4, w5, w6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
    first | (solve | ring) | linear_combination -hdot | linear_combination hskew

-- Terminal Case 2c: `X 0 2 - X 2 0 = 0` and `X 0 0 - X 2 2 = 0`.
theorem cover_case_2c {S : Submodule ℂ Mat}
    (h1 : ∀ X ∈ S, X 0 2 - X 2 0 = 0) (h2 : ∀ X ∈ S, X 0 0 - X 2 2 = 0) : CoveredBy S 7 := by
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1], ![1, 0, -1]]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![0, 1, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 1], ![1, 0, -1]]
  refine ⟨u, v, fun X hX => (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ?_⟩
  refine ⟨![X 0 1, X 1 0, X 1 1, X 1 2, X 2 1, (X 0 0 + X 0 2) / 2, (X 0 0 - X 0 2) / 2], ?_⟩
  have hskew := h1 X hX
  have hdiag := h2 X hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, u, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
    first | (solve | ring) | linear_combination hskew | linear_combination hdiag

/- ### Assembling the universal upper bound `≤ 7` -/

def col0Map : Mat →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun B := ![B 0 0, B 1 0, B 2 0]
  map_add' B C := by ext k; fin_cases k <;> simp
  map_smul' c B := by ext k; fin_cases k <;> simp

def jAuxMap : Mat →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun B := ![B 0 2, B 2 0, B 0 0 + B 2 2]
  map_add' B C := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c B := by ext k; fin_cases k <;> simp <;> ring

theorem dotM_single_00 (X : Mat) : dotM X (single 0 0 1) = X 0 0 := by
  simp [dotM_expand, Matrix.single]

theorem dotM_Jmat (X : Mat) : dotM X Jmat = X 0 2 - X 2 0 := by
  simp [dotM_expand, Jmat, Matrix.single, sub_eq_add_neg]

theorem coveredBy_seven_of_e00 (A : Fin 5 → Mat) (he00 : single 0 0 1 ∈ annA A) :
    CoveredBy (spanSlices A) 7 := by
  obtain ⟨B, hB, hB0, hker⟩ := exists_ne_zero_ker_fin3 A col0Map
  have hb00 : B 0 0 = 0 := congrFun hker 0
  have hb10 : B 1 0 = 0 := congrFun hker 1
  have hb20 : B 2 0 = 0 := congrFun hker 2
  by_cases hsub : ∃ i j : Fin 3, i ≠ 0 ∧ j ≠ 0 ∧ B i j ≠ 0
  · obtain ⟨i₀, j₀, hi₀, hj₀, hij⟩ := hsub
    let σ := Equiv.swap (2 : Fin 3) i₀
    let τ := Equiv.swap (2 : Fin 3) j₀
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi₀.symm
    have hτ0 : τ.symm 0 = 0 := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) hj₀.symm
    let M : Mat := (B i₀ j₀)⁻¹ • permMat σ
    let M' : Mat := B i₀ j₀ • permMat σ.symm
    let N : Mat := permMat τ
    let N' : Mat := permMat τ.symm
    have hM : M' * M = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hij, one_smul]
      exact permMat_symm_mul σ
    have hN : N * N' = 1 := mul_permMat_symm τ
    apply coveredBy_of_lr A hM hN
    let A' : Fin 5 → Mat := fun k => M'ᵀ * A k * N'ᵀ
    have he00' : M * single 0 0 1 * N ∈ annA A' := mem_annA_lr A hM hN he00
    have hB' : M * B * N ∈ annA A' := mem_annA_lr A hM hN hB
    have hB'_00 : (M * B * N) 0 0 = 0 := by
      simp [M, N, Matrix.smul_mul, mul_permMat_apply, permMat_mul_apply, hσ0, hτ0, hb00]
    have hB'_22 : (M * B * N) 2 2 = 1 := by
      simp only [M, N, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply, permMat_mul_apply,
        smul_eq_mul]
      have hσ2 : σ 2 = i₀ := Equiv.swap_apply_left 2 i₀
      have hτ2 : τ.symm 2 = j₀ := by simp [τ]
      rw [hσ2, hτ2, inv_mul_cancel₀ hij]
    have he00_eq : M * single 0 0 1 * N = (B i₀ j₀)⁻¹ • single 0 0 1 := by
      ext r s
      simp only [M, N, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply, permMat_mul_apply,
        Matrix.single]
      have hr : (σ r = 0) ↔ (r = 0) := by
        constructor
        · intro h; exact σ.injective (h.trans hσ0.symm)
        · rintro rfl; exact hσ0
      have hs : (τ.symm s = 0) ↔ (s = 0) := by
        constructor
        · intro h; exact τ.symm.injective (h.trans hτ0.symm)
        · rintro rfl; exact hτ0
      simp [of_apply, eq_comm (a := (0 : Fin 3)), hr, hs]
    refine cover_case_1a (M * B * N) hB'_00 hB'_22 ?_ ?_
    · intro X hX
      have h := dotM_eq_zero_of_mem_span he00' hX
      rw [he00_eq, dotM_smul_right, dotM_single_00, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero hij)
    · intro X hX
      exact dotM_eq_zero_of_mem_span hB' hX
  · push Not at hsub
    have hrow0 : B 0 1 ≠ 0 ∨ B 0 2 ≠ 0 := by
      by_contra! hboth
      apply hB0
      ext i j
      fin_cases i <;> fin_cases j
      · exact hb00
      · exact hboth.1
      · exact hboth.2
      · exact hb10
      · exact hsub 1 1 (by decide) (by decide)
      · exact hsub 1 2 (by decide) (by decide)
      · exact hb20
      · exact hsub 2 1 (by decide) (by decide)
      · exact hsub 2 2 (by decide) (by decide)
    let τ : Equiv.Perm (Fin 3) := if B 0 2 = 0 then Equiv.swap 1 2 else 1
    have hτ0 : τ.symm 0 = 0 := by
      by_cases h02 : B 0 2 = 0 <;> simp [τ, h02, Equiv.swap_apply_def, Equiv.Perm.one_def]
    let B₁ : Mat := B * permMat τ
    have hB₁_02 : B₁ 0 2 ≠ 0 := by
      simp only [B₁, τ, mul_permMat_apply]
      split_ifs with h02
      · simpa [Equiv.symm_swap] using hrow0.resolve_right (not_ne_iff.mpr h02)
      · exact h02
    let N : Mat := (B₁ 0 2)⁻¹ • permMat τ
    let N' : Mat := B₁ 0 2 • permMat τ.symm
    have hN : N * N' = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hB₁_02, one_smul]
      exact mul_permMat_symm τ
    apply coveredBy_of_lr A (one_mul (1 : Mat)) hN
    let A' : Fin 5 → Mat := fun k => (1 : Mat)ᵀ * A k * N'ᵀ
    have he00' : (1 : Mat) * single 0 0 1 * N ∈ annA A' :=
      mem_annA_lr A (one_mul 1) hN he00
    have hB' : (1 : Mat) * B * N ∈ annA A' := mem_annA_lr A (one_mul 1) hN hB
    have he00_eq : (1 : Mat) * single 0 0 1 * N = (B₁ 0 2)⁻¹ • single 0 0 1 := by
      ext r s
      simp only [Matrix.one_mul, N, Matrix.mul_smul, Matrix.smul_apply, mul_permMat_apply,
        Matrix.single]
      have hs : (τ.symm s = 0) ↔ (s = 0) := by
        constructor
        · intro h; exact τ.symm.injective (h.trans hτ0.symm)
        · rintro rfl; exact hτ0
      simp [of_apply, eq_comm (a := (0 : Fin 3)), hs]
    refine cover_case_1b (((1 : Mat) * B * N) 0 1) ?_ ?_
    · intro X hX
      have h := dotM_eq_zero_of_mem_span he00' hX
      rw [he00_eq, dotM_smul_right, dotM_single_00, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero hB₁_02)
    · intro X hX
      have h := dotM_eq_zero_of_mem_span hB' hX
      have hB'_entries : ∀ i j, ¬ (i = 0 ∧ (j = 1 ∨ j = 2)) → ((1 : Mat) * B * N) i j = 0 := by
        intro i j hij
        simp only [Matrix.one_mul, N, Matrix.mul_smul, Matrix.smul_apply, mul_permMat_apply,
          smul_eq_mul]
        rcases eq_or_ne j 0 with rfl | hj
        · rw [hτ0]
          fin_cases i <;> simp [hb00, hb10, hb20]
        · have hτj : τ.symm j ≠ 0 := fun h0 => hj (τ.symm.injective (h0.trans hτ0.symm))
          rcases eq_or_ne i 0 with rfl | hi
          · exfalso; apply hij; refine ⟨rfl, ?_⟩
            fin_cases j <;> simp at hj ⊢
          · rw [hsub i (τ.symm j) hi hτj, mul_zero]
      have hB'_02 : ((1 : Mat) * B * N) 0 2 = 1 := by
        simp only [Matrix.one_mul, N, Matrix.mul_smul, Matrix.smul_apply, B₁, smul_eq_mul]
        exact inv_mul_cancel₀ hB₁_02
      rw [dotM_expand,
        hB'_entries 0 0 (by decide), hB'_02,
        hB'_entries 1 0 (by decide), hB'_entries 1 1 (by decide), hB'_entries 1 2 (by decide),
        hB'_entries 2 0 (by decide), hB'_entries 2 1 (by decide), hB'_entries 2 2 (by decide)] at h
      linear_combination h

theorem coveredBy_seven_of_Jmat_col1 (A : Fin 5 → Mat) (hJ : Jmat ∈ annA A)
    (B : Mat) (hB : B ∈ annA A)
    (hb02 : B 0 2 = 0) (hb20 : B 2 0 = 0) (hb22 : B 2 2 = -B 0 0) (hb11 : B 1 1 = 0)
    (hcol1 : B 0 1 ≠ 0 ∨ B 2 1 ≠ 0) :
    CoveredBy (spanSlices A) 7 := by
  let σ : Equiv.Perm (Fin 3) := if B 0 1 = 0 then Equiv.swap 0 2 else 1
  have hσ1 : σ 1 = 1 := by by_cases h01 : B 0 1 = 0 <;> simp [σ, h01, Equiv.swap_apply_def, Equiv.Perm.one_def]
  have hσs1 : σ.symm 1 = 1 := by by_cases h01 : B 0 1 = 0 <;> simp [σ, h01, Equiv.swap_apply_def, Equiv.Perm.one_def]
  let B₁ : Mat := permMat σ * B * permMat σ.symm
  have hB₁_01 : B₁ 0 1 ≠ 0 := by
    simp only [B₁, σ, mul_permMat_apply, permMat_mul_apply, Equiv.symm_symm]
    split_ifs with h01
    · simpa [Equiv.swap_apply_def] using hcol1.resolve_left (not_ne_iff.mpr h01)
    · exact h01
  let M : Mat := (B₁ 0 1)⁻¹ • permMat σ
  let M' : Mat := B₁ 0 1 • permMat σ.symm
  let N : Mat := permMat σ.symm
  let N' : Mat := permMat σ
  have hM : M' * M = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hB₁_01, one_smul]
    exact permMat_symm_mul σ
  have hN : N * N' = 1 := permMat_symm_mul σ
  apply coveredBy_of_lr A hM hN
  let A' : Fin 5 → Mat := fun k => M'ᵀ * A k * N'ᵀ
  have hJ' : M * Jmat * N ∈ annA A' := mem_annA_lr A hM hN hJ
  have hB' : M * B * N ∈ annA A' := mem_annA_lr A hM hN hB
  let sgn : ℂ := if B 0 1 = 0 then -1 else 1
  have hsgn : sgn ≠ 0 := by by_cases h01 : B 0 1 = 0 <;> simp [sgn, h01]
  have hJ_eq : M * Jmat * N = ((B₁ 0 1)⁻¹ * sgn) • Jmat := by
    ext i j
    simp only [M, N, sgn, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply,
      permMat_mul_apply, Equiv.symm_symm, smul_eq_mul]
    by_cases h01 : B 0 1 = 0 <;>
      (simp only [σ, h01, ↓reduceIte]; fin_cases i <;> fin_cases j <;>
        simp [Jmat, Matrix.single, Equiv.swap_apply_def, Equiv.Perm.one_def])
  let B₂ : Mat := M * B * N
  have hB₂_02 : B₂ 0 2 = 0 := by
    simp only [B₂, M, N, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply, permMat_mul_apply,
      Equiv.symm_symm, smul_eq_mul]
    by_cases h01 : B 0 1 = 0 <;> simp [σ, h01, hb02, hb20]
  have hB₂_20 : B₂ 2 0 = 0 := by
    simp only [B₂, M, N, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply, permMat_mul_apply,
      Equiv.symm_symm, smul_eq_mul]
    by_cases h01 : B 0 1 = 0 <;> simp [σ, h01, hb02, hb20]
  have hB₂_22 : B₂ 2 2 = -B₂ 0 0 := by
    simp only [B₂, M, N, Matrix.smul_mul, Matrix.smul_apply, mul_permMat_apply, permMat_mul_apply,
      Equiv.symm_symm, smul_eq_mul]
    by_cases h01 : B 0 1 = 0 <;> (simp [σ, h01, hb22] <;> ring)
  have hB₂_11 : B₂ 1 1 = 0 := by
    simp [B₂, M, N, Matrix.smul_mul, mul_permMat_apply, permMat_mul_apply, hσ1, hb11]
  have hB₂_01 : B₂ 0 1 = 1 := by
    simp only [B₂, M, N, Matrix.smul_mul, Matrix.smul_apply, B₁, smul_eq_mul]
    exact inv_mul_cancel₀ hB₁_01
  refine cover_case_2b B₂ hB₂_02 hB₂_20 hB₂_22 hB₂_11 hB₂_01 ?_ ?_
  · intro X hX
    have h := dotM_eq_zero_of_mem_span hJ' hX
    rw [hJ_eq, dotM_smul_right, dotM_Jmat, mul_eq_zero] at h
    exact h.resolve_left (mul_ne_zero (inv_ne_zero hB₁_01) hsgn)
  · intro X hX
    exact dotM_eq_zero_of_mem_span hB' hX

theorem coveredBy_seven_of_Jmat (A : Fin 5 → Mat) (hJ : Jmat ∈ annA A) :
    CoveredBy (spanSlices A) 7 := by
  obtain ⟨B, hB, hB0, hker⟩ := exists_ne_zero_ker_fin3 A jAuxMap
  have hb02 : B 0 2 = 0 := congrFun hker 0
  have hb20 : B 2 0 = 0 := congrFun hker 1
  have hbdiag : B 0 0 + B 2 2 = 0 := congrFun hker 2
  have hb22 : B 2 2 = -B 0 0 := eq_neg_of_add_eq_zero_right hbdiag
  by_cases hb11 : B 1 1 ≠ 0
  · let B' : Mat := (B 1 1)⁻¹ • B
    have hB' : B' ∈ annA A := Submodule.smul_mem _ _ hB
    refine cover_case_2a B' (by simp [B', hb02]) (by simp [B', hb20])
      (by simp [B', hb22] <;> ring) (inv_mul_cancel₀ hb11) ?_ ?_
    · intro X hX
      simpa [dotM_Jmat] using dotM_eq_zero_of_mem_span hJ hX
    · intro X hX
      exact dotM_eq_zero_of_mem_span hB' hX
  · push Not at hb11
    by_cases hcol1 : B 0 1 ≠ 0 ∨ B 2 1 ≠ 0
    · exact coveredBy_seven_of_Jmat_col1 A hJ B hB hb02 hb20 hb22 hb11 hcol1
    · push Not at hcol1
      by_cases hrow1 : B 1 0 ≠ 0 ∨ B 1 2 ≠ 0
      · apply coveredBy_of_transpose_slices A
        have hJt : (-1 : ℂ) • Jmatᵀ ∈ annA (fun k => (A k)ᵀ) :=
          Submodule.smul_mem _ _ (mem_annA_transpose A hJ)
        have hJt_eq : (-1 : ℂ) • Jmatᵀ = Jmat := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat, Matrix.single]
        rw [hJt_eq] at hJt
        have hBt : Bᵀ ∈ annA (fun k => (A k)ᵀ) := mem_annA_transpose A hB
        exact coveredBy_seven_of_Jmat_col1 (fun k => (A k)ᵀ) hJt Bᵀ hBt
          (by simp [hb20]) (by simp [hb02]) (by simp [hb22]) (by simp [hb11])
          (by simpa using hrow1)
      · push Not at hrow1
        have hb00 : B 0 0 ≠ 0 := by
          intro h00
          apply hB0
          ext i j
          fin_cases i <;> fin_cases j
          · exact h00
          · exact hcol1.1
          · exact hb02
          · exact hrow1.1
          · exact hb11
          · exact hrow1.2
          · exact hb20
          · exact hcol1.2
          · change B 2 2 = 0; rw [hb22, h00, neg_zero]
        refine cover_case_2c ?_ ?_
        · intro X hX
          simpa [dotM_Jmat] using dotM_eq_zero_of_mem_span hJ hX
        · intro X hX
          have h := dotM_eq_zero_of_mem_span hB hX
          rw [dotM_expand, hcol1.1, hb02, hrow1.1, hb11, hrow1.2, hb20, hcol1.2, hb22] at h
          have hfactor : B 0 0 * (X 0 0 - X 2 2) = 0 := by linear_combination h
          exact (mul_eq_zero.mp hfactor).resolve_left hb00

theorem coveredBy_seven (A : Fin 5 → Mat) : CoveredBy (spanSlices A) 7 := by
  obtain ⟨B, hB, hB0, hker⟩ := exists_ne_zero_ker_fin3 A col0Map
  have hc0 : ∀ i, B i 0 = 0 := by
    intro i
    fin_cases i
    · exact congrFun hker 0
    · exact congrFun hker 1
    · exact congrFun hker 2
  obtain ⟨M, M', N, N', hM, hN, hform⟩ := exists_equiv_normal_form B hB0 hc0
  apply coveredBy_of_lr A hM hN
  have hB' : M * B * N ∈ annA (fun k => M'ᵀ * A k * N'ᵀ) := mem_annA_lr A hM hN hB
  rcases hform with he00 | hJ
  · rw [he00] at hB'
    exact coveredBy_seven_of_e00 _ hB'
  · rw [hJ] at hB'
    exact coveredBy_seven_of_Jmat _ hB'

theorem cprank_le_seven (T : Holor ℂ [3, 3, 5]) : T.cprank ≤ 7 :=
  (cprank_le_iff T 7).mpr (coveredBy_seven (slice T))

end tr335

theorem isMaxRank_three_three_five_bounds {R : ℕ} (hR : IsMaxRank [3, 3, 5] R) :
    6 ≤ R ∧ R ≤ 7 := by
  constructor
  · exact le_trans tr335.six_le_cprank_T₀ (hR.2 ⟨tr335.T₀, rfl⟩)
  · obtain ⟨T, hT⟩ := hR.1
    exact hT ▸ tr335.cprank_le_seven T

end OpenProofs.Arxiv.«0805.3777»
