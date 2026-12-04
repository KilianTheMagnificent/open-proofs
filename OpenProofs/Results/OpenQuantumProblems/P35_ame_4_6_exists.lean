import FormalConjectures.OpenQuantumProblems.«35»

/-!
# `OpenQuantumProblem35.ame_4_6_exists`

Upstream: `OpenQuantumProblem35.ame_4_6_exists` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 765.
Proof idea: Construct Palash Pandya's explicit 60-term real `AME(4, 6)` state (arXiv:2610.16673),
whose amplitudes scaled by `√72` lie in `{0, -1, +1, +√2} ⊂ ℤ[√2]` (12 classical officers with
amplitude `√2` and 24 Bell-type entangled officers with two `±1` terms). Represent `ℤ[√2]` as
integer pairs `ℤ × ℤ` with a ring homomorphism `z2ToC` into `ℂ`, verify the three primary
`36 × 36` bipartition orthogonality equations (`{0, 1}`, `{0, 2}`, `{0, 3}`) via sparse kernel
`decide`, deduce the three complementary cuts (`{2, 3}`, `{1, 3}`, `{1, 2}`) by finite-dimensional
left/right inverse equality (`LinearMap.injective_iff_surjective`), and assemble all 24 party
permutations in `Equiv.Perm (Fin 4)` together with unit `L²` norm from the `{0, 1}` cut.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

/- ### Exact arithmetic in `ℤ[√2]` -/

private abbrev ZSqrt2 := ℤ × ℤ

private def z2Zero : ZSqrt2 := (0, 0)
private def z2Pos1 : ZSqrt2 := (1, 0)
private def z2Neg1 : ZSqrt2 := (-1, 0)
private def z2Rt2 : ZSqrt2 := (0, 1)

private def z2Add (x y : ZSqrt2) : ZSqrt2 :=
  (x.1 + y.1, x.2 + y.2)

private def z2Mul (x y : ZSqrt2) : ZSqrt2 :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private noncomputable def z2ToC (x : ZSqrt2) : ℂ :=
  (x.1 : ℂ) + (x.2 : ℂ) * (Real.sqrt 2 : ℂ)

private lemma z2ToC_zero : z2ToC z2Zero = 0 := by
  simp [z2ToC, z2Zero]

private lemma z2ToC_add (x y : ZSqrt2) : z2ToC (z2Add x y) = z2ToC x + z2ToC y := by
  simp only [z2ToC, z2Add]
  push_cast
  ring

private lemma z2ToC_mul (x y : ZSqrt2) : z2ToC (z2Mul x y) = z2ToC x * z2ToC y := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [z2ToC, z2Mul]
  push_cast
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * h2

private lemma star_z2ToC (x : ZSqrt2) : star (z2ToC x) = z2ToC x := by
  apply Complex.ext <;> simp [z2ToC]

/- ### Pandya's 60-term real `AME(4, 6)` state -/

private def termsByA (a : Fin 6) : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2) :=
  match a.1 with
  | 0 =>
      [ (0, 1, 2, z2Neg1), (0, 2, 1, z2Pos1),
        (1, 0, 2, z2Neg1), (1, 2, 0, z2Pos1),
        (2, 0, 1, z2Neg1), (2, 1, 0, z2Pos1),
        (3, 4, 4, z2Rt2),  (4, 5, 5, z2Rt2),  (5, 3, 3, z2Rt2) ]
  | 1 =>
      [ (0, 0, 1, z2Neg1), (0, 1, 0, z2Neg1),
        (1, 0, 0, z2Pos1), (1, 5, 4, z2Pos1),
        (2, 3, 5, z2Pos1), (2, 4, 3, z2Pos1),
        (3, 1, 5, z2Neg1), (3, 3, 2, z2Neg1),
        (4, 2, 3, z2Neg1), (4, 4, 1, z2Pos1),
        (5, 2, 4, z2Neg1), (5, 5, 2, z2Pos1) ]
  | 2 =>
      [ (0, 0, 2, z2Pos1), (0, 2, 0, z2Pos1),
        (1, 3, 5, z2Neg1), (1, 4, 3, z2Pos1),
        (2, 0, 0, z2Pos1), (2, 5, 4, z2Neg1),
        (3, 2, 5, z2Neg1), (3, 3, 1, z2Pos1),
        (4, 1, 3, z2Neg1), (4, 4, 2, z2Pos1),
        (5, 1, 4, z2Pos1), (5, 5, 1, z2Pos1) ]
  | 3 =>
      [ (0, 3, 4, z2Rt2),
        (1, 2, 3, z2Neg1), (1, 4, 1, z2Neg1),
        (2, 1, 3, z2Pos1), (2, 4, 2, z2Pos1),
        (3, 5, 0, z2Rt2),
        (4, 1, 1, z2Neg1), (4, 2, 2, z2Pos1),
        (5, 0, 5, z2Rt2) ]
  | 4 =>
      [ (0, 5, 3, z2Rt2),
        (1, 1, 5, z2Pos1), (1, 3, 2, z2Neg1),
        (2, 2, 5, z2Pos1), (2, 3, 1, z2Pos1),
        (3, 1, 1, z2Pos1), (3, 2, 2, z2Pos1),
        (4, 0, 4, z2Rt2),  (5, 4, 0, z2Rt2) ]
  | _ =>
      [ (0, 4, 5, z2Rt2),
        (1, 1, 4, z2Neg1), (1, 5, 1, z2Pos1),
        (2, 2, 4, z2Pos1), (2, 5, 2, z2Pos1),
        (3, 0, 3, z2Rt2),  (4, 3, 0, z2Rt2),
        (5, 1, 2, z2Pos1), (5, 2, 1, z2Pos1) ]

private def lookup3 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2)) (b c d : Fin 6) : ZSqrt2 :=
  L.foldr (fun t acc => if b = t.1 ∧ c = t.2.1 ∧ d = t.2.2.1 then t.2.2.2 else acc) z2Zero

private def keys3 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2)) : List (Fin 6 × Fin 6 × Fin 6) :=
  L.map fun t => (t.1, t.2.1, t.2.2.1)

private def amp46 (a b c d : Fin 6) : ZSqrt2 :=
  lookup3 (termsByA a) b c d

private noncomputable def amp46C (a b c d : Fin 6) : ℂ :=
  z2ToC (amp46 a b c d)

private lemma termsByA_nodup (a : Fin 6) : (keys3 (termsByA a)).Nodup := by
  revert a; decide

private lemma lookup3_eq_zero_of_not_mem {L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2)}
    {b c d : Fin 6} (h : (b, c, d) ∉ keys3 L) :
    lookup3 L b c d = z2Zero := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b', c', d', v⟩
    simp only [keys3, List.map_cons, List.mem_cons, not_or] at h
    have hne : ¬ (b = b' ∧ c = c' ∧ d = d') := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h.1 rfl
    simp only [lookup3, List.foldr_cons, if_neg hne]
    exact ih h.2

/- ### Sparse inner products for the three primary bipartitions -/

private def sumDot01 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2)) (b₁ a₂ b₂ : Fin 6) : ZSqrt2 :=
  L.foldr (fun t acc =>
    if b₁ = t.1 then z2Add (z2Mul t.2.2.2 (amp46 a₂ b₂ t.2.1 t.2.2.1)) acc else acc) z2Zero

private def sumDot02 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2)) (c₁ a₂ c₂ : Fin 6) : ZSqrt2 :=
  L.foldr (fun t acc =>
    if c₁ = t.2.1 then z2Add (z2Mul t.2.2.2 (amp46 a₂ t.1 c₂ t.2.2.1)) acc else acc) z2Zero

private def sumDot03 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2)) (d₁ a₂ d₂ : Fin 6) : ZSqrt2 :=
  L.foldr (fun t acc =>
    if d₁ = t.2.2.1 then z2Add (z2Mul t.2.2.2 (amp46 a₂ t.1 t.2.1 d₂)) acc else acc) z2Zero

private lemma sum_lookup3_01 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2))
    (hnd : (keys3 L).Nodup) (b₁ a₂ b₂ : Fin 6) :
    (∑ c : Fin 6, ∑ d : Fin 6, z2ToC (lookup3 L b₁ c d) * amp46C a₂ b₂ c d) =
      z2ToC (sumDot01 L b₁ a₂ b₂) := by
  induction L with
  | nil => simp [lookup3, sumDot01, z2ToC_zero]
  | cons hd tl ih =>
    rcases hd with ⟨b', c', d', v⟩
    simp only [keys3, List.map_cons, List.nodup_cons] at hnd
    have hpt : ∀ c d : Fin 6,
        z2ToC (lookup3 ((b', c', d', v) :: tl) b₁ c d) * amp46C a₂ b₂ c d =
          (if b₁ = b' ∧ c = c' ∧ d = d' then z2ToC v * amp46C a₂ b₂ c d else 0) +
            z2ToC (lookup3 tl b₁ c d) * amp46C a₂ b₂ c d := by
      intro c d
      by_cases heq : b₁ = b' ∧ c = c' ∧ d = d'
      · rcases heq with ⟨rfl, rfl, rfl⟩
        have htl : lookup3 tl b₁ c d = z2Zero := lookup3_eq_zero_of_not_mem hnd.1
        rw [htl, z2ToC_zero, zero_mul, add_zero]
        simp [lookup3]
      · simp [lookup3, heq]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [ih hnd.2]
    have hhead :
        (∑ c : Fin 6, ∑ d : Fin 6,
            if b₁ = b' ∧ c = c' ∧ d = d' then z2ToC v * amp46C a₂ b₂ c d else 0) =
          if b₁ = b' then z2ToC v * amp46C a₂ b₂ c' d' else 0 := by
      by_cases hb : b₁ = b'
      · subst hb
        rw [if_pos rfl, Finset.sum_eq_single c']
        · rw [Finset.sum_eq_single d']
          · simp
          · intro d _ hdne; simp [hdne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro c _ hcne
          exact Finset.sum_eq_zero fun d _ => by simp [hcne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg hb]
        exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [hb]
    rw [hhead]
    by_cases hb : b₁ = b'
    · simp [sumDot01, hb, amp46C, z2ToC_add, z2ToC_mul]
    · simp [sumDot01, hb]

private lemma sum_lookup3_02 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2))
    (hnd : (keys3 L).Nodup) (c₁ a₂ c₂ : Fin 6) :
    (∑ b : Fin 6, ∑ d : Fin 6, z2ToC (lookup3 L b c₁ d) * amp46C a₂ b c₂ d) =
      z2ToC (sumDot02 L c₁ a₂ c₂) := by
  induction L with
  | nil => simp [lookup3, sumDot02, z2ToC_zero]
  | cons hd tl ih =>
    rcases hd with ⟨b', c', d', v⟩
    simp only [keys3, List.map_cons, List.nodup_cons] at hnd
    have hpt : ∀ b d : Fin 6,
        z2ToC (lookup3 ((b', c', d', v) :: tl) b c₁ d) * amp46C a₂ b c₂ d =
          (if b = b' ∧ c₁ = c' ∧ d = d' then z2ToC v * amp46C a₂ b c₂ d else 0) +
            z2ToC (lookup3 tl b c₁ d) * amp46C a₂ b c₂ d := by
      intro b d
      by_cases heq : b = b' ∧ c₁ = c' ∧ d = d'
      · rcases heq with ⟨rfl, rfl, rfl⟩
        have htl : lookup3 tl b c₁ d = z2Zero := lookup3_eq_zero_of_not_mem hnd.1
        rw [htl, z2ToC_zero, zero_mul, add_zero]
        simp [lookup3]
      · simp [lookup3, heq]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [ih hnd.2]
    have hhead :
        (∑ b : Fin 6, ∑ d : Fin 6,
            if b = b' ∧ c₁ = c' ∧ d = d' then z2ToC v * amp46C a₂ b c₂ d else 0) =
          if c₁ = c' then z2ToC v * amp46C a₂ b' c₂ d' else 0 := by
      by_cases hc : c₁ = c'
      · subst hc
        rw [if_pos rfl, Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single d']
          · simp
          · intro d _ hdne; simp [hdne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro b _ hbne
          exact Finset.sum_eq_zero fun d _ => by simp [hbne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg hc]
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by simp [hc]
    rw [hhead]
    by_cases hc : c₁ = c'
    · simp [sumDot02, hc, amp46C, z2ToC_add, z2ToC_mul]
    · simp [sumDot02, hc]

private lemma sum_lookup3_03 (L : List (Fin 6 × Fin 6 × Fin 6 × ZSqrt2))
    (hnd : (keys3 L).Nodup) (d₁ a₂ d₂ : Fin 6) :
    (∑ b : Fin 6, ∑ c : Fin 6, z2ToC (lookup3 L b c d₁) * amp46C a₂ b c d₂) =
      z2ToC (sumDot03 L d₁ a₂ d₂) := by
  induction L with
  | nil => simp [lookup3, sumDot03, z2ToC_zero]
  | cons hd tl ih =>
    rcases hd with ⟨b', c', d', v⟩
    simp only [keys3, List.map_cons, List.nodup_cons] at hnd
    have hpt : ∀ b c : Fin 6,
        z2ToC (lookup3 ((b', c', d', v) :: tl) b c d₁) * amp46C a₂ b c d₂ =
          (if b = b' ∧ c = c' ∧ d₁ = d' then z2ToC v * amp46C a₂ b c d₂ else 0) +
            z2ToC (lookup3 tl b c d₁) * amp46C a₂ b c d₂ := by
      intro b c
      by_cases heq : b = b' ∧ c = c' ∧ d₁ = d'
      · rcases heq with ⟨rfl, rfl, rfl⟩
        have htl : lookup3 tl b c d₁ = z2Zero := lookup3_eq_zero_of_not_mem hnd.1
        rw [htl, z2ToC_zero, zero_mul, add_zero]
        simp [lookup3]
      · simp [lookup3, heq]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [ih hnd.2]
    have hhead :
        (∑ b : Fin 6, ∑ c : Fin 6,
            if b = b' ∧ c = c' ∧ d₁ = d' then z2ToC v * amp46C a₂ b c d₂ else 0) =
          if d₁ = d' then z2ToC v * amp46C a₂ b' c' d₂ else 0 := by
      by_cases hd : d₁ = d'
      · subst hd
        rw [if_pos rfl, Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single c']
          · simp
          · intro c _ hcne; simp [hcne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro b _ hbne
          exact Finset.sum_eq_zero fun c _ => by simp [hbne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg hd]
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [hd]
    rw [hhead]
    by_cases hd : d₁ = d'
    · simp [sumDot03, hd, amp46C, z2ToC_add, z2ToC_mul]
    · simp [sumDot03, hd]

private lemma dot01_check :
    ∀ a₁ b₁ a₂ b₂ : Fin 6,
      sumDot01 (termsByA a₁) b₁ a₂ b₂ =
        if a₁ = a₂ ∧ b₁ = b₂ then (2, 0) else (0, 0) := by
  decide

private lemma dot02_check :
    ∀ a₁ c₁ a₂ c₂ : Fin 6,
      sumDot02 (termsByA a₁) c₁ a₂ c₂ =
        if a₁ = a₂ ∧ c₁ = c₂ then (2, 0) else (0, 0) := by
  decide

private lemma dot03_check :
    ∀ a₁ d₁ a₂ d₂ : Fin 6,
      sumDot03 (termsByA a₁) d₁ a₂ d₂ =
        if a₁ = a₂ ∧ d₁ = d₂ then (2, 0) else (0, 0) := by
  decide

private lemma cut01_ortho (a₁ b₁ a₂ b₂ : Fin 6) :
    (∑ c : Fin 6, ∑ d : Fin 6, amp46C a₁ b₁ c d * amp46C a₂ b₂ c d) =
      if a₁ = a₂ ∧ b₁ = b₂ then (2 : ℂ) else 0 := by
  have h := sum_lookup3_01 (termsByA a₁) (termsByA_nodup a₁) b₁ a₂ b₂
  rw [dot01_check] at h
  change (∑ c : Fin 6, ∑ d : Fin 6, amp46C a₁ b₁ c d * amp46C a₂ b₂ c d) =
    z2ToC (if a₁ = a₂ ∧ b₁ = b₂ then (2, 0) else (0, 0)) at h
  rw [h]
  split_ifs <;> simp [z2ToC]

private lemma cut02_ortho (a₁ c₁ a₂ c₂ : Fin 6) :
    (∑ b : Fin 6, ∑ d : Fin 6, amp46C a₁ b c₁ d * amp46C a₂ b c₂ d) =
      if a₁ = a₂ ∧ c₁ = c₂ then (2 : ℂ) else 0 := by
  have h := sum_lookup3_02 (termsByA a₁) (termsByA_nodup a₁) c₁ a₂ c₂
  rw [dot02_check] at h
  change (∑ b : Fin 6, ∑ d : Fin 6, amp46C a₁ b c₁ d * amp46C a₂ b c₂ d) =
    z2ToC (if a₁ = a₂ ∧ c₁ = c₂ then (2, 0) else (0, 0)) at h
  rw [h]
  split_ifs <;> simp [z2ToC]

private lemma cut03_ortho (a₁ d₁ a₂ d₂ : Fin 6) :
    (∑ b : Fin 6, ∑ c : Fin 6, amp46C a₁ b c d₁ * amp46C a₂ b c d₂) =
      if a₁ = a₂ ∧ d₁ = d₂ then (2 : ℂ) else 0 := by
  have h := sum_lookup3_03 (termsByA a₁) (termsByA_nodup a₁) d₁ a₂ d₂
  rw [dot03_check] at h
  change (∑ b : Fin 6, ∑ c : Fin 6, amp46C a₁ b c d₁ * amp46C a₂ b c d₂) =
    z2ToC (if a₁ = a₂ ∧ d₁ = d₂ then (2, 0) else (0, 0)) at h
  rw [h]
  split_ifs <;> simp [z2ToC]

/- ### Complementary three cuts via finite-dimensional left/right inverse -/

private lemma transpose_ortho_of_ortho (M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (h : ∀ r₁ r₂, (∑ c : Fin 6 × Fin 6, M r₁ c * M r₂ c) = if r₁ = r₂ then (2 : ℂ) else 0) :
    ∀ c₁ c₂, (∑ r : Fin 6 × Fin 6, M r c₁ * M r c₂) = if c₁ = c₂ then (2 : ℂ) else 0 := by
  let N : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ := ((2 : ℂ)⁻¹) • M.transpose
  have hmul : M * N = 1 := by
    ext r₁ r₂
    simp only [N, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.one_apply]
    have hfactor :
        (∑ c : Fin 6 × Fin 6, M r₁ c * ((2 : ℂ)⁻¹ * M r₂ c)) =
          (2 : ℂ)⁻¹ * ∑ c : Fin 6 × Fin 6, M r₁ c * M r₂ c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hfactor, h r₁ r₂]
    split_ifs <;> norm_num
  have hLR : ∀ v : (Fin 6 × Fin 6) → ℂ, M.mulVec (N.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  let L : ((Fin 6 × Fin 6) → ℂ) →ₗ[ℂ] ((Fin 6 × Fin 6) → ℂ) :=
    { toFun := M.mulVec
      map_add' := Matrix.mulVec_add M
      map_smul' := fun c v => by simpa using Matrix.mulVec_smul M c v }
  have hsurj : Function.Surjective L := fun v => ⟨N.mulVec v, hLR v⟩
  have hinj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hsurj
  have hRL : ∀ v : (Fin 6 × Fin 6) → ℂ, N.mulVec (M.mulVec v) = v := fun v =>
    hinj (by change M.mulVec (N.mulVec (M.mulVec v)) = M.mulVec v; rw [hLR])
  have hcomm : N * M = 1 := by
    ext c₁ c₂
    let e : (Fin 6 × Fin 6) → ℂ := fun j => if j = c₂ then 1 else 0
    have he := congrFun (hRL e) c₁
    rw [Matrix.mulVec_mulVec] at he
    have hlhs : ((N * M).mulVec e) c₁ = (N * M) c₁ c₂ := by
      simp only [Matrix.mulVec, dotProduct, e]
      rw [Finset.sum_eq_single c₂]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hlhs] at he
    simpa [e, Matrix.one_apply] using he
  intro c₁ c₂
  have hc := congrArg (fun K : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ => (2 : ℂ) * K c₁ c₂) hcomm
  simp only [N, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    Matrix.one_apply] at hc
  have hfactor :
      (2 : ℂ) * (∑ r : Fin 6 × Fin 6, (2 : ℂ)⁻¹ * M r c₁ * M r c₂) =
        ∑ r : Fin 6 × Fin 6, M r c₁ * M r c₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [← hfactor, hc]
  split_ifs <;> norm_num

private lemma cut23_ortho (c₁ d₁ c₂ d₂ : Fin 6) :
    (∑ a : Fin 6, ∑ b : Fin 6, amp46C a b c₁ d₁ * amp46C a b c₂ d₂) =
      if c₁ = c₂ ∧ d₁ = d₂ then (2 : ℂ) else 0 := by
  let M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ := fun p q => amp46C p.1 p.2 q.1 q.2
  have h := transpose_ortho_of_ortho M (fun r₁ r₂ => by
    simpa [M, Fintype.sum_prod_type, Prod.ext_iff] using cut01_ortho r₁.1 r₁.2 r₂.1 r₂.2)
    (c₁, d₁) (c₂, d₂)
  simpa [M, Fintype.sum_prod_type, Prod.ext_iff] using h

private lemma cut13_ortho (b₁ d₁ b₂ d₂ : Fin 6) :
    (∑ a : Fin 6, ∑ c : Fin 6, amp46C a b₁ c d₁ * amp46C a b₂ c d₂) =
      if b₁ = b₂ ∧ d₁ = d₂ then (2 : ℂ) else 0 := by
  let M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ := fun p q => amp46C p.1 q.1 p.2 q.2
  have h := transpose_ortho_of_ortho M (fun r₁ r₂ => by
    simpa [M, Fintype.sum_prod_type, Prod.ext_iff] using cut02_ortho r₁.1 r₁.2 r₂.1 r₂.2)
    (b₁, d₁) (b₂, d₂)
  simpa [M, Fintype.sum_prod_type, Prod.ext_iff] using h

private lemma cut12_ortho (b₁ c₁ b₂ c₂ : Fin 6) :
    (∑ a : Fin 6, ∑ d : Fin 6, amp46C a b₁ c₁ d * amp46C a b₂ c₂ d) =
      if b₁ = b₂ ∧ c₁ = c₂ then (2 : ℂ) else 0 := by
  let M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ := fun p q => amp46C p.1 q.1 q.2 p.2
  have h := transpose_ortho_of_ortho M (fun r₁ r₂ => by
    simpa [M, Fintype.sum_prod_type, Prod.ext_iff] using cut03_ortho r₁.1 r₁.2 r₂.1 r₂.2)
    (b₁, c₁) (b₂, c₂)
  simpa [M, Fintype.sum_prod_type, Prod.ext_iff] using h

/- ### Normalized state vector and all 24 permutations -/

private noncomputable def invSqrt72 : ℂ :=
  ((Real.sqrt 72 : ℝ)⁻¹ : ℂ)

private lemma star_invSqrt72 : star invSqrt72 = invSqrt72 := by
  apply Complex.ext <;> simp [invSqrt72]

private lemma invSqrt72_mul_star : invSqrt72 * star invSqrt72 = (72 : ℂ)⁻¹ := by
  have h72 : Real.sqrt 72 * Real.sqrt 72 = 72 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 72)⁻¹ * (Real.sqrt 72)⁻¹ = (72 : ℝ)⁻¹ := by
    rw [← mul_inv, h72]
  rw [star_invSqrt72]
  calc
    invSqrt72 * invSqrt72 = (((Real.sqrt 72)⁻¹ * (Real.sqrt 72)⁻¹ : ℝ) : ℂ) := by
      simp [invSqrt72]
    _ = (((72 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hinv]
    _ = (72 : ℂ)⁻¹ := by norm_num

private noncomputable def ame46State : StateVector 4 6 :=
  mkStateVector fun w => invSqrt72 * amp46C (w 0) (w 1) (w 2) (w 3)

private def cfg2Equiv : Config 2 6 ≃ Fin 6 × Fin 6 where
  toFun z := (z 0, z 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

private lemma cfg2Equiv_symm_0 (c d : Fin 6) : cfg2Equiv.symm (c, d) 0 = c := rfl
private lemma cfg2Equiv_symm_1 (c d : Fin 6) : cfg2Equiv.symm (c, d) 1 = d := rfl

private lemma cfg2_eq_iff (x y : Config 2 6) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption

private def cfg4Equiv : Config 4 6 ≃ (Fin 6 × Fin 6) × (Fin 6 × Fin 6) where
  toFun w := ((w 0, w 1), (w 2, w 3))
  invFun p i :=
    match i.1 with
    | 0 => p.1.1
    | 1 => p.1.2
    | 2 => p.2.1
    | _ => p.2.2
  left_inv w := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

private lemma cfg4Equiv_symm_0 (a b c d : Fin 6) : cfg4Equiv.symm ((a, b), (c, d)) 0 = a := rfl
private lemma cfg4Equiv_symm_1 (a b c d : Fin 6) : cfg4Equiv.symm ((a, b), (c, d)) 1 = b := rfl
private lemma cfg4Equiv_symm_2 (a b c d : Fin 6) : cfg4Equiv.symm ((a, b), (c, d)) 2 = c := rfl
private lemma cfg4Equiv_symm_3 (a b c d : Fin 6) : cfg4Equiv.symm ((a, b), (c, d)) 3 = d := rfl

private lemma combineFirst_0 (x z : Config 2 6) :
    combineFirst (n := 4) (d := 6) 2 (by decide) x z 0 = x 0 := rfl

private lemma combineFirst_1 (x z : Config 2 6) :
    combineFirst (n := 4) (d := 6) 2 (by decide) x z 1 = x 1 := rfl

private lemma combineFirst_2 (x z : Config 2 6) :
    combineFirst (n := 4) (d := 6) 2 (by decide) x z 2 = z 0 := rfl

private lemma combineFirst_3 (x z : Config 2 6) :
    combineFirst (n := 4) (d := 6) 2 (by decide) x z 3 = z 1 := rfl

private lemma sum_cut_of_perm (π : Equiv.Perm (Fin 4)) (x y : Config 2 6) :
    (∑ z : Config 2 6,
        amp46C (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 0)
               (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 1)
               (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 2)
               (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 3) *
        amp46C (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 0)
               (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 1)
               (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 2)
               (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 3)) =
      if x = y then (2 : ℂ) else 0 := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h03 : π 0 ≠ π 3 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  have h13 : π 1 ≠ π 3 := π.injective.ne (by decide)
  have h23 : π 2 ≠ π 3 := π.injective.ne (by decide)
  generalize h0 : π 0 = p0
  generalize h1 : π 1 = p1
  generalize h2 : π 2 = p2
  generalize h3 : π 3 = p3
  rw [h0, h1] at h01; rw [h0, h2] at h02; rw [h0, h3] at h03
  rw [h1, h2] at h12; rw [h1, h3] at h13; rw [h2, h3] at h23
  have hfin2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hfin3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  fin_cases p0 <;> fin_cases p1 <;> try exact False.elim (h01 rfl)
  all_goals fin_cases p2 <;> try exact False.elim (h02 rfl)
  all_goals try exact False.elim (h12 rfl)
  all_goals fin_cases p3 <;> try exact False.elim (h03 rfl)
  all_goals try exact False.elim (h13 rfl)
  all_goals try exact False.elim (h23 rfl)
  all_goals
    dsimp only at h0 h1 h2 h3
    simp only [Fin.zero_eta, Fin.mk_one, hfin2, hfin3] at h0 h1 h2 h3
    rw [← cfg2Equiv.symm.sum_comp, Fintype.sum_prod_type]
    simp only [permuteConfig, h0, h1, h2, h3, combineFirst_0, combineFirst_1, combineFirst_2,
      combineFirst_3, cfg2Equiv_symm_0, cfg2Equiv_symm_1]
    first
    | rw [cut01_ortho]
    | (rw [Finset.sum_comm]; rw [cut01_ortho])
    | rw [cut02_ortho]
    | (rw [Finset.sum_comm]; rw [cut02_ortho])
    | rw [cut03_ortho]
    | (rw [Finset.sum_comm]; rw [cut03_ortho])
    | rw [cut12_ortho]
    | (rw [Finset.sum_comm]; rw [cut12_ortho])
    | rw [cut13_ortho]
    | (rw [Finset.sum_comm]; rw [cut13_ortho])
    | rw [cut23_ortho]
    | (rw [Finset.sum_comm]; rw [cut23_ortho])
    by_cases hx0 : x 0 = y 0 <;> by_cases hx1 : x 1 = y 1 <;>
      simp [cfg2_eq_iff, hx0, hx1]

private lemma ame46State_isNormalized : IsNormalized ame46State := by
  have hsumC : (∑ w : Config 4 6, ame46State w * star (ame46State w)) = 1 := by
    rw [← cfg4Equiv.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hterm : ∀ a b c d : Fin 6,
        ame46State (cfg4Equiv.symm ((a, b), (c, d))) *
          star (ame46State (cfg4Equiv.symm ((a, b), (c, d)))) =
        (72 : ℂ)⁻¹ * (amp46C a b c d * amp46C a b c d) := by
      intro a b c d
      simp only [ame46State, mkStateVector_apply, cfg4Equiv_symm_0, cfg4Equiv_symm_1,
        cfg4Equiv_symm_2, cfg4Equiv_symm_3, star_mul', amp46C, star_z2ToC]
      calc
        invSqrt72 * z2ToC (amp46 a b c d) * (star invSqrt72 * z2ToC (amp46 a b c d))
            = (invSqrt72 * star invSqrt72) * (z2ToC (amp46 a b c d) * z2ToC (amp46 a b c d)) := by
              ring
        _ = (72 : ℂ)⁻¹ * (z2ToC (amp46 a b c d) * z2ToC (amp46 a b c d)) := by
              rw [invSqrt72_mul_star]
    simp_rw [hterm, ← Finset.mul_sum, cut01_ortho]
    simp
    norm_num
  have hnorm_sq : ‖ame46State‖ ^ 2 = 1 := by
    have hC : ((‖ame46State‖ ^ 2 : ℝ) : ℂ) = 1 := by
      calc
        ((‖ame46State‖ ^ 2 : ℝ) : ℂ)
            = ((∑ w : Config 4 6, ‖ame46State w‖ ^ 2 : ℝ) : ℂ) := by
              rw [EuclideanSpace.norm_sq_eq]
        _ = ∑ w : Config 4 6, ((‖ame46State w‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ∑ w : Config 4 6, ame46State w * star (ame46State w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              simpa [RCLike.star_def] using (RCLike.mul_conj (ame46State w)).symm
        _ = 1 := hsumC
    exact_mod_cast hC
  exact (isNormalized_iff_norm_sq_eq_one ame46State).2 hnorm_sq

private lemma ame46State_hasMaximallyMixed (π : Equiv.Perm (Fin 4)) :
    HasMaximallyMixedFirstReduction (n := 4) (d := 6) (4 / 2) (Nat.div_le_self 4 2)
      (permuteState π ame46State) := by
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [reducedDensityFirst, maximallyMixed_apply]
  have hterm : ∀ z : Config 2 6,
      permuteState π ame46State (combineFirst (n := 4) (d := 6) 2 (by decide) x z) *
        star (permuteState π ame46State (combineFirst (n := 4) (d := 6) 2 (by decide) y z)) =
      (72 : ℂ)⁻¹ *
        (amp46C (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 0)
                (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 1)
                (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 2)
                (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 3) *
         amp46C (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 0)
                (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 1)
                (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 2)
                (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 3)) := by
    intro z
    let u : ℂ := amp46C
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 0)
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 1)
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 2)
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) x z) 3)
    let v : ℂ := amp46C
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 0)
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 1)
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 2)
      (permuteConfig π (combineFirst (n := 4) (d := 6) 2 (by decide) y z) 3)
    have hsu : star v = v := star_z2ToC _
    change (invSqrt72 * u) * star (invSqrt72 * v) = (72 : ℂ)⁻¹ * (u * v)
    rw [star_mul', hsu]
    calc
      invSqrt72 * u * (star invSqrt72 * v)
          = (invSqrt72 * star invSqrt72) * (u * v) := by ring
      _ = (72 : ℂ)⁻¹ * (u * v) := by rw [invSqrt72_mul_star]
  change (∑ z : Config 2 6,
      permuteState π ame46State (combineFirst (n := 4) (d := 6) 2 (by decide) x z) *
        star (permuteState π ame46State (combineFirst (n := 4) (d := 6) 2 (by decide) y z))) = _
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_cut_of_perm]
  rw [card_config]
  by_cases hxy : x = y
  · rw [if_pos hxy, if_pos hxy]; norm_num
  · rw [if_neg hxy, if_neg hxy]; simp

theorem ame_4_6_exists : ExistsAME 4 6 :=
  ⟨ame46State, ame46State_isNormalized, ame46State_hasMaximallyMixed⟩

end OpenProofs.OpenQuantumProblem35
