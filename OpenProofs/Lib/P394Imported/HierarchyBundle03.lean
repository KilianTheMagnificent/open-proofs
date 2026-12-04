import OpenProofs.Lib.P394Imported.HierarchyBundle02

/-! MIT-licensed consecutive-product hierarchy; dependency-ordered source sections.
See the import provenance and license. -/

/- Source unit: RootBoxLocalCount.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RootBoxLocalCount.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Actual one-prime root-box hit counts

This identifies the arithmetic weights of F-028 with cardinalities of the
local congruence events for a block of `K` consecutive terms.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

noncomputable local instance zmodUnitsFintypeRootBox (p : ℕ) [NeZero p] :
    Fintype (ZMod p)ˣ := Fintype.ofFinite _

/-- A unit multiplier `h` hits one of the `K` consecutive local roots at time
`j` modulo `p`. -/
def localBlockHit (p K j : ℕ) (h : (ZMod p)ˣ) : Prop :=
  ∃ i ∈ Finset.range K,
    ((h : ZMod p) * (j : ZMod p) + (i : ZMod p)) = 0

/-- Finite set of local unit multipliers producing a hit. -/
noncomputable def localBlockHitSet (p K j : ℕ) [NeZero p] :
    Finset (ZMod p)ˣ := by
  classical
  exact Finset.univ.filter (localBlockHit p K j)

/-- If `p|j`, every unit multiplier hits via the zero label. -/
theorem card_localBlockHitSet_of_dvd {p K j : ℕ} [NeZero p]
    (hp : p.Prime) (hK : 0 < K) (hpj : p ∣ j) :
    (localBlockHitSet p K j).card = p - 1 := by
  classical
  have hjz : (j : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff j p).mpr hpj
  have hall : ∀ h : (ZMod p)ˣ, localBlockHit p K j h := by
    intro h
    refine ⟨0, Finset.mem_range.mpr hK, ?_⟩
    simp [hjz]
  have hset : localBlockHitSet p K j = Finset.univ := by
    ext h
    simp [localBlockHitSet, hall h]
  rw [hset, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- If `p∤j`, exactly the `K-1` nonzero labels determine a unit multiplier. -/
theorem card_localBlockHitSet_of_not_dvd {p K j : ℕ} [NeZero p]
    (hp : p.Prime) (hK : 1 ≤ K) (hKp : K < p) (hpj : ¬p ∣ j) :
    (localBlockHitSet p K j).card = K - 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let s := localBlockHitSet p K j
  let u := Icc 1 (K - 1)
  have hjz : (j : ZMod p) ≠ 0 := by
    intro hz
    exact hpj ((ZMod.natCast_eq_zero_iff j p).mp hz)
  let label : (ZMod p)ˣ → ℕ := fun h ↦
    (-((h : ZMod p) * (j : ZMod p))).val
  have hcardu : u.card = K - 1 := by
    simp [u, Nat.card_Icc]
  calc
    s.card = u.card := by
      apply Finset.card_bij (fun h _ ↦ label h)
      · intro h hh
        have hh' : h ∈ localBlockHitSet p K j := by simpa [s] using hh
        have hhit := (Finset.mem_filter.mp hh').2
        obtain ⟨i, hiK, hieq⟩ := hhit
        have hi_ltK : i < K := Finset.mem_range.mp hiK
        have hi_lt_p : i < p := hi_ltK.trans hKp
        have hprod_ne : (h : ZMod p) * (j : ZMod p) ≠ 0 :=
          mul_ne_zero h.ne_zero hjz
        have hi_ne : i ≠ 0 := by
          intro hi0
          subst i
          have hz : (h : ZMod p) * (j : ZMod p) = 0 := by
            simpa only [Nat.cast_zero, add_zero] using hieq
          exact hprod_ne hz
        have hlabel : label h = i := by
          unfold label
          have hz : -((h : ZMod p) * (j : ZMod p)) = (i : ZMod p) :=
            neg_eq_of_add_eq_zero_right hieq
          rw [hz, ZMod.val_natCast_of_lt hi_lt_p]
        rw [hlabel]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro h₁ hh₁ h₂ hh₂ heq
        have hval :
            (-((h₁ : ZMod p) * (j : ZMod p))).val =
              (-((h₂ : ZMod p) * (j : ZMod p))).val := heq
        have hz : -((h₁ : ZMod p) * (j : ZMod p)) =
            -((h₂ : ZMod p) * (j : ZMod p)) :=
          ZMod.val_injective p hval
        have hmul : (h₁ : ZMod p) * (j : ZMod p) =
            (h₂ : ZMod p) * (j : ZMod p) := by
          exact neg_injective hz
        apply Units.ext
        exact mul_right_cancel₀ hjz hmul
      · intro i hi
        have hiI := Finset.mem_Icc.mp hi
        have hi_pos : 0 < i := by omega
        have hi_ltK : i < K := by omega
        have hi_lt_p : i < p := hi_ltK.trans hKp
        have hiz : (i : ZMod p) ≠ 0 :=
          natCast_zmod_ne_zero_of_pos_of_lt hi_pos hi_lt_p
        let x : ZMod p := -(i : ZMod p) * (j : ZMod p)⁻¹
        have hxz : x ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr hiz) (inv_ne_zero hjz)
        let h : (ZMod p)ˣ := Units.mk0 x hxz
        have hhit : localBlockHit p K j h := by
          refine ⟨i, Finset.mem_range.mpr hi_ltK, ?_⟩
          change x * (j : ZMod p) + (i : ZMod p) = 0
          dsimp [x]
          field_simp
          ring
        refine ⟨h, ?_, ?_⟩
        · change h ∈ localBlockHitSet p K j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hhit⟩
        · unfold label
          rw [show (h : ZMod p) = x by rfl]
          have heq : -(x * (j : ZMod p)) = (i : ZMod p) := by
            dsimp [x]
            field_simp
          rw [heq, ZMod.val_natCast_of_lt hi_lt_p]
    _ = K - 1 := hcardu

/-- Uniform local count: `p-1` when `p|j`, and `K-1` otherwise. -/
theorem card_localBlockHitSet {p K j : ℕ} [NeZero p]
    (hp : p.Prime) (hK : 1 ≤ K) (hKp : K < p) :
    (localBlockHitSet p K j).card =
      if p ∣ j then p - 1 else K - 1 := by
  by_cases hpj : p ∣ j
  · rw [if_pos hpj]
    exact card_localBlockHitSet_of_dvd hp (by omega) hpj
  · rw [if_neg hpj]
    exact card_localBlockHitSet_of_not_dvd hp hK hKp hpj

/-- Number of independent local unit-multiplier tuples producing a root-box
hit at time `j`. -/
noncomputable def rootBoxHitTupleCount (P : Finset ℕ) (K j : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) : ℕ := by
  classical
  letI (p : ↥P) : NeZero p.1 :=
    ⟨(hprime p.1 p.2).ne_zero⟩
  exact ((Finset.univ : Finset ↥P).pi
    (fun p ↦ localBlockHitSet p.1 K j)).card

/-- Total number of independent local unit-multiplier tuples. -/
noncomputable def rootBoxTupleUniverseCount (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) : ℕ := by
  classical
  letI (p : ↥P) : NeZero p.1 :=
    ⟨(hprime p.1 p.2).ne_zero⟩
  letI (p : ↥P) : Fintype (ZMod p.1)ˣ := Fintype.ofFinite _
  exact ((Finset.univ : Finset ↥P).pi
    (fun p ↦ (Finset.univ : Finset (ZMod p.1)ˣ))).card

/-- The actual CRT tuple hit count equals the arithmetic local weight used in
F-028. -/
theorem rootBoxHitTupleCount_eq_weight (P : Finset ℕ) (K j : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 ≤ K)
    (hlarge : ∀ p ∈ P, K < p) :
    rootBoxHitTupleCount P K j hprime = rootBoxLocalWeight P K j := by
  classical
  letI (p : ↥P) : NeZero p.1 :=
    ⟨(hprime p.1 p.2).ne_zero⟩
  unfold rootBoxHitTupleCount
  rw [Finset.card_pi]
  calc
    (∏ p ∈ (Finset.univ : Finset ↥P),
        (localBlockHitSet p.1 K j).card) =
      ∏ p ∈ (Finset.univ : Finset ↥P),
        (if p.1 ∣ j then p.1 - 1 else K - 1) := by
          apply Finset.prod_congr rfl
          intro p hp
          exact card_localBlockHitSet (hprime p.1 p.2) hK (hlarge p.1 p.2)
    _ = ∏ p ∈ P, (if p ∣ j then p - 1 else K - 1) := by
          rw [← Finset.attach_eq_univ]
          simpa using Finset.prod_attach P
            (fun p ↦ if p ∣ j then p - 1 else K - 1)
    _ = rootBoxLocalWeight P K j := rfl

/-- The full CRT tuple universe has the expected product cardinality `Φ`. -/
theorem rootBoxTupleUniverseCount_eq_primeUnitCount (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    rootBoxTupleUniverseCount P hprime = primeUnitCount P := by
  classical
  letI (p : ↥P) : NeZero p.1 :=
    ⟨(hprime p.1 p.2).ne_zero⟩
  letI (p : ↥P) : Fintype (ZMod p.1)ˣ := Fintype.ofFinite _
  unfold rootBoxTupleUniverseCount
  rw [Finset.card_pi]
  calc
    (∏ p ∈ (Finset.univ : Finset ↥P),
        (Finset.univ : Finset (ZMod p.1)ˣ).card) =
      ∏ p ∈ (Finset.univ : Finset ↥P), (p.1 - 1) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [Finset.card_univ, ZMod.card_units_eq_totient,
            Nat.totient_prime (hprime p.1 p.2)]
    _ = ∏ p ∈ P, (p - 1) := by
          rw [← Finset.attach_eq_univ]
          simpa using Finset.prod_attach P (fun p ↦ p - 1)
    _ = primeUnitCount P := rfl

/-- Actual unnormalized first moment in the independent local CRT model. -/
noncomputable def rootBoxTupleFirstMoment (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) : ℕ :=
  ∑ j ∈ Icc 1 Y, rootBoxHitTupleCount P K j hprime

/-- The actual tuple first moment is exactly F-028's arithmetic moment. -/
theorem rootBoxTupleFirstMoment_eq (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 ≤ K)
    (hlarge : ∀ p ∈ P, K < p) :
    rootBoxTupleFirstMoment P K Y hprime = rootBoxFirstMoment P K Y := by
  unfold rootBoxTupleFirstMoment rootBoxFirstMoment
  apply Finset.sum_congr rfl
  intro j hj
  exact rootBoxHitTupleCount_eq_weight P K j hprime hK hlarge

/-- Therefore the normalized actual CRT tuple first moment lies between
`K^|P|Y/q-1` and `K^|P|Y/q`. -/
theorem normalized_rootBoxTupleFirstMoment_bounds (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 ≤ K)
    (hlarge : ∀ p ∈ P, K < p) :
    (K ^ P.card : ℝ) * (Y : ℝ) / (primeProduct P : ℝ) - 1 ≤
        (rootBoxTupleFirstMoment P K Y hprime : ℝ) /
          (rootBoxTupleUniverseCount P hprime : ℝ) ∧
    (rootBoxTupleFirstMoment P K Y hprime : ℝ) /
          (rootBoxTupleUniverseCount P hprime : ℝ) ≤
        (K ^ P.card : ℝ) * (Y : ℝ) / (primeProduct P : ℝ) := by
  rw [rootBoxTupleFirstMoment_eq P K Y hprime hK hlarge,
    rootBoxTupleUniverseCount_eq_primeUnitCount P hprime]
  exact normalized_rootBoxFirstMoment_bounds P K Y hK hprime
    (fun p hp ↦ (hlarge p hp).le)

end OpenProofs.Lib.P394Imported
end

/- Source unit: RootBoxSecondMoment.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RootBoxSecondMoment.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Actual CRT tuple hit counts and their second moment
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

variable {α β : Type*}

/-- Generic double-counting identity for a finite hit relation. -/
theorem sum_hitCount_sq_eq_pairCount [DecidableEq α] [DecidableEq β]
    (H : Finset α) (T : Finset β) (hit : α → β → Prop)
    [DecidableRel hit] :
    (∑ h ∈ H, ((T.filter (hit h)).card) ^ 2) =
      ∑ j ∈ T, ∑ l ∈ T,
        (H.filter (fun h ↦ hit h j ∧ hit h l)).card := by
  simp_rw [Finset.card_filter]
  simp only [pow_two]
  rw [show (∑ h ∈ H,
      (∑ j ∈ T, if hit h j then 1 else 0) *
        ∑ l ∈ T, if hit h l then 1 else 0) =
      ∑ h ∈ H, ∑ j ∈ T, ∑ l ∈ T,
        (if hit h j ∧ hit h l then 1 else 0) by
    apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjhit : hit h j <;> by_cases hlhit : hit h l <;>
      simp [hjhit, hlhit]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]

abbrev RootBoxMultiplierTuple (P : Finset ℕ) :=
  ∀ p : ↥P, (ZMod p.val)ˣ

/-- Full independent local-unit tuple universe. -/
noncomputable def rootBoxMultiplierUniverse
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Finset (RootBoxMultiplierTuple P) := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  exact Fintype.piFinset (fun p : ↥P ↦
    (Finset.univ : Finset (ZMod p.val)ˣ))

/-- A multiplier tuple hits the block at time `j` at every prime. -/
def rootBoxGlobalHit (P : Finset ℕ) (K j : ℕ)
    (h : RootBoxMultiplierTuple P) : Prop :=
  ∀ p : ↥P, localBlockHit p.val K j (h p)

/-- Global tuples hitting at one time, represented as the independent product
of local hit sets. -/
noncomputable def rootBoxGlobalHitSet
    (P : Finset ℕ) (K j : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Finset (RootBoxMultiplierTuple P) := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  exact Fintype.piFinset (fun p : ↥P ↦ localBlockHitSet p.val K j)

/-- Membership in the product hit set is exactly the global hit predicate. -/
theorem mem_rootBoxGlobalHitSet_iff
    (P : Finset ℕ) (K j : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (h : RootBoxMultiplierTuple P) :
    h ∈ rootBoxGlobalHitSet P K j hprime ↔ rootBoxGlobalHit P K j h := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  unfold rootBoxGlobalHitSet rootBoxGlobalHit
  rw [Fintype.mem_piFinset]
  constructor
  · intro hh p
    exact (Finset.mem_filter.mp (hh p)).2
  · intro hh p
    simpa [localBlockHitSet, hh p]

/-- Number of positive hit times through `Y` for one multiplier tuple. -/
noncomputable def rootBoxTupleHitNumber
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (h : RootBoxMultiplierTuple P) : ℕ :=
  ((Icc 1 Y).filter (fun j ↦ h ∈ rootBoxGlobalHitSet P K j hprime)).card

/-- Actual unnormalized second moment over all CRT multiplier tuples. -/
noncomputable def rootBoxTupleSecondMoment
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime) : ℕ :=
  ∑ h ∈ rootBoxMultiplierUniverse P hprime,
    (rootBoxTupleHitNumber P K Y hprime h) ^ 2

/-- Pair-incidence representation of the tuple second moment. -/
noncomputable def rootBoxTuplePairIncidence
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime) : ℕ :=
  ∑ j ∈ Icc 1 Y, ∑ l ∈ Icc 1 Y,
    ((rootBoxMultiplierUniverse P hprime).filter (fun h ↦
      h ∈ rootBoxGlobalHitSet P K j hprime ∧
      h ∈ rootBoxGlobalHitSet P K l hprime)).card

/-- The two definitions of the actual second moment agree exactly. -/
theorem rootBoxTupleSecondMoment_eq_pairIncidence
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    rootBoxTupleSecondMoment P K Y hprime =
      rootBoxTuplePairIncidence P K Y hprime := by
  classical
  unfold rootBoxTupleSecondMoment rootBoxTuplePairIncidence
  exact sum_hitCount_sq_eq_pairCount
    (rootBoxMultiplierUniverse P hprime) (Icc 1 Y)
    (fun h j ↦ h ∈ rootBoxGlobalHitSet P K j hprime)

/-- The tuple universe has cardinality `Φ=∏(p-1)`. -/
theorem card_rootBoxMultiplierUniverse
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (rootBoxMultiplierUniverse P hprime).card = primeUnitCount P := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  unfold rootBoxMultiplierUniverse
  rw [Fintype.card_piFinset]
  calc
    (∏ p : ↥P, (Finset.univ : Finset (ZMod p.val)ˣ).card) =
      ∏ p : ↥P, primeUnitFactor p.val := by
        apply Fintype.prod_congr
        intro p
        rw [Finset.card_univ, ZMod.card_units_eq_totient,
          Nat.totient_prime (hprime p.val p.property)]
        rfl
    _ = primeUnitCount P := prod_primeSubtype_units_eq P

/-- The underlying one-equation condition on a residue pair attached to two
root labels.  This deliberately allows the local origin unless both labels
are zero. -/
def localUnderlyingPairCondition (p j l : ℕ) (ab : ℕ × ℕ) : Prop :=
  if ab.1 = 0 ∧ ab.2 = 0 then
    (j : ZMod p) = 0 ∧ (l : ZMod p) = 0
  else if ab.1 = 0 then
    (j : ZMod p) = 0
  else if ab.2 = 0 then
    (l : ZMod p) = 0
  else
    (ab.1 : ZMod p) * (l : ZMod p) =
      (ab.2 : ZMod p) * (j : ZMod p)

/-- Natural indicator of the underlying local pair congruence. -/
noncomputable def localUnderlyingPairIndicator
    (p j l : ℕ) (ab : ℕ × ℕ) : ℕ := by
  classical
  exact if localUnderlyingPairCondition p j l ab then 1 else 0

/-- Unit multipliers realizing two fixed root labels at two fixed times. -/
noncomputable def fixedLabelPairMultiplierSet
    (p j l : ℕ) [NeZero p] (ab : ℕ × ℕ) : Finset (ZMod p)ˣ := by
  classical
  exact Finset.univ.filter fun h ↦
    (h : ZMod p) * (j : ZMod p) + (ab.1 : ZMod p) = 0 ∧
    (h : ZMod p) * (l : ZMod p) + (ab.2 : ZMod p) = 0

/-- Fixed-label equations imply the corresponding underlying pair-lattice
condition. -/
theorem fixedLabelPairMultiplierSet_implies_condition
    {p j l : ℕ} [NeZero p] {ab : ℕ × ℕ} {h : (ZMod p)ˣ}
    (hh : h ∈ fixedLabelPairMultiplierSet p j l ab) :
    localUnderlyingPairCondition p j l ab := by
  classical
  have heq := (Finset.mem_filter.mp hh).2
  have cancel_unit (x : ZMod p) (hx : (h : ZMod p) * x = 0) : x = 0 := by
    calc
      x = (↑(h⁻¹) : ZMod p) * ((h : ZMod p) * x) := by simp
      _ = 0 := by rw [hx, mul_zero]
  by_cases ha0 : ab.1 = 0
  · by_cases hb0 : ab.2 = 0
    · simp only [localUnderlyingPairCondition, ha0, hb0, and_self, if_true]
      constructor
      · apply cancel_unit
        simpa [ha0] using heq.1
      · apply cancel_unit
        simpa [hb0] using heq.2
    · simp only [localUnderlyingPairCondition, ha0, hb0, and_false,
        if_false, if_true]
      apply cancel_unit
      simpa [ha0] using heq.1
  · by_cases hb0 : ab.2 = 0
    · simp only [localUnderlyingPairCondition, ha0, hb0, false_and,
        if_false, if_true]
      apply cancel_unit
      simpa [hb0] using heq.2
    · simp only [localUnderlyingPairCondition, ha0, hb0, false_and,
        if_false]
      have hj : (h : ZMod p) * (j : ZMod p) = -(ab.1 : ZMod p) :=
        eq_neg_of_add_eq_zero_left heq.1
      have hl : (h : ZMod p) * (l : ZMod p) = -(ab.2 : ZMod p) :=
        eq_neg_of_add_eq_zero_left heq.2
      calc
        (ab.1 : ZMod p) * (l : ZMod p) =
            -((h : ZMod p) * (j : ZMod p)) * (l : ZMod p) := by rw [hj]; ring
        _ = -((h : ZMod p) * (l : ZMod p)) * (j : ZMod p) := by ring
        _ = (ab.2 : ZMod p) * (j : ZMod p) := by rw [hl]; ring

/-- At nonzero labels, at most one unit multiplier realizes both fixed-label
equations. -/
theorem card_fixedLabelPairMultiplierSet_le_one
    {p K j l : ℕ} [NeZero p] (hp : p.Prime) {ab : ℕ × ℕ}
    (hab : ab ∈ allLabelPairs K) (hKp : K < p) (hab0 : ab ≠ (0, 0)) :
    (fixedLabelPairMultiplierSet p j l ab).card ≤ 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  rw [Finset.card_le_one]
  intro h₁ hh₁ h₂ hh₂
  have heq₁ := (Finset.mem_filter.mp hh₁).2
  have heq₂ := (Finset.mem_filter.mp hh₂).2
  have habBounds := Finset.mem_product.mp hab
  have haK := Finset.mem_range.mp habBounds.1
  have hbK := Finset.mem_range.mp habBounds.2
  apply Units.ext
  by_cases ha0 : ab.1 = 0
  · have hb0 : ab.2 ≠ 0 := by
      intro hb0
      exact hab0 (Prod.ext ha0 hb0)
    have hbpos : 0 < ab.2 := Nat.pos_of_ne_zero hb0
    have hbmod : (ab.2 : ZMod p) ≠ 0 :=
      natCast_zmod_ne_zero_of_pos_of_lt hbpos (hbK.trans hKp)
    have hl0 : (l : ZMod p) ≠ 0 := by
      intro hl0
      have : (ab.2 : ZMod p) = 0 := by simpa [hl0] using heq₁.2
      exact hbmod this
    apply mul_right_cancel₀ hl0
    have e₁ : (h₁ : ZMod p) * (l : ZMod p) = -(ab.2 : ZMod p) :=
      eq_neg_of_add_eq_zero_left heq₁.2
    have e₂ : (h₂ : ZMod p) * (l : ZMod p) = -(ab.2 : ZMod p) :=
      eq_neg_of_add_eq_zero_left heq₂.2
    exact e₁.trans e₂.symm
  · have hapos : 0 < ab.1 := Nat.pos_of_ne_zero ha0
    have hamod : (ab.1 : ZMod p) ≠ 0 :=
      natCast_zmod_ne_zero_of_pos_of_lt hapos (haK.trans hKp)
    have hj0 : (j : ZMod p) ≠ 0 := by
      intro hj0
      have : (ab.1 : ZMod p) = 0 := by simpa [hj0] using heq₁.1
      exact hamod this
    apply mul_right_cancel₀ hj0
    have e₁ : (h₁ : ZMod p) * (j : ZMod p) = -(ab.1 : ZMod p) :=
      eq_neg_of_add_eq_zero_left heq₁.1
    have e₂ : (h₂ : ZMod p) * (j : ZMod p) = -(ab.1 : ZMod p) :=
      eq_neg_of_add_eq_zero_left heq₂.1
    exact e₁.trans e₂.symm

/-- A fixed label pair contributes at most its multiplier weight, and only
when its underlying pair-lattice congruence is satisfied. -/
theorem card_fixedLabelPairMultiplierSet_le_weight_indicator
    {p K j l : ℕ} [NeZero p] (hp : p.Prime) {ab : ℕ × ℕ}
    (hab : ab ∈ allLabelPairs K) (hKp : K < p) :
    (fixedLabelPairMultiplierSet p j l ab).card ≤
      pairMultiplierLocalWeight p ab *
        localUnderlyingPairIndicator p j l ab := by
  classical
  by_cases hcond : localUnderlyingPairCondition p j l ab
  · simp only [localUnderlyingPairIndicator, hcond, if_true, mul_one]
    by_cases hab0 : ab = (0, 0)
    · unfold pairMultiplierLocalWeight
      rw [if_pos hab0]
      calc
        (fixedLabelPairMultiplierSet p j l ab).card ≤
            (Finset.univ : Finset (ZMod p)ˣ).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = p - 1 := by
          rw [Finset.card_univ, ZMod.card_units_eq_totient,
            Nat.totient_prime hp]
    · simpa [pairMultiplierLocalWeight, hab0] using
        card_fixedLabelPairMultiplierSet_le_one hp hab hKp hab0
  · simp only [localUnderlyingPairIndicator, hcond, if_false, mul_zero]
    have hzero : (fixedLabelPairMultiplierSet p j l ab).card = 0 := by
      by_contra hne
      have hnonempty : (fixedLabelPairMultiplierSet p j l ab).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨h, hh⟩ := hnonempty
      exact hcond (fixedLabelPairMultiplierSet_implies_condition hh)
    omega

/-- Local unit multipliers hitting the block at both times. -/
noncomputable def localBlockDoubleHitSet
    (p K j l : ℕ) [NeZero p] : Finset (ZMod p)ˣ := by
  classical
  exact (localBlockHitSet p K j).filter (fun h ↦ localBlockHit p K l h)

/-- Membership in the local double-hit set. -/
theorem mem_localBlockDoubleHitSet_iff
    {p K j l : ℕ} [NeZero p] {h : (ZMod p)ˣ} :
    h ∈ localBlockDoubleHitSet p K j l ↔
      localBlockHit p K j h ∧ localBlockHit p K l h := by
  classical
  simp [localBlockDoubleHitSet, localBlockHitSet]

/-- Every double hit is covered by some fixed pair of root labels. -/
theorem localBlockDoubleHitSet_subset_labelUnion
    (p K j l : ℕ) [NeZero p] :
    localBlockDoubleHitSet p K j l ⊆
      (allLabelPairs K).biUnion
        (fixedLabelPairMultiplierSet p j l) := by
  classical
  intro h hh
  have hh' : h ∈ (localBlockHitSet p K j).filter
      (fun h ↦ localBlockHit p K l h) := by
    simpa [localBlockDoubleHitSet] using hh
  have hh' := Finset.mem_filter.mp hh'
  have hjhit := (Finset.mem_filter.mp hh'.1).2
  obtain ⟨A, hAK, hAj⟩ := hjhit
  obtain ⟨B, hBK, hBl⟩ := hh'.2
  apply Finset.mem_biUnion.mpr
  refine ⟨(A, B), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨hAK, hBK⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAj, hBl⟩

/-- The local double-hit count is bounded by the weighted sum of underlying
label-pair congruence indicators. -/
theorem card_localBlockDoubleHitSet_le_label_sum
    {p K j l : ℕ} [NeZero p] (hp : p.Prime) (hKp : K < p) :
    (localBlockDoubleHitSet p K j l).card ≤
      ∑ ab ∈ allLabelPairs K,
        pairMultiplierLocalWeight p ab *
          localUnderlyingPairIndicator p j l ab := by
  classical
  calc
    (localBlockDoubleHitSet p K j l).card ≤
        ((allLabelPairs K).biUnion
          (fixedLabelPairMultiplierSet p j l)).card :=
      Finset.card_le_card (localBlockDoubleHitSet_subset_labelUnion p K j l)
    _ ≤ ∑ ab ∈ allLabelPairs K,
        (fixedLabelPairMultiplierSet p j l ab).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ ab ∈ allLabelPairs K,
        pairMultiplierLocalWeight p ab *
          localUnderlyingPairIndicator p j l ab := by
      apply Finset.sum_le_sum
      intro ab hab
      exact card_fixedLabelPairMultiplierSet_le_weight_indicator hp hab hKp

/-- Membership of a positive integer pair in a pair-state lattice is exactly
the conjunction of its local underlying label congruences. -/
theorem natPair_mem_pairStateLattice_iff
    (P : Finset ℕ) (f : ∀ _p : ↥P, ℕ × ℕ) (j l : ℕ) :
    ![(j : ℤ), (l : ℤ)] ∈ pairStateLattice P f ↔
      ∀ p : ↥P, localUnderlyingPairCondition p.val j l (f p) := by
  classical
  let F := pairStateZeroPrimes P f
  let a := globalLabelFirst P f
  let b := globalLabelSecond P f
  let hFP : F ⊆ P := Finset.filter_subset _ _
  constructor
  · intro hx p
    have hker : globalForcedPairEquationLinear P F a b hFP
        ![(j : ℤ), (l : ℤ)] = 0 := by
      exact LinearMap.mem_ker.mp hx
    have hfirst := congrArg
      (fun y : ForcedPairEquationSpace P F ↦ y.1 p) hker
    change (if p.val ∈ F then ((j : ℤ) : ZMod p.val)
      else if a p.val = 0 then ((j : ℤ) : ZMod p.val)
      else if b p.val = 0 then ((l : ℤ) : ZMod p.val)
      else (a p.val : ZMod p.val) * ((l : ℤ) : ZMod p.val) -
        (b p.val : ZMod p.val) * ((j : ℤ) : ZMod p.val)) = 0 at hfirst
    simp only [Int.cast_natCast] at hfirst
    by_cases hz : f p = (0, 0)
    · have hpF : p.val ∈ F := by
        dsimp [F]
        exact (mem_pairStateZeroPrimes_iff P f p.property).mpr hz
      let pf : {r // r ∈ F} := ⟨p.val, hpF⟩
      have hsecond := congrArg
        (fun y : ForcedPairEquationSpace P F ↦ y.2 pf) hker
      change ((l : ℤ) : ZMod p.val) = 0 at hsecond
      simp only [Int.cast_natCast] at hsecond
      have ha0 : (f p).1 = 0 := congrArg Prod.fst hz
      have hb0 : (f p).2 = 0 := congrArg Prod.snd hz
      have hj0 : (j : ZMod p.val) = 0 := by
        simpa [hpF] using hfirst
      simpa [localUnderlyingPairCondition, ha0, hb0] using
        And.intro hj0 hsecond
    · have hpF : p.val ∉ F := by
        intro hp
        exact hz ((mem_pairStateZeroPrimes_iff P f p.property).mp hp)
      have ha : a p.val = (f p).1 := globalLabelFirst_at P f p.property
      have hb : b p.val = (f p).2 := globalLabelSecond_at P f p.property
      rw [if_neg hpF, ha, hb] at hfirst
      by_cases ha0 : (f p).1 = 0
      · have hb0 : (f p).2 ≠ 0 := by
          intro hb0
          exact hz (Prod.ext ha0 hb0)
        simpa [localUnderlyingPairCondition, ha0, hb0] using hfirst
      · by_cases hb0 : (f p).2 = 0
        · simpa [localUnderlyingPairCondition, ha0, hb0] using hfirst
        · simp only [ha0, hb0, if_false] at hfirst
          have hrel : (f p).1 * (l : ZMod p.val) =
              (f p).2 * (j : ZMod p.val) := sub_eq_zero.mp hfirst
          simpa [localUnderlyingPairCondition, ha0, hb0] using hrel
  · intro hall
    apply LinearMap.mem_ker.mpr
    change globalForcedPairEquationLinear P F a b hFP
      ![(j : ℤ), (l : ℤ)] = 0
    apply Prod.ext
    · funext p
      change (if p.val ∈ F then ((j : ℤ) : ZMod p.val)
        else if a p.val = 0 then ((j : ℤ) : ZMod p.val)
        else if b p.val = 0 then ((l : ℤ) : ZMod p.val)
        else (a p.val : ZMod p.val) * ((l : ℤ) : ZMod p.val) -
          (b p.val : ZMod p.val) * ((j : ℤ) : ZMod p.val)) = 0
      simp only [Int.cast_natCast]
      have hc := hall p
      by_cases hz : f p = (0, 0)
      · have hpF : p.val ∈ F := by
          dsimp [F]
          exact (mem_pairStateZeroPrimes_iff P f p.property).mpr hz
        have ha0 : (f p).1 = 0 := congrArg Prod.fst hz
        have hb0 : (f p).2 = 0 := congrArg Prod.snd hz
        have hc' : (j : ZMod p.val) = 0 ∧ (l : ZMod p.val) = 0 := by
          simpa [localUnderlyingPairCondition, ha0, hb0] using hc
        simp [hpF, hc'.1]
      · have hpF : p.val ∉ F := by
          intro hp
          exact hz ((mem_pairStateZeroPrimes_iff P f p.property).mp hp)
        have ha : a p.val = (f p).1 := globalLabelFirst_at P f p.property
        have hb : b p.val = (f p).2 := globalLabelSecond_at P f p.property
        rw [if_neg hpF, ha, hb]
        by_cases ha0 : (f p).1 = 0
        · have hb0 : (f p).2 ≠ 0 := by
            intro hb0
            exact hz (Prod.ext ha0 hb0)
          have hc' : (j : ZMod p.val) = 0 := by
            simpa [localUnderlyingPairCondition, ha0, hb0] using hc
          simp [ha0, hc']
        · by_cases hb0 : (f p).2 = 0
          · have hc' : (l : ZMod p.val) = 0 := by
              simpa [localUnderlyingPairCondition, ha0, hb0] using hc
            simp [ha0, hb0, hc']
          · have hc' : (f p).1 * (l : ZMod p.val) =
                (f p).2 * (j : ZMod p.val) := by
              simpa [localUnderlyingPairCondition, ha0, hb0] using hc
            simp [ha0, hb0, hc']
    · funext p
      change ((l : ℤ) : ZMod p.val) = 0
      simp only [Int.cast_natCast]
      let pp : ↥P := forcedPrimeIncl hFP p
      have hpF : pp.val ∈ F := p.property
      have hz : f pp = (0, 0) :=
        (mem_pairStateZeroPrimes_iff P f pp.property).mp hpF
      have ha0 : (f pp).1 = 0 := congrArg Prod.fst hz
      have hb0 : (f pp).2 = 0 := congrArg Prod.snd hz
      have hc := hall pp
      have hc' : (j : ZMod pp.val) = 0 ∧ (l : ZMod pp.val) = 0 := by
        simpa [localUnderlyingPairCondition, ha0, hb0] using hc
      change (l : ZMod p.val) = 0
      exact hc'.2

/-- The product of local congruence indicators is the global pair-state
lattice-membership indicator. -/
theorem prod_localUnderlyingPairIndicator_eq_latticeIndicator
    (P : Finset ℕ) (f : ∀ _p : ↥P, ℕ × ℕ) (j l : ℕ) :
    (∏ p : ↥P,
      localUnderlyingPairIndicator p.val j l (f p)) =
      latticeMembershipIndicator (pairStateLattice P f)
        ![(j : ℤ), (l : ℤ)] := by
  classical
  by_cases hx : ![(j : ℤ), (l : ℤ)] ∈ pairStateLattice P f
  · have hall := (natPair_mem_pairStateLattice_iff P f j l).mp hx
    unfold latticeMembershipIndicator
    rw [if_pos hx]
    apply Finset.prod_eq_one
    intro p hp
    simp [localUnderlyingPairIndicator, hall p]
  · have hnotall : ¬ ∀ p : ↥P,
        localUnderlyingPairCondition p.val j l (f p) := by
      intro hall
      exact hx ((natPair_mem_pairStateLattice_iff P f j l).mpr hall)
    push Not at hnotall
    obtain ⟨p, hp⟩ := hnotall
    unfold latticeMembershipIndicator
    rw [if_neg hx]
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    simp [localUnderlyingPairIndicator, hp]

/-- Product of the one-prime double-hit sets. -/
noncomputable def rootBoxGlobalDoubleHitSet
    (P : Finset ℕ) (K j l : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Finset (RootBoxMultiplierTuple P) := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  exact Fintype.piFinset (fun p : ↥P ↦
    @localBlockDoubleHitSet p.val K j l
      ⟨(hprime p.val p.property).ne_zero⟩)

/-- Membership in the global double-hit product is coordinatewise. -/
theorem mem_rootBoxGlobalDoubleHitSet_iff
    (P : Finset ℕ) (K j l : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (h : RootBoxMultiplierTuple P) :
    h ∈ rootBoxGlobalDoubleHitSet P K j l hprime ↔
      ∀ p : ↥P, h p ∈ @localBlockDoubleHitSet p.val K j l
        ⟨(hprime p.val p.property).ne_zero⟩ := by
  classical
  unfold rootBoxGlobalDoubleHitSet
  rw [Fintype.mem_piFinset]

/-- Filtering the full tuple universe by two global hit events gives exactly
the independent product of the local double-hit sets. -/
theorem filter_rootBoxMultiplierUniverse_doubleHit_eq
    (P : Finset ℕ) (K j l : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (rootBoxMultiplierUniverse P hprime).filter (fun h ↦
      h ∈ rootBoxGlobalHitSet P K j hprime ∧
      h ∈ rootBoxGlobalHitSet P K l hprime) =
      rootBoxGlobalDoubleHitSet P K j l hprime := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  ext h
  constructor
  · intro hh
    have hh' := (Finset.mem_filter.mp hh).2
    have hj := (mem_rootBoxGlobalHitSet_iff P K j hprime h).mp hh'.1
    have hl := (mem_rootBoxGlobalHitSet_iff P K l hprime h).mp hh'.2
    apply (mem_rootBoxGlobalDoubleHitSet_iff P K j l hprime h).mpr
    intro p
    exact mem_localBlockDoubleHitSet_iff.mpr ⟨hj p, hl p⟩
  · intro hh
    have hlocal : ∀ p : ↥P,
        h p ∈ @localBlockDoubleHitSet p.val K j l
          ⟨(hprime p.val p.property).ne_zero⟩ :=
      (mem_rootBoxGlobalDoubleHitSet_iff P K j l hprime h).mp hh
    apply Finset.mem_filter.mpr
    constructor
    · unfold rootBoxMultiplierUniverse
      apply Fintype.mem_piFinset.mpr
      intro p
      exact Finset.mem_univ _
    · constructor
      · apply (mem_rootBoxGlobalHitSet_iff P K j hprime h).mpr
        intro p
        exact (mem_localBlockDoubleHitSet_iff.mp (hlocal p)).1
      · apply (mem_rootBoxGlobalHitSet_iff P K l hprime h).mpr
        intro p
        exact (mem_localBlockDoubleHitSet_iff.mp (hlocal p)).2

/-- The global double-hit set cardinality factors into its local
cardinalities. -/
theorem card_rootBoxGlobalDoubleHitSet
    (P : Finset ℕ) (K j l : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (rootBoxGlobalDoubleHitSet P K j l hprime).card =
      ∏ p : ↥P, (@localBlockDoubleHitSet p.val K j l
        ⟨(hprime p.val p.property).ne_zero⟩).card := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  unfold rootBoxGlobalDoubleHitSet
  exact Fintype.card_piFinset _

/-- For each pair of times, the number of multiplier tuples hitting at both
is bounded by the weighted count of the corresponding pair-state lattices. -/
theorem card_rootBox_doubleHit_le_pairStateIndicators
    (P : Finset ℕ) (K j l : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) :
    ((rootBoxMultiplierUniverse P hprime).filter (fun h ↦
      h ∈ rootBoxGlobalHitSet P K j hprime ∧
      h ∈ rootBoxGlobalHitSet P K l hprime)).card ≤
      ∑ f ∈ globalLabelPairs P K,
        pairMultiplierGlobalWeight P f *
          latticeMembershipIndicator (pairStateLattice P f)
            ![(j : ℤ), (l : ℤ)] := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  rw [filter_rootBoxMultiplierUniverse_doubleHit_eq,
    card_rootBoxGlobalDoubleHitSet]
  calc
    (∏ p : ↥P, (@localBlockDoubleHitSet p.val K j l
      ⟨(hprime p.val p.property).ne_zero⟩).card) ≤
        ∏ p : ↥P, ∑ ab ∈ allLabelPairs K,
          pairMultiplierLocalWeight p.val ab *
            localUnderlyingPairIndicator p.val j l ab := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        exact card_localBlockDoubleHitSet_le_label_sum
          (hprime p.val p.property) (hKp p.val p.property)
    _ = ∑ f ∈ globalLabelPairs P K,
        ∏ p : ↥P,
          (pairMultiplierLocalWeight p.val (f p) *
            localUnderlyingPairIndicator p.val j l (f p)) := by
      unfold globalLabelPairs
      exact Finset.prod_univ_sum
        (fun _p : ↥P ↦ allLabelPairs K)
        (fun p ab ↦ pairMultiplierLocalWeight p.val ab *
          localUnderlyingPairIndicator p.val j l ab)
    _ = ∑ f ∈ globalLabelPairs P K,
        pairMultiplierGlobalWeight P f *
          latticeMembershipIndicator (pairStateLattice P f)
            ![(j : ℤ), (l : ℤ)] := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.prod_mul_distrib,
        prod_localUnderlyingPairIndicator_eq_latticeIndicator]
      rfl

/-- Summing the pointwise double-hit bound gives a natural-valued upper bound
for the actual tuple second moment by all positive pair-state lattice points. -/
theorem rootBoxTupleSecondMoment_le_pairLatticeSumNat
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) :
    rootBoxTupleSecondMoment P K Y hprime ≤
      ∑ f ∈ globalLabelPairs P K,
        pairMultiplierGlobalWeight P f *
          (latticePositiveSquare (pairStateLattice P f) Y).card := by
  classical
  rw [rootBoxTupleSecondMoment_eq_pairIncidence]
  unfold rootBoxTuplePairIncidence
  calc
    (∑ j ∈ Icc 1 Y, ∑ l ∈ Icc 1 Y,
      ((rootBoxMultiplierUniverse P hprime).filter (fun h ↦
        h ∈ rootBoxGlobalHitSet P K j hprime ∧
        h ∈ rootBoxGlobalHitSet P K l hprime)).card) ≤
      ∑ j ∈ Icc 1 Y, ∑ l ∈ Icc 1 Y,
        ∑ f ∈ globalLabelPairs P K,
          pairMultiplierGlobalWeight P f *
            latticeMembershipIndicator (pairStateLattice P f)
              ![(j : ℤ), (l : ℤ)] := by
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro l hl
        exact card_rootBox_doubleHit_le_pairStateIndicators
          P K j l hprime hKp
    _ = ∑ j ∈ Icc 1 Y, ∑ f ∈ globalLabelPairs P K,
        ∑ l ∈ Icc 1 Y,
          pairMultiplierGlobalWeight P f *
            latticeMembershipIndicator (pairStateLattice P f)
              ![(j : ℤ), (l : ℤ)] := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _ = ∑ f ∈ globalLabelPairs P K, ∑ j ∈ Icc 1 Y,
        ∑ l ∈ Icc 1 Y,
          pairMultiplierGlobalWeight P f *
            latticeMembershipIndicator (pairStateLattice P f)
              ![(j : ℤ), (l : ℤ)] := by
      rw [Finset.sum_comm]
    _ = ∑ f ∈ globalLabelPairs P K,
        pairMultiplierGlobalWeight P f *
          (latticePositiveSquare (pairStateLattice P f) Y).card := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [latticePositiveSquare_card_eq_sum_indicator,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]

/-- Real form of the actual-to-origin-ignored pair-lattice comparison. -/
theorem rootBoxTupleSecondMoment_le_pairLatticeWeightedSquareSum
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) :
    (rootBoxTupleSecondMoment P K Y hprime : ℝ) ≤
      pairLatticeWeightedSquareSum P K Y := by
  have hnat := rootBoxTupleSecondMoment_le_pairLatticeSumNat
    P K Y hprime hKp
  unfold pairLatticeWeightedSquareSum
  exact_mod_cast hnat

/-- Complete explicit upper bound for the normalized actual CRT root-box
second moment. -/
theorem normalized_rootBoxTupleSecondMoment_le
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p) :
    (rootBoxTupleSecondMoment P K Y hprime : ℝ) /
        (primeUnitCount P : ℝ) ≤
      (Y : ℝ) ^ 2 *
        ((((K * K) ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) ^ 2 *
          ∏ p ∈ P,
            (1 + ((K * K - 1 : ℕ) : ℝ) /
              (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))) +
      40 * (K * K - 1 : ℕ) *
        ((Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) *
          ∏ p ∈ P,
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1)))) +
      80 * (K : ℝ) * (Y : ℝ) *
        ((1 / (primeProduct P : ℝ)) *
          ∏ _p ∈ P,
            (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ))) +
      44 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have hp2 := (hprime p hp).two_le
        omega)
  have hbridge := rootBoxTupleSecondMoment_le_pairLatticeWeightedSquareSum
    P K Y hprime hKp
  have hdiv : (rootBoxTupleSecondMoment P K Y hprime : ℝ) /
        (primeUnitCount P : ℝ) ≤
      pairLatticeWeightedSquareSum P K Y /
        (primeUnitCount P : ℝ) :=
    (div_le_div_iff_of_pos_right hphi).mpr hbridge
  exact hdiv.trans (normalized_pairLatticeWeightedSquareSum_le
    P K Y Z hK hZ hprime hKp hK2p hlarge hZp hZ2p)

end OpenProofs.Lib.P394Imported
end

/- Source unit: RootBoxVariance.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RootBoxVariance.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Variance and no-hit bounds for actual CRT root boxes
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

variable {α β : Type*}

/-- First-moment double counting for a finite incidence relation. -/
theorem sum_hitCount_eq_singleCount [DecidableEq α] [DecidableEq β]
    (H : Finset α) (T : Finset β) (hit : α → β → Prop)
    [DecidableRel hit] :
    (∑ h ∈ H, (T.filter (hit h)).card) =
      ∑ j ∈ T, (H.filter (fun h ↦ hit h j)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

/-- The global one-time hit set lies in the full multiplier universe. -/
theorem rootBoxGlobalHitSet_subset_universe
    (P : Finset ℕ) (K j : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    rootBoxGlobalHitSet P K j hprime ⊆
      rootBoxMultiplierUniverse P hprime := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  intro h hh
  unfold rootBoxMultiplierUniverse
  apply Fintype.mem_piFinset.mpr
  intro p
  exact Finset.mem_univ _

/-- Filtering the universe by one global hit recovers the global hit set. -/
theorem filter_rootBoxMultiplierUniverse_hit_eq
    (P : Finset ℕ) (K j : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (rootBoxMultiplierUniverse P hprime).filter (fun h ↦
      h ∈ rootBoxGlobalHitSet P K j hprime) =
      rootBoxGlobalHitSet P K j hprime := by
  classical
  ext h
  simp only [Finset.mem_filter]
  constructor
  · exact fun hh ↦ hh.2
  · intro hh
    exact ⟨rootBoxGlobalHitSet_subset_universe P K j hprime hh, hh⟩

/-- The actual global one-time hit set has the arithmetic local weight. -/
theorem card_rootBoxGlobalHitSet_eq_weight
    (P : Finset ℕ) (K j : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hK : 1 ≤ K) (hKp : ∀ p ∈ P, K < p) :
    (rootBoxGlobalHitSet P K j hprime).card =
      rootBoxLocalWeight P K j := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  unfold rootBoxGlobalHitSet
  rw [Fintype.card_piFinset]
  calc
    (∏ p : ↥P, (localBlockHitSet p.val K j).card) =
        ∏ p : ↥P,
          (if p.val ∣ j then p.val - 1 else K - 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact card_localBlockHitSet (hprime p.val p.property) hK
        (hKp p.val p.property)
    _ = rootBoxLocalWeight P K j := by
      unfold rootBoxLocalWeight
      rw [← Finset.attach_eq_univ]
      simpa using Finset.prod_attach P
        (fun p ↦ if p ∣ j then p - 1 else K - 1)

/-- Summing the actual hit number over multiplier tuples gives exactly the
arithmetic first moment. -/
theorem sum_rootBoxTupleHitNumber_eq_firstMoment
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hK : 1 ≤ K) (hKp : ∀ p ∈ P, K < p) :
    (∑ h ∈ rootBoxMultiplierUniverse P hprime,
      rootBoxTupleHitNumber P K Y hprime h) =
      rootBoxFirstMoment P K Y := by
  unfold rootBoxTupleHitNumber rootBoxFirstMoment
  calc
    (∑ h ∈ rootBoxMultiplierUniverse P hprime,
      ((Icc 1 Y).filter (fun j ↦
        h ∈ rootBoxGlobalHitSet P K j hprime)).card) =
      ∑ j ∈ Icc 1 Y,
        ((rootBoxMultiplierUniverse P hprime).filter (fun h ↦
          h ∈ rootBoxGlobalHitSet P K j hprime)).card :=
      sum_hitCount_eq_singleCount
        (rootBoxMultiplierUniverse P hprime) (Icc 1 Y)
        (fun h j ↦ h ∈ rootBoxGlobalHitSet P K j hprime)
    _ = ∑ j ∈ Icc 1 Y,
        (rootBoxGlobalHitSet P K j hprime).card := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [filter_rootBoxMultiplierUniverse_hit_eq]
    _ = ∑ j ∈ Icc 1 Y, rootBoxLocalWeight P K j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact card_rootBoxGlobalHitSet_eq_weight P K j hprime hK hKp

/-- Main continuous first-moment parameter `K^|P| Y / ∏P`. -/
noncomputable def rootBoxMainParameter
    (P : Finset ℕ) (K Y : ℕ) : ℝ :=
  (K ^ P.card : ℝ) * (Y : ℝ) / (primeProduct P : ℝ)

/-- Corrected-area Euler factor from the origin-ignored pair count. -/
noncomputable def rootBoxAreaCorrection
    (P : Finset ℕ) (K : ℕ) : ℝ :=
  ∏ p ∈ P,
    (1 + ((K * K - 1 : ℕ) : ℝ) /
      (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))

/-- Rational-boundary Euler correction. -/
noncomputable def rootBoxRationalCorrection
    (P : Finset ℕ) (K : ℕ) : ℝ :=
  ∏ p ∈ P,
    (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
      ((K : ℝ) * ((p : ℝ) - 1)))

/-- Non-rational-boundary Euler correction at root scale `Z`. -/
noncomputable def rootBoxNonrationalCorrection
    (P : Finset ℕ) (K Z : ℕ) : ℝ :=
  ∏ _p ∈ P,
    (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ))

/-- Additive-constant Euler correction at root scale `Z`. -/
noncomputable def rootBoxConstantCorrection
    (P : Finset ℕ) (K Z : ℕ) : ℝ :=
  ∏ _p ∈ P,
    (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
      ((Z * Z : ℕ) : ℝ))

/-- F-065 rewritten in terms of the four named correction factors. -/
theorem normalized_rootBoxTupleSecondMoment_le_corrections
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p) :
    (rootBoxTupleSecondMoment P K Y hprime : ℝ) /
        (primeUnitCount P : ℝ) ≤
      (rootBoxMainParameter P K Y) ^ 2 *
        rootBoxAreaCorrection P K +
      40 * (K * K - 1 : ℕ) * rootBoxMainParameter P K Y *
        rootBoxRationalCorrection P K +
      80 * (K : ℝ) * ((Y : ℝ) / (primeProduct P : ℝ)) *
        rootBoxNonrationalCorrection P K Z +
      44 * rootBoxConstantCorrection P K Z := by
  have h := normalized_rootBoxTupleSecondMoment_le P K Y Z hK hZ
    hprime hKp hK2p hlarge hZp hZ2p
  unfold rootBoxMainParameter rootBoxAreaCorrection
    rootBoxRationalCorrection rootBoxNonrationalCorrection
    rootBoxConstantCorrection
  convert h using 1 <;> push_cast <;> ring

/-- If the area correction is within `1/R` and all three boundary corrections
are at most two, the normalized second moment has a simple variance-ready
bound. -/
theorem normalized_rootBoxTupleSecondMoment_le_simple
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (harea : rootBoxAreaCorrection P K ≤
      1 + 1 / ((K ^ P.card : ℕ) : ℝ))
    (hrat : rootBoxRationalCorrection P K ≤ 2)
    (hnon : rootBoxNonrationalCorrection P K Z ≤ 2)
    (hconst : rootBoxConstantCorrection P K Z ≤ 2) :
    (rootBoxTupleSecondMoment P K Y hprime : ℝ) /
        (primeUnitCount P : ℝ) ≤
      (rootBoxMainParameter P K Y) ^ 2 *
        (1 + 1 / ((K ^ P.card : ℕ) : ℝ)) +
      ((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) + 160 * (K : ℝ)) *
        rootBoxMainParameter P K Y + 88 := by
  have hraw := normalized_rootBoxTupleSecondMoment_le_corrections
    P K Y Z hK hZ hprime hKp hK2p hlarge hZp hZ2p
  have hq : (0 : ℝ) < primeProduct P := by
    exact_mod_cast (show 0 < primeProduct P by
      unfold primeProduct
      exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos)
  have hRnat : 1 ≤ K ^ P.card := by
    have : 0 < K ^ P.card := pow_pos (by omega) _
    omega
  have hR : (1 : ℝ) ≤ ((K ^ P.card : ℕ) : ℝ) := by
    exact_mod_cast hRnat
  have hyq : (Y : ℝ) / (primeProduct P : ℝ) ≤
      rootBoxMainParameter P K Y := by
    unfold rootBoxMainParameter
    have hyq0 : (0 : ℝ) ≤ (Y : ℝ) / (primeProduct P : ℝ) := by positivity
    rw [show (K : ℝ) ^ P.card * (Y : ℝ) / (primeProduct P : ℝ) =
        ((K ^ P.card : ℕ) : ℝ) *
          ((Y : ℝ) / (primeProduct P : ℝ)) by
      push_cast
      ring]
    nlinarith
  have hmu0 : 0 ≤ rootBoxMainParameter P K Y := by
    unfold rootBoxMainParameter
    positivity
  have hnon0 : 0 ≤ rootBoxNonrationalCorrection P K Z := by
    unfold rootBoxNonrationalCorrection
    apply Finset.prod_nonneg
    intro p hp
    have hZR : (0 : ℝ) < Z := by exact_mod_cast (Nat.zero_lt_of_lt hZ)
    positivity
  calc
    (rootBoxTupleSecondMoment P K Y hprime : ℝ) /
        (primeUnitCount P : ℝ) ≤
      (rootBoxMainParameter P K Y) ^ 2 *
        rootBoxAreaCorrection P K +
      40 * (K * K - 1 : ℕ) * rootBoxMainParameter P K Y *
        rootBoxRationalCorrection P K +
      80 * (K : ℝ) * ((Y : ℝ) / (primeProduct P : ℝ)) *
        rootBoxNonrationalCorrection P K Z +
      44 * rootBoxConstantCorrection P K Z := hraw
    _ ≤ (rootBoxMainParameter P K Y) ^ 2 *
        (1 + 1 / ((K ^ P.card : ℕ) : ℝ)) +
      40 * (K * K - 1 : ℕ) * rootBoxMainParameter P K Y * 2 +
      80 * (K : ℝ) * rootBoxMainParameter P K Y * 2 +
      44 * 2 := by
      gcongr
    _ = (rootBoxMainParameter P K Y) ^ 2 *
        (1 + 1 / ((K ^ P.card : ℕ) : ℝ)) +
      ((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) + 160 * (K : ℝ)) *
        rootBoxMainParameter P K Y + 88 := by
      push_cast
      ring

/-- Multiplier tuples with no hit through time `Y`. -/
noncomputable def rootBoxTupleNoHitSet
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Finset (RootBoxMultiplierTuple P) := by
  classical
  exact (rootBoxMultiplierUniverse P hprime).filter (fun h ↦
    rootBoxTupleHitNumber P K Y hprime h = 0)

/-- A generic finite Chebyshev estimate centered at an external main term.
The first moment may lie one unit below `mu`. -/
theorem finite_zero_fraction_le_of_moments
    [DecidableEq α] (H : Finset α) (N : α → ℕ)
    (mu delta A B : ℝ)
    (hH : 0 < H.card) (hmu : 0 < mu)
    (hfirst : mu - 1 ≤
      (∑ h ∈ H, (N h : ℝ)) / (H.card : ℝ))
    (hsecond :
      (∑ h ∈ H, ((N h : ℝ) ^ 2)) / (H.card : ℝ) ≤
        mu ^ 2 * (1 + delta) + A * mu + B) :
    (((H.filter (fun h ↦ N h = 0)).card : ℝ) / (H.card : ℝ)) ≤
      delta + (A + 2) / mu + B / mu ^ 2 := by
  classical
  let Z := H.filter (fun h ↦ N h = 0)
  have hZsub : Z ⊆ H := Finset.filter_subset _ _
  have hzeroSquare : (Z.card : ℝ) * mu ^ 2 ≤
      ∑ h ∈ H, ((N h : ℝ) - mu) ^ 2 := by
    calc
      (Z.card : ℝ) * mu ^ 2 =
          ∑ _h ∈ Z, mu ^ 2 := by simp
      _ = ∑ h ∈ Z, ((N h : ℝ) - mu) ^ 2 := by
        apply Finset.sum_congr rfl
        intro h hh
        have hNh : N h = 0 := (Finset.mem_filter.mp hh).2
        rw [hNh]
        norm_num
      _ ≤ ∑ h ∈ H, ((N h : ℝ) - mu) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hZsub
        intro h hh hnot
        positivity
  have hcardR : (0 : ℝ) < H.card := by exact_mod_cast hH
  have hcenterEq :
      (∑ h ∈ H, ((N h : ℝ) - mu) ^ 2) / (H.card : ℝ) =
        (∑ h ∈ H, ((N h : ℝ) ^ 2)) / (H.card : ℝ) -
          2 * mu * ((∑ h ∈ H, (N h : ℝ)) / (H.card : ℝ)) +
          mu ^ 2 := by
    rw [show (∑ h ∈ H, ((N h : ℝ) - mu) ^ 2) =
        (∑ h ∈ H, ((N h : ℝ) ^ 2)) -
          2 * mu * (∑ h ∈ H, (N h : ℝ)) +
          H.card * mu ^ 2 by
      calc
        (∑ h ∈ H, ((N h : ℝ) - mu) ^ 2) =
            ∑ h ∈ H,
              (((N h : ℝ) ^ 2 - 2 * mu * (N h : ℝ)) + mu ^ 2) := by
          apply Finset.sum_congr rfl
          intro h hh
          ring
        _ = (∑ h ∈ H, ((N h : ℝ) ^ 2)) -
            2 * mu * (∑ h ∈ H, (N h : ℝ)) +
            H.card * mu ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul]]
    field_simp
  have hcenter :
      (∑ h ∈ H, ((N h : ℝ) - mu) ^ 2) / (H.card : ℝ) ≤
        mu ^ 2 * delta + (A + 2) * mu + B := by
    rw [hcenterEq]
    have hmupos : 0 ≤ mu := hmu.le
    nlinarith
  have hzeroNorm :
      ((Z.card : ℝ) / (H.card : ℝ)) * mu ^ 2 ≤
        (∑ h ∈ H, ((N h : ℝ) - mu) ^ 2) / (H.card : ℝ) := by
    calc
      ((Z.card : ℝ) / (H.card : ℝ)) * mu ^ 2 =
          ((Z.card : ℝ) * mu ^ 2) / (H.card : ℝ) := by ring
      _ ≤ (∑ h ∈ H, ((N h : ℝ) - mu) ^ 2) / (H.card : ℝ) :=
        (div_le_div_iff_of_pos_right hcardR).mpr hzeroSquare
  have hmain : ((Z.card : ℝ) / (H.card : ℝ)) * mu ^ 2 ≤
      mu ^ 2 * delta + (A + 2) * mu + B := hzeroNorm.trans hcenter
  have hmu0 : mu ≠ 0 := ne_of_gt hmu
  have hid :
      (delta + (A + 2) / mu + B / mu ^ 2) * mu ^ 2 =
        mu ^ 2 * delta + (A + 2) * mu + B := by
    field_simp [hmu0]
  dsimp [Z] at hmain ⊢
  nlinarith [sq_pos_of_pos hmu]

/-- Quantitative no-hit tail obtained from the first and second moments, under
explicit bounds on the four Euler corrections. -/
theorem normalized_rootBoxTupleNoHitSet_le
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hY : 0 < Y)
    (hZ : 1 ≤ Z) (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (harea : rootBoxAreaCorrection P K ≤
      1 + 1 / ((K ^ P.card : ℕ) : ℝ))
    (hrat : rootBoxRationalCorrection P K ≤ 2)
    (hnon : rootBoxNonrationalCorrection P K Z ≤ 2)
    (hconst : rootBoxConstantCorrection P K Z ≤ 2) :
    ((rootBoxTupleNoHitSet P K Y hprime).card : ℝ) /
        (primeUnitCount P : ℝ) ≤
      1 / ((K ^ P.card : ℕ) : ℝ) +
      (((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) + 160 * (K : ℝ)) + 2) /
        rootBoxMainParameter P K Y +
      88 / (rootBoxMainParameter P K Y) ^ 2 := by
  let H := rootBoxMultiplierUniverse P hprime
  let N : RootBoxMultiplierTuple P → ℕ :=
    rootBoxTupleHitNumber P K Y hprime
  let mu := rootBoxMainParameter P K Y
  let delta : ℝ := 1 / ((K ^ P.card : ℕ) : ℝ)
  let A : ℝ := (80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) + 160 * (K : ℝ)
  have hphiNat : 0 < primeUnitCount P := by
    unfold primeUnitCount
    exact Finset.prod_pos fun p hp ↦ by
      have hp2 := (hprime p hp).two_le
      omega
  have hHcard : H.card = primeUnitCount P :=
    card_rootBoxMultiplierUniverse P hprime
  have hH : 0 < H.card := by rw [hHcard]; exact hphiNat
  have hq : (0 : ℝ) < primeProduct P := by
    exact_mod_cast (show 0 < primeProduct P by
      unfold primeProduct
      exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos)
  have hmu : 0 < mu := by
    dsimp [mu, rootBoxMainParameter]
    positivity
  have hsumFirst : (∑ h ∈ H, N h) = rootBoxFirstMoment P K Y := by
    exact sum_rootBoxTupleHitNumber_eq_firstMoment P K Y hprime
      (by omega) hKp
  have hfirst : mu - 1 ≤
      (∑ h ∈ H, (N h : ℝ)) / (H.card : ℝ) := by
    have hfirstRaw := (normalized_rootBoxFirstMoment_bounds P K Y
      (by omega) hprime (fun p hp ↦ (hKp p hp).le)).1
    have hsumFirstR : (∑ h ∈ H, (N h : ℝ)) =
        (rootBoxFirstMoment P K Y : ℝ) := by
      exact_mod_cast hsumFirst
    rw [hHcard, hsumFirstR]
    dsimp [mu, rootBoxMainParameter]
    simpa using hfirstRaw
  have hsumSecond : (∑ h ∈ H, ((N h : ℝ) ^ 2)) =
      (rootBoxTupleSecondMoment P K Y hprime : ℝ) := by
    unfold H N rootBoxTupleSecondMoment
    push_cast
    rfl
  have hsecond :
      (∑ h ∈ H, ((N h : ℝ) ^ 2)) / (H.card : ℝ) ≤
        mu ^ 2 * (1 + delta) + A * mu + 88 := by
    rw [hsumSecond, hHcard]
    exact normalized_rootBoxTupleSecondMoment_le_simple
      P K Y Z hK hZ hprime hKp hK2p hlarge hZp hZ2p
      harea hrat hnon hconst
  have htail := finite_zero_fraction_le_of_moments H N mu delta A 88
    hH hmu hfirst hsecond
  dsimp [rootBoxTupleNoHitSet, H, N, mu, delta, A] at htail ⊢
  rw [hHcard] at htail
  exact htail

end OpenProofs.Lib.P394Imported
end

/- Source unit: EulerProductLinear.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/EulerProductLinear.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Elementary linear bounds for small finite Euler products
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- If every nonnegative local increment is at most `e` and
`2 |S| e ≤ 1`, then the product is bounded by its linear majorant. -/
theorem prod_one_add_le_linear
    {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hg0 : ∀ a ∈ S, 0 ≤ g a)
    (hge : ∀ a ∈ S, g a ≤ e)
    (hsmall : 2 * (S.card : ℝ) * e ≤ 1) :
    ∏ a ∈ S, (1 + g a) ≤ 1 + 2 * (S.card : ℝ) * e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hcard : ((insert a S).card : ℝ) = (S.card : ℝ) + 1 := by
        simp [ha]
      have hsmallS : 2 * (S.card : ℝ) * e ≤ 1 := by
        rw [hcard] at hsmall
        nlinarith
      have ih' := ih (fun x hx ↦ hg0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hge x (Finset.mem_insert_of_mem hx)) hsmallS
      have hga0 := hg0 a (Finset.mem_insert_self a S)
      have hgae := hge a (Finset.mem_insert_self a S)
      have hfac0 : 0 ≤ 1 + g a := by linarith
      have h1e0 : 0 ≤ 1 + e := by linarith
      have hprod0 : 0 ≤ ∏ x ∈ S, (1 + g x) := by
        apply Finset.prod_nonneg
        intro x hx
        have := hg0 x (Finset.mem_insert_of_mem hx)
        linarith
      have hlin0 : 0 ≤ 1 + 2 * (S.card : ℝ) * e := by positivity
      have hcross : 0 ≤ e * (1 - 2 * (S.card : ℝ) * e) := by
        exact mul_nonneg he (by linarith)
      rw [Finset.prod_insert ha, hcard]
      calc
        (1 + g a) * ∏ x ∈ S, (1 + g x) ≤
            (1 + e) * (1 + 2 * (S.card : ℝ) * e) := by
          exact mul_le_mul (by linarith) ih' hprod0 h1e0
        _ ≤ 1 + 2 * ((S.card : ℝ) + 1) * e := by
          nlinarith

/-- Under the same hypothesis the product is at most two. -/
theorem prod_one_add_le_two
    {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hg0 : ∀ a ∈ S, 0 ≤ g a)
    (hge : ∀ a ∈ S, g a ≤ e)
    (hsmall : 2 * (S.card : ℝ) * e ≤ 1) :
    ∏ a ∈ S, (1 + g a) ≤ 2 := by
  have hlin := prod_one_add_le_linear S g e he hg0 hge hsmall
  linarith

/-- A simple minimum-prime condition makes the corrected area product differ
from one by at most `K^{-|P|}`. -/
theorem rootBoxAreaCorrection_le
    (P : Finset ℕ) (K : ℕ) (hK : 1 < K) (hP : 0 < P.card)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsize : ∀ p ∈ P,
      2 * P.card * K ^ P.card ≤ p - 1) :
    rootBoxAreaCorrection P K ≤
      1 + 1 / ((K ^ P.card : ℕ) : ℝ) := by
  let r : ℝ := P.card
  let R : ℝ := (K ^ P.card : ℕ)
  let e : ℝ := 1 / (2 * r * R)
  let g : ℕ → ℝ := fun p ↦
    ((K * K - 1 : ℕ) : ℝ) /
      (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ))
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast hP
  have hR : 0 < R := by
    dsimp [R]
    exact_mod_cast (pow_pos (by omega : 0 < K) P.card)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hg0 : ∀ p ∈ P, 0 ≤ g p := by
    intro p hp
    dsimp [g]
    positivity
  have hge : ∀ p ∈ P, g p ≤ e := by
    intro p hp
    have hp2 := (hprime p hp).two_le
    have hp1pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < p - 1 by omega)
    have hKKpos : (0 : ℝ) < ((K * K : ℕ) : ℝ) := by positivity
    have hden1 : (0 : ℝ) <
        ((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) := mul_pos hKKpos hp1pos
    have hden2 : (0 : ℝ) < 2 * r * R := by positivity
    apply (div_le_div_iff₀ hden1 hden2).mpr
    have hc : ((K * K - 1 : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_le (K * K) 1)
    have hsizeR : 2 * r * R ≤ ((p - 1 : ℕ) : ℝ) := by
      dsimp [r, R]
      exact_mod_cast hsize p hp
    calc
      ((K * K - 1 : ℕ) : ℝ) * (2 * r * R) ≤
          ((K * K : ℕ) : ℝ) * (2 * r * R) :=
        mul_le_mul_of_nonneg_right hc hden2.le
      _ ≤ ((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsizeR hKKpos.le
      _ = 1 * (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) := by ring
  have hsmall : 2 * (P.card : ℝ) * e ≤ 1 := by
    dsimp [e, r]
    have hR1 : (1 : ℝ) ≤ R := by
      dsimp [R]
      exact_mod_cast (show 1 ≤ K ^ P.card by
        have : 0 < K ^ P.card := pow_pos (by omega) _
        omega)
    field_simp
    nlinarith
  have hprod := prod_one_add_le_linear P g e he hg0 hge hsmall
  unfold rootBoxAreaCorrection
  change (∏ p ∈ P, (1 + g p)) ≤ _
  calc
    (∏ p ∈ P, (1 + g p)) ≤ 1 + 2 * (P.card : ℝ) * e := hprod
    _ = 1 + 1 / R := by
      dsimp [e, r]
      field_simp
    _ = 1 + 1 / ((K ^ P.card : ℕ) : ℝ) := by rfl

/-- A minimum-prime condition bounds the rational-boundary Euler correction
by two. -/
theorem rootBoxRationalCorrection_le_two
    (P : Finset ℕ) (K : ℕ) (hK : 1 < K) (hP : 0 < P.card)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsize : ∀ p ∈ P, 4 * P.card * K ≤ p - 1) :
    rootBoxRationalCorrection P K ≤ 2 := by
  let r : ℝ := P.card
  let e : ℝ := 1 / (2 * r)
  let g : ℕ → ℝ := fun p ↦
    (2 * (K * K - 1 : ℕ) : ℝ) /
      ((K : ℝ) * ((p : ℝ) - 1))
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast hP
  have hKR : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hg0 : ∀ p ∈ P, 0 ≤ g p := by
    intro p hp
    dsimp [g]
    have hpR : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    positivity
  have hge : ∀ p ∈ P, g p ≤ e := by
    intro p hp
    have hp1 : 1 ≤ p := (hprime p hp).one_le
    have hp1R : (0 : ℝ) < (p : ℝ) - 1 := by
      have hpSub : 0 < p - 1 := by
        have := (hprime p hp).one_lt
        omega
      have hpSubR : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast hpSub
      norm_num only [Nat.cast_sub hp1, Nat.cast_one] at hpSubR
      exact hpSubR
    have hden1 : (0 : ℝ) < (K : ℝ) * ((p : ℝ) - 1) :=
      mul_pos hKR hp1R
    have hden2 : (0 : ℝ) < 2 * r := by positivity
    apply (div_le_div_iff₀ hden1 hden2).mpr
    have hc : ((K * K - 1 : ℕ) : ℝ) ≤ (K : ℝ) * (K : ℝ) := by
      have hcNat : K * K - 1 ≤ K * K := Nat.sub_le _ _
      exact_mod_cast hcNat
    have hnum : 2 * ((K * K - 1 : ℕ) : ℝ) ≤
        2 * (K : ℝ) * (K : ℝ) := by
      nlinarith
    have hsizeR : 4 * r * (K : ℝ) ≤ (p : ℝ) - 1 := by
      have hs : ((4 * P.card * K : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsize p hp
      rw [Nat.cast_sub hp1] at hs
      norm_num only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hs
      simpa [r] using hs
    calc
      (2 * ((K * K - 1 : ℕ) : ℝ)) * (2 * r) ≤
          (2 * (K : ℝ) * (K : ℝ)) * (2 * r) :=
        mul_le_mul_of_nonneg_right hnum hden2.le
      _ = (K : ℝ) * (4 * r * (K : ℝ)) := by ring
      _ ≤ (K : ℝ) * ((p : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hsizeR hKR.le
      _ = 1 * ((K : ℝ) * ((p : ℝ) - 1)) := by ring
  have hsmall : 2 * (P.card : ℝ) * e ≤ 1 := by
    dsimp [e, r]
    field_simp
    norm_num
  have hprod := prod_one_add_le_two P g e he hg0 hge hsmall
  unfold rootBoxRationalCorrection
  exact hprod

/-- Choosing `Z` linearly larger than the number of primes and `K²` bounds
the non-rational correction by two. -/
theorem rootBoxNonrationalCorrection_le_two
    (P : Finset ℕ) (K Z : ℕ) (hP : 0 < P.card) (hZ : 1 ≤ Z)
    (hZsize : 8 * P.card * (K * K - 1) ≤ Z) :
    rootBoxNonrationalCorrection P K Z ≤ 2 := by
  let r : ℝ := P.card
  let e : ℝ := 1 / (2 * r)
  let g : ℕ → ℝ := fun _p ↦
    4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ)
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast hP
  have hZR : (0 : ℝ) < Z := by exact_mod_cast (Nat.zero_lt_of_lt hZ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hg0 : ∀ p ∈ P, 0 ≤ g p := by
    intro p hp
    dsimp [g]
    positivity
  have hge : ∀ p ∈ P, g p ≤ e := by
    intro p hp
    have hden2 : (0 : ℝ) < 2 * r := by positivity
    apply (div_le_div_iff₀ hZR hden2).mpr
    have hs : ((8 * P.card * (K * K - 1) : ℕ) : ℝ) ≤ (Z : ℝ) := by
      exact_mod_cast hZsize
    dsimp [r]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hs ⊢
    nlinarith
  have hsmall : 2 * (P.card : ℝ) * e ≤ 1 := by
    dsimp [e, r]
    field_simp
    norm_num
  have hprod := prod_one_add_le_two P g e he hg0 hge hsmall
  unfold rootBoxNonrationalCorrection
  exact hprod

/-- The same choice of `Z` also bounds the additive-constant correction by
two. -/
theorem rootBoxConstantCorrection_le_two
    (P : Finset ℕ) (K Z : ℕ) (hP : 0 < P.card) (hZ : 1 ≤ Z)
    (hZsize : 8 * P.card * (K * K - 1) ≤ Z) :
    rootBoxConstantCorrection P K Z ≤ 2 := by
  let r : ℝ := P.card
  let e : ℝ := 1 / (2 * r)
  let g : ℕ → ℝ := fun _p ↦
    4 * ((K * K - 1 : ℕ) : ℝ) / ((Z * Z : ℕ) : ℝ)
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast hP
  have hZZnat : 0 < Z * Z := Nat.mul_pos
    (Nat.zero_lt_of_lt hZ) (Nat.zero_lt_of_lt hZ)
  have hZZR : (0 : ℝ) < ((Z * Z : ℕ) : ℝ) := by exact_mod_cast hZZnat
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hg0 : ∀ p ∈ P, 0 ≤ g p := by
    intro p hp
    dsimp [g]
    positivity
  have hge : ∀ p ∈ P, g p ≤ e := by
    intro p hp
    have hden2 : (0 : ℝ) < 2 * r := by positivity
    apply (div_le_div_iff₀ hZZR hden2).mpr
    have hZZle : Z ≤ Z * Z := by
      nth_rewrite 1 [← Nat.mul_one Z]
      exact Nat.mul_le_mul_left Z hZ
    have hsizeZZ : 8 * P.card * (K * K - 1) ≤ Z * Z :=
      (hZsize.trans hZZle)
    have hs : ((8 * P.card * (K * K - 1) : ℕ) : ℝ) ≤
        ((Z * Z : ℕ) : ℝ) := by exact_mod_cast hsizeZZ
    dsimp [r]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hs ⊢
    nlinarith
  have hsmall : 2 * (P.card : ℝ) * e ≤ 1 := by
    dsimp [e, r]
    field_simp
    norm_num
  have hprod := prod_one_add_le_two P g e he hg0 hge hsmall
  unfold rootBoxConstantCorrection
  exact hprod

/-- Arithmetic size hypotheses imply the explicit no-hit tail without any
remaining abstract Euler-correction assumptions. -/
theorem normalized_rootBoxTupleNoHitSet_le_of_sizes
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hY : 0 < Y)
    (hZ : 1 ≤ Z) (hP : 0 < P.card)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ P,
      2 * P.card * K ^ P.card ≤ p - 1)
    (hratSize : ∀ p ∈ P, 4 * P.card * K ≤ p - 1)
    (hZsize : 8 * P.card * (K * K - 1) ≤ Z) :
    ((rootBoxTupleNoHitSet P K Y hprime).card : ℝ) /
        (primeUnitCount P : ℝ) ≤
      1 / ((K ^ P.card : ℕ) : ℝ) +
      (((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) + 160 * (K : ℝ)) + 2) /
        rootBoxMainParameter P K Y +
      88 / (rootBoxMainParameter P K Y) ^ 2 := by
  exact normalized_rootBoxTupleNoHitSet_le P K Y Z hK hY hZ hprime
    hKp hK2p hlarge hZp hZ2p
    (rootBoxAreaCorrection_le P K hK hP hprime hareaSize)
    (rootBoxRationalCorrection_le_two P K hK hP hprime hratSize)
    (rootBoxNonrationalCorrection_le_two P K Z hP hZ hZsize)
    (rootBoxConstantCorrection_le_two P K Z hP hZ hZsize)

end OpenProofs.Lib.P394Imported
end

/- Source unit: RootBoxLeastMean.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RootBoxLeastMean.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Least root times and geometric tail summation
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- A monotone sequence telescopes through its successive natural
increments. -/
theorem initial_add_sum_successive_sub
    (T : ℕ → ℕ) (hT : Monotone T) (r : ℕ) :
    T 0 + ∑ i ∈ Finset.range r, (T (i + 1) - T i) = T r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have hstep : T r ≤ T (r + 1) := hT (Nat.le_succ r)
      omega

/-- Geometric-layer pointwise tail decomposition for a bounded natural
variable. -/
theorem le_initial_add_tail_layers
    (T : ℕ → ℕ) (hT : Monotone T) (r n : ℕ) (hn : n ≤ T r) :
    n ≤ T 0 + ∑ i ∈ Finset.range r,
      (T (i + 1) - T i) * (if T i < n then 1 else 0) := by
  induction r with
  | zero => simpa using hn
  | succ r ih =>
      by_cases hprev : n ≤ T r
      · rw [Finset.sum_range_succ]
        have hi := ih hprev
        omega
      · have hri : T r < n := by omega
        have hall : ∀ i ∈ Finset.range (r + 1), T i < n := by
          intro i hi
          have hir : i ≤ r := by
            have := Finset.mem_range.mp hi
            omega
          exact (hT hir).trans_lt hri
        calc
          n ≤ T (r + 1) := hn
          _ = T 0 + ∑ i ∈ Finset.range (r + 1),
              (T (i + 1) - T i) :=
            (initial_add_sum_successive_sub T hT (r + 1)).symm
          _ = T 0 + ∑ i ∈ Finset.range (r + 1),
              (T (i + 1) - T i) *
                (if T i < n then 1 else 0) := by
            apply congrArg (T 0 + ·)
            apply Finset.sum_congr rfl
            intro i hi
            simp [hall i hi]

/-- Summed form of the geometric-layer tail decomposition. -/
theorem sum_le_initial_add_tail_layers
    {α : Type*} [DecidableEq α] (H : Finset α) (N : α → ℕ)
    (T : ℕ → ℕ) (hT : Monotone T) (r : ℕ)
    (hbound : ∀ h ∈ H, N h ≤ T r) :
    (∑ h ∈ H, N h) ≤
      H.card * T 0 + ∑ i ∈ Finset.range r,
        (T (i + 1) - T i) *
          (H.filter (fun h ↦ T i < N h)).card := by
  calc
    (∑ h ∈ H, N h) ≤ ∑ h ∈ H,
        (T 0 + ∑ i ∈ Finset.range r,
          (T (i + 1) - T i) * (if T i < N h then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro h hh
      exact le_initial_add_tail_layers T hT r (N h) (hbound h hh)
    _ = H.card * T 0 + ∑ i ∈ Finset.range r,
        (T (i + 1) - T i) *
          (H.filter (fun h ↦ T i < N h)).card := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, Finset.card_filter]

/-- `K`-adic threshold `ceil(q K^i / K^r)` used to sum the least-hit
tail in exactly `r=|P|` layers. -/
def rootBoxGeometricThreshold
    (P : Finset ℕ) (K i : ℕ) : ℕ :=
  (primeProduct P * K ^ i) ⌈/⌉ (K ^ P.card)

/-- The geometric thresholds are monotone. -/
theorem rootBoxGeometricThreshold_monotone
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K) :
    Monotone (rootBoxGeometricThreshold P K) := by
  intro i j hij
  unfold rootBoxGeometricThreshold
  have hR : 0 < K ^ P.card := pow_pos hK _
  apply (gc_mul_ceilDiv hR).monotone_l
  exact Nat.mul_le_mul_left (primeProduct P) (Nat.pow_le_pow_right hK hij)

/-- The final threshold is exactly the full modulus. -/
theorem rootBoxGeometricThreshold_card
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K) :
    rootBoxGeometricThreshold P K P.card = primeProduct P := by
  unfold rootBoxGeometricThreshold
  have hR : 0 < K ^ P.card := pow_pos hK _
  simpa [nsmul_eq_mul, Nat.mul_comm] using
    (smul_ceilDiv (α := ℕ) (β := ℕ) hR (primeProduct P))

/-- Every threshold up to the final layer lies below the modulus. -/
theorem rootBoxGeometricThreshold_le_primeProduct
    (P : Finset ℕ) (K i : ℕ) (hK : 0 < K) (hi : i ≤ P.card) :
    rootBoxGeometricThreshold P K i ≤ primeProduct P := by
  unfold rootBoxGeometricThreshold
  have hR : 0 < K ^ P.card := pow_pos hK _
  apply (ceilDiv_le_iff_le_mul hR).mpr
  have hpow := Nat.pow_le_pow_right hK hi
  nlinarith

/-- Elementary real upper bound for a ceiling quotient. -/
theorem natCast_ceilDiv_le_div_add_one
    (n d : ℕ) (hd : 0 < d) :
    ((n ⌈/⌉ d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) + 1 := by
  have hnat : n ⌈/⌉ d ≤ n / d + 1 := by
    apply (ceilDiv_le_iff_le_mul hd).mpr
    have hlt : n < (n / d + 1) * d := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hd
    exact le_of_lt (by simpa [Nat.mul_comm] using hlt)
  calc
    ((n ⌈/⌉ d : ℕ) : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    _ = ((n / d : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (n : ℝ) / (d : ℝ) + 1 := by
      gcongr
      exact Nat.cast_div_le

/-- A threshold increment has the expected geometric real upper bound. -/
theorem rootBoxGeometricThreshold_sub_le
    (P : Finset ℕ) (K i : ℕ) (hK : 0 < K) :
    ((rootBoxGeometricThreshold P K (i + 1) -
        rootBoxGeometricThreshold P K i : ℕ) : ℝ) ≤
      (primeProduct P : ℝ) * ((K ^ (i + 1) : ℕ) : ℝ) /
          ((K ^ P.card : ℕ) : ℝ) + 1 := by
  have hsub : rootBoxGeometricThreshold P K (i + 1) -
      rootBoxGeometricThreshold P K i ≤
      rootBoxGeometricThreshold P K (i + 1) := Nat.sub_le _ _
  calc
    ((rootBoxGeometricThreshold P K (i + 1) -
        rootBoxGeometricThreshold P K i : ℕ) : ℝ) ≤
      (rootBoxGeometricThreshold P K (i + 1) : ℝ) := by exact_mod_cast hsub
    _ ≤ (primeProduct P * K ^ (i + 1) : ℕ) /
          (K ^ P.card : ℕ) + 1 := by
      exact natCast_ceilDiv_le_div_add_one
        (primeProduct P * K ^ (i + 1)) (K ^ P.card) (pow_pos hK _)
    _ = (primeProduct P : ℝ) * ((K ^ (i + 1) : ℕ) : ℝ) /
          ((K ^ P.card : ℕ) : ℝ) + 1 := by push_cast; rfl

/-- Every geometric threshold is positive. -/
theorem rootBoxGeometricThreshold_pos
    (P : Finset ℕ) (K i : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) :
    0 < rootBoxGeometricThreshold P K i := by
  have hR : 0 < K ^ P.card := pow_pos hK _
  have hunit : primeProduct P * K ^ i ≤
      K ^ P.card * rootBoxGeometricThreshold P K i :=
    (gc_mul_ceilDiv hR).le_u_l (primeProduct P * K ^ i)
  have hq : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hnum : 0 < primeProduct P * K ^ i :=
    Nat.mul_pos hq (pow_pos hK _)
  by_contra hz
  have : rootBoxGeometricThreshold P K i = 0 := by omega
  rw [this, Nat.mul_zero] at hunit
  omega

/-- At the `i`th threshold the continuous first-moment parameter is at least
`K^i`. -/
theorem pow_le_rootBoxMainParameter_threshold
    (P : Finset ℕ) (K i : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) :
    ((K ^ i : ℕ) : ℝ) ≤
      rootBoxMainParameter P K (rootBoxGeometricThreshold P K i) := by
  have hR : 0 < K ^ P.card := pow_pos hK _
  have hunit : primeProduct P * K ^ i ≤
      K ^ P.card * rootBoxGeometricThreshold P K i := by
    exact (gc_mul_ceilDiv hR).le_u_l (primeProduct P * K ^ i)
  have hq : (0 : ℝ) < primeProduct P := by
    exact_mod_cast (show 0 < primeProduct P by
      unfold primeProduct
      exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos)
  unfold rootBoxMainParameter
  apply (le_div_iff₀ hq).mpr
  have hunitR :
      (primeProduct P : ℝ) * ((K ^ i : ℕ) : ℝ) ≤
        ((K ^ P.card : ℕ) : ℝ) *
          (rootBoxGeometricThreshold P K i : ℝ) := by
    exact_mod_cast hunit
  simpa [mul_comm] using hunitR

/-- The explicit no-hit bound at a geometric threshold, with its
`K^{-i}` dependence made visible. -/
theorem normalized_noHit_geometricThreshold_le
    (P : Finset ℕ) (K Z i : ℕ) (hK : 1 < K) (hZ : 1 ≤ Z)
    (hP : 0 < P.card) (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ P,
      2 * P.card * K ^ P.card ≤ p - 1)
    (hratSize : ∀ p ∈ P, 4 * P.card * K ≤ p - 1)
    (hZsize : 8 * P.card * (K * K - 1) ≤ Z) :
    ((rootBoxTupleNoHitSet P K (rootBoxGeometricThreshold P K i) hprime).card : ℝ) /
        (primeUnitCount P : ℝ) ≤
      1 / ((K ^ P.card : ℕ) : ℝ) +
      (((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) + 160 * (K : ℝ)) + 2) /
        ((K ^ i : ℕ) : ℝ) +
      88 / (((K ^ i : ℕ) : ℝ) ^ 2) := by
  let C : ℝ := ((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
    160 * (K : ℝ)) + 2
  have htail := normalized_rootBoxTupleNoHitSet_le_of_sizes
    P K (rootBoxGeometricThreshold P K i) Z hK
    (rootBoxGeometricThreshold_pos P K i (by omega) hprime) hZ hP
    hprime hKp hK2p hlarge hZp hZ2p hareaSize hratSize hZsize
  have hmu := pow_le_rootBoxMainParameter_threshold P K i (by omega) hprime
  have hpow : (0 : ℝ) < ((K ^ i : ℕ) : ℝ) := by positivity
  have hmuPos : 0 < rootBoxMainParameter P K
      (rootBoxGeometricThreshold P K i) := hpow.trans_le hmu
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdivC : C / rootBoxMainParameter P K
      (rootBoxGeometricThreshold P K i) ≤ C / ((K ^ i : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hC hpow hmu
  have hsquare : (((K ^ i : ℕ) : ℝ) ^ 2) ≤
      (rootBoxMainParameter P K
        (rootBoxGeometricThreshold P K i)) ^ 2 := by nlinarith
  have hdiv88 : 88 / (rootBoxMainParameter P K
      (rootBoxGeometricThreshold P K i)) ^ 2 ≤
      88 / (((K ^ i : ℕ) : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hpow) hsquare
  dsimp [C] at hdivC ⊢
  exact htail.trans (by gcongr)

/-- One geometric shell contributes only a constant multiple of `q/R`
to the least-hit mean. -/
theorem geometric_layer_product_le
    (K R q s C d prob : ℝ)
    (hK : 0 ≤ K) (hR : 1 ≤ R) (hqR : R ≤ q)
    (hs : 1 ≤ s) (hKs : K * s ≤ R) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hprob : 0 ≤ prob)
    (hdle : d ≤ q * K * s / R + 1)
    (hple : prob ≤ 1 / R + C / s + 88 / s ^ 2) :
    d * prob ≤ (2 + (C + 88) * (K + 1)) * (q / R) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hq0 : 0 ≤ q := (le_trans (by norm_num : (0 : ℝ) ≤ 1) hR).trans hqR
  let A := q / R
  have hA : 1 ≤ A := by
    dsimp [A]
    apply (le_div_iff₀ hRpos).mpr
    simpa [one_mul] using hqR
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hdle' : d ≤ A * K * s + 1 := by
    dsimp [A]
    convert hdle using 1 <;> ring
  have harea : d * (1 / R) ≤ 2 * A := by
    calc
      d * (1 / R) ≤ (A * K * s + 1) * (1 / R) := by
        gcongr
      _ = (A * K * s + 1) / R := by ring
      _ ≤ 2 * A := by
        apply (div_le_iff₀ hRpos).mpr
        have hAKs : A * (K * s) ≤ A * R :=
          mul_le_mul_of_nonneg_left hKs hA0
        have hOne : 1 ≤ A * R := by
          have hh := mul_le_mul hA hR (by norm_num : (0 : ℝ) ≤ 1) hA0
          nlinarith
        nlinarith
  have hCterm : d * (C / s) ≤ C * (K + 1) * A := by
    calc
      d * (C / s) ≤ (A * K * s + 1) * (C / s) := by
        gcongr
      _ = ((A * K * s + 1) * C) / s := by ring
      _ ≤ C * (K + 1) * A := by
        apply (div_le_iff₀ hspos).mpr
        have hAs : 1 ≤ A * s := by
          have hh := mul_le_mul hA hs (by norm_num : (0 : ℝ) ≤ 1) hA0
          nlinarith
        have hins : A * K * s + 1 ≤ (K + 1) * A * s := by
          nlinarith
        have hh := mul_le_mul_of_nonneg_right hins hC
        simpa [mul_assoc, mul_left_comm, mul_comm] using hh
  have h88term : d * (88 / s ^ 2) ≤ 88 * (K + 1) * A := by
    have hs2 : 1 ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    have hs2pos : 0 < s ^ 2 := sq_pos_of_pos hspos
    calc
      d * (88 / s ^ 2) ≤ (A * K * s + 1) * (88 / s ^ 2) := by
        gcongr
      _ = ((A * K * s + 1) * 88) / s ^ 2 := by ring
      _ ≤ 88 * (K + 1) * A := by
        apply (div_le_iff₀ hs2pos).mpr
        have hsle : s ≤ s ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hs) hspos.le]
        have hAs2 : 1 ≤ A * s ^ 2 := by
          have hh := mul_le_mul_of_nonneg_right hA (sq_nonneg s)
          nlinarith
        have hins : A * K * s + 1 ≤ (K + 1) * A * s ^ 2 := by
          have hfirst : A * K * s ≤ A * K * s ^ 2 := by
            exact mul_le_mul_of_nonneg_left hsle (mul_nonneg hA0 hK)
          nlinarith
        nlinarith
  have hmul : d * prob ≤
      d * (1 / R + C / s + 88 / s ^ 2) :=
    mul_le_mul_of_nonneg_left hple hd
  dsimp [A] at harea hCterm h88term ⊢
  calc
    d * prob ≤ d * (1 / R + C / s + 88 / s ^ 2) := hmul
    _ = d * (1 / R) + d * (C / s) + d * (88 / s ^ 2) := by ring
    _ ≤ 2 * (q / R) + C * (K + 1) * (q / R) +
        88 * (K + 1) * (q / R) := by gcongr
    _ = (2 + (C + 88) * (K + 1)) * (q / R) := by ring

/-- Positive hit times through the full modulus. -/
noncomputable def rootBoxTupleHitTimes
    (P : Finset ℕ) (K : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (h : RootBoxMultiplierTuple P) : Finset ℕ := by
  classical
  exact (Icc 1 (primeProduct P)).filter (fun j ↦
    h ∈ rootBoxGlobalHitSet P K j hprime)

/-- Time `q=∏P` is always a hit when the block contains its zero label. -/
theorem primeProduct_mem_rootBoxTupleHitTimes
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (h : RootBoxMultiplierTuple P) :
    primeProduct P ∈ rootBoxTupleHitTimes P K hprime h := by
  classical
  have hqpos : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_Icc.mpr ⟨hqpos, le_rfl⟩
  · apply (mem_rootBoxGlobalHitSet_iff P K (primeProduct P) hprime h).mpr
    intro p
    unfold localBlockHit
    refine ⟨0, Finset.mem_range.mpr hK, ?_⟩
    have hpq : p.val ∣ primeProduct P :=
      (primeProduct_dvd_iff_all_dvd P hprime (primeProduct P)).mp
        (dvd_refl (primeProduct P)) p.val p.property
    have hqz : (primeProduct P : ZMod p.val) = 0 :=
      (ZMod.natCast_eq_zero_iff (primeProduct P) p.val).mpr hpq
    simp [hqz]

/-- The full-modulus hit-time set is nonempty. -/
theorem rootBoxTupleHitTimes_nonempty
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (h : RootBoxMultiplierTuple P) :
    (rootBoxTupleHitTimes P K hprime h).Nonempty :=
  ⟨primeProduct P,
    primeProduct_mem_rootBoxTupleHitTimes P K hK hprime h⟩

/-- Least positive block-root time for one independent CRT multiplier tuple. -/
noncomputable def rootBoxTupleLeastHit
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (h : RootBoxMultiplierTuple P) : ℕ :=
  (rootBoxTupleHitTimes P K hprime h).min'
    (rootBoxTupleHitTimes_nonempty P K hK hprime h)

/-- The least time belongs to the hit-time set. -/
theorem rootBoxTupleLeastHit_mem
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (h : RootBoxMultiplierTuple P) :
    rootBoxTupleLeastHit P K hK hprime h ∈
      rootBoxTupleHitTimes P K hprime h :=
  Finset.min'_mem _ _

/-- The least time is positive and no larger than the modulus. -/
theorem rootBoxTupleLeastHit_bounds
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (h : RootBoxMultiplierTuple P) :
    1 ≤ rootBoxTupleLeastHit P K hK hprime h ∧
      rootBoxTupleLeastHit P K hK hprime h ≤ primeProduct P := by
  have hm := rootBoxTupleLeastHit_mem P K hK hprime h
  exact (Finset.mem_filter.mp hm).1 |> Finset.mem_Icc.mp

/-- A tuple has no hit through `Y≤q` exactly when its least hit exceeds `Y`. -/
theorem rootBoxTupleHitNumber_eq_zero_iff_lt_least
    (P : Finset ℕ) (K Y : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (hYq : Y ≤ primeProduct P)
    (h : RootBoxMultiplierTuple P) :
    rootBoxTupleHitNumber P K Y hprime h = 0 ↔
      Y < rootBoxTupleLeastHit P K hK hprime h := by
  classical
  let m := rootBoxTupleLeastHit P K hK hprime h
  constructor
  · intro hzero
    by_contra hnot
    have hmY : m ≤ Y := by omega
    have hmmem := rootBoxTupleLeastHit_mem P K hK hprime h
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hmmem).1
    have hmhit := (Finset.mem_filter.mp hmmem).2
    have hmSmall : m ∈ (Icc 1 Y).filter (fun j ↦
        h ∈ rootBoxGlobalHitSet P K j hprime) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmI.1, hmY⟩, hmhit⟩
    unfold rootBoxTupleHitNumber at hzero
    have : ((Icc 1 Y).filter (fun j ↦
        h ∈ rootBoxGlobalHitSet P K j hprime)).Nonempty := ⟨m, hmSmall⟩
    rw [Finset.card_eq_zero] at hzero
    exact this.ne_empty hzero
  · intro hYm
    unfold rootBoxTupleHitNumber
    rw [Finset.card_eq_zero]
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hne
    obtain ⟨j, hj⟩ := hne
    have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    have hjhit := (Finset.mem_filter.mp hj).2
    have hjFull : j ∈ rootBoxTupleHitTimes P K hprime h := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨hjI.1, hjI.2.trans hYq⟩, hjhit⟩
    have hmj : rootBoxTupleLeastHit P K hK hprime h ≤ j :=
      Finset.min'_le _ _ hjFull
    omega

/-- The least-hit upper-tail set is exactly the no-hit set. -/
theorem filter_leastHit_gt_eq_noHitSet
    (P : Finset ℕ) (K Y : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (hYq : Y ≤ primeProduct P) :
    (rootBoxMultiplierUniverse P hprime).filter (fun h ↦
      Y < rootBoxTupleLeastHit P K hK hprime h) =
      rootBoxTupleNoHitSet P K Y hprime := by
  classical
  unfold rootBoxTupleNoHitSet
  apply Finset.filter_congr
  intro h hh
  exact (rootBoxTupleHitNumber_eq_zero_iff_lt_least
    P K Y hK hprime hYq h).symm

/-- Complete finite mean estimate: under the explicit large-prime
hypotheses, the average least root is `O_K((r+1)q/K^r)`. -/
theorem normalized_sum_rootBoxTupleLeastHit_le
    (P : Finset ℕ) (K Z : ℕ) (hK : 1 < K)
    (hZ : 1 ≤ Z) (hP : 0 < P.card)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ P,
      2 * P.card * K ^ P.card ≤ p - 1)
    (hratSize : ∀ p ∈ P, 4 * P.card * K ≤ p - 1)
    (hZsize : 8 * P.card * (K * K - 1) ≤ Z)
    (hRq : K ^ P.card ≤ primeProduct P) :
    (∑ h ∈ rootBoxMultiplierUniverse P hprime,
        (rootBoxTupleLeastHit P K (by omega) hprime h : ℝ)) /
        (primeUnitCount P : ℝ) ≤
      (2 + (P.card : ℝ) *
        (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
          160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))) *
        ((primeProduct P : ℝ) / ((K ^ P.card : ℕ) : ℝ)) := by
  classical
  let H := rootBoxMultiplierUniverse P hprime
  let N : RootBoxMultiplierTuple P → ℕ :=
    rootBoxTupleLeastHit P K (by omega) hprime
  let T : ℕ → ℕ := rootBoxGeometricThreshold P K
  let r := P.card
  let q := primeProduct P
  let R := K ^ P.card
  let C : ℝ := ((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
    160 * (K : ℝ)) + 2
  let D : ℝ := 2 + (C + 88) * ((K : ℝ) + 1)
  have hTmono : Monotone T :=
    rootBoxGeometricThreshold_monotone P K (by omega)
  have hTlast : T r = q := by
    exact rootBoxGeometricThreshold_card P K (by omega)
  have hNbound : ∀ h ∈ H, N h ≤ T r := by
    intro h hh
    rw [hTlast]
    exact (rootBoxTupleLeastHit_bounds P K (by omega) hprime h).2
  have hsumNat := sum_le_initial_add_tail_layers H N T hTmono r hNbound
  have hsumR : (∑ h ∈ H, (N h : ℝ)) ≤
      (H.card : ℝ) * (T 0 : ℝ) +
        ∑ i ∈ Finset.range r,
          ((T (i + 1) - T i : ℕ) : ℝ) *
            (((H.filter (fun h ↦ T i < N h)).card : ℝ)) := by
    exact_mod_cast hsumNat
  have hphiNat : 0 < primeUnitCount P := by
    unfold primeUnitCount
    exact Finset.prod_pos fun p hp ↦ by
      have hp2 := (hprime p hp).two_le
      omega
  have hHcard : H.card = primeUnitCount P :=
    card_rootBoxMultiplierUniverse P hprime
  have hphi : (0 : ℝ) < primeUnitCount P := by exact_mod_cast hphiNat
  have hmeanRaw :
      (∑ h ∈ H, (N h : ℝ)) / (primeUnitCount P : ℝ) ≤
        (T 0 : ℝ) + ∑ i ∈ Finset.range r,
          ((T (i + 1) - T i : ℕ) : ℝ) *
            (((H.filter (fun h ↦ T i < N h)).card : ℝ) /
              (primeUnitCount P : ℝ)) := by
    rw [← hHcard]
    have hHposNat : 0 < H.card := by rw [hHcard]; exact hphiNat
    have hHpos : (0 : ℝ) < H.card := by exact_mod_cast hHposNat
    have hdiv := (div_le_div_iff_of_pos_right hHpos).mpr hsumR
    calc
      (∑ h ∈ H, (N h : ℝ)) / (H.card : ℝ) ≤
          ((H.card : ℝ) * (T 0 : ℝ) +
            ∑ i ∈ Finset.range r,
              ((T (i + 1) - T i : ℕ) : ℝ) *
                ((H.filter (fun h ↦ T i < N h)).card : ℝ)) /
              (H.card : ℝ) := hdiv
      _ = (T 0 : ℝ) + ∑ i ∈ Finset.range r,
          ((T (i + 1) - T i : ℕ) : ℝ) *
            (((H.filter (fun h ↦ T i < N h)).card : ℝ) /
              (H.card : ℝ)) := by
        rw [add_div, Finset.sum_div]
        congr 1
        · field_simp
        · apply Finset.sum_congr rfl
          intro i hi
          ring
  have hqR : (1 : ℝ) ≤ (q : ℝ) / (R : ℝ) := by
    have hRpos : (0 : ℝ) < R := by
      dsimp [R]
      positivity
    apply (le_div_iff₀ hRpos).mpr
    have hRqR : (R : ℝ) ≤ (q : ℝ) := by
      dsimp [R, q]
      exact_mod_cast hRq
    simpa using hRqR
  have hbase : (T 0 : ℝ) ≤ 2 * ((q : ℝ) / (R : ℝ)) := by
    have hu := natCast_ceilDiv_le_div_add_one q R (by
      dsimp [R]
      exact pow_pos (by omega) _)
    have hu' : (T 0 : ℝ) ≤ (q : ℝ) / (R : ℝ) + 1 := by
      simpa [T, q, R, rootBoxGeometricThreshold] using hu
    calc
      (T 0 : ℝ) ≤ (q : ℝ) / (R : ℝ) + 1 := hu'
      _ ≤ 2 * ((q : ℝ) / (R : ℝ)) := by nlinarith
  have hlayer : ∀ i ∈ Finset.range r,
      ((T (i + 1) - T i : ℕ) : ℝ) *
          (((H.filter (fun h ↦ T i < N h)).card : ℝ) /
            (primeUnitCount P : ℝ)) ≤
        D * ((q : ℝ) / (R : ℝ)) := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    have hi1r : i + 1 ≤ P.card := by dsimp [r] at hir; omega
    have hTiQ : T i ≤ primeProduct P := by
      exact rootBoxGeometricThreshold_le_primeProduct P K i (by omega)
        (by dsimp [r] at hir; omega)
    have hfilter : H.filter (fun h ↦ T i < N h) =
        rootBoxTupleNoHitSet P K (T i) hprime := by
      dsimp [H, N, T]
      exact filter_leastHit_gt_eq_noHitSet P K
        (rootBoxGeometricThreshold P K i) (by omega) hprime hTiQ
    have htail := normalized_noHit_geometricThreshold_le
      P K Z i hK hZ hP hprime hKp hK2p hlarge hZp hZ2p
      hareaSize hratSize hZsize
    have hple :
        (((H.filter (fun h ↦ T i < N h)).card : ℝ) /
            (primeUnitCount P : ℝ)) ≤
          1 / (R : ℝ) + C / ((K ^ i : ℕ) : ℝ) +
            88 / (((K ^ i : ℕ) : ℝ) ^ 2) := by
      rw [hfilter]
      simpa [R, C] using htail
    have hdle := rootBoxGeometricThreshold_sub_le P K i (by omega)
    have hKsNat : K * K ^ i ≤ R := by
      have hh := Nat.pow_le_pow_right (by omega : 0 < K) hi1r
      simpa [R, pow_succ, Nat.mul_comm] using hh
    have hKs : (K : ℝ) * ((K ^ i : ℕ) : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast hKsNat
    have hRone : (1 : ℝ) ≤ R := by
      exact_mod_cast (show 1 ≤ R by
        have : 0 < R := by dsimp [R]; positivity
        omega)
    have hsone : (1 : ℝ) ≤ ((K ^ i : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ K ^ i by
        have : 0 < K ^ i := pow_pos (by omega) _
        omega)
    have hd0 : (0 : ℝ) ≤ ((T (i + 1) - T i : ℕ) : ℝ) := by positivity
    have hp0 : (0 : ℝ) ≤
        ((H.filter (fun h ↦ T i < N h)).card : ℝ) /
          (primeUnitCount P : ℝ) := by positivity
    have hqRcast : (R : ℝ) ≤ (q : ℝ) := by exact_mod_cast hRq
    have hl := geometric_layer_product_le
      (K : ℝ) (R : ℝ) (q : ℝ) ((K ^ i : ℕ) : ℝ) C
      ((T (i + 1) - T i : ℕ) : ℝ)
      (((H.filter (fun h ↦ T i < N h)).card : ℝ) /
        (primeUnitCount P : ℝ))
      (by positivity) hRone hqRcast hsone hKs (by dsimp [C]; positivity)
      hd0 hp0 (by
        norm_num only [Nat.cast_pow] at hdle
        simpa [q, R, T, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hdle) hple
    simpa [D] using hl
  calc
    (∑ h ∈ rootBoxMultiplierUniverse P hprime,
        (rootBoxTupleLeastHit P K (by omega) hprime h : ℝ)) /
        (primeUnitCount P : ℝ) =
      (∑ h ∈ H, (N h : ℝ)) / (primeUnitCount P : ℝ) := by rfl
    _ ≤ (T 0 : ℝ) + ∑ i ∈ Finset.range r,
          ((T (i + 1) - T i : ℕ) : ℝ) *
            (((H.filter (fun h ↦ T i < N h)).card : ℝ) /
              (primeUnitCount P : ℝ)) := hmeanRaw
    _ ≤ 2 * ((q : ℝ) / (R : ℝ)) +
        ∑ _i ∈ Finset.range r, D * ((q : ℝ) / (R : ℝ)) := by
      apply add_le_add hbase
      apply Finset.sum_le_sum
      intro i hi
      exact hlayer i hi
    _ = (2 + (r : ℝ) * D) * ((q : ℝ) / (R : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    _ = (2 + (P.card : ℝ) *
        (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
          160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))) *
        ((primeProduct P : ℝ) / ((K ^ P.card : ℕ) : ℝ)) := by
      rfl


end OpenProofs.Lib.P394Imported
end

/- Source unit: RootBoxCandidate.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RootBoxCandidate.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Converting a finite root-box hit into an admissible consecutive-product start
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- A simultaneous local block hit for the residue tuple of `m` makes `m*j`
an admissible start modulo `m∏P`. -/
theorem t_le_mul_of_rootBoxGlobalHit
    (P : Finset ℕ) (K m j : ℕ) (hK : 0 < K) (hm : 0 < m)
    (hj : 0 < j) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : m.Coprime (primeProduct P))
    (h : RootBoxMultiplierTuple P)
    (hmh : ∀ p : ↥P, (h p : ZMod p.val) = (m : ZMod p.val))
    (hhit : rootBoxGlobalHit P K j h) :
    t K (m * primeProduct P) ≤ m * j := by
  have hqdiv : primeProduct P ∣ consecutiveProduct K (m * j) := by
    apply (primeProduct_dvd_iff_all_dvd P hprime
      (consecutiveProduct K (m * j))).mpr
    intro p hp
    let pp : ↥P := ⟨p, hp⟩
    obtain ⟨i, hiK, hieq⟩ := hhit pp
    have hz : ((m * j + i : ℕ) : ZMod p) = 0 := by
      calc
        ((m * j + i : ℕ) : ZMod p) =
            (m : ZMod p) * (j : ZMod p) + (i : ZMod p) := by push_cast; rfl
        _ = (h pp : ZMod p) * (j : ZMod p) + (i : ZMod p) := by
          rw [hmh pp]
        _ = 0 := hieq
    have hpd : p ∣ m * j + i :=
      (ZMod.natCast_eq_zero_iff (m * j + i) p).mp hz
    unfold consecutiveProduct
    exact dvd_trans hpd
      (Finset.dvd_prod_of_mem (fun a : ℕ ↦ m * j + a) hiK)
  have hmdiv : m ∣ consecutiveProduct K (m * j) := by
    exact dvd_trans (dvd_mul_right m j) (start_dvd_consecutiveProduct hK)
  have hmqdiv : m * primeProduct P ∣ consecutiveProduct K (m * j) :=
    hcop.mul_dvd_of_dvd_of_dvd hmdiv hqdiv
  exact t_min (Nat.mul_pos hm hj) hmqdiv

/-- Specialization to the least root-box hit time. -/
theorem t_le_mul_rootBoxTupleLeastHit
    (P : Finset ℕ) (K m : ℕ) (hK : 0 < K) (hm : 0 < m)
    (hprime : ∀ p ∈ P, p.Prime)
    (hcop : m.Coprime (primeProduct P))
    (h : RootBoxMultiplierTuple P)
    (hmh : ∀ p : ↥P, (h p : ZMod p.val) = (m : ZMod p.val)) :
    t K (m * primeProduct P) ≤
      m * rootBoxTupleLeastHit P K hK hprime h := by
  let j := rootBoxTupleLeastHit P K hK hprime h
  have hjpos : 0 < j := (rootBoxTupleLeastHit_bounds P K hK hprime h).1
  have hjmem := rootBoxTupleLeastHit_mem P K hK hprime h
  have hjhitSet := (Finset.mem_filter.mp hjmem).2
  have hjhit := (mem_rootBoxGlobalHitSet_iff P K j hprime h).mp hjhitSet
  exact t_le_mul_of_rootBoxGlobalHit P K m j hK hm hjpos hprime
    hcop h hmh hjhit

end OpenProofs.Lib.P394Imported
end

/- Source unit: RootBoxUnitCRT.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RootBoxUnitCRT.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# CRT equivalence between global units and independent local-unit tuples
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

noncomputable local instance zmodUnitsFintypeCRT (q : ℕ) :
    Fintype (ZMod q)ˣ := Fintype.ofFinite _

noncomputable local instance rootBoxMultiplierTupleFintypeCRT
    (P : Finset ℕ) : Fintype (RootBoxMultiplierTuple P) := Fintype.ofFinite _

/-- Congruence modulo a finite product of distinct primes is equivalent to
congruence at every prime factor. -/
theorem modEq_primeProduct_iff
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) (a b : ℕ) :
    a ≡ b [MOD primeProduct P] ↔ ∀ p ∈ P, a ≡ b [MOD p] := by
  induction P using Finset.induction_on with
  | empty =>
      simp only [primeProduct_empty]
      constructor
      · intro h p hp
        simp at hp
      · intro h
        exact Nat.modEq_one
  | @insert p P hpP ih =>
      have hp := hprime p (Finset.mem_insert_self p P)
      have hPprime : ∀ z ∈ P, z.Prime := by
        intro z hz
        exact hprime z (Finset.mem_insert_of_mem hz)
      have hcop : p.Coprime (primeProduct P) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdiv
        rw [primeProduct] at hdiv
        obtain ⟨z, hz, hpz⟩ :=
          (_root_.Prime.dvd_finsetProd_iff hp.prime (fun z : ℕ ↦ z)).mp hdiv
        exact hpP (((Nat.prime_dvd_prime_iff_eq hp (hPprime z hz)).mp hpz) ▸ hz)
      rw [primeProduct_insert hpP,
        ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih hPprime]
      constructor
      · rintro ⟨hpab, hPab⟩ z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact hpab
        · exact hPab z hzP
      · intro hall
        exact ⟨hall p (Finset.mem_insert_self p P),
          fun z hz ↦ hall z (Finset.mem_insert_of_mem hz)⟩

/-- The least residue of a global unit is coprime to its modulus. -/
theorem unitResidue_coprime_modulus
    {q : ℕ} (hq : 0 < q) (u : (ZMod q)ˣ) :
    (unitResidue q u).Coprime q := by
  letI : NeZero q := ⟨hq.ne'⟩
  apply coprime_of_mod_eq_unitResidue hq u
  exact Nat.mod_eq_of_lt (ZMod.val_lt (u : ZMod q))

/-- Natural reduction from a global unit modulo `∏P` to its tuple of local
units. -/
noncomputable def globalUnitToRootBoxTuple
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (ZMod (primeProduct P))ˣ → RootBoxMultiplierTuple P := by
  intro u p
  have hq : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun z hz ↦ (hprime z hz).pos
  have hpq : p.val ∣ primeProduct P :=
    (primeProduct_dvd_iff_all_dvd P hprime (primeProduct P)).mp
      (dvd_refl (primeProduct P)) p.val p.property
  have hcopq := unitResidue_coprime_modulus hq u
  exact ZMod.unitOfCoprime (unitResidue (primeProduct P) u)
    (Nat.Coprime.coprime_dvd_right hpq hcopq)

/-- The natural CRT map sends the global class of a coprime integer to its
ordinary reduction at every selected prime. -/
theorem globalUnitToRootBoxTuple_unitOfCoprime
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (m : ℕ) (hcop : m.Coprime (primeProduct P)) (p : ↥P) :
    (globalUnitToRootBoxTuple P hprime
      (ZMod.unitOfCoprime m hcop) p : ZMod p.val) =
        (m : ZMod p.val) := by
  unfold globalUnitToRootBoxTuple
  rw [ZMod.coe_unitOfCoprime, unitResidue_unitOfCoprime hcop]
  apply (ZMod.natCast_eq_natCast_iff (m % primeProduct P) m p.val).mpr
  have hpq : p.val ∣ primeProduct P :=
    (primeProduct_dvd_iff_all_dvd P hprime (primeProduct P)).mp
      (dvd_refl (primeProduct P)) p.val p.property
  exact Nat.ModEq.of_dvd hpq (Nat.mod_modEq m (primeProduct P))

/-- The natural reduction map is injective. -/
theorem globalUnitToRootBoxTuple_injective
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Function.Injective (globalUnitToRootBoxTuple P hprime) := by
  classical
  have hq : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  letI : NeZero (primeProduct P) := ⟨hq.ne'⟩
  intro u v huv
  have hall : ∀ p ∈ P,
      unitResidue (primeProduct P) u ≡
        unitResidue (primeProduct P) v [MOD p] := by
    intro p hp
    let pp : ↥P := ⟨p, hp⟩
    have huvP := congrFun huv pp
    have hz := congrArg (fun z : (ZMod p)ˣ ↦ (z : ZMod p)) huvP
    have hz' : (unitResidue (primeProduct P) u : ZMod p) =
        (unitResidue (primeProduct P) v : ZMod p) := by
      simpa [globalUnitToRootBoxTuple, ZMod.coe_unitOfCoprime] using hz
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hz'
  have hmod := (modEq_primeProduct_iff P hprime
    (unitResidue (primeProduct P) u)
    (unitResidue (primeProduct P) v)).mpr hall
  have hres : unitResidue (primeProduct P) u =
      unitResidue (primeProduct P) v :=
    hmod.eq_of_lt_of_lt (ZMod.val_lt (u : ZMod (primeProduct P)))
      (ZMod.val_lt (v : ZMod (primeProduct P)))
  apply Units.ext
  apply ZMod.val_injective (primeProduct P)
  simpa [unitResidue] using hres

/-- Euler totient of a product of distinct primes. -/
theorem totient_primeProduct_eq_primeUnitCount
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (primeProduct P).totient = primeUnitCount P := by
  induction P using Finset.induction_on with
  | empty => simp [primeProduct, primeUnitCount]
  | @insert p P hpP ih =>
      have hp := hprime p (Finset.mem_insert_self p P)
      have hPprime : ∀ z ∈ P, z.Prime := by
        intro z hz
        exact hprime z (Finset.mem_insert_of_mem hz)
      have hcop : p.Coprime (primeProduct P) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdiv
        rw [primeProduct] at hdiv
        obtain ⟨z, hz, hpz⟩ :=
          (_root_.Prime.dvd_finsetProd_iff hp.prime (fun z : ℕ ↦ z)).mp hdiv
        exact hpP (((Nat.prime_dvd_prime_iff_eq hp (hPprime z hz)).mp hpz) ▸ hz)
      rw [primeProduct_insert hpP, Nat.totient_mul hcop,
        Nat.totient_prime hp, ih hPprime]
      simp [primeUnitCount, hpP]

/-- The independent local-unit tuple type has cardinality `∏(p-1)`. -/
theorem natCard_rootBoxMultiplierTuple
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Nat.card (RootBoxMultiplierTuple P) = primeUnitCount P := by
  classical
  rw [Nat.card_pi]
  calc
    (∏ p : ↥P, Nat.card (ZMod p.val)ˣ) =
        ∏ p : ↥P, (p.val - 1) := by
      apply Fintype.prod_congr
      intro p
      letI : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
      letI : Fintype (ZMod p.val)ˣ := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime (hprime p.val p.property)]
    _ = primeUnitCount P := by
      simpa [primeUnitCount] using
        Finset.prod_coe_sort P (fun p : ℕ ↦ p - 1)

/-- Natural CRT equivalence on unit groups. -/
noncomputable def globalUnitsRootBoxEquiv
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (ZMod (primeProduct P))ˣ ≃ RootBoxMultiplierTuple P := by
  classical
  have hq : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  letI : NeZero (primeProduct P) := ⟨hq.ne'⟩
  letI : Fintype (ZMod (primeProduct P))ˣ := Fintype.ofFinite _
  letI : Fintype (RootBoxMultiplierTuple P) := Fintype.ofFinite _
  apply Equiv.ofBijective (globalUnitToRootBoxTuple P hprime)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · exact globalUnitToRootBoxTuple_injective P hprime
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_rootBoxMultiplierTuple P hprime, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient,
      totient_primeProduct_eq_primeUnitCount P hprime]

@[simp] theorem globalUnitsRootBoxEquiv_apply
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (u : (ZMod (primeProduct P))ˣ) :
    globalUnitsRootBoxEquiv P hprime u =
      globalUnitToRootBoxTuple P hprime u := rfl

/-- F-068 transported from local tuples to ordinary global unit classes. -/
theorem normalized_sum_globalUnitLeastHit_le
    (P : Finset ℕ) (K Z : ℕ) (hK : 1 < K)
    (hZ : 1 ≤ Z) (hP : 0 < P.card)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ P,
      2 * P.card * K ^ P.card ≤ p - 1)
    (hratSize : ∀ p ∈ P, 4 * P.card * K ≤ p - 1)
    (hZsize : 8 * P.card * (K * K - 1) ≤ Z)
    (hRq : K ^ P.card ≤ primeProduct P) :
    (∑ u : (ZMod (primeProduct P))ˣ,
      (rootBoxTupleLeastHit P K (by omega) hprime
        (globalUnitsRootBoxEquiv P hprime u) : ℝ)) /
        (primeUnitCount P : ℝ) ≤
      (2 + (P.card : ℝ) *
        (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
          160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))) *
        ((primeProduct P : ℝ) / ((K ^ P.card : ℕ) : ℝ)) := by
  have hmean := normalized_sum_rootBoxTupleLeastHit_le P K Z hK hZ hP
    hprime hKp hK2p hlarge hZp hZ2p hareaSize hratSize hZsize hRq
  have hsum := Equiv.sum_comp (globalUnitsRootBoxEquiv P hprime)
    (fun h : RootBoxMultiplierTuple P ↦
      (rootBoxTupleLeastHit P K (by omega) hprime h : ℝ))
  have hUniverse : rootBoxMultiplierUniverse P hprime =
      (Finset.univ : Finset (RootBoxMultiplierTuple P)) := by
    apply Finset.eq_univ_of_card
    rw [card_rootBoxMultiplierUniverse P hprime,
      ← Nat.card_eq_fintype_card,
      natCard_rootBoxMultiplierTuple P hprime]
  rw [hsum, ← hUniverse]
  exact hmean

/-- F-069 for the natural global unit class of `m`. -/
theorem t_le_mul_globalUnitLeastHit
    (P : Finset ℕ) (K m : ℕ) (hK : 0 < K) (hm : 0 < m)
    (hprime : ∀ p ∈ P, p.Prime)
    (hcop : m.Coprime (primeProduct P)) :
    t K (m * primeProduct P) ≤ m *
      rootBoxTupleLeastHit P K hK hprime
        (globalUnitsRootBoxEquiv P hprime
          (ZMod.unitOfCoprime m hcop)) := by
  apply t_le_mul_rootBoxTupleLeastHit P K m hK hm hprime hcop
  intro p
  rw [globalUnitsRootBoxEquiv_apply]
  exact globalUnitToRootBoxTuple_unitOfCoprime P hprime m hcop p

end OpenProofs.Lib.P394Imported
end

/- Source unit: GeneralRootSieve.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GeneralRootSieve.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Fixed-modulus Brun aggregate for a general block length
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

noncomputable local instance zmodUnitsFintypeGeneralRootSieve (q : ℕ) :
    Fintype (ZMod q)ˣ := Fintype.ofFinite _

/-- `t_K(mq)` mass over positive, coprime, sifted quotients. -/
noncomputable def tKMulCoprimeSiftedMass
    (K : ℕ) (P : Finset ℕ) (M q : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1),
    if hm : 0 < m then
      if hcop : m.Coprime q then
        if badPrimeSet P m = ∅ then (t K (m * q) : ℝ) else 0
      else 0
    else 0

/-- Weighted sifted mass attached to an arbitrary nonnegative function on
unit residue classes. -/
noncomputable def unitWeightedSiftedMass
    (P : Finset ℕ) (M q : ℕ) (L : (ZMod q)ˣ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1),
    if hm : 0 < m then
      if hcop : m.Coprime q then
        if badPrimeSet P m = ∅ then
          (m : ℝ) * L (ZMod.unitOfCoprime m hcop)
        else 0
      else 0
    else 0

/-- Partition an arbitrary unit-class weight into residue progressions. -/
theorem unitWeightedSiftedMass_eq_sum_units
    (P : Finset ℕ) (M q : ℕ) (hq : 0 < q)
    (L : (ZMod q)ˣ → ℝ) :
    unitWeightedSiftedMass P M q L =
      ∑ a : (ZMod q)ˣ,
        L a * siftedMass (residueClassUpTo M q (unitResidue q a))
          (fun m : ℕ ↦ (m : ℝ)) (badPrimeSet P) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let F : (ZMod q)ˣ → ℕ → ℝ := fun a m ↦
    if 0 < m ∧ badPrimeSet P m = ∅ then L a * (m : ℝ) else 0
  have hfilter : ∀ m : ℕ,
      (Finset.univ.filter (fun a : (ZMod q)ˣ ↦ unitResidue q a = m % q)) =
        if hcop : m.Coprime q then {ZMod.unitOfCoprime m hcop} else ∅ := by
    intro m
    split_ifs with hcop
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact unitResidue_eq_mod_iff_eq_unitOfCoprime hq hcop a
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hres
        exact (hcop (coprime_of_mod_eq_unitResidue hq a hres.symm)).elim
      · intro ha
        simp at ha
  have hpartition :
      (∑ a : (ZMod q)ˣ,
        ∑ m ∈ residueClassUpTo M q (unitResidue q a), F a m) =
      ∑ m ∈ Finset.range (M + 1),
        if hcop : m.Coprime q then F (ZMod.unitOfCoprime m hcop) m else 0 := by
    calc
      (∑ a : (ZMod q)ˣ,
        ∑ m ∈ residueClassUpTo M q (unitResidue q a), F a m) =
        ∑ a : (ZMod q)ˣ, ∑ m ∈ Finset.range (M + 1),
          if unitResidue q a = m % q then F a m else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        unfold residueClassUpTo
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m hm
        by_cases h : m % q = unitResidue q a
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      _ = ∑ m ∈ Finset.range (M + 1), ∑ a : (ZMod q)ˣ,
          if unitResidue q a = m % q then F a m else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range (M + 1),
          if hcop : m.Coprime q then F (ZMod.unitOfCoprime m hcop) m else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [← Finset.sum_filter, hfilter m]
        split_ifs <;> simp
  have hnatural : unitWeightedSiftedMass P M q L =
      ∑ m ∈ Finset.range (M + 1),
        if hcop : m.Coprime q then F (ZMod.unitOfCoprime m hcop) m else 0 := by
    unfold unitWeightedSiftedMass
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hmpos : 0 < m
    · rw [dif_pos hmpos]
      by_cases hcop : m.Coprime q
      · rw [dif_pos hcop, dif_pos hcop]
        by_cases hsift : badPrimeSet P m = ∅
        · rw [if_pos hsift]
          simp [F, hmpos, hsift]
          ring
        · rw [if_neg hsift]
          simp [F, hmpos, hsift]
      · rw [dif_neg hcop, dif_neg hcop]
    · rw [dif_neg hmpos]
      by_cases hcop : m.Coprime q
      · rw [dif_pos hcop]
        simp [F, hmpos]
      · rw [dif_neg hcop]
  rw [hnatural, ← hpartition]
  apply Finset.sum_congr rfl
  intro a ha
  unfold siftedMass F
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hsift : badPrimeSet P m = ∅
  · rw [if_pos hsift]
    by_cases hmpos : 0 < m
    · rw [if_pos ⟨hmpos, hsift⟩]
    · have hmzero : m = 0 := Nat.eq_zero_of_not_pos hmpos
      subst m
      simp
  · rw [if_neg hsift]
    have hpair : ¬(0 < m ∧ badPrimeSet P m = ∅) := fun h ↦ hsift h.2
    rw [if_neg hpair]
    ring

/-- F-070 gives the pointwise root-weight majorant for every sifted quotient. -/
theorem tKMulCoprimeSiftedMass_le_unitLeastHit
    (K : ℕ) (S Q : Finset ℕ) (M : ℕ) (hK : 0 < K)
    (hQprime : ∀ p ∈ Q, p.Prime) :
    tKMulCoprimeSiftedMass K S M (primeProduct Q) ≤
      unitWeightedSiftedMass S M (primeProduct Q) (fun a ↦
        rootBoxTupleLeastHit Q K hK hQprime
          (globalUnitsRootBoxEquiv Q hQprime a)) := by
  unfold tKMulCoprimeSiftedMass unitWeightedSiftedMass
  apply Finset.sum_le_sum
  intro m hm
  by_cases hmpos : 0 < m
  · rw [dif_pos hmpos, dif_pos hmpos]
    by_cases hcop : m.Coprime (primeProduct Q)
    · rw [dif_pos hcop, dif_pos hcop]
      by_cases hsift : badPrimeSet S m = ∅
      · rw [if_pos hsift, if_pos hsift]
        have ht := t_le_mul_globalUnitLeastHit Q K m hK hmpos hQprime hcop
        have htR : (t K (m * primeProduct Q) : ℝ) ≤
            (m * rootBoxTupleLeastHit Q K hK hQprime
              (globalUnitsRootBoxEquiv Q hQprime
                (ZMod.unitOfCoprime m hcop)) : ℕ) := by
          exact_mod_cast ht
        push_cast at htR
        exact htR
      · rw [if_neg hsift, if_neg hsift]
    · rw [dif_neg hcop, dif_neg hcop]
  · rw [dif_neg hmpos, dif_neg hmpos]

/-- Complete fixed-selected-modulus Brun bound for a general block length.
The factor `W` is F-068's explicit linear polynomial in `|Q|`. -/
theorem tKMulCoprimeSiftedMass_le_brun
    (K Z : ℕ) (S Q : Finset ℕ) (M Rbrun : ℕ)
    (hK : 1 < K) (hZ : 1 ≤ Z) (hQ : 0 < Q.card)
    (hQprime : ∀ p ∈ Q, p.Prime)
    (hKp : ∀ p ∈ Q, K < p) (hK2p : ∀ p ∈ Q, K * K < p)
    (hlarge : ∀ p ∈ Q, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ Q, Z ≤ p) (hZ2p : ∀ p ∈ Q, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ Q, 2 * Q.card * K ^ Q.card ≤ p - 1)
    (hratSize : ∀ p ∈ Q, 4 * Q.card * K ≤ p - 1)
    (hZsize : 8 * Q.card * (K * K - 1) ≤ Z)
    (hRq : K ^ Q.card ≤ primeProduct Q)
    (hSprime : ∀ p ∈ S, p.Prime)
    (hcopS : ∀ p ∈ S, (primeProduct Q).Coprime p)
    (hR : Even Rbrun)
    (htail :
      (∑ p ∈ S, (1 / (p : ℝ))) ^ (Rbrun + 1) /
          ((Rbrun + 1).factorial : ℝ) ≤
        localEulerProduct S (fun p ↦ 1 / (p : ℝ))) :
    tKMulCoprimeSiftedMass K S M (primeProduct Q) ≤
      ((((M : ℝ) ^ 2 / (primeProduct Q : ℝ)) *
          localEulerProduct S (fun p ↦ 1 / (p : ℝ)) +
        (truncatedSubsets S Rbrun).card * (2 * (M : ℝ))) *
        (primeUnitCount Q : ℝ)) *
      ((2 + (Q.card : ℝ) *
        (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
          160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))) *
        ((primeProduct Q : ℝ) / ((K ^ Q.card : ℕ) : ℝ))) := by
  have hq : 0 < primeProduct Q := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hQprime p hp).pos
  letI : NeZero (primeProduct Q) := ⟨hq.ne'⟩
  let L : (ZMod (primeProduct Q))ˣ → ℝ := fun a ↦
    rootBoxTupleLeastHit Q K (by omega) hQprime
      (globalUnitsRootBoxEquiv Q hQprime a)
  apply (tKMulCoprimeSiftedMass_le_unitLeastHit K S Q M
    (by omega) hQprime).trans
  rw [unitWeightedSiftedMass_eq_sum_units S M (primeProduct Q) hq L]
  let Xmain : ℝ := ((M : ℝ) ^ 2 / (primeProduct Q : ℝ)) *
    localEulerProduct S (fun p ↦ 1 / (p : ℝ)) +
      (truncatedSubsets S Rbrun).card * (2 * (M : ℝ))
  let W : ℝ := (2 + (Q.card : ℝ) *
    (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
      160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1)))
  have hL0 : ∀ a : (ZMod (primeProduct Q))ˣ, 0 ≤ L a := by
    intro a
    dsimp [L]
    positivity
  have hclass : ∀ a : (ZMod (primeProduct Q))ˣ,
      siftedMass (residueClassUpTo M (primeProduct Q)
        (unitResidue (primeProduct Q) a))
          (fun m : ℕ ↦ (m : ℝ)) (badPrimeSet S) ≤ Xmain := by
    intro a
    have ha_lt : unitResidue (primeProduct Q) a < primeProduct Q :=
      ZMod.val_lt (a : ZMod (primeProduct Q))
    have hsieve := primeSiftedMass_le_two_product_add_error
      S hSprime (M := M) (q := primeProduct Q)
      (h := unitResidue (primeProduct Q) a) (R := Rbrun)
      hq ha_lt hcopS hR htail
    dsimp [Xmain]
    convert hsieve using 1 <;> ring
  have hsumL := normalized_sum_globalUnitLeastHit_le Q K Z hK hZ hQ
    hQprime hKp hK2p hlarge hZp hZ2p hareaSize hratSize hZsize hRq
  have hphi : (0 : ℝ) < primeUnitCount Q := by
    exact_mod_cast (show 0 < primeUnitCount Q by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have hp2 := (hQprime p hp).two_le
        omega)
  have hEuler0 : 0 ≤ localEulerProduct S (fun p ↦ 1 / (p : ℝ)) := by
    apply localEulerProduct_nonneg S (fun p ↦ 1 / (p : ℝ))
    · intro p hp
      positivity
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hSprime p hp).one_le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hSprime p hp).pos
      rw [div_le_iff₀ hp0]
      simpa using hp1
  have hsumL' : (∑ a : (ZMod (primeProduct Q))ˣ, L a) ≤
      (primeUnitCount Q : ℝ) *
        (W * ((primeProduct Q : ℝ) /
          ((K ^ Q.card : ℕ) : ℝ))) := by
    have hscaled := (div_le_iff₀ hphi).mp hsumL
    have htransport := sum_univ_fintype_independent
      (zmodUnitsFintypeGeneralRootSieve (primeProduct Q))
      (OpenProofs.Lib.P394Imported.zmodUnitsFintypeCRT (primeProduct Q)) L
    have hcustom : (∑ a : (ZMod (primeProduct Q))ˣ, L a) ≤
        (2 + (Q.card : ℝ) *
          (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
            160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))) *
          ((primeProduct Q : ℝ) / ((K ^ Q.card : ℕ) : ℝ)) *
            (primeUnitCount Q : ℝ) := by
      rw [htransport]
      simpa [L] using hscaled
    dsimp [W]
    calc
      (∑ a : (ZMod (primeProduct Q))ˣ, L a) ≤
        (2 + (Q.card : ℝ) *
          (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
            160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))) *
          ((primeProduct Q : ℝ) / ((K ^ Q.card : ℕ) : ℝ)) *
            (primeUnitCount Q : ℝ) := hcustom
      _ = (primeUnitCount Q : ℝ) *
          ((2 + (Q.card : ℝ) *
            (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
              160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))) *
            ((primeProduct Q : ℝ) / ((K ^ Q.card : ℕ) : ℝ))) := by ring
  calc
    (∑ a : (ZMod (primeProduct Q))ˣ,
      L a * siftedMass (residueClassUpTo M (primeProduct Q)
        (unitResidue (primeProduct Q) a))
          (fun m : ℕ ↦ (m : ℝ)) (badPrimeSet S)) ≤
        ∑ a : (ZMod (primeProduct Q))ˣ, L a * Xmain := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (hclass a) (hL0 a)
    _ = Xmain * ∑ a : (ZMod (primeProduct Q))ˣ, L a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ ≤ Xmain * ((primeUnitCount Q : ℝ) *
        (W * ((primeProduct Q : ℝ) /
          ((K ^ Q.card : ℕ) : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hsumL' (by
        dsimp [Xmain]
        positivity)
    _ = (Xmain * (primeUnitCount Q : ℝ)) *
        (W * ((primeProduct Q : ℝ) /
          ((K ^ Q.card : ℕ) : ℝ))) := by ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: GeneralMediumDecomposition.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GeneralMediumDecomposition.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Medium-prime decomposition for a general block length
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- The general-`K` fixed-modulus indicator mass is the sum over admissible
medium-prime quotient starts. -/
theorem tKMulCoprimeSiftedMass_eq_sum_admissible
    (K : ℕ) (P : Finset ℕ) (X : ℕ) (T : Finset ℕ) :
    tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T) (primeProduct T) =
      ∑ m ∈ admissibleMediumStarts P X T,
        (t K (m * primeProduct T) : ℝ) := by
  unfold tKMulCoprimeSiftedMass admissibleMediumStarts
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hmpos : 0 < m
  · rw [dif_pos hmpos]
    by_cases hcop : m.Coprime (primeProduct T)
    · rw [dif_pos hcop]
      by_cases hsift : badPrimeSet (P \ T) m = ∅
      · simp [hmpos, hcop, hsift]
      · simp [hmpos, hcop, hsift]
    · simp [hcop]
  · simp [hmpos]

/-- Each good fiber is bounded by its general-`K` fixed-subset sifted mass. -/
theorem sum_tK_goodMediumFiber_le_tKMul
    (K : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {X Q : ℕ} {T : Finset ℕ} :
    (∑ n ∈ goodMediumFiber P X Q T, (t K n : ℝ)) ≤
      tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
        (primeProduct T) := by
  classical
  rw [tKMulCoprimeSiftedMass_eq_sum_admissible]
  let f : ℕ → ℕ := fun n ↦ n / primeProduct T
  have hinj : Set.InjOn f (↑(goodMediumFiber P X Q T)) :=
    div_primeProduct_injective_goodFiber P hprime
  have hsub : (goodMediumFiber P X Q T).image f ⊆
      admissibleMediumStarts P X T :=
    div_primePart_image_goodFiber_subset P hprime
  calc
    (∑ n ∈ goodMediumFiber P X Q T, (t K n : ℝ)) =
        ∑ m ∈ (goodMediumFiber P X Q T).image f,
          (t K (m * primeProduct T) : ℝ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hT : badPrimeSet P n = T := hn'.2
      have hrec := div_primePart_mul_primePart P hprime n
      rw [primePart_eq_primeProduct, hT] at hrec
      rw [hrec]
    _ ≤ ∑ m ∈ admissibleMediumStarts P X T,
          (t K (m * primeProduct T) : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro m hm hnot
      positivity

/-- The good set is exactly partitioned by its selected-prime subset for an
arbitrary block length. -/
theorem sum_tK_goodMediumNumbers_eq_sum_fibers
    (K : ℕ) (P : Finset ℕ) (X Q : ℕ) :
    (∑ n ∈ goodMediumNumbers P X Q, (t K n : ℝ)) =
      ∑ T ∈ smallPrimeSubsets P Q,
        ∑ n ∈ goodMediumFiber P X Q T, (t K n : ℝ) := by
  classical
  symm
  calc
    (∑ T ∈ smallPrimeSubsets P Q,
        ∑ n ∈ goodMediumFiber P X Q T, (t K n : ℝ)) =
      ∑ T ∈ smallPrimeSubsets P Q,
        ∑ n ∈ goodMediumNumbers P X Q,
          if badPrimeSet P n = T then (t K n : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      unfold goodMediumFiber
      rw [Finset.sum_filter]
    _ = ∑ n ∈ goodMediumNumbers P X Q,
        ∑ T ∈ smallPrimeSubsets P Q,
          if badPrimeSet P n = T then (t K n : ℝ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ goodMediumNumbers P X Q, (t K n : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n ∈ Finset.range (X + 1) ∧
          (n ≠ 0 ∧ noSquaredPrime P n ∧ primePart P n ≤ Q) := by
        simpa [goodMediumNumbers] using hn
      have hbadSmall : badPrimeSet P n ∈ smallPrimeSubsets P Q := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (badPrimeSet_subset P n), ?_⟩
        simpa [primePart_eq_primeProduct] using hn'.2.2.2
      rw [Finset.sum_eq_single (badPrimeSet P n)]
      · simp
      · intro T hT hTne
        rw [if_neg]
        exact fun h ↦ hTne h.symm
      · exact fun hnot ↦ (hnot hbadSmall).elim

/-- The total good contribution is bounded by the sum of general-`K`
fixed-subset masses. -/
theorem sum_tK_goodMediumNumbers_le_sum_tKMul
    (K : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) {X Q : ℕ} :
    (∑ n ∈ goodMediumNumbers P X Q, (t K n : ℝ)) ≤
      ∑ T ∈ smallPrimeSubsets P Q,
        tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
          (primeProduct T) := by
  rw [sum_tK_goodMediumNumbers_eq_sum_fibers]
  apply Finset.sum_le_sum
  intro T hT
  exact sum_tK_goodMediumFiber_le_tKMul K P hprime

/-- The trivial bound `t_K(n)≤n` controls squared-prime exceptions for every
positive block length. -/
theorem sum_tK_squaredPrimeException_le
    (K : ℕ) (hK : 0 < K) (P : Finset ℕ) {X z y : ℕ}
    (hz : z ≠ 0) (hzy : z ≤ y)
    (hP : ∀ p ∈ P, z < p ∧ p ≤ y) :
    (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) ≤
      (X : ℝ) ^ 2 / (z : ℝ) := by
  have hpoint : ∀ n ∈ squaredPrimeException P X, (t K n : ℝ) ≤ (X : ℝ) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn'.2.1
    have hnX : n ≤ X := by
      have := Finset.mem_range.mp hn'.1
      omega
    exact_mod_cast (t_le_self hK hnpos).trans hnX
  have hcard := card_squaredPrimeException_le P (X := X) hz hzy hP
  calc
    (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) ≤
        ∑ _n ∈ squaredPrimeException P X, (X : ℝ) :=
      Finset.sum_le_sum hpoint
    _ = (X : ℝ) * (squaredPrimeException P X).card := by simp [mul_comm]
    _ ≤ (X : ℝ) * ((X : ℝ) / (z : ℝ)) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (X : ℝ) ^ 2 / (z : ℝ) := by ring

/-- The trivial bound also controls the large-selected-prime-part tail for
every positive block length. -/
theorem sum_tK_largePrimePart_le_factorial_tail
    (K : ℕ) (hK : 0 < K) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    {R X y : ℕ} (hy : 0 < y) (hPy : ∀ p ∈ P, p ≤ y) :
    (∑ n ∈ largePrimePart P R X y, (t K n : ℝ)) ≤
      (X : ℝ) ^ 2 *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ)) := by
  have hpoint : ∀ n ∈ largePrimePart P R X y,
      (t K n : ℝ) ≤ (X : ℝ) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn'.2.1
    have hnX : n ≤ X := by
      have := Finset.mem_range.mp hn'.1
      omega
    exact_mod_cast (t_le_self hK hnpos).trans hnX
  have hsum : (∑ n ∈ largePrimePart P R X y, (t K n : ℝ)) ≤
      (X : ℝ) * (largePrimePart P R X y).card := by
    calc
      (∑ n ∈ largePrimePart P R X y, (t K n : ℝ)) ≤
          ∑ _n ∈ largePrimePart P R X y, (X : ℝ) :=
        Finset.sum_le_sum hpoint
      _ = (X : ℝ) * (largePrimePart P R X y).card := by
        simp [mul_comm]
  have hcard := card_largePrimePart_le_factorial_tail P hprime
    (R := R) (X := X) (y := y) hy hPy
  calc
    (∑ n ∈ largePrimePart P R X y, (t K n : ℝ)) ≤
        (X : ℝ) * (largePrimePart P R X y).card := hsum
    _ ≤ (X : ℝ) * ((X : ℝ) *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (X : ℝ) ^ 2 *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ)) := by ring

/-- The total general-`K` sum is bounded by the squared, large-prime-part, and
good pieces. -/
theorem sum_tK_le_three_pieces
    (K : ℕ) (P : Finset ℕ) (R X y : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) ≤
      (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) +
      (∑ n ∈ largePrimePart P R X y, (t K n : ℝ)) +
      (∑ n ∈ goodMediumNumbers P X (y ^ R), (t K n : ℝ)) := by
  classical
  rw [← positiveNumbersUpTo_eq_Icc]
  have hcover := positiveNumbersUpTo_subset_exceptions_union_good P R X y
  calc
    (∑ n ∈ positiveNumbersUpTo X, (t K n : ℝ)) ≤
        ∑ n ∈ squaredPrimeException P X ∪
          (largePrimePart P R X y ∪ goodMediumNumbers P X (y ^ R)),
            (t K n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hcover
      intro n hn hnot
      positivity
    _ ≤ (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) +
        ∑ n ∈ largePrimePart P R X y ∪ goodMediumNumbers P X (y ^ R),
          (t K n : ℝ) := by
      apply sum_union_le_add
      intro n hn
      positivity
    _ ≤ (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) +
        ((∑ n ∈ largePrimePart P R X y, (t K n : ℝ)) +
          ∑ n ∈ goodMediumNumbers P X (y ^ R), (t K n : ℝ)) := by
      apply _root_.add_le_add_right
      apply sum_union_le_add
      intro n hn
      positivity
    _ = _ := by ring

/-- Finite reduction of the full general-`K` sum to fixed selected-prime
masses, before estimating those masses. -/
theorem finite_general_medium_decomposition
    (K : ℕ) (hK : 0 < K) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    {X R y z : ℕ} (hz : z ≠ 0) (hzy : z ≤ y)
    (hPinterval : ∀ p ∈ P, z < p ∧ p ≤ y) :
    (∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) ≤
      (X : ℝ) ^ 2 / (z : ℝ) +
      (X : ℝ) ^ 2 *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ)) +
      ∑ T ∈ smallPrimeSubsets P (y ^ R),
        tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
          (primeProduct T) := by
  have hpieces := sum_tK_le_three_pieces K P R X y
  have hsquare := sum_tK_squaredPrimeException_le K hK P
    (X := X) hz hzy hPinterval
  have hlarge := sum_tK_largePrimePart_le_factorial_tail K hK P hprime
    (R := R) (X := X) (y := y) (by omega)
      (fun p hp ↦ (hPinterval p hp).2)
  have hgood := sum_tK_goodMediumNumbers_le_sum_tKMul K P hprime
    (X := X) (Q := y ^ R)
  linarith

end OpenProofs.Lib.P394Imported
end
