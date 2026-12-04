import FormalConjectures.Wikipedia.SteinerSystem

set_option maxHeartbeats 1000000

/-!
# `SteinerSystems.steiner_system_5_8_24`

Upstream: `SteinerSystems.steiner_system_5_8_24` (category research solved), `FormalConjectures/Wikipedia/SteinerSystem.lean` line 253.
Proof idea: Construct the large Witt design `S(5, 8, 24)` from the 759 octads (weight-8 codewords)
of the extended binary Golay code `𝒢₂₄ = {(x, B x) : x ∈ 𝔽₂¹²}`, where `B` is the 12×12 Paley
parity matrix over `ZMod 2`. Small 12×12 finite checks (`decide`) verify `B * Bᵀ = I₁₂`,
`Bᵀ * B = I₁₂`, row/column weights in `{7, 11}`, pairwise column-sum weight `6`, and `B · 1 = 1`.
From these alone:
1. `𝒢₂₄` is self-dual (`C⊥ = C`), doubly-even (`4 ∣ wt(c)`), contains the all-ones vector, and has
   minimum weight `≥ 8` (no weight-4 codeword can exist because `wt(x) ∈ {1, 2}` gives weight `≥ 8`
   and `wt(x) = 3, wt(Bx) = 1` forces `x = Bᵀ e_k` to be a row of `B`, which has weight `7` or `11`).
2. The 4th-moment character sum `∑_{c ∈ 𝒢₂₄} (24 - 2 wt(c))⁴ = 1680 · 4096` immediately forces the
   number of octads to equal `A₈ = (1680 · 4096 - 2 · 24⁴) / (2 · 8⁴) = 759`.
3. Two distinct octads have symmetric difference of weight `≥ 8`, so they meet in at most `4` points.
   Hence every 5-subset lies in at most one octad; double-counting `759 * C(8, 5) = 42504 = C(24, 5)`
   forces every 5-subset to lie in a unique octad.
-/

open SteinerSystems

namespace OpenProofs.SteinerSystems

private def isGolayNonRes (d : ℕ) : Bool :=
  d == 0 || d == 2 || d == 6 || d == 7 || d == 8 || d == 10

private def golayB : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then 0 else 1
    else if j.val = 0 then
      1
    else if isGolayNonRes ((j.val + 11 - i.val) % 11) then 1 else 0

private def wt {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, if v i = 0 then 0 else 1

private def overlap {n : ℕ} (u v : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, if u i ≠ 0 ∧ v i ≠ 0 then 1 else 0

private def e12 (i : Fin 12) : Fin 12 → ZMod 2 := Pi.single i 1

private def e24 (i : Fin 24) : Fin 24 → ZMod 2 := Pi.single i 1

private lemma zmod2_eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

private lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

private lemma zmod2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

private lemma zmod2_eq_one_of_add_one_eq_zero : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide

private lemma nat_dvd_four_step {a b c d : ℕ} (ha : 4 ∣ a) (hb : 4 ∣ b) (hc : 2 ∣ c)
    (hrel : d + 2 * c = a + b) : 4 ∣ d := by
  omega

private lemma nat_cases_four {a b : ℕ} (ha : a ≠ 0) (hab : a + b = 4) :
    (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 0) := by
  omega

private lemma nat_ge_eight_of_dvd_four {w : ℕ} (h4 : 4 ∣ w) (h0 : w ≠ 0) (h4ne : w ≠ 4) :
    8 ≤ w := by
  omega

private lemma nat_sub_of_add_eq {a b n : ℕ} (h : a + b = n) : a = n - b := by
  omega

private lemma nat_wt_cases_24 {w : ℕ} (hle : w ≤ 24) (h4 : 4 ∣ w) (h8 : 8 ≤ w) (h8' : 8 ≤ 24 - w) :
    w = 0 ∨ w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 24 := by
  omega

private lemma nat_overlap_le_four {d o : ℕ} (hd : 8 ≤ d) (hrel : d + 2 * o = 8 + 8) : o ≤ 4 := by
  omega

private lemma wt_ones_24 : wt (fun _ : Fin 24 => (1 : ZMod 2)) = 24 := by
  unfold wt
  simp

private lemma append_castAdd12 (u v : Fin 12 → ZMod 2) (j : Fin 12) :
    Fin.append u v (Fin.castAdd 12 j) = u j :=
  Fin.append_left u v j

private lemma append_addNat12 (u v : Fin 12 → ZMod 2) (j : Fin 12) :
    Fin.append u v (Fin.addNat j 12) = v j := by
  rw [show Fin.addNat j 12 = Fin.natAdd 12 j from Fin.ext (by simp [Nat.add_comm]),
    Fin.append_right]

private lemma golayB_mul_transpose_entry :
    ∀ i j : Fin 12, (∑ k : Fin 12, golayB i k * golayB j k) = if i = j then 1 else 0 := by
  decide

private lemma golayB_transpose_mul_entry :
    ∀ i j : Fin 12, (∑ k : Fin 12, golayB k i * golayB k j) = if i = j then 1 else 0 := by
  decide

private lemma golayB_mul_transpose : golayB * golayB.transpose = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    golayB_mul_transpose_entry i j

private lemma golayB_transpose_mul : golayB.transpose * golayB = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    golayB_transpose_mul_entry i j

private lemma golayB_row_wt :
    ∀ i : Fin 12, wt (fun j => golayB i j) = 7 ∨ wt (fun j => golayB i j) = 11 := by
  decide

private lemma golayB_col_wt :
    ∀ j : Fin 12, wt (fun i => golayB i j) = 7 ∨ wt (fun i => golayB i j) = 11 := by
  decide

private lemma golayB_col_add_wt :
    ∀ j₁ j₂ : Fin 12, j₁ ≠ j₂ → wt (fun i => golayB i j₁ + golayB i j₂) = 6 := by
  decide

private lemma golayB_mulVec_ones_entry :
    ∀ i : Fin 12, (∑ j : Fin 12, golayB i j) = 1 := by
  decide

private lemma golayB_mulVec_e12 (r : Fin 12) :
    golayB.mulVec (e12 r) = fun i => golayB i r := by
  ext i
  simp only [Matrix.mulVec, e12, dotProduct_single, mul_one]

private lemma golayB_transpose_mulVec_e12 (k : Fin 12) :
    golayB.transpose.mulVec (e12 k) = fun j => golayB k j := by
  ext j
  simp only [Matrix.mulVec, Matrix.transpose_apply, e12, dotProduct_single, mul_one]

private def encode (x : Fin 12 → ZMod 2) : Fin 24 → ZMod 2 :=
  Fin.append x (golayB.mulVec x)

private lemma encode_add (x y : Fin 12 → ZMod 2) :
    encode (x + y) = encode x + encode y := by
  ext i
  refine Fin.addCases (m := 12) (n := 12) (fun j => ?_) (fun j => ?_) i
  · simp only [encode, Pi.add_apply, append_castAdd12]
  · simp only [encode, Pi.add_apply, Fin.append_right, append_addNat12, Matrix.mulVec_add]

private lemma encode_zero : encode 0 = 0 := by
  ext i
  refine Fin.addCases (m := 12) (n := 12) (fun j => ?_) (fun j => ?_) i
  · simp only [encode, Pi.zero_apply, append_castAdd12]
  · simp only [encode, Pi.zero_apply, Fin.append_right, append_addNat12, Matrix.mulVec_zero]

private lemma encode_ones : encode (fun _ => 1) = (fun _ => 1) := by
  ext i
  refine Fin.addCases (m := 12) (n := 12) (fun j => ?_) (fun j => ?_) i
  · simp only [encode, append_castAdd12]
  · simp only [encode, Fin.append_right, append_addNat12, Matrix.mulVec, dotProduct, mul_one]
    exact golayB_mulVec_ones_entry j

private lemma encode_injective : Function.Injective encode := by
  intro x y h
  ext j
  have := congrFun h (Fin.castAdd 12 j)
  simpa only [encode, append_castAdd12] using this

private lemma wt_append (u v : Fin 12 → ZMod 2) :
    wt (Fin.append u v) = wt u + wt v := by
  unfold wt
  rw [Fin.sum_univ_add]
  simp only [append_castAdd12, Fin.append_right, append_addNat12]

private lemma wt_eq_card_filter {n : ℕ} (v : Fin n → ZMod 2) :
    wt v = (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  unfold wt
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : v i = 0 <;> simp [h]

private lemma wt_eq_zero_iff {n : ℕ} (v : Fin n → ZMod 2) : wt v = 0 ↔ v = 0 := by
  rw [wt_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i
    simpa using h (Finset.mem_univ i)
  · intro h i _
    simp [h]

private lemma eq_e12_of_wt_one {v : Fin 12 → ZMod 2} (hv : wt v = 1) :
    ∃ r : Fin 12, v = e12 r := by
  have hcard : (Finset.univ.filter fun i : Fin 12 => v i ≠ 0).card = 1 := by
    rw [← wt_eq_card_filter]; exact hv
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  refine ⟨r, ?_⟩
  ext i
  by_cases hir : i = r
  · rw [hir]
    have hmem : r ∈ Finset.univ.filter fun j : Fin 12 => v j ≠ 0 := by rw [hr]; simp
    have hne : v r ≠ 0 := (Finset.mem_filter.mp hmem).2
    rw [e12, Pi.single_eq_same]
    exact zmod2_eq_one_of_ne_zero _ hne
  · have hnot : i ∉ Finset.univ.filter fun j : Fin 12 => v j ≠ 0 := by rw [hr]; simp [hir]
    have hv0 : v i = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    rw [e12, Pi.single_eq_of_ne hir, hv0]

private lemma eq_e12_add_of_wt_two {v : Fin 12 → ZMod 2} (hv : wt v = 2) :
    ∃ r s : Fin 12, r ≠ s ∧ v = e12 r + e12 s := by
  have hcard : (Finset.univ.filter fun i : Fin 12 => v i ≠ 0).card = 2 := by
    rw [← wt_eq_card_filter]; exact hv
  obtain ⟨r, s, hrs, hrs_eq⟩ := Finset.card_eq_two.mp hcard
  refine ⟨r, s, hrs, ?_⟩
  ext i
  by_cases hir : i = r
  · rw [hir]
    have hmem : r ∈ Finset.univ.filter fun j : Fin 12 => v j ≠ 0 := by rw [hrs_eq]; simp
    have hne : v r ≠ 0 := (Finset.mem_filter.mp hmem).2
    simp only [Pi.add_apply, e12, Pi.single_eq_same, Pi.single_eq_of_ne hrs, add_zero]
    exact zmod2_eq_one_of_ne_zero _ hne
  · by_cases his : i = s
    · rw [his]
      have hmem : s ∈ Finset.univ.filter fun j : Fin 12 => v j ≠ 0 := by rw [hrs_eq]; simp
      have hne : v s ≠ 0 := (Finset.mem_filter.mp hmem).2
      simp only [Pi.add_apply, e12, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hrs), zero_add]
      exact zmod2_eq_one_of_ne_zero _ hne
    · have hnot : i ∉ Finset.univ.filter fun j : Fin 12 => v j ≠ 0 := by
        rw [hrs_eq]; simp [hir, his]
      have hv0 : v i = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp only [Pi.add_apply, e12, Pi.single_eq_of_ne hir, Pi.single_eq_of_ne his, add_zero, hv0]

private lemma wt_add_two_overlap {n : ℕ} (u v : Fin n → ZMod 2) :
    wt (u + v) + 2 * overlap u v = wt u + wt v := by
  unfold wt overlap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : ∀ a b : ZMod 2,
      (if a + b = 0 then 0 else 1) + 2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) =
      (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) := by
    decide
  exact h0 (u i) (v i)

private lemma overlap_cast_zmod2 {n : ℕ} (u v : Fin n → ZMod 2) :
    ((overlap u v : ℕ) : ZMod 2) = dotProduct u v := by
  unfold overlap dotProduct
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : ∀ a b : ZMod 2,
      (((if a ≠ 0 ∧ b ≠ 0 then 1 else 0 : ℕ) : ZMod 2)) = a * b := by
    decide
  exact h0 (u i) (v i)

private lemma dotProduct_append (u₁ u₂ v₁ v₂ : Fin 12 → ZMod 2) :
    dotProduct (Fin.append u₁ u₂) (Fin.append v₁ v₂) = dotProduct u₁ v₁ + dotProduct u₂ v₂ := by
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp only [append_castAdd12, Fin.append_right, append_addNat12]

private lemma encode_self_orthogonal (x y : Fin 12 → ZMod 2) :
    dotProduct (encode x) (encode y) = 0 := by
  unfold encode
  rw [dotProduct_append]
  have h2 : dotProduct (golayB.mulVec x) (golayB.mulVec y) = dotProduct x y := by
    calc
      dotProduct (golayB.mulVec x) (golayB.mulVec y)
          = dotProduct (Matrix.vecMul (golayB.mulVec x) golayB) y :=
            Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (golayB.transpose.mulVec (golayB.mulVec x)) y := by
            rw [← Matrix.mulVec_transpose]
      _ = dotProduct ((golayB.transpose * golayB).mulVec x) y := by
            rw [Matrix.mulVec_mulVec]
      _ = dotProduct x y := by rw [golayB_transpose_mul, Matrix.one_mulVec]
  rw [h2]
  exact zmod2_add_self _

private lemma mem_code_of_orthogonal (v : Fin 24 → ZMod 2)
    (hv : ∀ x : Fin 12 → ZMod 2, dotProduct v (encode x) = 0) :
    ∃ x : Fin 12 → ZMod 2, encode x = v := by
  let v₁ : Fin 12 → ZMod 2 := fun i => v (Fin.castAdd 12 i)
  let v₂ : Fin 12 → ZMod 2 := fun i => v (Fin.natAdd 12 i)
  have hv_app : v = Fin.append v₁ v₂ := by
    ext i
    refine Fin.addCases (m := 12) (n := 12) (fun j => ?_) (fun j => ?_) i
    · simp only [append_castAdd12, v₁]
    · simp only [Fin.append_right, append_addNat12, v₂]
  have hv1 : v₁ = golayB.transpose.mulVec v₂ := by
    ext i
    have h0 := hv (e12 i)
    rw [hv_app, encode, dotProduct_append, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] at h0
    simp only [e12, dotProduct_single, mul_one] at h0
    exact zmod2_eq_of_add_eq_zero _ _ h0
  refine ⟨v₁, ?_⟩
  rw [hv_app, encode]
  congr 1
  rw [hv1, Matrix.mulVec_mulVec, golayB_mul_transpose, Matrix.one_mulVec]

private lemma encode_four_dvd_wt (x : Fin 12 → ZMod 2) : 4 ∣ wt (encode x) := by
  have hstep : ∀ s : Finset (Fin 12), 4 ∣ wt (encode (fun i => if i ∈ s then 1 else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun _ : Fin 12 => (0 : ZMod 2)) = 0 := rfl
      simp [h0, encode_zero, wt]
    | @insert a s ha ih =>
      have heq : (fun i : Fin 12 => if i ∈ insert a s then (1 : ZMod 2) else 0) =
          e12 a + (fun i : Fin 12 => if i ∈ s then 1 else 0) := by
        ext i
        by_cases hia : i = a
        · rw [hia]; simp [e12, ha]
        · simp [e12, hia, Pi.single_eq_of_ne hia]
      rw [heq, encode_add]
      have hsingle : 4 ∣ wt (encode (e12 a)) := by
        unfold encode
        rw [wt_append]
        have hw1 : wt (e12 a) = 1 := by
          rw [wt_eq_card_filter]
          have hfilt : Finset.univ.filter (fun i : Fin 12 => e12 a i ≠ 0) = {a} := by
            ext i
            rw [Finset.mem_filter, Finset.mem_singleton]
            simp only [Finset.mem_univ, true_and, e12]
            by_cases hia : i = a
            · rw [hia, Pi.single_eq_same]; simp
            · rw [Pi.single_eq_of_ne hia]; simp [hia]
          rw [hfilt, Finset.card_singleton]
        rw [hw1, golayB_mulVec_e12]
        rcases golayB_col_wt a with h7 | h11
        · rw [h7]; decide
        · rw [h11]; decide
      have hrel := wt_add_two_overlap (encode (e12 a))
        (encode (fun i => if i ∈ s then 1 else 0))
      have hov_mod : ((overlap (encode (e12 a))
          (encode (fun i => if i ∈ s then 1 else 0)) : ℕ) : ZMod 2) = 0 := by
        rw [overlap_cast_zmod2, encode_self_orthogonal]
      have hov_even : 2 ∣ overlap (encode (e12 a))
          (encode (fun i => if i ∈ s then 1 else 0)) :=
        (ZMod.natCast_eq_zero_iff _ 2).mp hov_mod
      exact nat_dvd_four_step hsingle ih hov_even hrel
  have hx : x = fun i => if i ∈ Finset.univ.filter (fun i => x i ≠ 0) then 1 else 0 := by
    ext i
    have h0 : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
    simpa using h0 (x i)
  rw [hx]
  exact hstep _

private lemma encode_min_weight {x : Fin 12 → ZMod 2} (hx : x ≠ 0) :
    8 ≤ wt (encode x) := by
  have h4 := encode_four_dvd_wt x
  have hne0 : wt (encode x) ≠ 0 := by
    intro h0
    exact hx (encode_injective (by rw [(wt_eq_zero_iff _).mp h0, encode_zero]))
  have hne4 : wt (encode x) ≠ 4 := by
    intro hwt4
    have hsplit : wt x + wt (golayB.mulVec x) = 4 := by
      rw [encode, wt_append] at hwt4
      exact hwt4
    have hx0 : wt x ≠ 0 := fun h => hx ((wt_eq_zero_iff x).mp h)
    rcases nat_cases_four hx0 hsplit with ⟨hwx, hwy⟩ | ⟨hwx, hwy⟩ | ⟨hwx, hwy⟩ | ⟨hwx, hwy⟩
    · obtain ⟨r, rfl⟩ := eq_e12_of_wt_one hwx
      rw [golayB_mulVec_e12] at hwy
      rcases golayB_col_wt r with h7 | h11
      · exact absurd (hwy.symm.trans h7) (by decide)
      · exact absurd (hwy.symm.trans h11) (by decide)
    · obtain ⟨r, s, hrs, rfl⟩ := eq_e12_add_of_wt_two hwx
      rw [Matrix.mulVec_add, golayB_mulVec_e12, golayB_mulVec_e12] at hwy
      have h6 := golayB_col_add_wt r s hrs
      change wt (fun i => golayB i r + golayB i s) = 2 at hwy
      exact absurd (hwy.symm.trans h6) (by decide)
    · obtain ⟨k, hk⟩ := eq_e12_of_wt_one hwy
      have hxrow : x = fun j => golayB k j := by
        calc
          x = (golayB.transpose * golayB).mulVec x := by
                rw [golayB_transpose_mul, Matrix.one_mulVec]
          _ = golayB.transpose.mulVec (golayB.mulVec x) := by rw [Matrix.mulVec_mulVec]
          _ = golayB.transpose.mulVec (e12 k) := by rw [hk]
          _ = fun j => golayB k j := golayB_transpose_mulVec_e12 k
      rw [hxrow] at hwx
      rcases golayB_row_wt k with h7 | h11
      · exact absurd (hwx.symm.trans h7) (by decide)
      · exact absurd (hwx.symm.trans h11) (by decide)
    · have hy0 : golayB.mulVec x = 0 := (wt_eq_zero_iff _).mp hwy
      have hx_zero : x = 0 := by
        calc
          x = (golayB.transpose * golayB).mulVec x := by
                rw [golayB_transpose_mul, Matrix.one_mulVec]
          _ = golayB.transpose.mulVec (golayB.mulVec x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hy0, Matrix.mulVec_zero]
      exact hx hx_zero
  exact nat_ge_eight_of_dvd_four h4 hne0 hne4

private def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sum_chi_eq (c : Fin 24 → ZMod 2) :
    (∑ i : Fin 24, chi (c i)) = 24 - 2 * (wt c : ℤ) := by
  unfold wt
  rw [Nat.cast_sum, Finset.mul_sum]
  have h24 : (24 : ℤ) = ∑ _i : Fin 24, (1 : ℤ) := by simp
  rw [h24, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : ∀ a : ZMod 2, chi a = 1 - 2 * ((if a = 0 then 0 else 1 : ℕ) : ℤ) := by decide
  exact h0 (c i)

private lemma sum_chi_dotProduct (v : Fin 24 → ZMod 2) :
    (∑ x : Fin 12 → ZMod 2, chi (dotProduct v (encode x))) =
      if ∀ x, dotProduct v (encode x) = 0 then 4096 else 0 := by
  by_cases hall : ∀ x, dotProduct v (encode x) = 0
  · rw [if_pos hall]
    have hconst : ∀ x : Fin 12 → ZMod 2, chi (dotProduct v (encode x)) = 1 := fun x => by
      rw [hall x]; rfl
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨x₀, hx₀⟩ := hall
    have hx₀1 : dotProduct v (encode x₀) = 1 := zmod2_eq_one_of_ne_zero _ hx₀
    let S : ℤ := ∑ x : Fin 12 → ZMod 2, chi (dotProduct v (encode x))
    have hshift : S = -S := by
      calc S = ∑ x : Fin 12 → ZMod 2, chi (dotProduct v (encode (x + x₀))) :=
            (Fintype.sum_equiv (Equiv.addRight x₀) _ _ (fun _ => rfl)).symm
        _ = ∑ x : Fin 12 → ZMod 2, -(chi (dotProduct v (encode x))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [encode_add, dotProduct_add, hx₀1, chi_add]
            have h1 : chi 1 = -1 := rfl
            rw [h1]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

private lemma single_four_sum_eq_zero_iff (i j k l : Fin 24) :
    (e24 i + e24 j + e24 k + e24 l = 0) ↔
      (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  constructor
  · intro h
    have hi : (e24 i + e24 j + e24 k + e24 l) i = 0 := by
      rw [h]; rfl
    simp only [Pi.add_apply, e24, Pi.single_eq_same] at hi
    by_cases hij : i = j
    · left
      refine ⟨hij, ?_⟩
      subst hij
      have hkl : e24 k + e24 l = 0 := by
        ext m
        have hm := congrFun h m
        simp only [Pi.add_apply, Pi.zero_apply] at hm ⊢
        have := zmod2_add_self (e24 i m)
        linear_combination hm - this
      by_contra hne
      have hk := congrFun hkl k
      simp [e24, Pi.single_eq_of_ne hne] at hk
    · by_cases hik : i = k
      · right; left
        refine ⟨hik, ?_⟩
        subst hik
        have hjl : e24 j + e24 l = 0 := by
          ext m
          have hm := congrFun h m
          simp only [Pi.add_apply, Pi.zero_apply] at hm ⊢
          have := zmod2_add_self (e24 i m)
          linear_combination hm - this
        by_contra hne
        have hj := congrFun hjl j
        simp [e24, Pi.single_eq_of_ne hne] at hj
      · by_cases hil : i = l
        · right; right
          refine ⟨hil, ?_⟩
          subst hil
          have hjk : e24 j + e24 k = 0 := by
            ext m
            have hm := congrFun h m
            simp only [Pi.add_apply, Pi.zero_apply] at hm ⊢
            have := zmod2_add_self (e24 i m)
            linear_combination hm - this
          by_contra hne
          have hj := congrFun hjk j
          simp [e24, Pi.single_eq_of_ne hne] at hj
        · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hil] at hi
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · ext m
      simp only [Pi.add_apply, Pi.zero_apply]
      linear_combination zmod2_add_self (e24 i m) + zmod2_add_self (e24 k m)
    · ext m
      simp only [Pi.add_apply, Pi.zero_apply]
      linear_combination zmod2_add_self (e24 i m) + zmod2_add_self (e24 j m)
    · ext m
      simp only [Pi.add_apply, Pi.zero_apply]
      linear_combination zmod2_add_self (e24 i m) + zmod2_add_self (e24 j m)

private lemma wt_single_four_le (i j k l : Fin 24) :
    wt (e24 i + e24 j + e24 k + e24 l) ≤ 4 := by
  rw [wt_eq_card_filter]
  have hsub : Finset.univ.filter (fun m : Fin 24 => (e24 i + e24 j + e24 k + e24 l) m ≠ 0) ⊆
      {i, j, k, l} := by
    intro m hm
    rw [Finset.mem_filter] at hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hm.2
    simp [e24, Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2.1,
      Pi.single_eq_of_ne hnot.2.2.1, Pi.single_eq_of_ne hnot.2.2.2]
  exact (Finset.card_le_card hsub).trans (by
    calc ({i, j, k, l} : Finset (Fin 24)).card ≤ ({j, k, l} : Finset (Fin 24)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({k, l} : Finset (Fin 24)).card + 2 := by have := Finset.card_insert_le j {k, l}; omega
      _ ≤ ({l} : Finset (Fin 24)).card + 3 := by have := Finset.card_insert_le k {l}; omega
      _ = 4 := by simp)

private lemma count_paired_quadruples :
    (∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24,
      (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℤ) else 0)) = 1680 := by
  have hinner : ∀ i j : Fin 24,
      (∑ k : Fin 24, ∑ l : Fin 24,
        (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℤ) else 0)) =
      if i = j then 24 else 2 := by
    intro i j
    by_cases hij : i = j
    · rw [hij, if_pos rfl]
      have hsimp : ∀ k l : Fin 24,
          ((j = j ∧ k = l) ∨ (j = k ∧ j = l) ∨ (j = l ∧ j = k)) ↔ k = l := by
        intro k l; constructor <;> intro h
        · rcases h with ⟨_, hkl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hkl
          · rfl
          · rfl
        · exact Or.inl ⟨rfl, h⟩
      have h1 : ∀ k : Fin 24,
          (∑ l : Fin 24,
            if (j = j ∧ k = l) ∨ (j = k ∧ j = l) ∨ (j = l ∧ j = k) then (1 : ℤ) else 0) = 1 := by
        intro k
        trans (∑ l : Fin 24, if k = l then (1 : ℤ) else 0)
        · exact Finset.sum_congr rfl fun l _ => by
            by_cases hB : k = l
            · rw [if_pos ((hsimp k l).mpr hB), if_pos hB]
            · rw [if_neg (fun h => hB ((hsimp k l).mp h)), if_neg hB]
        · simp
      rw [Finset.sum_congr rfl fun k _ => h1 k]
      simp
    · rw [if_neg hij]
      have hsimp : ∀ k l : Fin 24,
          ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ↔
            (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
        intro k l; constructor <;> intro h
        · rcases h with ⟨h1, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd h1 hij
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      have h2 : ∀ k : Fin 24,
          (∑ l : Fin 24,
            if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℤ) else 0) =
          (if k = i then (1 : ℤ) else 0) + (if k = j then (1 : ℤ) else 0) := by
        intro k
        have hstep : ∀ l : Fin 24,
            (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℤ) else 0) =
            if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0 := fun l =>
          if_congr (hsimp k l) rfl rfl
        simp_rw [hstep]
        by_cases hki : k = i
        · rw [hki]; simp [hij]
        · by_cases hkj : k = j
          · rw [hkj]; simp [Ne.symm hij]
          · simp [hki, hkj]
      simp [h2, Finset.sum_add_distrib]
  simp_rw [hinner]
  have houter : ∀ i : Fin 24, (∑ j : Fin 24, if i = j then (24 : ℤ) else 2) = 70 := by
    intro i
    have hsplit : ∀ j : Fin 24, (if i = j then (24 : ℤ) else 2) = 2 + (if i = j then 22 else 0) := by
      intro j; split_ifs <;> norm_num
    simp [hsplit, Finset.sum_add_distrib]
  simp [houter]

private lemma encode_comp_wt (x : Fin 12 → ZMod 2) :
    wt (encode (x + fun _ => 1)) = 24 - wt (encode x) := by
  rw [encode_add, encode_ones]
  have hsum : wt (encode x + fun _ => 1) + wt (encode x) = 24 := by
    unfold wt
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin 24,
        (if encode x i + 1 = 0 then 0 else 1) + (if encode x i = 0 then 0 else 1) = 1 := by
      intro i
      have h0 : ∀ a : ZMod 2, (if a + 1 = 0 then 0 else 1) + (if a = 0 then 0 else 1) = 1 := by
        decide
      exact h0 (encode x i)
    simp [h1]
  exact nat_sub_of_add_eq hsum

private lemma encode_wt_eq_zero_iff (x : Fin 12 → ZMod 2) : wt (encode x) = 0 ↔ x = 0 := by
  rw [wt_eq_zero_iff]
  exact ⟨fun h => encode_injective (h.trans encode_zero.symm), fun h => by rw [h, encode_zero]⟩

private lemma encode_wt_eq_24_iff (x : Fin 12 → ZMod 2) :
    wt (encode x) = 24 ↔ x = fun _ => 1 := by
  constructor
  · intro h24
    have h0 : wt (encode (x + fun _ => 1)) = 0 := by rw [encode_comp_wt, h24]
    have hsum0 : x + (fun _ => 1) = 0 := (encode_wt_eq_zero_iff _).mp h0
    ext i
    have hi := congrFun hsum0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    exact zmod2_eq_one_of_add_one_eq_zero _ hi
  · intro hx1; rw [hx1, encode_ones]; exact wt_ones_24

private lemma encode_wt_cases (x : Fin 12 → ZMod 2) :
    wt (encode x) = 0 ∨ wt (encode x) = 8 ∨ wt (encode x) = 12 ∨
    wt (encode x) = 16 ∨ wt (encode x) = 24 := by
  have hle : wt (encode x) ≤ 24 := by
    rw [wt_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h4 := encode_four_dvd_wt x
  by_cases hx0 : x = 0
  · left; rw [hx0, encode_zero, wt_eq_zero_iff]
  · have h8 := encode_min_weight hx0
    by_cases hx1 : x = fun _ => 1
    · right; right; right; right
      rw [hx1, encode_ones]
      exact wt_ones_24
    · have hne : x + (fun _ => 1) ≠ 0 := by
        intro h0
        apply hx1
        ext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        exact zmod2_eq_one_of_add_one_eq_zero _ hi
      have h8' := encode_min_weight hne
      rw [encode_comp_wt] at h8'
      exact nat_wt_cases_24 hle h4 h8 h8'

private lemma card_wt16_eq_wt8 :
    (Finset.univ.filter (fun x : Fin 12 → ZMod 2 => wt (encode x) = 16)).card =
    (Finset.univ.filter (fun x : Fin 12 → ZMod 2 => wt (encode x) = 8)).card := by
  refine Finset.card_bij (fun x _ => x + fun _ => 1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [encode_comp_wt, hx.2]
  · intro x₁ _ x₂ _ h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply] at hi
    exact add_right_cancel hi
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y + fun _ => 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [encode_comp_wt, hy.2]⟩, ?_⟩
    ext i
    have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
    exact h2 (y i)

private lemma sum_pow_four_fin24 (f : Fin 24 → ℤ) :
    (∑ i : Fin 24, f i) ^ 4 =
    ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24, f i * (f j * (f k * f l)) := by
  have h : (∑ i : Fin 24, f i) ^ 4 =
      (∑ i : Fin 24, f i) * ((∑ j : Fin 24, f j) * ((∑ k : Fin 24, f k) * (∑ l : Fin 24, f l))) := by
    ring
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

private lemma sum_chi_pow_four_rhs :
    (∑ x : Fin 12 → ZMod 2, (∑ i : Fin 24, chi (encode x i)) ^ 4) = 1680 * 4096 := by
  have hexp : ∀ x : Fin 12 → ZMod 2,
      (∑ i : Fin 24, chi (encode x i)) ^ 4 =
      ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24,
        chi (dotProduct (e24 i + e24 j + e24 k + e24 l) (encode x)) := by
    intro x
    rw [sum_pow_four_fin24]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [e24, add_dotProduct, single_dotProduct, one_mul, chi_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 12 → ZMod 2)))]
  have hterm : ∀ i j k l : Fin 24,
      (∑ x : Fin 12 → ZMod 2,
        chi (dotProduct (e24 i + e24 j + e24 k + e24 l) (encode x))) =
      (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℤ) else 0) * 4096 := by
    intro i j k l
    rw [sum_chi_dotProduct]
    have hiff : (∀ x, dotProduct (e24 i + e24 j + e24 k + e24 l) (encode x) = 0) ↔
        (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
      rw [← single_four_sum_eq_zero_iff]
      constructor
      · intro hall
        obtain ⟨x, hx⟩ := mem_code_of_orthogonal (e24 i + e24 j + e24 k + e24 l) hall
        by_contra hv0
        have hx0 : x ≠ 0 := fun h => hv0 (by rw [← hx, h, encode_zero])
        have h8 := encode_min_weight hx0
        have h4 := wt_single_four_le i j k l
        rw [hx] at h8
        exact absurd (h8.trans h4) (by decide)
      · intro hv0 x
        rw [hv0, zero_dotProduct]
    by_cases h : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · rw [if_pos (hiff.mpr h), if_pos h, one_mul]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, zero_mul]
  simp_rw [hterm]
  simp_rw [← Finset.sum_mul]
  rw [count_paired_quadruples]

private lemma chi_pow_four_term (x : Fin 12 → ZMod 2) :
    (∑ i : Fin 24, chi (encode x i)) ^ 4 =
    (if x = 0 then (24 : ℤ) ^ 4 else 0) +
    (if x = fun _ => 1 then (24 : ℤ) ^ 4 else 0) +
    (if wt (encode x) = 8 then (4096 : ℤ) else 0) +
    (if wt (encode x) = 16 then (4096 : ℤ) else 0) := by
  rw [sum_chi_eq]
  rcases encode_wt_cases x with hw | hw | hw | hw | hw
  · have hx0 := (encode_wt_eq_zero_iff x).mp hw
    have hx1 : x ≠ fun _ => 1 := fun h => by
      rw [h] at hx0; exact absurd (congrFun hx0 0) (by decide)
    rw [hw, if_pos hx0, if_neg hx1]; norm_num
  · have hx0 : x ≠ 0 := fun h => by
      have h0 := (encode_wt_eq_zero_iff x).mpr h; rw [hw] at h0; exact absurd h0 (by decide)
    have hx1 : x ≠ fun _ => 1 := fun h => by
      have h24 := (encode_wt_eq_24_iff x).mpr h; rw [hw] at h24; exact absurd h24 (by decide)
    rw [hw, if_neg hx0, if_neg hx1]; norm_num
  · have hx0 : x ≠ 0 := fun h => by
      have h0 := (encode_wt_eq_zero_iff x).mpr h; rw [hw] at h0; exact absurd h0 (by decide)
    have hx1 : x ≠ fun _ => 1 := fun h => by
      have h24 := (encode_wt_eq_24_iff x).mpr h; rw [hw] at h24; exact absurd h24 (by decide)
    rw [hw, if_neg hx0, if_neg hx1]; norm_num
  · have hx0 : x ≠ 0 := fun h => by
      have h0 := (encode_wt_eq_zero_iff x).mpr h; rw [hw] at h0; exact absurd h0 (by decide)
    have hx1 : x ≠ fun _ => 1 := fun h => by
      have h24 := (encode_wt_eq_24_iff x).mpr h; rw [hw] at h24; exact absurd h24 (by decide)
    rw [hw, if_neg hx0, if_neg hx1]; norm_num
  · have hx1 := (encode_wt_eq_24_iff x).mp hw
    have hx0 : x ≠ 0 := fun h => by
      rw [h] at hx1; exact absurd (congrFun hx1 0) (by decide)
    rw [hw, if_neg hx0, if_pos hx1]; norm_num

private lemma sum_chi_pow_four_lhs :
    (∑ x : Fin 12 → ZMod 2, (∑ i : Fin 24, chi (encode x i)) ^ 4) =
      2 * 24 ^ 4 +
      2 * 4096 * ((Finset.univ.filter (fun x : Fin 12 → ZMod 2 => wt (encode x) = 8)).card : ℤ) := by
  have hsum0 : (∑ x : Fin 12 → ZMod 2, if x = 0 then (24 : ℤ) ^ 4 else 0) = 24 ^ 4 := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hsum1 : (∑ x : Fin 12 → ZMod 2, if x = (fun _ => 1) then (24 : ℤ) ^ 4 else 0) = 24 ^ 4 := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hsum8 : (∑ x : Fin 12 → ZMod 2, if wt (encode x) = 8 then (4096 : ℤ) else 0) =
      4096 * ((Finset.univ.filter (fun x : Fin 12 → ZMod 2 => wt (encode x) = 8)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum16 : (∑ x : Fin 12 → ZMod 2, if wt (encode x) = 16 then (4096 : ℤ) else 0) =
      4096 * ((Finset.univ.filter (fun x : Fin 12 → ZMod 2 => wt (encode x) = 16)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [chi_pow_four_term, Finset.sum_add_distrib]
  rw [hsum0, hsum1, hsum8, hsum16, card_wt16_eq_wt8]
  ring

private lemma card_octads_eq_759 :
    (Finset.univ.filter (fun x : Fin 12 → ZMod 2 => wt (encode x) = 8)).card = 759 := by
  have heq := sum_chi_pow_four_lhs.symm.trans sum_chi_pow_four_rhs
  have hint :
      ((Finset.univ.filter (fun x : Fin 12 → ZMod 2 => wt (encode x) = 8)).card : ℤ) = 759 := by
    linarith [heq]
  exact_mod_cast hint

private def supp24 (c : Fin 24 → ZMod 2) : Finset (Fin 24) :=
  Finset.univ.filter (fun i => c i ≠ 0)

private lemma supp24_injective : Function.Injective supp24 := by
  intro c₁ c₂ h
  ext i
  have hiff : c₁ i ≠ 0 ↔ c₂ i ≠ 0 := by
    have := Finset.ext_iff.mp h i
    simpa [supp24] using this
  have h0 : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
  exact h0 (c₁ i) (c₂ i) hiff

private lemma supp24_inter_card (c₁ c₂ : Fin 24 → ZMod 2) :
    (supp24 c₁ ∩ supp24 c₂).card = overlap c₁ c₂ := by
  unfold supp24 overlap
  rw [← Finset.filter_and, Finset.card_filter]

private lemma eq_one_of_le_one_of_sum_eq_card {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hle : ∀ a ∈ s, f a ≤ 1) (hsum : ∑ a ∈ s, f a = s.card) :
    ∀ a ∈ s, f a = 1 := by
  intro a ha
  by_contra hne
  have h0 : f a = 0 := by have := hle a ha; omega
  have hlt : ∑ x ∈ s, f x < s.card := by
    rw [← Finset.add_sum_erase s f ha, h0, zero_add]
    have hrest : ∑ x ∈ s.erase a, f x ≤ (s.erase a).card := by
      calc ∑ x ∈ s.erase a, f x ≤ ∑ _x ∈ s.erase a, 1 :=
            Finset.sum_le_sum fun x hx => hle x (Finset.mem_of_mem_erase hx)
        _ = (s.erase a).card := by simp
    have herase : (s.erase a).card + 1 = s.card := by
      rw [Finset.card_erase_of_mem ha]
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    omega
  omega

theorem steiner_system_5_8_24 : Nonempty S(5, 8, 24) := by
  let octads : Finset (Fin 12 → ZMod 2) :=
    Finset.univ.filter (fun x => wt (encode x) = 8)
  let blocks : Finset (Finset (Fin 24)) :=
    octads.image (fun x => supp24 (encode x))
  have hblocks_card : blocks.card = 759 := by
    change (octads.image (supp24 ∘ encode)).card = 759
    rw [Finset.card_image_of_injective _ (supp24_injective.comp encode_injective)]
    exact card_octads_eq_759
  have hblock_card : ∀ B ∈ blocks, B.card = 8 := by
    intro B hB
    rw [Finset.mem_image] at hB
    obtain ⟨x, hx, rfl⟩ := hB
    rw [Finset.mem_filter] at hx
    rw [supp24, ← wt_eq_card_filter]
    exact hx.2
  have hcover_le_one : ∀ R : Finset (Fin 24), R.card = 5 → (blocks.filter (R ⊆ ·)).card ≤ 1 := by
    intro R hR
    rw [Finset.card_le_one]
    intro B₁ hB₁ B₂ hB₂
    rw [Finset.mem_filter] at hB₁ hB₂
    by_contra hne
    rw [Finset.mem_image] at hB₁ hB₂
    obtain ⟨x₁, hx₁, rfl⟩ := hB₁.1
    obtain ⟨x₂, hx₂, rfl⟩ := hB₂.1
    rw [Finset.mem_filter] at hx₁ hx₂
    have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
    have hxadd : x₁ + x₂ ≠ 0 := by
      intro h0
      apply hxne
      ext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      exact zmod2_eq_of_add_eq_zero _ _ hi
    have hmin := encode_min_weight hxadd
    rw [encode_add] at hmin
    have hrel := wt_add_two_overlap (encode x₁) (encode x₂)
    rw [hx₁.2, hx₂.2] at hrel
    have hinter_le : (supp24 (encode x₁) ∩ supp24 (encode x₂)).card ≤ 4 := by
      rw [supp24_inter_card]
      exact nat_overlap_le_four hmin hrel
    have hRsub : R ⊆ supp24 (encode x₁) ∩ supp24 (encode x₂) :=
      Finset.subset_inter hB₁.2 hB₂.2
    have hRle := Finset.card_le_card hRsub
    omega
  let S5 : Finset (Finset (Fin 24)) := Finset.univ.powersetCard 5
  have hdouble : ∑ R ∈ S5, (blocks.filter (R ⊆ ·)).card = S5.card := by
    have h1 : ∑ R ∈ S5, (blocks.filter (R ⊆ ·)).card =
        ∑ B ∈ blocks, (S5.filter (· ⊆ B)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have h2 : ∀ B ∈ blocks, (S5.filter (· ⊆ B)).card = 56 := by
      intro B hB
      have heq : S5.filter (· ⊆ B) = B.powersetCard 5 := by
        ext R
        simp only [S5, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact and_comm
      rw [heq, Finset.card_powersetCard, hblock_card B hB]
      decide
    have hS5_card : S5.card = 42504 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hblocks_card, hS5_card]
  refine ⟨⟨blocks, hblock_card, fun R hR => ?_⟩⟩
  have hRmem : R ∈ S5 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩
  exact eq_one_of_le_one_of_sum_eq_card S5 (fun R => (blocks.filter (R ⊆ ·)).card)
    (fun R hR' => hcover_le_one R (Finset.mem_powersetCard.mp hR').2) hdouble R hRmem

end OpenProofs.SteinerSystems
