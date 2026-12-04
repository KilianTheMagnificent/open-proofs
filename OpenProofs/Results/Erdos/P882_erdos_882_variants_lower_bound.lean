import FormalConjectures.ErdosProblems.«882»

/-!
# `Erdos882.erdos_882.variants.lower_bound`

Upstream: `Erdos882.erdos_882.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/882.lean` line 113.
Proof idea: Pull back distinct nonempty subsets `S₁, S₂ ⊆ A m` along the injective map
`i ↦ 2 ^ m - 2 ^ i` on `Finset.range m` to distinct nonempty index sets `I₁, I₂ ⊆ Finset.range m`,
so each subset sum equals `I_t.card * 2 ^ m - b_t` with `b_t = ∑ i ∈ I_t, 2 ^ i ∈ [1, 2 ^ m - 1]`.
If the first sum divides the second with quotient `q`, then `q = 1` forces `b₁ = b₂` and hence
`I₁ = I₂` by uniqueness of binary expansions, while `q ≥ 2` yields `q * b₁ = r * 2 ^ m + b₂` with
`r = q * I₁.card - I₂.card < q`. Comparing binary popcounts (`Nat.bitIndices.length`) gives
`(q - pc q) * I₁.card ≤ r - pc r`, contradicting the monotonicity and growth of `n ↦ n - pc n`
(splitting on `I₁.card ≥ 2` versus `I₁.card = 1`, where `2 * r < q`).
-/

open Finset
open Erdos882

namespace OpenProofs.Erdos882

private lemma p882_bitIndices_length_add_le (x y : ℕ) :
    (x + y).bitIndices.length ≤ x.bitIndices.length + y.bitIndices.length := by
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; simp
    · have hxdiv : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
      have hydiv : 2 * (y / 2) + y % 2 = y := Nat.div_add_mod y 2
      rcases Nat.mod_two_eq_zero_or_one x with hxm | hxm <;>
        rcases Nat.mod_two_eq_zero_or_one y with hym | hym
      · have hx : x = 2 * (x / 2) := by omega
        have hy : y = 2 * (y / 2) := by omega
        have hxy : n = 2 * (x / 2 + y / 2) := by omega
        rw [hxy, Nat.bitIndices_two_mul, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul, List.length_map, List.length_map]
        exact ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
      · have hx : x = 2 * (x / 2) := by omega
        have hy : y = 2 * (y / 2) + 1 := by omega
        have hxy : n = 2 * (x / 2 + y / 2) + 1 := by omega
        rw [hxy, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one,
          List.length_cons, List.length_map, List.length_map]
        have hrec := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        omega
      · have hx : x = 2 * (x / 2) + 1 := by omega
        have hy : y = 2 * (y / 2) := by omega
        have hxy : n = 2 * (x / 2 + y / 2) + 1 := by omega
        rw [hxy, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul,
          List.length_cons, List.length_map, List.length_map]
        have hrec := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        omega
      · have hx : x = 2 * (x / 2) + 1 := by omega
        have hy : y = 2 * (y / 2) + 1 := by omega
        have hxy : n = 2 * (x / 2 + y / 2 + 1) := by omega
        rw [hxy, Nat.bitIndices_two_mul, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul_add_one,
          List.length_cons, List.length_cons, List.length_map, List.length_map]
        have hrec1 := ih (x / 2 + y / 2 + 1) (by omega) (x / 2 + y / 2) 1 rfl
        have hrec2 := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        simp only [Nat.bitIndices_one, List.length_cons, List.length_nil] at hrec1
        omega

private lemma p882_bitIndices_length_mul_le (q x : ℕ) :
    (q * x).bitIndices.length ≤ q.bitIndices.length * x.bitIndices.length := by
  induction q using Nat.binaryRec with
  | zero => simp
  | bit b q ih =>
    cases b
    · rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map, mul_assoc,
        Nat.bitIndices_two_mul, List.length_map]
      exact ih
    · rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
      have hmul : (2 * q + 1) * x = 2 * (q * x) + x := by ring
      rw [hmul]
      have h1 := p882_bitIndices_length_add_le (2 * (q * x)) x
      rw [Nat.bitIndices_two_mul, List.length_map] at h1
      have h2 : (q.bitIndices.length + 1) * x.bitIndices.length =
          q.bitIndices.length * x.bitIndices.length + x.bitIndices.length := by ring
      omega

private lemma p882_bitIndices_length_mul_two_pow_add (m r b : ℕ) (hb : b < 2 ^ m) :
    (r * 2 ^ m + b).bitIndices.length = r.bitIndices.length + b.bitIndices.length := by
  induction m generalizing r b with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp
  | succ m ih =>
    have hbdiv : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
    have hb2 : b / 2 < 2 ^ m := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hpowr : r * 2 ^ (m + 1) = 2 * (r * 2 ^ m) := by ring
    rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
    · have hbeq : b = 2 * (b / 2) := by omega
      have hsum : r * 2 ^ (m + 1) + b = 2 * (r * 2 ^ m + b / 2) := by omega
      rw [hsum, Nat.bitIndices_two_mul, List.length_map, ih r (b / 2) hb2]
      conv_rhs => rw [hbeq]
      rw [Nat.bitIndices_two_mul, List.length_map]
    · have hbeq : b = 2 * (b / 2) + 1 := by omega
      have hsum : r * 2 ^ (m + 1) + b = 2 * (r * 2 ^ m + b / 2) + 1 := by omega
      rw [hsum, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map,
        ih r (b / 2) hb2]
      conv_rhs => rw [hbeq]
      rw [Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
      omega

private lemma p882_bitIndices_length_le (n : ℕ) : n.bitIndices.length ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := p882_bitIndices_length_add_le n 1
    simp only [Nat.bitIndices_one, List.length_cons, List.length_nil] at h
    omega

private lemma p882_sub_bitIndices_length_mono {a b : ℕ} (h : a ≤ b) :
    a - a.bitIndices.length ≤ b - b.bitIndices.length := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hle : k.bitIndices.length ≤ k := p882_bitIndices_length_le k
    have hstep := p882_bitIndices_length_add_le k 1
    simp only [Nat.bitIndices_one, List.length_cons, List.length_nil] at hstep
    simp only [Nat.succ_eq_add_one]
    omega

private lemma p882_bitIndices_length_sum_two_pow (I : Finset ℕ) :
    (∑ i ∈ I, 2 ^ i).bitIndices.length = I.card := by
  have h := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := ∑ i ∈ I, 2 ^ i))
  rw [Finset.toFinset_bitIndices_sum_two_pow] at h
  exact h.symm

private lemma p882_sum_two_pow_inj {I₁ I₂ : Finset ℕ}
    (h : ∑ i ∈ I₁, 2 ^ i = ∑ i ∈ I₂, 2 ^ i) : I₁ = I₂ := by
  have h1 := congrArg (fun n : ℕ => n.bitIndices.toFinset) h
  simpa [Finset.toFinset_bitIndices_sum_two_pow] using h1

private lemma p882_sum_range_two_pow_lt (m : ℕ) :
    (∑ i ∈ Finset.range m, 2 ^ i) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma p882_sum_sub_two_pow {m : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.range m) :
    (∑ i ∈ I, (2 ^ m - 2 ^ i)) + (∑ i ∈ I, 2 ^ i) = I.card * 2 ^ m := by
  rw [← Finset.sum_add_distrib]
  calc ∑ i ∈ I, (2 ^ m - 2 ^ i + 2 ^ i)
      = ∑ _i ∈ I, 2 ^ m := Finset.sum_congr rfl fun i hi =>
          Nat.sub_add_cancel
            (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (Finset.mem_range.mp (hI hi))))
    _ = I.card * 2 ^ m := by simp [Finset.sum_const, smul_eq_mul]

theorem erdos_882.variants.lower_bound (m : ℕ) : IsSubsetSumAntichain (A m) := by
  change ∀ S₁ ⊆ (Finset.range m).image (fun i : ℕ => 2 ^ m - 2 ^ i),
    ∀ S₂ ⊆ (Finset.range m).image (fun i : ℕ => 2 ^ m - 2 ^ i),
    S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ →
    ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a)
  intro S₁ hS₁ S₂ hS₂ hS₁ne hS₂ne hne hdiv
  let f : ℕ → ℕ := fun i => 2 ^ m - 2 ^ i
  have hf_inj : Set.InjOn f (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    have hi' : 2 ^ i < 2 ^ m :=
      Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    have hj' : 2 ^ j < 2 ^ m :=
      Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    have heq : 2 ^ i = 2 ^ j := by dsimp only [f] at hij; omega
    exact Nat.pow_right_injective le_rfl heq
  let I₁ : Finset ℕ := (Finset.range m).filter (fun i => f i ∈ S₁)
  let I₂ : Finset ℕ := (Finset.range m).filter (fun i => f i ∈ S₂)
  have hI₁sub : I₁ ⊆ Finset.range m := Finset.filter_subset _ _
  have hI₂sub : I₂ ⊆ Finset.range m := Finset.filter_subset _ _
  have hI₁img : I₁.image f = S₁ := by
    ext a
    simp only [I₁, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiS⟩, rfl⟩
      exact hiS
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS₁ ha)
      exact ⟨i, ⟨hi, ha⟩, rfl⟩
  have hI₂img : I₂.image f = S₂ := by
    ext a
    simp only [I₂, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiS⟩, rfl⟩
      exact hiS
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS₂ ha)
      exact ⟨i, ⟨hi, ha⟩, rfl⟩
  have hI₁ne : I₁.Nonempty := by
    obtain ⟨a, ha⟩ := hS₁ne
    rw [← hI₁img] at ha
    obtain ⟨i, hi, _⟩ := Finset.mem_image.mp ha
    exact ⟨i, hi⟩
  have hI₂ne : I₂.Nonempty := by
    obtain ⟨a, ha⟩ := hS₂ne
    rw [← hI₂img] at ha
    obtain ⟨i, hi, _⟩ := Finset.mem_image.mp ha
    exact ⟨i, hi⟩
  have hIne : I₁ ≠ I₂ := fun h => hne (by rw [← hI₁img, ← hI₂img, h])
  have hS₁sum : ∑ a ∈ S₁, a = ∑ i ∈ I₁, (2 ^ m - 2 ^ i) := by
    rw [← hI₁img, Finset.sum_image (hf_inj.mono (Finset.coe_subset.mpr hI₁sub))]
  have hS₂sum : ∑ a ∈ S₂, a = ∑ i ∈ I₂, (2 ^ m - 2 ^ i) := by
    rw [← hI₂img, Finset.sum_image (hf_inj.mono (Finset.coe_subset.mpr hI₂sub))]
  set b₁ : ℕ := ∑ i ∈ I₁, 2 ^ i
  set b₂ : ℕ := ∑ i ∈ I₂, 2 ^ i
  have hb₁_pos : 1 ≤ b₁ := by
    obtain ⟨i₀, hi₀⟩ := hI₁ne
    exact le_trans Nat.one_le_two_pow
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
  have hb₂_pos : 1 ≤ b₂ := by
    obtain ⟨i₀, hi₀⟩ := hI₂ne
    exact le_trans Nat.one_le_two_pow
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
  have hb₁_lt : b₁ < 2 ^ m :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hI₁sub) (p882_sum_range_two_pow_lt m)
  have hb₂_lt : b₂ < 2 ^ m :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hI₂sub) (p882_sum_range_two_pow_lt m)
  have hI₁card_pos : 1 ≤ I₁.card := Finset.Nonempty.card_pos hI₁ne
  have hI₂card_pos : 1 ≤ I₂.card := Finset.Nonempty.card_pos hI₂ne
  have hsum₁_add : (∑ a ∈ S₁, a) + b₁ = I₁.card * 2 ^ m := by
    rw [hS₁sum]; exact p882_sum_sub_two_pow hI₁sub
  have hsum₂_add : (∑ a ∈ S₂, a) + b₂ = I₂.card * 2 ^ m := by
    rw [hS₂sum]; exact p882_sum_sub_two_pow hI₂sub
  have hsum₂_pos : 0 < ∑ a ∈ S₂, a := by
    have hpow_le : 2 ^ m ≤ I₂.card * 2 ^ m := Nat.le_mul_of_pos_left (2 ^ m) hI₂card_pos
    omega
  obtain ⟨q, hq⟩ := hdiv
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    rw [mul_zero] at hq
    omega
  by_cases hq1 : q = 1
  · subst hq1
    simp only [mul_one] at hq
    have hbal : I₂.card * 2 ^ m + b₁ = I₁.card * 2 ^ m + b₂ := by omega
    have hcard_eq : I₁.card = I₂.card := by
      by_contra hne_c
      rcases Nat.lt_or_gt_of_ne hne_c with hlt | hgt
      · have hstep : (I₁.card + 1) * 2 ^ m ≤ I₂.card * 2 ^ m :=
          Nat.mul_le_mul_right (2 ^ m) hlt
        rw [add_mul, one_mul] at hstep
        omega
      · have hstep : (I₂.card + 1) * 2 ^ m ≤ I₁.card * 2 ^ m :=
          Nat.mul_le_mul_right (2 ^ m) hgt
        rw [add_mul, one_mul] at hstep
        omega
    have hb_eq : b₁ = b₂ := by rw [hcard_eq] at hbal; omega
    exact hIne (p882_sum_two_pow_inj hb_eq)
  · have hq2 : 2 ≤ q := by omega
    have hmul_eq : q * I₁.card * 2 ^ m + b₂ = I₂.card * 2 ^ m + q * b₁ := by
      have h1 : (∑ a ∈ S₁, a) * q + q * b₁ = q * I₁.card * 2 ^ m := by
        calc (∑ a ∈ S₁, a) * q + q * b₁
            = q * ((∑ a ∈ S₁, a) + b₁) := by ring
          _ = q * (I₁.card * 2 ^ m) := by rw [hsum₁_add]
          _ = q * I₁.card * 2 ^ m := by ring
      omega
    have hI₂_le : I₂.card ≤ q * I₁.card := by
      by_contra hlt
      have hstep : (q * I₁.card + 1) * 2 ^ m ≤ I₂.card * 2 ^ m :=
        Nat.mul_le_mul_right (2 ^ m) (by omega)
      rw [add_mul, one_mul] at hstep
      omega
    set r : ℕ := q * I₁.card - I₂.card
    have hr_add : r + I₂.card = q * I₁.card := Nat.sub_add_cancel hI₂_le
    have hqb₁ : q * b₁ = r * 2 ^ m + b₂ := by
      have hmul_r : r * 2 ^ m + I₂.card * 2 ^ m = q * I₁.card * 2 ^ m := by
        rw [← add_mul, hr_add]
      omega
    have hr_lt_q : r < q := by
      have hlt : r * 2 ^ m < q * 2 ^ m := by
        have hqb_lt : q * b₁ < q * 2 ^ m := Nat.mul_lt_mul_of_pos_left hb₁_lt (by omega)
        omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    have hpc_ineq : r.bitIndices.length + I₂.card ≤ q.bitIndices.length * I₁.card := by
      have hlhs : (r * 2 ^ m + b₂).bitIndices.length = r.bitIndices.length + I₂.card := by
        rw [p882_bitIndices_length_mul_two_pow_add m r b₂ hb₂_lt,
          p882_bitIndices_length_sum_two_pow]
      have hrhs : (q * b₁).bitIndices.length ≤ q.bitIndices.length * I₁.card := by
        have h := p882_bitIndices_length_mul_le q b₁
        rw [p882_bitIndices_length_sum_two_pow] at h
        exact h
      rw [hqb₁, hlhs] at hrhs
      exact hrhs
    have hq_pc_le : q.bitIndices.length ≤ q := p882_bitIndices_length_le q
    have hr_pc_le : r.bitIndices.length ≤ r := p882_bitIndices_length_le r
    have hq_sub_pos : 1 ≤ q - q.bitIndices.length := by
      have h2 := p882_sub_bitIndices_length_mono hq2
      have hpc2 : (2 : ℕ).bitIndices.length = 1 := by
        have : (2 : ℕ) = 2 * 1 := rfl
        rw [this, Nat.bitIndices_two_mul, List.length_map, Nat.bitIndices_one]
        rfl
      omega
    have hmain : (q - q.bitIndices.length) * I₁.card ≤ r - r.bitIndices.length := by
      have hsplit : (q - q.bitIndices.length) * I₁.card + q.bitIndices.length * I₁.card =
          q * I₁.card := by
        rw [← add_mul, Nat.sub_add_cancel hq_pc_le]
      omega
    by_cases hI₁2 : 2 ≤ I₁.card
    · have hmono : r - r.bitIndices.length ≤ q - q.bitIndices.length :=
        p882_sub_bitIndices_length_mono (Nat.le_of_lt hr_lt_q)
      have hmul2 : 2 * (q - q.bitIndices.length) ≤ (q - q.bitIndices.length) * I₁.card := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left (q - q.bitIndices.length) hI₁2
      omega
    · have hI₁1 : I₁.card = 1 := by omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hI₁1
      have hi_lt : i < m := Finset.mem_range.mp (hI₁sub (by rw [hi_eq]; simp))
      have hb₁_eq : b₁ = 2 ^ i := by simp [b₁, hi_eq]
      have h2b₁ : 2 * b₁ ≤ 2 ^ m := by
        rw [hb₁_eq, ← pow_succ']
        exact Nat.pow_le_pow_right (by omega) hi_lt
      have h2r_lt_q : 2 * r < q := by
        have hmul : (2 * r) * 2 ^ m < q * 2 ^ m := by
          have hq2b : q * (2 * b₁) ≤ q * 2 ^ m := Nat.mul_le_mul_left q h2b₁
          have hrel : 2 * (q * b₁) = q * (2 * b₁) := by ring
          have hrel2 : 2 * (r * 2 ^ m + b₂) = (2 * r) * 2 ^ m + 2 * b₂ := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      rw [hI₁1, mul_one] at hmain
      by_cases hr0 : r = 0
      · rw [hr0] at hmain
        simp at hmain
        omega
      · have hmono2 : 2 * r - (2 * r).bitIndices.length ≤ q - q.bitIndices.length :=
          p882_sub_bitIndices_length_mono (Nat.le_of_lt h2r_lt_q)
        rw [Nat.bitIndices_two_mul, List.length_map] at hmono2
        omega

end OpenProofs.Erdos882
