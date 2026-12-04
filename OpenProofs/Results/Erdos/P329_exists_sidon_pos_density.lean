import FormalConjectures.ErdosProblems.«329»

/-!
# `Erdos329.exists_sidon_pos_density`

Upstream: `Erdos329.exists_sidon_pos_density` (category textbook), `FormalConjectures/ErdosProblems/329.lean` line 111.
Proof idea: build an infinite Sidon set `A` as a sparse union of shifted Erdős–Turán blocks.
Recursively set `U 0 = 0`, pick an odd prime `p k > U k`, shift `L k = 2 * (p k) ^ 2 + U k`,
and take `block k = {L k + 2 * p k * x + (x ^ 2 % p k) + 1 : x < p k} ⊆ [L k + 1, U (k + 1))`
where `U (k + 1) = L k + 2 * (p k) ^ 2 = 4 * (p k) ^ 2 + U k`. Each block is a translate of an
Erdős–Turán Sidon set, and the three sum ranges (two earlier elements, one earlier and one in
`block k`, two in `block k`) are strictly disjoint; in the mixed case distinct elements of
`block k` differ by more than `p k > U k`, forcing equality. Thus every finite prefix union is
Sidon, hence `A` is Sidon. For every `k`, `|A ∩ [1, U (k + 1)]| ≥ p k` while `U (k + 1) ≤ 9 * (p k) ^ 2`,
giving density at least `1 / 3` infinitely often; since any Sidon set has density at most `3`,
`sidonUpperDensity A ≥ 1 / 3 > 0`.
-/

open Function Set Filter
open Erdos329

namespace OpenProofs.Erdos329

/-- Modulo an odd prime, the sum and sum of squares determine an unordered pair. -/
private lemma sidon329_pair_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {a b c d : ℕ}
    (ha : a < p) (hc : c < p) (hd : d < p)
    (hs : a + b = c + d) (hq : a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have := Fact.mk hp
  have hs' : (a : ZMod p) + b = c + d := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have hq' : (a : ZMod p) ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hq
    push_cast [ZMod.natCast_mod] at this
    exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hprod : (a : ZMod p) * b = c * d := by
    have h0 : (2 : ZMod p) * ((a : ZMod p) * b - c * d) = 0 := by
      linear_combination (↑a + ↑b + ↑c + ↑d) * hs' - hq'
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h h2
    · exact sub_eq_zero.mp h
  have hfac : ((a : ZMod p) - c) * ((a : ZMod p) - d) = 0 := by
    linear_combination (a : ZMod p) * hs' - hprod
  rcases mul_eq_zero.mp hfac with h | h
  · have h' := (ZMod.natCast_eq_natCast_iff' a c p).mp (sub_eq_zero.mp h)
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h'
    exact Or.inl ⟨h', by omega⟩
  · have h' := (ZMod.natCast_eq_natCast_iff' a d p).mp (sub_eq_zero.mp h)
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hd] at h'
    exact Or.inr ⟨h', by omega⟩

/-- Quotient of `2 * p * x + y` by `2 * p` when `y < 2 * p`. -/
private lemma sidon329_div_two_mul {p x y : ℕ} (hp : 0 < p) (hy : y < 2 * p) :
    (2 * p * x + y) / (2 * p) = x := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]

/-- Element `x` of the shifted Erdős–Turán block with shift `L` and prime `p`. -/
private def sidon329_etVal (L p x : ℕ) : ℕ :=
  L + (2 * p * x + x ^ 2 % p + 1)

/-- Shifted Erdős–Turán block of cardinality `p`. -/
private def sidon329_etBlock (L p : ℕ) : Finset ℕ :=
  (Finset.range p).image (sidon329_etVal L p)

private lemma sidon329_etVal_inj {L p : ℕ} (hp2 : 2 ≤ p) :
    Function.Injective (sidon329_etVal L p) := by
  intro a b hab
  unfold sidon329_etVal at hab
  have hp0 : 0 < p := by omega
  have hra := Nat.mod_lt (a ^ 2) hp0
  have hrb := Nat.mod_lt (b ^ 2) hp0
  have e1 := sidon329_div_two_mul (x := a) hp0 (by omega : a ^ 2 % p + 1 < 2 * p)
  have e2 := sidon329_div_two_mul (x := b) hp0 (by omega : b ^ 2 % p + 1 < 2 * p)
  have hcancel : 2 * p * a + (a ^ 2 % p + 1) = 2 * p * b + (b ^ 2 % p + 1) := by omega
  rw [hcancel] at e1
  omega

private lemma sidon329_etBlock_card {L p : ℕ} (hp2 : 2 ≤ p) :
    (sidon329_etBlock L p).card = p := by
  rw [sidon329_etBlock, Finset.card_image_of_injective _ (sidon329_etVal_inj hp2),
    Finset.card_range]

private lemma sidon329_etVal_bounds {L p x : ℕ} (hp0 : 0 < p) (hx : x < p) :
    L + 1 ≤ sidon329_etVal L p x ∧ sidon329_etVal L p x < L + 2 * p ^ 2 := by
  unfold sidon329_etVal
  have hr := Nat.mod_lt (x ^ 2) hp0
  have hmul : 2 * p * x + 2 * p ≤ 2 * p ^ 2 := by nlinarith
  omega

private lemma sidon329_etBlock_isSidon {L p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    IsSidon (sidon329_etBlock L p : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
  simp only [sidon329_etBlock, Finset.coe_image, Finset.coe_range, Set.mem_image,
    Set.mem_Iio] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a, ha, rfl⟩ := hi₁
  obtain ⟨c, hc, rfl⟩ := hj₁
  obtain ⟨b, hb, rfl⟩ := hi₂
  obtain ⟨d, hd, rfl⟩ := hj₂
  have hp0 : 0 < p := hp.pos
  have hra := Nat.mod_lt (a ^ 2) hp0
  have hrb := Nat.mod_lt (b ^ 2) hp0
  have hrc := Nat.mod_lt (c ^ 2) hp0
  have hrd := Nat.mod_lt (d ^ 2) hp0
  unfold sidon329_etVal at h
  have key : 2 * p * (a + b) + (a ^ 2 % p + b ^ 2 % p)
      = 2 * p * (c + d) + (c ^ 2 % p + d ^ 2 % p) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hsum : a + b = c + d := by
    have e1 := sidon329_div_two_mul (x := a + b) hp0 (by omega : a ^ 2 % p + b ^ 2 % p < 2 * p)
    have e2 := sidon329_div_two_mul (x := c + d) hp0 (by omega : c ^ 2 % p + d ^ 2 % p < 2 * p)
    rw [key] at e1
    omega
  have hq : a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p := by
    rw [hsum] at key
    omega
  rcases sidon329_pair_eq hp hp3 ha hc hd hsum hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Because distinct elements of a block differ by more than `p > U`, a mixed sum determines
both summands uniquely. -/
private lemma sidon329_etBlock_mixed_eq {L p U s₁ s₂ b₁ b₂ : ℕ}
    (hp0 : 0 < p) (hUp : U < p) (hs₁ : s₁ ≤ U) (hs₂ : s₂ ≤ U)
    (hb₁ : b₁ ∈ (sidon329_etBlock L p : Set ℕ)) (hb₂ : b₂ ∈ (sidon329_etBlock L p : Set ℕ))
    (h : s₁ + b₁ = s₂ + b₂) :
    s₁ = s₂ ∧ b₁ = b₂ := by
  simp only [sidon329_etBlock, Finset.coe_image, Finset.coe_range, Set.mem_image,
    Set.mem_Iio] at hb₁ hb₂
  obtain ⟨x₁, _, rfl⟩ := hb₁
  obtain ⟨x₂, _, rfl⟩ := hb₂
  have hx : x₁ = x₂ := by
    have hr₁ := Nat.mod_lt (x₁ ^ 2) hp0
    have hr₂ := Nat.mod_lt (x₂ ^ 2) hp0
    unfold sidon329_etVal at h
    rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
    · have hmul : 2 * p * (x₁ + 1) ≤ 2 * p * x₂ := Nat.mul_le_mul_left (2 * p) hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · exact heq
    · have hmul : 2 * p * (x₂ + 1) ≤ 2 * p * x₁ := Nat.mul_le_mul_left (2 * p) hgt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  subst hx
  exact ⟨by omega, rfl⟩

/-- A prime at least `n`. -/
private noncomputable def sidon329_nextPrime (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes n)

private lemma sidon329_nextPrime_spec (n : ℕ) :
    n ≤ sidon329_nextPrime n ∧ (sidon329_nextPrime n).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes n)

/-- Upper bound `U k` strictly dominating the first `k` blocks. -/
private noncomputable def sidon329_U : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let u := sidon329_U k
    let p := sidon329_nextPrime (max 3 (u + 1))
    4 * p ^ 2 + u

private noncomputable def sidon329_p (k : ℕ) : ℕ :=
  sidon329_nextPrime (max 3 (sidon329_U k + 1))

private noncomputable def sidon329_L (k : ℕ) : ℕ :=
  2 * (sidon329_p k) ^ 2 + sidon329_U k

private noncomputable def sidon329_block (k : ℕ) : Finset ℕ :=
  sidon329_etBlock (sidon329_L k) (sidon329_p k)

private lemma sidon329_p_prime (k : ℕ) : (sidon329_p k).Prime :=
  (sidon329_nextPrime_spec _).2

private lemma sidon329_three_le_p (k : ℕ) : 3 ≤ sidon329_p k :=
  le_trans (le_max_left _ _) (sidon329_nextPrime_spec _).1

private lemma sidon329_U_lt_p (k : ℕ) : sidon329_U k < sidon329_p k :=
  le_trans (le_max_right _ _) (sidon329_nextPrime_spec _).1

private lemma sidon329_U_succ (k : ℕ) :
    sidon329_U (k + 1) = sidon329_L k + 2 * (sidon329_p k) ^ 2 := by
  simp only [sidon329_U, sidon329_L, sidon329_p]
  ring

private lemma sidon329_le_U (k : ℕ) : k ≤ sidon329_U k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sidon329_U_succ]
    have hp := sidon329_three_le_p k
    have hL : sidon329_U k ≤ sidon329_L k := Nat.le_add_left _ _
    have hsq : 1 ≤ (sidon329_p k) ^ 2 := by nlinarith
    omega

private lemma sidon329_U_mono : Monotone sidon329_U := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [sidon329_U_succ, sidon329_L]
  omega

private lemma sidon329_block_bounds {k x : ℕ} (hx : x ∈ (sidon329_block k : Set ℕ)) :
    sidon329_L k + 1 ≤ x ∧ x < sidon329_L k + 2 * (sidon329_p k) ^ 2 := by
  simp only [sidon329_block, sidon329_etBlock, Finset.coe_image, Finset.coe_range,
    Set.mem_image, Set.mem_Iio] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact sidon329_etVal_bounds (sidon329_p_prime k).pos hy

private def sidon329_prefix (n : ℕ) : Set ℕ :=
  ⋃ k < n, (sidon329_block k : Set ℕ)

private def sidon329_A : Set ℕ :=
  ⋃ k : ℕ, (sidon329_block k : Set ℕ)

private lemma sidon329_prefix_le {n x : ℕ} (hx : x ∈ sidon329_prefix n) :
    x ≤ sidon329_U n := by
  simp only [sidon329_prefix, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨k, hkn, hxk⟩ := hx
  have hxb := (sidon329_block_bounds hxk).2
  rw [← sidon329_U_succ] at hxb
  exact le_trans (le_of_lt hxb) (sidon329_U_mono hkn)

private lemma sidon329_prefix_succ (n : ℕ) :
    sidon329_prefix (n + 1) = sidon329_prefix n ∪ (sidon329_block n : Set ℕ) := by
  ext x
  simp only [sidon329_prefix, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hxk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact Or.inl ⟨k, hlt, hxk⟩
    · exact Or.inr hxk
  · rintro (⟨k, hk, hxk⟩ | hxn)
    · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
    · exact ⟨n, Nat.lt_succ_self n, hxn⟩

private lemma sidon329_prefix_isSidon (n : ℕ) : IsSidon (sidon329_prefix n) := by
  induction n with
  | zero =>
    intro i₁ hi₁
    simp [sidon329_prefix] at hi₁
  | succ n ih =>
    rw [sidon329_prefix_succ]
    have hp := sidon329_p_prime n
    have hp3 := sidon329_three_le_p n
    have hUp := sidon329_U_lt_p n
    have hB : IsSidon (sidon329_block n : Set ℕ) := sidon329_etBlock_isSidon hp hp3
    have hL : sidon329_L n = 2 * (sidon329_p n) ^ 2 + sidon329_U n := rfl
    have hUp2 : sidon329_U n < 2 * (sidon329_p n) ^ 2 := by nlinarith
    intro a ha c hc b hb d hd hsum
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact ih a ha c hc b hb d hd hsum
    · have := sidon329_prefix_le ha
      have := sidon329_prefix_le hb
      have := sidon329_prefix_le hc
      have := sidon329_block_bounds hd
      omega
    · have := sidon329_prefix_le ha
      have := sidon329_prefix_le hb
      have := sidon329_block_bounds hc
      have := sidon329_prefix_le hd
      omega
    · have := sidon329_prefix_le ha
      have := sidon329_prefix_le hb
      have := sidon329_block_bounds hc
      have := sidon329_block_bounds hd
      omega
    · have := sidon329_prefix_le ha
      have := sidon329_block_bounds hb
      have := sidon329_prefix_le hc
      have := sidon329_prefix_le hd
      omega
    · exact Or.inl (sidon329_etBlock_mixed_eq hp.pos hUp
        (sidon329_prefix_le ha) (sidon329_prefix_le hc) hb hd hsum)
    · have h' := sidon329_etBlock_mixed_eq hp.pos hUp
        (sidon329_prefix_le ha) (sidon329_prefix_le hd) hb hc (by omega)
      exact Or.inr ⟨h'.1, h'.2⟩
    · have := sidon329_prefix_le ha
      have := sidon329_block_bounds hb
      have := sidon329_block_bounds hc
      have := sidon329_block_bounds hd
      omega
    · have := sidon329_block_bounds ha
      have := sidon329_prefix_le hb
      have := sidon329_prefix_le hc
      have := sidon329_prefix_le hd
      omega
    · have h' := sidon329_etBlock_mixed_eq hp.pos hUp
        (sidon329_prefix_le hb) (sidon329_prefix_le hc) ha hd (by omega)
      exact Or.inr ⟨h'.2, h'.1⟩
    · have h' := sidon329_etBlock_mixed_eq hp.pos hUp
        (sidon329_prefix_le hb) (sidon329_prefix_le hd) ha hc (by omega)
      exact Or.inl ⟨h'.2, h'.1⟩
    · have := sidon329_block_bounds ha
      have := sidon329_prefix_le hb
      have := sidon329_block_bounds hc
      have := sidon329_block_bounds hd
      omega
    · have := sidon329_block_bounds ha
      have := sidon329_block_bounds hb
      have := sidon329_prefix_le hc
      have := sidon329_prefix_le hd
      omega
    · have := sidon329_block_bounds ha
      have := sidon329_block_bounds hb
      have := sidon329_prefix_le hc
      have := sidon329_block_bounds hd
      omega
    · have := sidon329_block_bounds ha
      have := sidon329_block_bounds hb
      have := sidon329_block_bounds hc
      have := sidon329_prefix_le hd
      omega
    · exact hB a ha c hc b hb d hd hsum

private lemma sidon329_A_isSidon : IsSidon sidon329_A := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [sidon329_A, Set.mem_iUnion] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨k₁, hk₁⟩ := hi₁
  obtain ⟨l₁, hl₁⟩ := hj₁
  obtain ⟨k₂, hk₂⟩ := hi₂
  obtain ⟨l₂, hl₂⟩ := hj₂
  let N := max (max k₁ l₁) (max k₂ l₂) + 1
  have mem_pref : ∀ {x k}, k < N → x ∈ (sidon329_block k : Set ℕ) → x ∈ sidon329_prefix N :=
    fun hlt hx => Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hlt, hx⟩⟩
  exact sidon329_prefix_isSidon N
    i₁ (mem_pref (by omega) hk₁)
    j₁ (mem_pref (by omega) hl₁)
    i₂ (mem_pref (by omega) hk₂)
    j₂ (mem_pref (by omega) hl₂) hsum

/-- Every Sidon set has normalized counting function bounded above by `3`. -/
private lemma sidon329_density_le_three (A : Set ℕ) (hA : IsSidon A) (N : ℕ) :
    sqrtPartialDensity A N ≤ 3 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · unfold sqrtPartialDensity
    simp
  · have hfin : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
    let S : Finset ℕ := hfin.toFinset
    have hScard : (A ∩ Set.Icc 1 N).ncard = S.card := by
      rw [← Set.ncard_coe_finset S, Set.Finite.coe_toFinset]
    have hSsidon : IsSidon (S : Set ℕ) :=
      hA.subset (by rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_left)
    have hSle : ∀ x ∈ S, x ≤ N := fun x hx =>
      (Set.mem_Icc.mp ((hfin.mem_toFinset.mp hx).2)).2
    let T : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p => p.1 ≤ p.2
    have hTle : T.card ≤ 2 * N + 1 := by
      have hcard := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
        (s := T) (t := Finset.range (2 * N + 1))
        (fun p hp => by
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_product] at hp
          simp only [Finset.mem_coe, Finset.mem_range]
          have h1 := hSle p.1 hp.1.1
          have h2 := hSle p.2 hp.1.2
          omega)
        (fun p hp q hq hpq => by
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_product] at hp hq
          have hsid := hSsidon p.1 (by exact_mod_cast hp.1.1) q.1 (by exact_mod_cast hq.1.1)
            p.2 (by exact_mod_cast hp.1.2) q.2 (by exact_mod_cast hq.1.2) hpq
          ext <;> omega)
      simpa using hcard
    have hSsq : S.card ^ 2 ≤ 2 * T.card := by
      have hsub : S ×ˢ S ⊆ T ∪ T.image Prod.swap := by
        intro p hp
        simp only [Finset.mem_product] at hp
        simp only [Finset.mem_union, Finset.mem_image, T, Finset.mem_filter, Finset.mem_product]
        rcases le_total p.1 p.2 with hle | hle
        · exact Or.inl ⟨hp, hle⟩
        · exact Or.inr ⟨(p.2, p.1), ⟨⟨hp.2, hp.1⟩, hle⟩, by simp⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le T (T.image Prod.swap)
      have h3 : (T.image Prod.swap).card ≤ T.card := Finset.card_image_le
      rw [Finset.card_product] at h1
      nlinarith
    have hS9N : S.card ^ 2 ≤ 9 * N := by omega
    unfold sqrtPartialDensity
    rw [hScard]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsqrt_pos : (0 : ℝ) < (N : ℝ).sqrt := Real.sqrt_pos.mpr hNpos
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : ((S.card : ℝ)) ^ 2 ≤ (3 * (N : ℝ).sqrt) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)]
      have : (S.card : ℝ) ^ 2 ≤ 9 * (N : ℝ) := by exact_mod_cast hS9N
      linarith
    nlinarith [Real.sqrt_nonneg (N : ℝ)]

/-- Along the checkpoints `U (M + 1)`, the normalized density of `sidon329_A` is at least `1 / 3`. -/
private lemma sidon329_frequently_ge :
    ∃ᶠ N in atTop, (1 / 3 : ℝ) ≤ sqrtPartialDensity sidon329_A N := by
  rw [Filter.frequently_atTop]
  intro M
  refine ⟨sidon329_U (M + 1), le_trans (Nat.le_succ M) (sidon329_le_U (M + 1)), ?_⟩
  have hsub : (sidon329_block M : Set ℕ) ⊆ sidon329_A ∩ Set.Icc 1 (sidon329_U (M + 1)) := by
    intro x hx
    refine ⟨Set.mem_iUnion.mpr ⟨M, hx⟩, ?_⟩
    have hb := sidon329_block_bounds hx
    rw [← sidon329_U_succ] at hb
    exact ⟨by omega, le_of_lt hb.2⟩
  have hcard : sidon329_p M ≤ (sidon329_A ∩ Set.Icc 1 (sidon329_U (M + 1))).ncard := by
    calc sidon329_p M
        = (sidon329_block M).card :=
            (sidon329_etBlock_card (sidon329_p_prime M).two_le).symm
      _ = (sidon329_block M : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (sidon329_A ∩ Set.Icc 1 (sidon329_U (M + 1))).ncard :=
            Set.ncard_le_ncard hsub ((Set.finite_Icc 1 _).subset Set.inter_subset_right)
  have hUle : sidon329_U (M + 1) ≤ 9 * (sidon329_p M) ^ 2 := by
    have hsucc := sidon329_U_succ M
    have hL : sidon329_L M = 2 * (sidon329_p M) ^ 2 + sidon329_U M := rfl
    have hUp := sidon329_U_lt_p M
    have hp3 := sidon329_three_le_p M
    nlinarith
  have hUpos_nat : 0 < sidon329_U (M + 1) := by
    have := sidon329_le_U (M + 1)
    omega
  have hUpos : (0 : ℝ) < (sidon329_U (M + 1) : ℝ) := by exact_mod_cast hUpos_nat
  have hsqrt_pos : (0 : ℝ) < (sidon329_U (M + 1) : ℝ).sqrt := Real.sqrt_pos.mpr hUpos
  have hsqrt_le : (sidon329_U (M + 1) : ℝ).sqrt ≤ 3 * (sidon329_p M : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (sidon329_U (M + 1) : ℝ) ≤ 9 * (sidon329_p M : ℝ) ^ 2 := by exact_mod_cast hUle
    nlinarith
  have hcard_r : (sidon329_p M : ℝ) ≤ ((sidon329_A ∩ Set.Icc 1 (sidon329_U (M + 1))).ncard : ℝ) := by
    exact_mod_cast hcard
  unfold sqrtPartialDensity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hsqrt_pos]
  nlinarith

theorem exists_sidon_pos_density : ∃ (A : Set ℕ), IsSidon A ∧ 0 < sidonUpperDensity A := by
  refine ⟨sidon329_A, sidon329_A_isSidon, ?_⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N => sqrtPartialDensity sidon329_A N) :=
    ⟨3, eventually_map.mpr <| Eventually.of_forall (sidon329_density_le_three sidon329_A sidon329_A_isSidon)⟩
  have hle : (1 / 3 : ℝ) ≤ sidonUpperDensity sidon329_A :=
    Filter.le_limsup_of_frequently_le sidon329_frequently_ge hbdd
  linarith

end OpenProofs.Erdos329
