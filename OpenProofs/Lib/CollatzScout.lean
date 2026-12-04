import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# CollatzScout: machine-checked structural results around the Collatz map

Self-contained proofs of the six statements in `OpenProofs.Statements.CollatzScout`:

1. `cs_collatz_iff_finite_stopping_time`: equivalence of reaching `1` with having an iterate below
   the starting value.
2. `cs_bohm_sontacchi_cycle_equation`: exact Böhm–Sontacchi (1978) Diophantine identity for any
   positive periodic point of `CollatzConjecture.collatzStep`.
3. `cs_steiner_one_cycle_equation`: elementary Steiner (1977) Diophantine equation, divisibility
   criterion, and gap bound for any `1`-cycle.
4. `cs_variant_nontrivial_cycles`: explicit disjoint nontrivial cycles for `3x - 1` and `5x + 1`.
5. `cs_a153330_consec_merge_quarter`: exact same-step trajectory coalescence of `n` and `n + 1` on
   eight residue classes modulo `32` (density `1/4`).
6. `cs_a153330_conditional_conj2_conj3`: conditional resolution of OEIS A153330 Conjectures 2 and 3
   under the trajectory distortion bound `2 ^ e / (3 ^ o * m) < 13 / 10`.
-/

namespace OpenProofs.Lib.CollatzScout

open CollatzConjecture

/- ### Basic step helpers -/

lemma cs_step_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr h)]

lemma cs_step_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]

lemma cs_step_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [cs_step_even h]; omega
  · rw [cs_step_odd h]; omega

lemma cs_iterate_pos (m n : ℕ) (hn : 0 < n) : 0 < collatzStep^[m] n := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact cs_step_pos ih

/- ### 1. Equivalence with finite stopping time -/

theorem cs_collatz_iff_finite_stopping_time :
    (∀ n : ℕ, 0 < n → ∃ m, collatzStep^[m] n = 1) ↔
      (∀ n : ℕ, 1 < n → ∃ m, collatzStep^[m] n < n) := by
  constructor
  · intro h n hn
    obtain ⟨m, hm⟩ := h n (by omega)
    exact ⟨m, by omega⟩
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
      · exact ⟨0, rfl⟩
      · obtain ⟨m₁, hm₁⟩ := h n hgt
        have hpos : 0 < collatzStep^[m₁] n := cs_iterate_pos m₁ n hn
        obtain ⟨m₂, hm₂⟩ := ih (collatzStep^[m₁] n) hm₁ hpos
        exact ⟨m₂ + m₁, by rw [Function.iterate_add_apply]; exact hm₂⟩

/- ### 2. Exact orbit identity and Böhm–Sontacchi (1978) cycle equation -/

/-- Number of odd iterates among the first `p` steps starting at `n`. -/
def csOddCount (p n : ℕ) : ℕ :=
  ((Finset.range p).filter (fun i => ¬ Even (collatzStep^[i] n))).card

lemma csOddCount_zero (n : ℕ) : csOddCount 0 n = 0 := by
  simp [csOddCount]

lemma csOddCount_le (p n : ℕ) : csOddCount p n ≤ p := by
  calc csOddCount p n ≤ (Finset.range p).card := Finset.card_filter_le _ _
    _ = p := Finset.card_range p

lemma csOddCount_succ_even (p n : ℕ) (he : Even (collatzStep^[p] n)) :
    csOddCount (p + 1) n = csOddCount p n := by
  rw [csOddCount, csOddCount, Finset.range_add_one, Finset.filter_insert, if_neg (not_not.mpr he)]

lemma csOddCount_succ_odd (p n : ℕ) (ho : ¬ Even (collatzStep^[p] n)) :
    csOddCount (p + 1) n = csOddCount p n + 1 := by
  have hmem : p ∉ (Finset.range p).filter (fun i => ¬ Even (collatzStep^[i] n)) := by
    simp
  rw [csOddCount, csOddCount, Finset.range_add_one, Finset.filter_insert, if_pos ho,
    Finset.card_insert_of_notMem hmem]

/-- Exact affine identity along any `p` steps of `collatzStep`, tracking the odd count `o`,
even count `e = p - o`, and strictly increasing cumulative halving counts `a j`. -/
lemma cs_orbit_identity (n p : ℕ) :
    let o := csOddCount p n
    let e := p - o
    ∃ a : ℕ → ℕ,
      (∀ j, j < o → a j ≤ e) ∧
      (¬ Even (collatzStep^[p] n) → ∀ j, j < o → a j < e) ∧
      (∀ j₁ j₂, j₁ < j₂ → j₂ < o → a j₁ < a j₂) ∧
      2 ^ e * collatzStep^[p] n =
        3 ^ o * n + ∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ (a j) := by
  induction p with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro j hj; simp [csOddCount_zero] at hj
    · intro _ j hj; simp [csOddCount_zero] at hj
    · intro j₁ j₂ _ h2; simp [csOddCount_zero] at h2
    · simp [csOddCount_zero]
  | succ p ih =>
    dsimp only at ih ⊢
    obtain ⟨a, ha_le, ha_lt, ha_inc, ha_eq⟩ := ih
    have hle : csOddCount p n ≤ p := csOddCount_le p n
    by_cases he : Even (collatzStep^[p] n)
    · have hodd_eq : csOddCount (p + 1) n = csOddCount p n := csOddCount_succ_even p n he
      have hev_eq : p + 1 - csOddCount (p + 1) n = (p - csOddCount p n) + 1 := by omega
      refine ⟨a, ?_, ?_, ?_, ?_⟩
      · intro j hj; rw [hodd_eq] at hj; rw [hev_eq]; exact Nat.le_succ_of_le (ha_le j hj)
      · intro _ j hj; rw [hodd_eq] at hj; rw [hev_eq]; exact Nat.lt_succ_of_le (ha_le j hj)
      · intro j₁ j₂ h1 h2; rw [hodd_eq] at h2; exact ha_inc j₁ j₂ h1 h2
      · rw [hev_eq, hodd_eq, Function.iterate_succ_apply', collatzStep, if_pos he]
        have h2 : 2 * (collatzStep^[p] n / 2) = collatzStep^[p] n :=
          Nat.two_mul_div_two_of_even he
        calc 2 ^ (p - csOddCount p n + 1) * (collatzStep^[p] n / 2)
            = 2 ^ (p - csOddCount p n) * (2 * (collatzStep^[p] n / 2)) := by rw [pow_succ]; ring
          _ = 2 ^ (p - csOddCount p n) * collatzStep^[p] n := by rw [h2]
          _ = 3 ^ csOddCount p n * n +
                ∑ j ∈ Finset.range (csOddCount p n),
                  3 ^ (csOddCount p n - 1 - j) * 2 ^ a j := ha_eq
    · have hodd_eq : csOddCount (p + 1) n = csOddCount p n + 1 := csOddCount_succ_odd p n he
      have hev_eq : p + 1 - csOddCount (p + 1) n = p - csOddCount p n := by omega
      have hnext_even : Even (collatzStep^[p + 1] n) := by
        rw [Function.iterate_succ_apply', collatzStep, if_neg he, Nat.even_iff]
        rw [Nat.even_iff] at he
        omega
      let o := csOddCount p n
      let e := p - o
      let a' : ℕ → ℕ := fun j => if j < o then a j else e
      refine ⟨a', ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hodd_eq] at hj; rw [hev_eq]
        dsimp only [a']
        split_ifs with hjo
        · exact ha_le j hjo
        · exact le_rfl
      · intro hne; exact absurd hnext_even hne
      · intro j₁ j₂ h1 h2
        rw [hodd_eq] at h2
        dsimp only [a']
        have hj1 : j₁ < o := by omega
        rw [if_pos hj1]
        split_ifs with hj2
        · exact ha_inc j₁ j₂ h1 hj2
        · exact ha_lt he j₁ hj1
      · rw [hev_eq, hodd_eq, Function.iterate_succ_apply', collatzStep, if_neg he]
        have hsum :
            ∑ j ∈ Finset.range (o + 1), 3 ^ (o + 1 - 1 - j) * 2 ^ a' j =
              3 * (∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ a j) + 2 ^ e := by
          rw [Finset.sum_range_succ]
          have hlast : 3 ^ (o + 1 - 1 - o) * 2 ^ a' o = 2 ^ e := by
            simp [a']
          rw [hlast, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hjo : j < o := Finset.mem_range.mp hj
          have hpow : o + 1 - 1 - j = (o - 1 - j) + 1 := by omega
          simp only [a', if_pos hjo, hpow, pow_succ]
          ring
        change 2 ^ e * (3 * collatzStep^[p] n + 1) =
          3 ^ (o + 1) * n + ∑ j ∈ Finset.range (o + 1), 3 ^ (o + 1 - 1 - j) * 2 ^ a' j
        rw [hsum]
        have hmul : 2 ^ e * (3 * collatzStep^[p] n + 1) =
            3 * (2 ^ e * collatzStep^[p] n) + 2 ^ e := by ring
        rw [hmul, ha_eq]
        rw [pow_succ]
        ring

theorem cs_bohm_sontacchi_cycle_equation (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) :
    ∃ (o e : ℕ) (a : ℕ → ℕ),
      o + e = p ∧ 0 < o ∧ 3 ^ o < 2 ^ e ∧
      (∀ j, j < o → a j ≤ e) ∧
      (∀ j₁ j₂, j₁ < j₂ → j₂ < o → a j₁ < a j₂) ∧
      (2 ^ e - 3 ^ o) * n = ∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ (a j) := by
  obtain ⟨a, ha_le, _, ha_inc, ha_eq⟩ := cs_orbit_identity n p
  rw [hcyc] at ha_eq
  set o := csOddCount p n
  set e := p - o
  have hle : o ≤ p := csOddCount_le p n
  have hsum_eq : o + e = p := by omega
  have ho_pos : 0 < o := by
    by_contra h0
    have ho0 : o = 0 := by omega
    rw [ho0] at ha_eq
    have he_p : e = p := by omega
    rw [he_p] at ha_eq
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero] at ha_eq
    have h2p : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    nlinarith
  have hS_pos : 0 < ∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ (a j) := by
    have hmem : o - 1 ∈ Finset.range o := Finset.mem_range.mpr (by omega)
    have hterm : 0 < 3 ^ (o - 1 - (o - 1)) * 2 ^ (a (o - 1)) := by positivity
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun j => 3 ^ (o - 1 - j) * 2 ^ (a j))
        (fun _ _ => Nat.zero_le _) hmem)
  have h3lt2 : 3 ^ o < 2 ^ e := by
    by_contra hge
    have hle' : 2 ^ e ≤ 3 ^ o := Nat.le_of_not_lt hge
    have hmul : 2 ^ e * n ≤ 3 ^ o * n := Nat.mul_le_mul_right n hle'
    omega
  have hsub : (2 ^ e - 3 ^ o) * n = ∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ (a j) := by
    rw [Nat.sub_mul]
    omega
  exact ⟨o, e, a, hsum_eq, ho_pos, h3lt2, ha_le, ha_inc, hsub⟩

/- ### 3. Elementary Steiner (1977) 1-cycle theorem -/

lemma cs_one_cycle_rise (n k : ℕ)
    (hodd : ∀ j < k, ¬ Even (collatzStep^[2 * j] n)) :
    ∀ j ≤ k, 2 ^ j * (collatzStep^[2 * j] n + 1) = 3 ^ j * (n + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hjk
    have hjlt : j < k := by omega
    have ho : ¬ Even (collatzStep^[2 * j] n) := hodd j hjlt
    have ho_mod : collatzStep^[2 * j] n % 2 = 1 := by rw [Nat.even_iff] at ho; omega
    have hstep1 : collatzStep^[2 * j + 1] n = 3 * collatzStep^[2 * j] n + 1 := by
      rw [Function.iterate_succ_apply', cs_step_odd ho_mod]
    have hev_mod : (3 * collatzStep^[2 * j] n + 1) % 2 = 0 := by omega
    have hstep2 : collatzStep^[2 * (j + 1)] n = (3 * collatzStep^[2 * j] n + 1) / 2 := by
      have e : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [e, Function.iterate_succ_apply', hstep1, cs_step_even hev_mod]
    have hdiv : 2 * ((3 * collatzStep^[2 * j] n + 1) / 2) = 3 * collatzStep^[2 * j] n + 1 := by
      omega
    have hmul : 2 * (collatzStep^[2 * (j + 1)] n + 1) = 3 * (collatzStep^[2 * j] n + 1) := by
      rw [hstep2]; omega
    calc 2 ^ (j + 1) * (collatzStep^[2 * (j + 1)] n + 1)
        = 2 ^ j * (2 * (collatzStep^[2 * (j + 1)] n + 1)) := by rw [pow_succ]; ring
      _ = 2 ^ j * (3 * (collatzStep^[2 * j] n + 1)) := by rw [hmul]
      _ = 3 * (2 ^ j * (collatzStep^[2 * j] n + 1)) := by ring
      _ = 3 * (3 ^ j * (n + 1)) := by rw [ih (by omega)]
      _ = 3 ^ (j + 1) * (n + 1) := by rw [pow_succ]; ring

lemma cs_even_run (x l : ℕ) (heven : ∀ j < l, Even (collatzStep^[j] x)) :
    2 ^ l * collatzStep^[l] x = x := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he : Even (collatzStep^[l] x) := heven l (Nat.lt_succ_self l)
    rw [Function.iterate_succ_apply', collatzStep, if_pos he]
    have h2 : 2 * (collatzStep^[l] x / 2) = collatzStep^[l] x :=
      Nat.two_mul_div_two_of_even he
    calc 2 ^ (l + 1) * (collatzStep^[l] x / 2)
        = 2 ^ l * (2 * (collatzStep^[l] x / 2)) := by rw [pow_succ]; ring
      _ = 2 ^ l * collatzStep^[l] x := by rw [h2]
      _ = x := ih (fun j hj => heven j (by omega))

theorem cs_steiner_one_cycle_equation (n k l : ℕ) (_hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (hodd : ∀ j < k, ¬ Even (collatzStep^[2 * j] n))
    (heven : ∀ j < l, Even (collatzStep^[2 * k + j] n))
    (hcyc : collatzStep^[2 * k + l] n = n) :
    3 ^ k < 2 ^ (k + l) ∧
    (2 ^ (k + l) - 3 ^ k) * n = 3 ^ k - 2 ^ k ∧
    (2 ^ (k + l) - 3 ^ k) ∣ (2 ^ l - 1) ∧
    2 ^ (k + l) - 3 ^ k < 2 ^ l := by
  have hrise : 2 ^ k * (collatzStep^[2 * k] n + 1) = 3 ^ k * (n + 1) :=
    cs_one_cycle_rise n k hodd k le_rfl
  have hdrop : 2 ^ l * collatzStep^[l] (collatzStep^[2 * k] n) = collatzStep^[2 * k] n := by
    apply cs_even_run
    intro j hj
    rw [← Function.iterate_add_apply, add_comm]
    exact heven j hj
  have hcyc' : collatzStep^[l] (collatzStep^[2 * k] n) = n := by
    rw [← Function.iterate_add_apply, add_comm]; exact hcyc
  rw [hcyc'] at hdrop
  have hmain : 2 ^ (k + l) * n + 2 ^ k = 3 ^ k * n + 3 ^ k := by
    have e1 : 2 ^ k * (2 ^ l * n + 1) = 2 ^ (k + l) * n + 2 ^ k := by rw [pow_add]; ring
    have e2 : 3 ^ k * (n + 1) = 3 ^ k * n + 3 ^ k := by ring
    rw [← e1, hdrop, hrise, e2]
  have h2lt3 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h3lt2 : 3 ^ k < 2 ^ (k + l) := by
    by_contra hge
    have hle : 2 ^ (k + l) ≤ 3 ^ k := Nat.le_of_not_lt hge
    have hmul : 2 ^ (k + l) * n ≤ 3 ^ k * n := Nat.mul_le_mul_right n hle
    omega
  have heqn : (2 ^ (k + l) - 3 ^ k) * n = 3 ^ k - 2 ^ k := by
    rw [Nat.sub_mul]
    omega
  have hprod : (2 ^ (k + l) - 3 ^ k) * (n + 1) = 2 ^ k * (2 ^ l - 1) := by
    have h1l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    have e1 : (2 ^ (k + l) - 3 ^ k) * (n + 1) =
        (2 ^ (k + l) - 3 ^ k) * n + (2 ^ (k + l) - 3 ^ k) := by ring
    rw [e1, heqn, Nat.mul_sub, mul_one, ← pow_add]
    omega
  have hd_odd : (2 ^ (k + l) - 3 ^ k) % 2 = 1 := by
    have h2ev : 2 ^ (k + l) % 2 = 0 := by
      have e : k + l = (k + l - 1) + 1 := by omega
      rw [e, pow_succ]; omega
    have h3odd : 3 ^ k % 2 = 1 := by
      have : Odd (3 ^ k) := Odd.pow (by decide)
      exact Nat.odd_iff.mp this
    omega
  have hcop : Nat.Coprime (2 ^ (k + l) - 3 ^ k) (2 ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right, Nat.odd_iff]
    exact hd_odd
  have hdvd : (2 ^ (k + l) - 3 ^ k) ∣ (2 ^ l - 1) := by
    have hmul_dvd : (2 ^ (k + l) - 3 ^ k) ∣ (2 ^ k * (2 ^ l - 1)) := ⟨n + 1, hprod.symm⟩
    exact hcop.dvd_of_dvd_mul_left hmul_dvd
  have h2l_gt1 : 1 < 2 ^ l := Nat.one_lt_two_pow (by omega)
  have hlt : 2 ^ (k + l) - 3 ^ k < 2 ^ l := by
    have hle : 2 ^ (k + l) - 3 ^ k ≤ 2 ^ l - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  exact ⟨h3lt2, heqn, hdvd, hlt⟩

/- ### 4. Explicit nontrivial cycles for `3x - 1` and `5x + 1` -/

lemma cs_iterate_mod {α : Type*} (f : α → α) (a : α) (p : ℕ) (_hp : 0 < p)
    (hcyc : f^[p] a = a) (m : ℕ) : f^[m] a = f^[m % p] a := by
  conv_lhs =>
    rw [← Nat.div_add_mod m p, add_comm, Function.iterate_add_apply,
      Function.iterate_mul, Function.iterate_fixed hcyc]

lemma cs_orbit_ne (f : ℕ → ℕ) (a b p : ℕ) (hp : 0 < p) (hcyc : f^[p] a = a)
    (hne : ∀ i < p, f^[i] a ≠ b) (m : ℕ) : f^[m] a ≠ b := by
  rw [cs_iterate_mod f a p hp hcyc m]
  exact hne (m % p) (Nat.mod_lt m hp)

theorem cs_variant_nontrivial_cycles :
    let f3m : ℕ → ℕ := fun n => if Even n then n / 2 else 3 * n - 1
    let f5p : ℕ → ℕ := fun n => if Even n then n / 2 else 5 * n + 1
    (f3m^[5] 5 = 5 ∧ (∀ m, f3m^[m] 5 ≠ 1)) ∧
    (f3m^[18] 17 = 17 ∧ (∀ m, f3m^[m] 17 ≠ 1) ∧ (∀ m, f3m^[m] 17 ≠ 5)) ∧
    (f5p^[10] 13 = 13 ∧ (∀ m, f5p^[m] 13 ≠ 1)) ∧
    (f5p^[10] 17 = 17 ∧ (∀ m, f5p^[m] 17 ≠ 1) ∧ (∀ m, f5p^[m] 17 ≠ 13)) := by
  dsimp only
  let f3m : ℕ → ℕ := fun n => if Even n then n / 2 else 3 * n - 1
  let f5p : ℕ → ℕ := fun n => if Even n then n / 2 else 5 * n + 1
  have hc1 : f3m^[5] 5 = 5 := by decide
  have hc2 : f3m^[18] 17 = 17 := by decide
  have hc3 : f5p^[10] 13 = 13 := by decide
  have hc4 : f5p^[10] 17 = 17 := by decide
  refine ⟨⟨hc1, ?_⟩, ⟨hc2, ?_, ?_⟩, ⟨hc3, ?_⟩, ⟨hc4, ?_, ?_⟩⟩
  · exact cs_orbit_ne f3m 5 1 5 (by decide) hc1 (by decide)
  · exact cs_orbit_ne f3m 17 1 18 (by decide) hc2 (by decide)
  · exact cs_orbit_ne f3m 17 5 18 (by decide) hc2 (by decide)
  · exact cs_orbit_ne f5p 13 1 10 (by decide) hc3 (by decide)
  · exact cs_orbit_ne f5p 17 1 10 (by decide) hc4 (by decide)
  · exact cs_orbit_ne f5p 17 13 10 (by decide) hc4 (by decide)

/- ### 5. Exact same-step consecutive merging on 8 residue classes mod 32 -/

lemma cs_merge_implies_equal_steps (n t : ℕ)
    (hmerge : collatzStep^[t] n = collatzStep^[t] (n + 1))
    (hno1 : ∀ j < t, collatzStep^[j] n ≠ 1 ∧ collatzStep^[j] (n + 1) ≠ 1) :
    (∃ t', collatzStep^[t'] n = collatzStep^[t'] (n + 1)) ∧
    ((∃ m, collatzStep^[m] n = 1) ↔ (∃ m, collatzStep^[m] (n + 1) = 1)) ∧
    ((∃ m, collatzStep^[m] n = 1) →
      sInf {m : ℕ | collatzStep^[m] (n + 1) = 1} = sInf {m : ℕ | collatzStep^[m] n = 1}) := by
  have hset : {m : ℕ | collatzStep^[m] (n + 1) = 1} = {m : ℕ | collatzStep^[m] n = 1} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    by_cases hm : m < t
    · obtain ⟨h1, h2⟩ := hno1 m hm
      exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
    · have heq : collatzStep^[m] (n + 1) = collatzStep^[m] n := by
        have e : m = (m - t) + t := by omega
        rw [e, Function.iterate_add_apply, Function.iterate_add_apply, hmerge]
      rw [heq]
  refine ⟨⟨t, hmerge⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨m, hm⟩
      have : m ∈ {m : ℕ | collatzStep^[m] (n + 1) = 1} := by rw [hset]; exact hm
      exact ⟨m, this⟩
    · rintro ⟨m, hm⟩
      have : m ∈ {m : ℕ | collatzStep^[m] n = 1} := by rw [← hset]; exact hm
      exact ⟨m, this⟩
  · intro _; rw [hset]

lemma cs_merge_8q4 (q : ℕ) (hq : 1 ≤ q) :
    collatzStep^[3] (8 * q + 4) = collatzStep^[3] (8 * q + 4 + 1) ∧
    (∀ j < 3, collatzStep^[j] (8 * q + 4) ≠ 1 ∧ collatzStep^[j] (8 * q + 4 + 1) ≠ 1) := by
  have a1 : collatzStep (8 * q + 4) = 4 * q + 2 := by rw [cs_step_even (by omega)]; omega
  have a2 : collatzStep (4 * q + 2) = 2 * q + 1 := by rw [cs_step_even (by omega)]; omega
  have a3 : collatzStep (2 * q + 1) = 6 * q + 4 := by rw [cs_step_odd (by omega)]; omega
  have b1 : collatzStep (8 * q + 4 + 1) = 24 * q + 16 := by rw [cs_step_odd (by omega)]; omega
  have b2 : collatzStep (24 * q + 16) = 12 * q + 8 := by rw [cs_step_even (by omega)]; omega
  have b3 : collatzStep (12 * q + 8) = 6 * q + 4 := by rw [cs_step_even (by omega)]; omega
  constructor
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, a1, a2, a3, b1, b2, b3]
  · intro j hj
    interval_cases j <;>
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, a1, a2, b1, b2] <;>
      omega

lemma cs_merge_16q2 (q : ℕ) (hq : 1 ≤ q) :
    collatzStep^[5] (16 * q + 2) = collatzStep^[5] (16 * q + 2 + 1) ∧
    (∀ j < 5, collatzStep^[j] (16 * q + 2) ≠ 1 ∧ collatzStep^[j] (16 * q + 2 + 1) ≠ 1) := by
  have a1 : collatzStep (16 * q + 2) = 8 * q + 1 := by rw [cs_step_even (by omega)]; omega
  have a2 : collatzStep (8 * q + 1) = 24 * q + 4 := by rw [cs_step_odd (by omega)]; omega
  have a3 : collatzStep (24 * q + 4) = 12 * q + 2 := by rw [cs_step_even (by omega)]; omega
  have a4 : collatzStep (12 * q + 2) = 6 * q + 1 := by rw [cs_step_even (by omega)]; omega
  have a5 : collatzStep (6 * q + 1) = 18 * q + 4 := by rw [cs_step_odd (by omega)]; omega
  have b1 : collatzStep (16 * q + 2 + 1) = 48 * q + 10 := by rw [cs_step_odd (by omega)]; omega
  have b2 : collatzStep (48 * q + 10) = 24 * q + 5 := by rw [cs_step_even (by omega)]; omega
  have b3 : collatzStep (24 * q + 5) = 72 * q + 16 := by rw [cs_step_odd (by omega)]; omega
  have b4 : collatzStep (72 * q + 16) = 36 * q + 8 := by rw [cs_step_even (by omega)]; omega
  have b5 : collatzStep (36 * q + 8) = 18 * q + 4 := by rw [cs_step_even (by omega)]; omega
  constructor
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  · intro j hj
    interval_cases j <;>
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
        a1, a2, a3, a4, b1, b2, b3, b4] <;>
      omega

lemma cs_merge_32k5 (k : ℕ) (hk : 1 ≤ k) :
    collatzStep^[6] (32 * k + 5) = collatzStep^[6] (32 * k + 5 + 1) ∧
    (∀ j < 6, collatzStep^[j] (32 * k + 5) ≠ 1 ∧ collatzStep^[j] (32 * k + 5 + 1) ≠ 1) := by
  have a1 : collatzStep (32 * k + 5) = 96 * k + 16 := by rw [cs_step_odd (by omega)]; omega
  have a2 : collatzStep (96 * k + 16) = 48 * k + 8 := by rw [cs_step_even (by omega)]; omega
  have a3 : collatzStep (48 * k + 8) = 24 * k + 4 := by rw [cs_step_even (by omega)]; omega
  have a4 : collatzStep (24 * k + 4) = 12 * k + 2 := by rw [cs_step_even (by omega)]; omega
  have a5 : collatzStep (12 * k + 2) = 6 * k + 1 := by rw [cs_step_even (by omega)]; omega
  have a6 : collatzStep (6 * k + 1) = 18 * k + 4 := by rw [cs_step_odd (by omega)]; omega
  have b1 : collatzStep (32 * k + 5 + 1) = 16 * k + 3 := by rw [cs_step_even (by omega)]; omega
  have b2 : collatzStep (16 * k + 3) = 48 * k + 10 := by rw [cs_step_odd (by omega)]; omega
  have b3 : collatzStep (48 * k + 10) = 24 * k + 5 := by rw [cs_step_even (by omega)]; omega
  have b4 : collatzStep (24 * k + 5) = 72 * k + 16 := by rw [cs_step_odd (by omega)]; omega
  have b5 : collatzStep (72 * k + 16) = 36 * k + 8 := by rw [cs_step_even (by omega)]; omega
  have b6 : collatzStep (36 * k + 8) = 18 * k + 4 := by rw [cs_step_even (by omega)]; omega
  constructor
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
  · intro j hj
    interval_cases j <;>
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
        a1, a2, a3, a4, a5, b1, b2, b3, b4, b5] <;>
      omega

lemma cs_merge_32k22 (k : ℕ) :
    collatzStep^[7] (32 * k + 22) = collatzStep^[7] (32 * k + 22 + 1) ∧
    (∀ j < 7, collatzStep^[j] (32 * k + 22) ≠ 1 ∧ collatzStep^[j] (32 * k + 22 + 1) ≠ 1) := by
  have a1 : collatzStep (32 * k + 22) = 16 * k + 11 := by rw [cs_step_even (by omega)]; omega
  have a2 : collatzStep (16 * k + 11) = 48 * k + 34 := by rw [cs_step_odd (by omega)]; omega
  have a3 : collatzStep (48 * k + 34) = 24 * k + 17 := by rw [cs_step_even (by omega)]; omega
  have a4 : collatzStep (24 * k + 17) = 72 * k + 52 := by rw [cs_step_odd (by omega)]; omega
  have a5 : collatzStep (72 * k + 52) = 36 * k + 26 := by rw [cs_step_even (by omega)]; omega
  have a6 : collatzStep (36 * k + 26) = 18 * k + 13 := by rw [cs_step_even (by omega)]; omega
  have a7 : collatzStep (18 * k + 13) = 54 * k + 40 := by rw [cs_step_odd (by omega)]; omega
  have b1 : collatzStep (32 * k + 22 + 1) = 96 * k + 70 := by rw [cs_step_odd (by omega)]; omega
  have b2 : collatzStep (96 * k + 70) = 48 * k + 35 := by rw [cs_step_even (by omega)]; omega
  have b3 : collatzStep (48 * k + 35) = 144 * k + 106 := by rw [cs_step_odd (by omega)]; omega
  have b4 : collatzStep (144 * k + 106) = 72 * k + 53 := by rw [cs_step_even (by omega)]; omega
  have b5 : collatzStep (72 * k + 53) = 216 * k + 160 := by rw [cs_step_odd (by omega)]; omega
  have b6 : collatzStep (216 * k + 160) = 108 * k + 80 := by rw [cs_step_even (by omega)]; omega
  have b7 : collatzStep (108 * k + 80) = 54 * k + 40 := by rw [cs_step_even (by omega)]; omega
  constructor
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7]
  · intro j hj
    interval_cases j <;>
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
        a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6] <;>
      omega

theorem cs_a153330_consec_merge_quarter (k r : ℕ) (hk : 1 ≤ k)
    (hr : r ∈ ({2, 4, 5, 12, 18, 20, 22, 28} : Finset ℕ)) :
    let n := 32 * k + r
    (∃ t, collatzStep^[t] n = collatzStep^[t] (n + 1)) ∧
    ((∃ m, collatzStep^[m] n = 1) ↔ (∃ m, collatzStep^[m] (n + 1) = 1)) ∧
    ((∃ m, collatzStep^[m] n = 1) →
      sInf {m : ℕ | collatzStep^[m] (n + 1) = 1} = sInf {m : ℕ | collatzStep^[m] n = 1}) := by
  dsimp only
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : 32 * k + 2 = 16 * (2 * k) + 2 := by ring
    rw [e]
    obtain ⟨hm, hno⟩ := cs_merge_16q2 (2 * k) (by omega)
    exact cs_merge_implies_equal_steps _ 5 hm hno
  · have e : 32 * k + 4 = 8 * (4 * k) + 4 := by ring
    rw [e]
    obtain ⟨hm, hno⟩ := cs_merge_8q4 (4 * k) (by omega)
    exact cs_merge_implies_equal_steps _ 3 hm hno
  · obtain ⟨hm, hno⟩ := cs_merge_32k5 k hk
    exact cs_merge_implies_equal_steps _ 6 hm hno
  · have e : 32 * k + 12 = 8 * (4 * k + 1) + 4 := by ring
    rw [e]
    obtain ⟨hm, hno⟩ := cs_merge_8q4 (4 * k + 1) (by omega)
    exact cs_merge_implies_equal_steps _ 3 hm hno
  · have e : 32 * k + 18 = 16 * (2 * k + 1) + 2 := by ring
    rw [e]
    obtain ⟨hm, hno⟩ := cs_merge_16q2 (2 * k + 1) (by omega)
    exact cs_merge_implies_equal_steps _ 5 hm hno
  · have e : 32 * k + 20 = 8 * (4 * k + 2) + 4 := by ring
    rw [e]
    obtain ⟨hm, hno⟩ := cs_merge_8q4 (4 * k + 2) (by omega)
    exact cs_merge_implies_equal_steps _ 3 hm hno
  · obtain ⟨hm, hno⟩ := cs_merge_32k22 k
    exact cs_merge_implies_equal_steps _ 7 hm hno
  · have e : 32 * k + 28 = 8 * (4 * k + 3) + 4 := by ring
    rw [e]
    obtain ⟨hm, hno⟩ := cs_merge_8q4 (4 * k + 3) (by omega)
    exact cs_merge_implies_equal_steps _ 3 hm hno

/- ### 6. Conditional proof of OEIS A153330 Conjectures 2 and 3 -/

/-- Every integer `d ≥ 28` is a nonnegative combination `5 * x + 8 * y`. -/
lemma cs_rep58_of_ge_28 : ∀ d : ℕ, 28 ≤ d → ∃ x y : ℕ, d = 5 * x + 8 * y := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hlt : d < 33
    · interval_cases d
      · exact ⟨4, 1, by decide⟩
      · exact ⟨1, 3, by decide⟩
      · exact ⟨6, 0, by decide⟩
      · exact ⟨3, 2, by decide⟩
      · exact ⟨0, 4, by decide⟩
    · obtain ⟨x, y, hxy⟩ := ih (d - 5) (by omega) (by omega)
      exact ⟨x + 1, y, by omega⟩

/-- For every `d < 28`, either `d` is `5 * x + 8 * y` (with `d ≠ 16`) or no `j ≤ d` satisfies
`3 * 2 ^ (d - j) < 4 * 3 ^ j ∧ 3 * 3 ^ j < 4 * 2 ^ (d - j)`. -/
def csGapForbids (d : ℕ) : Bool :=
  (List.range (d + 1)).all (fun j =>
    !(Nat.blt (3 * 2 ^ (d - j)) (4 * 3 ^ j) && Nat.blt (3 * 3 ^ j) (4 * 2 ^ (d - j))))

lemma cs_forbids_bad_small :
    ([1, 2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 19, 22, 27] : List ℕ).all csGapForbids = true := by
  decide

lemma cs_gap_forbids_sound (d : ℕ) (h : csGapForbids d = true) (j : ℕ) (hj : j ≤ d)
    (h1 : 3 * 2 ^ (d - j) < 4 * 3 ^ j) (h2 : 3 * 3 ^ j < 4 * 2 ^ (d - j)) : False := by
  rw [csGapForbids, List.all_eq_true] at h
  have hmem : j ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
  have h' := h j hmem
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h'
  rcases h' with h' | h'
  · have ht : Nat.blt (3 * 2 ^ (d - j)) (4 * 3 ^ j) = true := Nat.blt_eq.mpr h1
    rw [ht] at h'; exact Bool.noConfusion h'
  · have ht : Nat.blt (3 * 3 ^ j) (4 * 2 ^ (d - j)) = true := Nat.blt_eq.mpr h2
    rw [ht] at h'; exact Bool.noConfusion h'

lemma cs_window_forces_rep58 (o₁ e₁ o₂ e₂ : ℕ)
    (hA : 3 * (2 ^ e₂ * 3 ^ o₁) < 4 * (2 ^ e₁ * 3 ^ o₂))
    (hB : 3 * (2 ^ e₁ * 3 ^ o₂) < 4 * (2 ^ e₂ * 3 ^ o₁))
    (hle : o₁ + e₁ ≤ o₂ + e₂) :
    let d := (o₂ + e₂) - (o₁ + e₁)
    d ≠ 16 ∧ ∃ x y : ℕ, d = 5 * x + 8 * y := by
  dsimp only
  set d := (o₂ + e₂) - (o₁ + e₁)
  have hsum : o₂ + e₂ = o₁ + e₁ + d := by omega
  have hno_gap : ¬ csGapForbids d = true := by
    intro hforb
    by_cases ho : o₁ ≤ o₂
    · set j := o₂ - o₁
      have ho2 : o₂ = o₁ + j := by omega
      by_cases hjd : j ≤ d
      · have he2 : e₂ = e₁ + (d - j) := by omega
        have hpos : 0 < 2 ^ e₁ * 3 ^ o₁ := by positivity
        have hA' : 3 * 2 ^ (d - j) * (2 ^ e₁ * 3 ^ o₁) < 4 * 3 ^ j * (2 ^ e₁ * 3 ^ o₁) := by
          have eA1 : 3 * 2 ^ (d - j) * (2 ^ e₁ * 3 ^ o₁) = 3 * (2 ^ e₂ * 3 ^ o₁) := by
            rw [he2, pow_add]; ring
          have eA2 : 4 * 3 ^ j * (2 ^ e₁ * 3 ^ o₁) = 4 * (2 ^ e₁ * 3 ^ o₂) := by
            rw [ho2, pow_add]; ring
          rw [eA1, eA2]; exact hA
        have hB' : 3 * 3 ^ j * (2 ^ e₁ * 3 ^ o₁) < 4 * 2 ^ (d - j) * (2 ^ e₁ * 3 ^ o₁) := by
          have eB1 : 3 * 3 ^ j * (2 ^ e₁ * 3 ^ o₁) = 3 * (2 ^ e₁ * 3 ^ o₂) := by
            rw [ho2, pow_add]; ring
          have eB2 : 4 * 2 ^ (d - j) * (2 ^ e₁ * 3 ^ o₁) = 4 * (2 ^ e₂ * 3 ^ o₁) := by
            rw [he2, pow_add]; ring
          rw [eB1, eB2]; exact hB
        exact cs_gap_forbids_sound d hforb j hjd
          (Nat.lt_of_mul_lt_mul_right hA') (Nat.lt_of_mul_lt_mul_right hB')
      · have he1 : e₁ = e₂ + (j - d) := by omega
        have hjpos : 1 ≤ j := by omega
        have h3j : 3 ≤ 3 ^ j := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hjpos
        have h2pos : 1 ≤ 2 ^ (j - d) := Nat.one_le_two_pow
        have hpos : 0 < 2 ^ e₂ * 3 ^ o₁ := by positivity
        have hB' : 3 * (2 ^ (j - d) * 3 ^ j) * (2 ^ e₂ * 3 ^ o₁) < 4 * (2 ^ e₂ * 3 ^ o₁) := by
          have eB1 : 3 * (2 ^ (j - d) * 3 ^ j) * (2 ^ e₂ * 3 ^ o₁) = 3 * (2 ^ e₁ * 3 ^ o₂) := by
            rw [he1, ho2, pow_add, pow_add]; ring
          rw [eB1]; exact hB
        have hlt : 3 * (2 ^ (j - d) * 3 ^ j) < 4 := Nat.lt_of_mul_lt_mul_right hB'
        have hge : 9 ≤ 3 * (2 ^ (j - d) * 3 ^ j) := by nlinarith
        omega
    · set k := o₁ - o₂
      have ho1 : o₁ = o₂ + k := by omega
      have he2 : e₂ = e₁ + (d + k) := by omega
      have hkpos : 1 ≤ k := by omega
      have h3k : 3 ≤ 3 ^ k := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hkpos
      have h2pos : 1 ≤ 2 ^ (d + k) := Nat.one_le_two_pow
      have hpos : 0 < 2 ^ e₁ * 3 ^ o₂ := by positivity
      have hA' : 3 * (2 ^ (d + k) * 3 ^ k) * (2 ^ e₁ * 3 ^ o₂) < 4 * (2 ^ e₁ * 3 ^ o₂) := by
        have eA1 : 3 * (2 ^ (d + k) * 3 ^ k) * (2 ^ e₁ * 3 ^ o₂) = 3 * (2 ^ e₂ * 3 ^ o₁) := by
          rw [he2, ho1, pow_add, pow_add]; ring
        rw [eA1]; exact hA
      have hlt : 3 * (2 ^ (d + k) * 3 ^ k) < 4 := Nat.lt_of_mul_lt_mul_right hA'
      have hge : 9 ≤ 3 * (2 ^ (d + k) * 3 ^ k) := by nlinarith
      omega
  have hnotmem : d ∉ ([1, 2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 19, 22, 27] : List ℕ) := by
    intro hmem
    have hf := List.all_eq_true.mp cs_forbids_bad_small d hmem
    exact hno_gap hf
  have hne16 : d ≠ 16 := by intro h; rw [h] at hnotmem; exact hnotmem (by decide)
  refine ⟨hne16, ?_⟩
  by_cases hd28 : 28 ≤ d
  · exact cs_rep58_of_ge_28 d hd28
  · interval_cases d
    · exact ⟨0, 0, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact absurd (by decide) hnotmem
    · exact absurd (by decide) hnotmem
    · exact absurd (by decide) hnotmem
    · exact ⟨1, 0, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact absurd (by decide) hnotmem
    · exact ⟨0, 1, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact ⟨2, 0, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact absurd (by decide) hnotmem
    · exact ⟨1, 1, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact ⟨3, 0, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact absurd (by decide) hnotmem
    · exact ⟨2, 1, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact ⟨4, 0, by decide⟩
    · exact ⟨1, 2, by decide⟩
    · exact absurd (by decide) hnotmem
    · exact ⟨3, 1, by decide⟩
    · exact ⟨0, 3, by decide⟩
    · exact ⟨5, 0, by decide⟩
    · exact ⟨2, 2, by decide⟩
    · exact absurd (by decide) hnotmem

/-- Bounded first-hitting-time finder defined via `Nat.rec` (no equation-compiler recursion). -/
def csFirstHitAux (fuel : ℕ) : ℕ → ℕ → Option ℕ :=
  Nat.rec (fun _ _ => none)
    (fun _ ih x k =>
      if x = 1 then some k else ih (if x % 2 = 0 then x / 2 else 3 * x + 1) (k + 1))
    fuel

lemma csFirstHitAux_succ (fuel x k : ℕ) :
    csFirstHitAux (fuel + 1) x k =
      if x = 1 then some k else csFirstHitAux fuel (if x % 2 = 0 then x / 2 else 3 * x + 1) (k + 1) :=
  rfl

lemma cs_step_mod_eq (x : ℕ) :
    (if x % 2 = 0 then x / 2 else 3 * x + 1) = collatzStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h, cs_step_even h]
  · rw [if_neg (by omega), cs_step_odd h]

lemma csFirstHitAux_sound (fuel : ℕ) : ∀ n k s : ℕ,
    (∀ j < k, collatzStep^[j] n ≠ 1) →
    csFirstHitAux fuel (collatzStep^[k] n) k = some s →
    IsLeast {m : ℕ | collatzStep^[m] n = 1} s := by
  induction fuel with
  | zero => intro n k s _ h; simp [csFirstHitAux] at h
  | succ fuel ih =>
    intro n k s hprev h
    rw [csFirstHitAux_succ] at h
    by_cases hx : collatzStep^[k] n = 1
    · rw [if_pos hx] at h
      injection h with hks
      subst hks
      refine ⟨hx, ?_⟩
      intro m hm
      by_contra hlt
      exact hprev m (Nat.lt_of_not_le hlt) hm
    · rw [if_neg hx, cs_step_mod_eq, ← Function.iterate_succ_apply' collatzStep k n] at h
      apply ih n (k + 1) s _ h
      intro j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hprev j hlt
      · exact hx

lemma cs_sInf_of_firstHit (n fuel s : ℕ) (h : csFirstHitAux fuel n 0 = some s) :
    sInf {m : ℕ | collatzStep^[m] n = 1} = s := by
  have hleast : IsLeast {m : ℕ | collatzStep^[m] n = 1} s :=
    csFirstHitAux_sound fuel n 0 s (fun j hj => by omega) h
  exact hleast.csInf_eq

def csIsRep58 (d : ℕ) : Bool :=
  (List.range (d / 5 + 1)).any (fun x => (d - 5 * x) % 8 == 0)

lemma csIsRep58_sound (d : ℕ) (h : csIsRep58 d = true) :
    ∃ x y : ℕ, d = 5 * x + 8 * y := by
  rw [csIsRep58, List.any_eq_true] at h
  obtain ⟨x, hx, hmod⟩ := h
  have hxle : 5 * x ≤ d := by
    have : x < d / 5 + 1 := List.mem_range.mp hx
    omega
  have h8 : (d - 5 * x) % 8 = 0 := by simpa using hmod
  exact ⟨x, (d - 5 * x) / 8, by omega⟩

def csCheckOneSmall (n : ℕ) : Bool :=
  match csFirstHitAux 120 n 0, csFirstHitAux 120 (n + 1) 0 with
  | some s₁, some s₂ =>
    let v : ℤ := (s₂ : ℤ) - (s₁ : ℤ)
    ((v == 1) == (n == 1)) &&
    ((v == 6) == (n == 2)) &&
    ((v == 16) == (n == 8)) &&
    ((v == 3) == (n == 4 || n == 5)) &&
    ((v == 1 || v == 3 || v == 6) || csIsRep58 v.natAbs)
  | _, _ => false

lemma cs_check_small_all :
    (List.range 39).all (fun i => csCheckOneSmall (i + 1)) = true := by
  decide +kernel

lemma cs_bool_eq_iff {b₁ b₂ : Bool} (h : (b₁ == b₂) = true) : b₁ = true ↔ b₂ = true := by
  have h' : b₁ = b₂ := beq_iff_eq.mp h
  rw [h']

lemma cs_small_case (n : ℕ) (hn : 0 < n) (hlt : n < 40) :
    let v : ℤ :=
      ((sInf {k : ℕ | collatzStep^[k] (n + 1) = 1} : ℕ) : ℤ) -
        ((sInf {k : ℕ | collatzStep^[k] n = 1} : ℕ) : ℤ)
    ((v = 1 ↔ n = 1) ∧ (v = 6 ↔ n = 2) ∧ (v = 16 ↔ n = 8) ∧ (v = 3 ↔ n = 4 ∨ n = 5)) ∧
    ((v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6) → ∃ x y : ℕ, v.natAbs = 5 * x + 8 * y) := by
  have hmem : n - 1 ∈ List.range 39 := List.mem_range.mpr (by omega)
  have hchk : csCheckOneSmall n = true := by
    have h := List.all_eq_true.mp cs_check_small_all (n - 1) hmem
    have e : n - 1 + 1 = n := by omega
    rwa [e] at h
  dsimp only [csCheckOneSmall] at hchk
  cases h1 : csFirstHitAux 120 n 0 with
  | none => rw [h1] at hchk; simp at hchk
  | some s₁ =>
    cases h2 : csFirstHitAux 120 (n + 1) 0 with
    | none => rw [h1, h2] at hchk; simp at hchk
    | some s₂ =>
      rw [h1, h2] at hchk
      dsimp only
      rw [cs_sInf_of_firstHit n 120 s₁ h1, cs_sInf_of_firstHit (n + 1) 120 s₂ h2]
      set v : ℤ := (s₂ : ℤ) - (s₁ : ℤ)
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨⟨c1, c6⟩, c16⟩, c3⟩, crep⟩ := hchk
      have hc1 : v = 1 ↔ n = 1 := by simpa [beq_iff_eq] using cs_bool_eq_iff c1
      have hc6 : v = 6 ↔ n = 2 := by simpa [beq_iff_eq] using cs_bool_eq_iff c6
      have hc16 : v = 16 ↔ n = 8 := by simpa [beq_iff_eq] using cs_bool_eq_iff c16
      have hc3 : v = 3 ↔ n = 4 ∨ n = 5 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using cs_bool_eq_iff c3
      refine ⟨⟨hc1, hc6, hc16, hc3⟩, ?_⟩
      rintro ⟨hv1, hv3, hv6⟩
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at crep
      rcases crep with ((h | h) | h) | h
      · exact absurd (beq_iff_eq.mp h) hv1
      · exact absurd (beq_iff_eq.mp h) hv3
      · exact absurd (beq_iff_eq.mp h) hv6
      · exact csIsRep58_sound v.natAbs h

theorem cs_a153330_conditional_conj2_conj3
    (hP : ∀ m : ℕ, 0 < m → (∃ k, collatzStep^[k] m = 1) →
      let s := sInf {k : ℕ | collatzStep^[k] m = 1}
      let o := ((Finset.range s).filter (fun i => ¬ Even (collatzStep^[i] m))).card
      10 * 2 ^ (s - o) < 13 * 3 ^ o * m)
    (n : ℕ) (hn : 0 < n)
    (h1 : ∃ k, collatzStep^[k] n = 1)
    (h2 : ∃ k, collatzStep^[k] (n + 1) = 1) :
    let v : ℤ :=
      ((sInf {k : ℕ | collatzStep^[k] (n + 1) = 1} : ℕ) : ℤ) -
        ((sInf {k : ℕ | collatzStep^[k] n = 1} : ℕ) : ℤ)
    ((v = 1 ↔ n = 1) ∧ (v = 6 ↔ n = 2) ∧ (v = 16 ↔ n = 8) ∧ (v = 3 ↔ n = 4 ∨ n = 5)) ∧
    ((v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6) → ∃ x y : ℕ, v.natAbs = 5 * x + 8 * y) := by
  by_cases hlt : n < 40
  · exact cs_small_case n hn hlt
  · have hn40 : 40 ≤ n := Nat.le_of_not_lt hlt
    dsimp only
    set s₁ := sInf {k : ℕ | collatzStep^[k] n = 1}
    set s₂ := sInf {k : ℕ | collatzStep^[k] (n + 1) = 1}
    set o₁ := csOddCount s₁ n
    set o₂ := csOddCount s₂ (n + 1)
    set e₁ := s₁ - o₁
    set e₂ := s₂ - o₂
    have hs₁_mem : collatzStep^[s₁] n = 1 := Nat.sInf_mem h1
    have hs₂_mem : collatzStep^[s₂] (n + 1) = 1 := Nat.sInf_mem h2
    have hlow₁ : 3 ^ o₁ * n ≤ 2 ^ e₁ := by
      obtain ⟨_, _, _, _, heq⟩ := cs_orbit_identity n s₁
      rw [hs₁_mem, mul_one] at heq
      exact le_trans (Nat.le_add_right _ _) (le_of_eq heq.symm)
    have hlow₂ : 3 ^ o₂ * (n + 1) ≤ 2 ^ e₂ := by
      obtain ⟨_, _, _, _, heq⟩ := cs_orbit_identity (n + 1) s₂
      rw [hs₂_mem, mul_one] at heq
      exact le_trans (Nat.le_add_right _ _) (le_of_eq heq.symm)
    have hup₁ : 10 * 2 ^ e₁ < 13 * 3 ^ o₁ * n := hP n hn h1
    have hup₂ : 10 * 2 ^ e₂ < 13 * 3 ^ o₂ * (n + 1) := hP (n + 1) (by omega) h2
    have hA : 3 * (2 ^ e₂ * 3 ^ o₁) < 4 * (2 ^ e₁ * 3 ^ o₂) := by
      have hn41 : 40 * (n + 1) ≤ 41 * n := by omega
      have hmul1 : 400 * (2 ^ e₂ * 3 ^ o₁) * n < 533 * (2 ^ e₁ * 3 ^ o₂) * n := by
        calc 400 * (2 ^ e₂ * 3 ^ o₁) * n
            = 40 * (10 * 2 ^ e₂) * (3 ^ o₁ * n) := by ring
          _ < 40 * (13 * 3 ^ o₂ * (n + 1)) * (3 ^ o₁ * n) := by
              have h3pos : 0 < 3 ^ o₁ * n := by positivity
              have h40 : 40 * (10 * 2 ^ e₂) < 40 * (13 * 3 ^ o₂ * (n + 1)) :=
                Nat.mul_lt_mul_of_pos_left hup₂ (by decide)
              exact Nat.mul_lt_mul_of_pos_right h40 h3pos
          _ = 13 * 3 ^ o₂ * (40 * (n + 1)) * (3 ^ o₁ * n) := by ring
          _ ≤ 13 * 3 ^ o₂ * (41 * n) * (3 ^ o₁ * n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn41)
          _ = 533 * 3 ^ o₂ * n * (3 ^ o₁ * n) := by ring
          _ ≤ 533 * 3 ^ o₂ * n * 2 ^ e₁ := Nat.mul_le_mul_left _ hlow₁
          _ = 533 * (2 ^ e₁ * 3 ^ o₂) * n := by ring
      have h400 : 400 * (2 ^ e₂ * 3 ^ o₁) < 533 * (2 ^ e₁ * 3 ^ o₂) :=
        Nat.lt_of_mul_lt_mul_right hmul1
      omega
    have hB : 3 * (2 ^ e₁ * 3 ^ o₂) < 4 * (2 ^ e₂ * 3 ^ o₁) := by
      have hmul2 : 10 * (2 ^ e₁ * 3 ^ o₂) * (n + 1) < 13 * (2 ^ e₂ * 3 ^ o₁) * (n + 1) := by
        calc 10 * (2 ^ e₁ * 3 ^ o₂) * (n + 1)
            = (10 * 2 ^ e₁) * (3 ^ o₂ * (n + 1)) := by ring
          _ < (13 * 3 ^ o₁ * n) * (3 ^ o₂ * (n + 1)) := by
              have h3pos : 0 < 3 ^ o₂ * (n + 1) := by positivity
              exact Nat.mul_lt_mul_of_pos_right hup₁ h3pos
          _ ≤ (13 * 3 ^ o₁ * n) * 2 ^ e₂ := Nat.mul_le_mul_left _ hlow₂
          _ < (13 * 3 ^ o₁ * (n + 1)) * 2 ^ e₂ := by
              have hpos : 0 < 13 * 3 ^ o₁ * 2 ^ e₂ := by positivity
              nlinarith
          _ = 13 * (2 ^ e₂ * 3 ^ o₁) * (n + 1) := by ring
      have h10 : 10 * (2 ^ e₁ * 3 ^ o₂) < 13 * (2 ^ e₂ * 3 ^ o₁) :=
        Nat.lt_of_mul_lt_mul_right hmul2
      omega
    have hs1 : o₁ + e₁ = s₁ := Nat.add_sub_of_le (csOddCount_le s₁ n)
    have hs2 : o₂ + e₂ = s₂ := Nat.add_sub_of_le (csOddCount_le s₂ (n + 1))
    set v : ℤ := (s₂ : ℤ) - (s₁ : ℤ)
    have hcore : v.natAbs ≠ 16 ∧ ∃ x y : ℕ, v.natAbs = 5 * x + 8 * y := by
      by_cases hle : s₁ ≤ s₂
      · have hvabs : v.natAbs = (o₂ + e₂) - (o₁ + e₁) := by
          rw [hs1, hs2]; omega
        rw [hvabs]
        exact cs_window_forces_rep58 o₁ e₁ o₂ e₂ hA hB (by omega)
      · have hvabs : v.natAbs = (o₁ + e₁) - (o₂ + e₂) := by
          rw [hs1, hs2]; omega
        rw [hvabs]
        exact cs_window_forces_rep58 o₂ e₂ o₁ e₁ hB hA (by omega)
    obtain ⟨hne16, hrep⟩ := hcore
    have hne1 : v ≠ 1 := by
      intro hv; obtain ⟨x, y, hxy⟩ := hrep; rw [hv] at hxy; simp at hxy; omega
    have hne3 : v ≠ 3 := by
      intro hv; obtain ⟨x, y, hxy⟩ := hrep; rw [hv] at hxy; simp at hxy; omega
    have hne6 : v ≠ 6 := by
      intro hv; obtain ⟨x, y, hxy⟩ := hrep; rw [hv] at hxy; simp at hxy; omega
    have hne16' : v ≠ 16 := by
      intro hv; apply hne16; rw [hv]; rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ => hrep⟩
    · exact ⟨fun hv => absurd hv hne1, fun h => by omega⟩
    · exact ⟨fun hv => absurd hv hne6, fun h => by omega⟩
    · exact ⟨fun hv => absurd hv hne16', fun h => by omega⟩
    · exact ⟨fun hv => absurd hv hne3, fun h => by omega⟩

end OpenProofs.Lib.CollatzScout
