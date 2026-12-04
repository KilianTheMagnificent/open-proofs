import FormalConjectures.OEIS.«102722»

/-!
# `OeisA102722.conjecture`

Upstream: `OeisA102722.conjecture` (category research solved), `FormalConjectures/OEIS/102722.lean` line 103.
Proof idea: Write `F n = ∑_{k=1}^n {n / k} = n * H n - ∑_{k=1}^n ⌊n / k⌋`. By Dirichlet's hyperbola
identity (counting lattice points `{(a, b) | 1 ≤ a, b ≤ n, a * b ≤ n}` via `s = Nat.sqrt n`),
`∑_{k=1}^n (n / k) + s ^ 2 = 2 * ∑_{k=1}^s (n / k)`. Since each `n / k` lies in
`(n / k - 1, n / k]`, dividing by `n` gives
`F n / n = (H n - 2 * H s) + s ^ 2 / n + O(s / n)`. Writing `H m = log m + γ + T m` with `T m → 0`
(`Real.tendsto_harmonic_sub_log`) and using `s ^ 2 / n → 1` (`log (n / s ^ 2) → 0`), we obtain
`F n / n → 1 - γ`, hence `(a n : ℝ) / n → 1 - γ`. Since `γ ≤ H 2 - log 2 = 3 / 2 - log 2 < 1`,
`1 - γ ≠ 0`, yielding `(a n : ℝ) ~[atTop] (1 - γ) * n`.
-/

open BigOperators Finset Int Asymptotics Filter
open OeisA102722

namespace OpenProofs.OeisA102722

private lemma o102722_dirichlet_hyperbola (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, n / k) + (Nat.sqrt n) ^ 2 =
      2 * ∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k := by
  set s := Nat.sqrt n
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 * p.2 ≤ n)
  let A : Finset (ℕ × ℕ) := P.filter (fun p => p.1 ≤ s)
  let B : Finset (ℕ × ℕ) := P.filter (fun p => p.2 ≤ s)
  have hP_union : P = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p.1 ≤ s
      · exact Or.inl ⟨hp, h1⟩
      · right
        refine ⟨hp, ?_⟩
        by_contra h2
        have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
        have hmul : (s + 1) * (s + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
        have hle : p.1 * p.2 ≤ n := (Finset.mem_filter.mp hp).2
        omega
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hAB_inter : A ∩ B = Finset.Icc 1 s ×ˢ Finset.Icc 1 s := by
    ext p
    simp only [A, B, P, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hsn : s ≤ n := Nat.sqrt_le_self n
    have hs2 : s * s ≤ n := Nat.sqrt_le n
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, hp1⟩, ⟨_, hp2⟩⟩
      exact ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩
    · rintro ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩
      have hmul : p.1 * p.2 ≤ n := le_trans (Nat.mul_le_mul hp1 hp2) hs2
      exact ⟨⟨⟨⟨⟨h1, le_trans hp1 hsn⟩, ⟨h2, le_trans hp2 hsn⟩⟩, hmul⟩, hp1⟩,
        ⟨⟨⟨⟨h1, le_trans hp1 hsn⟩, ⟨h2, le_trans hp2 hsn⟩⟩, hmul⟩, hp2⟩⟩
  have hcard_slice : ∀ m, m ≤ n →
      ((Finset.Icc 1 m ×ˢ Finset.Icc 1 n).filter (fun p => p.1 * p.2 ≤ n)).card =
        ∑ k ∈ Finset.Icc 1 m, n / k := by
    intro m _
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt : (Finset.Icc 1 n).filter (fun b => k * b ≤ n) = Finset.Icc 1 (n / k) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hb1, _⟩, hmul⟩
        exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
      · rintro ⟨hb1, hbd⟩
        have hmul : k * b ≤ n := by
          have := (Nat.le_div_iff_mul_le (by omega)).mp hbd
          linarith
        exact ⟨⟨hb1, by nlinarith⟩, hmul⟩
    rw [← Finset.card_filter, hfilt, Nat.card_Icc]
    exact Nat.add_sub_cancel _ 1
  have hP_card : P.card = ∑ k ∈ Finset.Icc 1 n, n / k := hcard_slice n le_rfl
  have hA_eq : A = (Finset.Icc 1 s ×ˢ Finset.Icc 1 n).filter (fun p => p.1 * p.2 ≤ n) := by
    ext p
    simp only [A, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hsn : s ≤ n := Nat.sqrt_le_self n
    constructor
    · rintro ⟨⟨⟨⟨h1, _⟩, h2⟩, hmul⟩, hs1⟩
      exact ⟨⟨⟨h1, hs1⟩, h2⟩, hmul⟩
    · rintro ⟨⟨⟨h1, hs1⟩, h2⟩, hmul⟩
      exact ⟨⟨⟨⟨h1, le_trans hs1 hsn⟩, h2⟩, hmul⟩, hs1⟩
  have hA_card : A.card = ∑ k ∈ Finset.Icc 1 s, n / k := by
    rw [hA_eq]
    exact hcard_slice s (Nat.sqrt_le_self n)
  have hB_card : B.card = A.card := by
    have hswap : B = A.image Prod.swap := by
      ext p
      simp only [A, B, P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hmul⟩, hs2⟩
        exact ⟨(p.2, p.1), ⟨⟨⟨h2, h1⟩, by simpa [mul_comm] using hmul⟩, hs2⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨⟨h1, h2⟩, hmul⟩, hs1⟩, hpeq⟩
        cases hpeq
        exact ⟨⟨⟨h2, h1⟩, by simpa [mul_comm] using hmul⟩, hs1⟩
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hinter_card : (A ∩ B).card = s ^ 2 := by
    rw [hAB_inter, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  have hci := Finset.card_union_add_card_inter A B
  rw [← hP_union, hP_card, hB_card, hA_card, hinter_card] at hci
  omega

private lemma o102722_gamma_lt_one : Real.eulerMascheroniConstant < 1 := by
  have hmono : ∀ m : ℕ, 2 ≤ m →
      (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        (harmonic m : ℝ) - Real.log (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      rw [one_div]
    have hlog : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      rw [this]
      field_simp
      ring
    rw [hharm]
    linarith
  have hle_all : ∀ m : ℕ, 2 ≤ m →
      (harmonic m : ℝ) - Real.log (m : ℝ) ≤ (harmonic 2 : ℝ) - Real.log 2 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      calc (harmonic (2 + (d + 1)) : ℝ) - Real.log ((2 + (d + 1) : ℕ) : ℝ)
          = (harmonic ((2 + d) + 1) : ℝ) - Real.log (((2 + d) + 1 : ℕ) : ℝ) := by rfl
        _ ≤ (harmonic (2 + d) : ℝ) - Real.log ((2 + d : ℕ) : ℝ) := hmono (2 + d) (by omega)
        _ ≤ (harmonic 2 : ℝ) - Real.log 2 := ih (by omega)
  have hle_lim : Real.eulerMascheroniConstant ≤ (harmonic 2 : ℝ) - Real.log 2 := by
    apply le_of_tendsto Real.tendsto_harmonic_sub_log
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact hle_all m hm
  have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  have hlog2 : (6 / 10 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  linarith

private lemma o102722_harmonic_eq_sum (m : ℕ) :
    (harmonic m : ℝ) = ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    rw [ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
    simp

private lemma o102722_floor_div_nat (n k : ℕ) (hk : 0 < k) :
    Int.floor ((n : ℝ) / (k : ℝ)) = ((n / k : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv := Nat.div_add_mod n k
  have hmod_lt : n % k < k := Nat.mod_lt n hk
  constructor
  · rw [le_div_iff₀ hk_pos]
    exact_mod_cast Nat.div_mul_le_self n k
  · rw [div_lt_iff₀ hk_pos]
    have hnat : n < (n / k + 1) * k := by
      rw [add_mul, one_mul, mul_comm (n / k) k]
      omega
    exact_mod_cast hnat

theorem conjecture :
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => (1 - Real.eulerMascheroniConstant) * (n : ℝ)) := by
  set c : ℝ := 1 - Real.eulerMascheroniConstant
  have hc_pos : 0 < c := by dsimp only [c]; linarith [o102722_gamma_lt_one]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · suffices hdiv : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (nhds c) by
      have h1 : Tendsto (fun n : ℕ => ((a n : ℝ) / (n : ℝ)) / c) atTop (nhds (c / c)) :=
        hdiv.div_const c
      rw [div_self hc_ne] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [Pi.div_apply]
      field_simp
    -- Show F n / n → c where F n = ∑ k ∈ Icc 1 n, fract (n / k)
    let F : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ))
    have hF_tend : Tendsto (fun n : ℕ => F n / (n : ℝ)) atTop (nhds c) := by
      let T : ℕ → ℝ := fun m => (harmonic m : ℝ) - Real.log (m : ℝ) - Real.eulerMascheroniConstant
      have hT : Tendsto T atTop (nhds 0) := by
        simpa [T] using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
      have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨b ^ 2, fun n hn => Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
      have hT_sqrt : Tendsto (fun n => T (Nat.sqrt n)) atTop (nhds 0) := hT.comp hsqrt_top
      have hsq_ratio : Tendsto (fun n : ℕ => ((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ)) atTop (nhds 1) := by
        have hlo : ∀ n : ℕ, 1 ≤ n →
            1 - 2 / Real.sqrt (n : ℝ) ≤ ((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ) := by
          intro n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hs_gt : Real.sqrt (n : ℝ) - 1 < (Nat.sqrt n : ℝ) := by
            have hlt : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
              have hnat : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
              have hcast : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) * ((Nat.sqrt n : ℝ) + 1) := by
                exact_mod_cast hnat
              linarith
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
            nlinarith
          have hs2 : (n : ℝ) - 2 * Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ) ^ 2 := by
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
            have hge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              nlinarith
            have hsub_nn : 0 ≤ Real.sqrt (n : ℝ) - 1 := by linarith
            have hsq_le : (Real.sqrt (n : ℝ) - 1) ^ 2 ≤ (Nat.sqrt n : ℝ) ^ 2 := by nlinarith
            nlinarith
          rw [le_div_iff₀ hn_pos]
          have : (1 - 2 / Real.sqrt (n : ℝ)) * (n : ℝ) = (n : ℝ) - 2 * Real.sqrt (n : ℝ) := by
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
            field_simp [hsqn_pos.ne']
            linarith
          linarith
        have hhi : ∀ n : ℕ, 1 ≤ n → ((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ) ≤ 1 := by
          intro n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [div_le_one hn_pos]
          have hnat : (Nat.sqrt n) * (Nat.sqrt n) ≤ n := Nat.sqrt_le n
          have hcast : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
          linarith
        have hinv_sq : Tendsto (fun n : ℕ => 1 - 2 / Real.sqrt (n : ℝ)) atTop (nhds 1) := by
          have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          have h0 : Tendsto (fun n : ℕ => 2 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hsq
          simpa using tendsto_const_nhds.sub h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_sq tendsto_const_nhds
          (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hlo n hn)
          (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hhi n hn)
      have hlog_ratio : Tendsto (fun n : ℕ => Real.log (((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ)))
          atTop (nhds 0) := by
        have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
        have hcomp : Tendsto (fun n : ℕ => Real.log (((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ)))
            atTop (nhds (Real.log 1)) := hcont.tendsto.comp hsq_ratio
        simpa [Real.log_one] using hcomp
      have hsn_zero : Tendsto (fun n : ℕ => 2 * (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        have h0 : Tendsto (fun n : ℕ => 2 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hsq
        refine squeeze_zero' (by filter_upwards with n; positivity) ?_ h0
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hs_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have hnat : (Nat.sqrt n) * (Nat.sqrt n) ≤ n := Nat.sqrt_le n
          have hcast : (Nat.sqrt n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hn_pos)]
            have : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
            linarith
          nlinarith
        rw [div_le_div_iff₀ hn_pos hsqn_pos]
        have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
        nlinarith
      let G : ℕ → ℝ := fun n =>
        c + T n - 2 * T (Nat.sqrt n) - Real.log (((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ)) +
          (((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ) - 1)
      have hG_tend : Tendsto G atTop (nhds c) := by
        have h1 : Tendsto G atTop (nhds (c + 0 - 2 * 0 - 0 + (1 - 1))) :=
          (((tendsto_const_nhds.add hT).sub (hT_sqrt.const_mul 2)).sub hlog_ratio).add
            (hsq_ratio.sub tendsto_const_nhds)
        simpa using h1
      have hF_sandwich : ∀ n : ℕ, 1 ≤ n →
          G n ≤ F n / (n : ℝ) ∧ F n / (n : ℝ) ≤ G n + 2 * (Nat.sqrt n : ℝ) / (n : ℝ) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
          have : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
          exact_mod_cast this
        have hF_eq : F n = (n : ℝ) * (harmonic n : ℝ) -
            ((∑ k ∈ Finset.Icc 1 n, n / k : ℕ) : ℝ) := by
          dsimp only [F]
          have hterm : ∀ k ∈ Finset.Icc 1 n,
              Int.fract ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (k : ℝ) - ((n / k : ℕ) : ℝ) := by
            intro k hk
            rw [Int.fract, o102722_floor_div_nat n k (by have := (Finset.mem_Icc.mp hk).1; omega)]
            push_cast
            rfl
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, o102722_harmonic_eq_sum,
            Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => by ring
          · push_cast; rfl
        have hhyp : ((∑ k ∈ Finset.Icc 1 n, n / k : ℕ) : ℝ) =
            2 * ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) - (Nat.sqrt n : ℝ) ^ 2 := by
          have hnat := o102722_dirichlet_hyperbola n
          have hcast : ((∑ k ∈ Finset.Icc 1 n, n / k : ℕ) : ℝ) + (Nat.sqrt n : ℝ) ^ 2 =
              2 * ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        have hsum_ub : ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) ≤
            (n : ℝ) * (harmonic (Nat.sqrt n) : ℝ) := by
          rw [o102722_harmonic_eq_sum, Finset.mul_sum]
          push_cast
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
          have hle := Int.floor_le ((n : ℝ) / (k : ℝ))
          rw [o102722_floor_div_nat n k (by have := (Finset.mem_Icc.mp hk).1; omega),
            Int.cast_natCast] at hle
          linarith [show (n : ℝ) * (1 / (k : ℝ)) = (n : ℝ) / (k : ℝ) by ring]
        have hsum_lb : (n : ℝ) * (harmonic (Nat.sqrt n) : ℝ) - (Nat.sqrt n : ℝ) ≤
            ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) := by
          rw [o102722_harmonic_eq_sum, Finset.mul_sum]
          have hcard_s : ∑ _k ∈ Finset.Icc 1 (Nat.sqrt n), (1 : ℝ) = (Nat.sqrt n : ℝ) := by
            simp [Nat.card_Icc]
          rw [← hcard_s, ← Finset.sum_sub_distrib]
          push_cast
          refine Finset.sum_le_sum fun k hk => ?_
          have hlt := Int.lt_floor_add_one ((n : ℝ) / (k : ℝ))
          rw [o102722_floor_div_nat n k (by have := (Finset.mem_Icc.mp hk).1; omega),
            Int.cast_natCast] at hlt
          linarith [show (n : ℝ) * (1 / (k : ℝ)) = (n : ℝ) / (k : ℝ) by ring]
        have hlog_id : Real.log (((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ)) =
            2 * Real.log (Nat.sqrt n : ℝ) - Real.log (n : ℝ) := by
          rw [Real.log_div (pow_ne_zero 2 hs_pos.ne') hn_pos.ne', Real.log_pow]
          ring
        have hG_eq : G n = (harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ) +
            ((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ) := by
          dsimp only [G, T, c]
          rw [hlog_id]
          ring
        rw [hF_eq, hhyp, hG_eq]
        constructor
        · rw [le_div_iff₀ hn_pos]
          have h1 : ((Nat.sqrt n : ℝ) ^ 2 / (n : ℝ)) * (n : ℝ) = (Nat.sqrt n : ℝ) ^ 2 :=
            div_mul_cancel₀ _ hn_pos.ne'
          nlinarith
        · rw [div_le_iff₀ hn_pos]
          have h1 : ((Nat.sqrt n : ℝ) ^ 2 / (n : ℝ)) * (n : ℝ) = (Nat.sqrt n : ℝ) ^ 2 :=
            div_mul_cancel₀ _ hn_pos.ne'
          have h2 : (2 * (Nat.sqrt n : ℝ) / (n : ℝ)) * (n : ℝ) = 2 * (Nat.sqrt n : ℝ) :=
            div_mul_cancel₀ _ hn_pos.ne'
          nlinarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hG_tend
        (by simpa using hG_tend.add hsn_zero)
        (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hF_sandwich n hn).1)
        (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hF_sandwich n hn).2)
    have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hF_tend.sub hinv_zero) hF_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hF_nn : 0 ≤ F n := Finset.sum_nonneg fun k _ => Int.fract_nonneg _
      have ha_eq : (a n : ℝ) = (Int.floor (F n) : ℝ) := by
        change ((Int.floor (F n)).toNat : ℝ) = (Int.floor (F n) : ℝ)
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hF_nn)
      rw [ha_eq, ← one_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (F n)]) (le_of_lt hn_pos)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hF_nn : 0 ≤ F n := Finset.sum_nonneg fun k _ => Int.fract_nonneg _
      have ha_eq : (a n : ℝ) = (Int.floor (F n) : ℝ) := by
        change ((Int.floor (F n)).toNat : ℝ) = (Int.floor (F n) : ℝ)
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hF_nn)
      rw [ha_eq]
      exact div_le_div_of_nonneg_right (Int.floor_le (F n)) (le_of_lt hn_pos)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hc_ne (by exact_mod_cast (by omega : n ≠ 0))

end OpenProofs.OeisA102722
