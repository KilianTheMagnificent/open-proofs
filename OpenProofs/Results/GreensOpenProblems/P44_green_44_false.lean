import FormalConjectures.GreensOpenProblems.«44»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Combinatorics.Pigeonhole

/-!
# Disproof of `Green44.green_44` (variant, tier b)

Reference: `OpenProofs.Statements.Green44Neg.green_44_false`, the negation of the upstream
statement `Green44.green_44` (Ben Green's Open Problem #44, the halving sieve; Erdős 1980).

Attribution: Ben Green's Problem #44 (also cataloged as Erdős #1202) was independently resolved
negatively in September 2026 (Liam Price and GPT-5.4 Pro). This file gives an independent,
clean-room elementary proof with zero lookup tables and zero `decide`.

Proof overview:
1. By `Chebyshev.pi_ge (2 ^ 90)`, there are at least `2 ^ 83` primes `≤ 2 ^ 90`, hence at least
   `2 ^ 82` primes in `[2 ^ 80, 2 ^ 90)`.
2. Partitioning `[0, 2 ^ 90)` into `2 ^ 30` intervals of width `2 ^ 60`, pigeonhole gives a base
   `M ∈ [2 ^ 80, 2 ^ 90)` such that `[M, M + 2 ^ 60)` contains at least `1000` primes
   `p 0 < p 1 < ⋯ < p 999`.
3. Taking `K = 2 ^ 12` and `N = K * M`, we have `(p 999) ^ 10 < N ^ 9`. Removing the upper half
   `[p i - p i / 2, p i)` modulo each `p i` leaves every `q * M + r` (`0 ≤ q < K`,
   `K * 2 ^ 60 + 1 ≤ r < M / 2`) intact, because `q * M + r = q * p i + (r - q * (p i - M))`
   with `r - q * (p i - M) < M / 2 ≤ p i / 2`. This yields strictly more than `N / 10` survivors.
-/

namespace OpenProofs.Green44

private lemma primeCounting_two_pow_ninety : 2 ^ 83 ≤ (Nat.primesLE (2 ^ 90)).card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hpi := Chebyshev.pi_ge (2 ^ 90)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcast90 : ((2 ^ 90 : ℕ) : ℝ) = (2 : ℝ) ^ (90 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcast83 : ((2 ^ 83 : ℕ) : ℝ) = (2 : ℝ) ^ (83 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlog90 : Real.log ((2 : ℝ) ^ (90 : ℕ)) = 90 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have hlog91 : Real.log ((2 : ℝ) ^ (90 : ℕ) + 1) ≤ 91 * Real.log 2 := by
    have hle : (2 : ℝ) ^ (90 : ℕ) + 1 ≤ (2 : ℝ) ^ (91 : ℕ) := by norm_num
    calc Real.log ((2 : ℝ) ^ (90 : ℕ) + 1)
        ≤ Real.log ((2 : ℝ) ^ (91 : ℕ)) := Real.log_le_log (by positivity) hle
      _ = 91 * Real.log 2 := by rw [Real.log_pow]; norm_num
  rw [hcast90] at hpi
  have hreal : (2 : ℝ) ^ (83 : ℕ) ≤ (Nat.primeCounting (2 ^ 90) : ℝ) := by
    refine le_trans ?_ hpi
    rw [hlog90, le_div_iff₀ (by positivity)]
    have hcoeff : (2 : ℝ) ^ (83 : ℕ) * 90 + 91 ≤ (2 : ℝ) ^ (90 : ℕ) := by norm_num
    nlinarith [hcoeff, hlog2, hlog91]
  rw [← hcast83] at hreal
  exact_mod_cast hreal

private lemma exists_dense_prime_window :
    ∃ (M : ℕ) (T : Finset ℕ),
      2 ^ 80 ≤ M ∧ M < 2 ^ 90 ∧ 1000 ≤ T.card ∧
      ∀ q ∈ T, q.Prime ∧ M ≤ q ∧ q < M + 2 ^ 60 := by
  let S : Finset ℕ := (Nat.primesLE (2 ^ 90)).filter (fun q => 2 ^ 80 ≤ q ∧ q < 2 ^ 90)
  have hsub : Nat.primesLE (2 ^ 90) ⊆ S ∪ insert (2 ^ 90) (Finset.range (2 ^ 80)) := by
    intro q hq
    have hqle : q ≤ 2 ^ 90 := (Nat.mem_primesLE.mp hq).1
    rw [Finset.mem_union]
    by_cases hlt : q < 2 ^ 80
    · right
      exact Finset.mem_insert_of_mem (Finset.mem_range.mpr hlt)
    · by_cases heq : q = 2 ^ 90
      · right
        rw [heq]
        exact Finset.mem_insert_self _ _
      · left
        exact Finset.mem_filter.mpr ⟨hq, Nat.le_of_not_lt hlt, lt_of_le_of_ne hqle heq⟩
  have hScard : 2 ^ 82 ≤ S.card := by
    have h1 : 2 ^ 83 ≤ (Nat.primesLE (2 ^ 90)).card := primeCounting_two_pow_ninety
    have h2 : (Nat.primesLE (2 ^ 90)).card ≤
        (S ∪ insert (2 ^ 90) (Finset.range (2 ^ 80))).card := Finset.card_le_card hsub
    have h3 : (S ∪ insert (2 ^ 90) (Finset.range (2 ^ 80))).card ≤
        S.card + (insert (2 ^ 90) (Finset.range (2 ^ 80))).card := Finset.card_union_le _ _
    have h4 : (insert (2 ^ 90) (Finset.range (2 ^ 80))).card ≤ 2 ^ 80 + 1 := by
      calc (insert (2 ^ 90) (Finset.range (2 ^ 80))).card
          ≤ (Finset.range (2 ^ 80)).card + 1 := Finset.card_insert_le _ _
        _ = 2 ^ 80 + 1 := by rw [Finset.card_range]
    have h5 : 2 ^ 82 + (2 ^ 80 + 1) ≤ 2 ^ 83 := by norm_num
    omega
  have hmaps : ∀ q ∈ S, q / 2 ^ 60 ∈ Finset.range (2 ^ 30) := by
    intro q hq
    rw [Finset.mem_range]
    have hqlt : q < 2 ^ 90 := (Finset.mem_filter.mp hq).2.2
    by_contra h
    have hge : 2 ^ 30 ≤ q / 2 ^ 60 := Nat.le_of_not_lt h
    have hdm := Nat.div_add_mod q (2 ^ 60)
    have h90 : 2 ^ 90 = 2 ^ 60 * 2 ^ 30 := by norm_num
    have hmul : 2 ^ 60 * 2 ^ 30 ≤ 2 ^ 60 * (q / 2 ^ 60) := Nat.mul_le_mul_left _ hge
    omega
  have hpig : (Finset.range (2 ^ 30)).card * 1000 < S.card := by
    rw [Finset.card_range]
    have hnum : 2 ^ 30 * 1000 < 2 ^ 82 := by norm_num
    exact lt_of_lt_of_le hnum hScard
  obtain ⟨b, hb_mem, hb_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpig
  let T : Finset ℕ := S.filter (fun q => q / 2 ^ 60 = b)
  have hTcard : 1000 ≤ T.card := Nat.le_of_lt hb_card
  have hTne : T.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hTcard)
  obtain ⟨q₀, hq₀⟩ := hTne
  have hq₀S : q₀ ∈ S := (Finset.mem_filter.mp hq₀).1
  have hq₀div : q₀ / 2 ^ 60 = b := (Finset.mem_filter.mp hq₀).2
  have hq₀ge : 2 ^ 80 ≤ q₀ := (Finset.mem_filter.mp hq₀S).2.1
  have hb_ge : 2 ^ 20 ≤ b := by
    rw [← hq₀div]
    have h20 : 2 ^ 20 = 2 ^ 80 / 2 ^ 60 := by norm_num
    rw [h20]
    exact Nat.div_le_div_right hq₀ge
  have hb_lt : b < 2 ^ 30 := Finset.mem_range.mp hb_mem
  refine ⟨b * 2 ^ 60, T, ?_, ?_, hTcard, ?_⟩
  · calc (2 ^ 80 : ℕ) = 2 ^ 20 * 2 ^ 60 := by norm_num
      _ ≤ b * 2 ^ 60 := Nat.mul_le_mul_right _ hb_ge
  · calc b * 2 ^ 60 < 2 ^ 30 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hb_lt (by positivity)
      _ = 2 ^ 90 := by norm_num
  · intro q hq
    have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
    have hqdiv : q / 2 ^ 60 = b := (Finset.mem_filter.mp hq).2
    have hqP : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hqS).1).2
    have hdivmod : 2 ^ 60 * (q / 2 ^ 60) + q % 2 ^ 60 = q := Nat.div_add_mod q (2 ^ 60)
    have hmodlt : q % 2 ^ 60 < 2 ^ 60 := Nat.mod_lt q (by positivity)
    rw [hqdiv, mul_comm] at hdivmod
    exact ⟨hqP, by omega, by omega⟩

private def upperHalfZMod (m : ℕ) : Finset (ZMod m) :=
  (Finset.Ico (m - m / 2) m).image (fun k : ℕ => (k : ZMod m))

private lemma card_upperHalfZMod (m : ℕ) : (upperHalfZMod m).card = m / 2 := by
  unfold upperHalfZMod
  rw [Finset.card_image_of_injOn]
  · rw [Nat.card_Ico]
    omega
  · intro a ha b hb hab
    have ha_lt : a < m := (Finset.mem_Ico.mp (Finset.mem_coe.mp ha)).2
    have hb_lt : b < m := (Finset.mem_Ico.mp (Finset.mem_coe.mp hb)).2
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval

private lemma notMem_upperHalfZMod {m x : ℕ} (hx : x % m < m / 2) :
    (x : ZMod m) ∉ upperHalfZMod m := by
  intro hmem
  unfold upperHalfZMod at hmem
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hmem
  have hk_ge : m - m / 2 ≤ k := (Finset.mem_Ico.mp hk).1
  have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
  have hval := congrArg ZMod.val hkx
  rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_natCast] at hval
  omega

theorem green_44_false : ¬ (type_of% Green44.green_44) := by
  intro hconj
  obtain ⟨M, T, hM_ge, hM_lt, hT_card, hT_prop⟩ := exists_dense_prime_window
  let emb : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  let p : Fin 1000 → ℕ := fun i => emb ⟨i.1, lt_of_lt_of_le i.2 hT_card⟩
  have hp_mem : ∀ i : Fin 1000, p i ∈ T := fun i => Finset.orderEmbOfFin_mem T rfl _
  have hp_prime : ∀ i : Fin 1000, (p i).Prime := fun i => (hT_prop (p i) (hp_mem i)).1
  have hp_ge : ∀ i : Fin 1000, M ≤ p i := fun i => (hT_prop (p i) (hp_mem i)).2.1
  have hp_lt : ∀ i : Fin 1000, p i < M + 2 ^ 60 := fun i => (hT_prop (p i) (hp_mem i)).2.2
  have hp_mono : StrictMono p := fun i j hij => emb.strictMono (Fin.mk_lt_mk.mpr hij)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ 12 := ⟨2 ^ 12, rfl⟩
  let N : ℕ := K * M
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
  have hp_bound : (p 999) ^ 10 < N ^ 9 := by
    have h60_le_M : 2 ^ 60 ≤ M := le_trans (by norm_num) hM_ge
    have hp999_lt : p 999 < 2 * M := by
      have := hp_lt 999
      omega
    have h3 : 2 ^ 10 * M < K ^ 9 := by
      rw [hK]
      calc 2 ^ 10 * M < 2 ^ 10 * 2 ^ 90 := Nat.mul_lt_mul_of_pos_left hM_lt (by positivity)
        _ < (2 ^ 12) ^ 9 := by norm_num
    calc (p 999) ^ 10
        ≤ (2 * M) ^ 10 := Nat.pow_le_pow_left hp999_lt.le 10
      _ = (2 ^ 10 * M) * M ^ 9 := by ring
      _ < K ^ 9 * M ^ 9 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hM_pos 9)
      _ = N ^ 9 := by dsimp only [N]; rw [mul_pow]
  let A : (i : Fin 1000) → Finset (ZMod (p i)) := fun i => upperHalfZMod (p i)
  have hA_card : ∀ i : Fin 1000, (A i).card = (p i) / 2 := fun i => card_upperHalfZMod (p i)
  have hbound := hconj N p A hp_prime hp_mono hp_bound hA_card
  let Q : Finset ℕ := Finset.range K
  let R : Finset ℕ := Finset.Ico (K * 2 ^ 60 + 1) (M / 2)
  let Surv : Finset ℕ := (Q ×ˢ R).image (fun qr => qr.1 * M + qr.2)
  have hSurv_card : Surv.card = K * (M / 2 - (K * 2 ^ 60 + 1)) := by
    dsimp only [Surv]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
    · intro x hx y hy hxy
      rcases x with ⟨q₁, r₁⟩
      rcases y with ⟨q₂, r₂⟩
      have hr₁ : r₁ < M := by
        have := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx)).2).2
        omega
      have hr₂ : r₂ < M := by
        have := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2).2
        omega
      dsimp only at hxy
      have hmod : r₁ = r₂ := by
        have h0₁ : (q₁ * M) % M = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left M q₁)
        have h0₂ : (q₂ * M) % M = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left M q₂)
        have h1 : (q₁ * M + r₁) % M = r₁ := by
          rw [Nat.add_mod, h0₁, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr₁]
        have h2 : (q₂ * M + r₂) % M = r₂ := by
          rw [Nat.add_mod, h0₂, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr₂]
        rw [← h1, ← h2, hxy]
      have hq : q₁ = q₂ := by
        have hmul : q₁ * M = q₂ * M := by omega
        exact Nat.eq_of_mul_eq_mul_right hM_pos hmul
      exact Prod.ext hq hmod
  have hSurv_sub : Surv ⊆
      (Finset.Icc 1 N).filter (fun x => ∀ i : Fin 1000, (x : ZMod (p i)) ∉ A i) := by
    intro x hx
    obtain ⟨⟨q, r⟩, hqr, rfl⟩ := Finset.mem_image.mp hx
    have hq_lt : q < K := Finset.mem_range.mp (Finset.mem_product.mp hqr).1
    have hr_ge : K * 2 ^ 60 + 1 ≤ r := (Finset.mem_Ico.mp (Finset.mem_product.mp hqr).2).1
    have hr_lt : r < M / 2 := (Finset.mem_Ico.mp (Finset.mem_product.mp hqr).2).2
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have hq1 : q + 1 ≤ K := hq_lt
      calc q * M + r ≤ q * M + M := by omega
        _ = (q + 1) * M := by ring
        _ ≤ K * M := Nat.mul_le_mul_right M hq1
    · intro i
      apply notMem_upperHalfZMod
      let δ : ℕ := p i - M
      have hpi_eq : p i = M + δ := by
        have := hp_ge i
        omega
      have hδ_lt : δ < 2 ^ 60 := by
        have := hp_lt i
        omega
      have hqδ_le : q * δ ≤ K * 2 ^ 60 := Nat.mul_le_mul hq_lt.le hδ_lt.le
      have hdecomp : q * M + r = q * p i + (r - q * δ) := by
        have hmul : q * p i = q * M + q * δ := by
          rw [hpi_eq, Nat.mul_add]
        omega
      have hrem_lt_half : r - q * δ < p i / 2 := by
        have := hp_ge i
        omega
      have hrem_lt_pi : r - q * δ < p i := by omega
      have h0 : (q * p i) % p i = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left (p i) q)
      rw [hdecomp, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrem_lt_pi]
      exact hrem_lt_half
  have hcard_le : Surv.card ≤
      ((Finset.Icc 1 N).filter (fun x => ∀ i : Fin 1000, (x : ZMod (p i)) ∉ A i)).card :=
    Finset.card_le_card hSurv_sub
  have h10 : N < 10 * Surv.card := by
    rw [hSurv_card]
    have hKpos : 0 < K := by rw [hK]; positivity
    have hKdelta : K * 2 ^ 60 + 1 = 2 ^ 72 + 1 := by rw [hK]; norm_num
    have hM_big : M < 10 * (M / 2 - (K * 2 ^ 60 + 1)) := by
      rw [hKdelta]
      have h72 : 2 * (2 ^ 72 + 1) + 2 ≤ 2 ^ 80 := by norm_num
      have h80 : 10 * (2 ^ 72 + 1) + 10 < 4 * 2 ^ 80 := by norm_num
      omega
    calc N = K * M := rfl
      _ < K * (10 * (M / 2 - (K * 2 ^ 60 + 1))) := Nat.mul_lt_mul_of_pos_left hM_big hKpos
      _ = 10 * (K * (M / 2 - (K * 2 ^ 60 + 1))) := by ring
  change 10 * ((Finset.Icc 1 N).filter (fun x => ∀ i : Fin 1000, (x : ZMod (p i)) ∉ A i)).card ≤ N
    at hbound
  omega

end OpenProofs.Green44
