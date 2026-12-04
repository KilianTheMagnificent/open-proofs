import FormalConjectures.ErdosProblems.«141»
import OpenProofs.Lib.VanDerWaerdenNumbers

/-! Convert local primality and gap certificates into consecutive-prime progressions. -/

namespace OpenProofs.Lib.ConsecutivePrimeProgressions
open Erdos141

noncomputable def cpap_modpow (a m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1 % m) fun _ previous k =>
    if k = 0 then 1 % m else
      let r := previous (k / 2)
      if k % 2 = 0 then r * r % m else a * (r * r) % m

theorem cpap_modpow_cast (a m fuel k : ℕ) (hk : k < 2 ^ fuel) :
    (cpap_modpow a m fuel k : ZMod m) = (a : ZMod m) ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    simp [cpap_modpow, hk0, ZMod.natCast_mod]
  | succ fuel ih =>
    change ((if k = 0 then 1 % m else
      let r := cpap_modpow a m fuel (k / 2)
      if k % 2 = 0 then r * r % m else a * (r * r) % m : ℕ) : ZMod m) = _
    have hhalf : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
    have hi := ih (k / 2) hhalf
    split_ifs with hzero heven
    · simp [hzero, ZMod.natCast_mod]
    · simp only [ZMod.natCast_mod, Nat.cast_mul, hi, ← pow_add]
      congr 1
      omega
    · simp only [ZMod.natCast_mod, Nat.cast_mul, hi, ← pow_add, ← pow_succ']
      congr 1
      omega

theorem cpap_fermat_composite (n a fuel : ℕ) (ha0 : 0 < a) (han : a < n)
    (hbound : n - 1 < 2 ^ fuel) (hbad : cpap_modpow a n fuel (n - 1) % n ≠ 1) :
    ¬ n.Prime := by
  intro hp
  let : Fact n.Prime := ⟨hp⟩
  have ha : (a : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha0 han
  have he := (cpap_modpow_cast a n fuel (n - 1) hbound).trans
    (ZMod.pow_card_sub_one_eq_one ha)
  have hm := (ZMod.natCast_eq_natCast_iff' (cpap_modpow a n fuel (n - 1)) 1 n).mp
    (by simpa only [Nat.cast_one] using he)
  exact hbad (by simpa only [Nat.mod_eq_of_lt hp.one_lt] using hm)

theorem cpap_factor_composite (n q : ℕ) (hq : 1 < q) (hqn : q < n) (hd : q ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem cpap_count_step (a d : ℕ) (hd : 0 < d) (hp : a.Prime)
    (hgap : ∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime) :
    Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a + 1 := by
  rw [Nat.count_add, Nat.count_eq_card_filter_range (fun k => Nat.Prime (a + k)) d]
  have he : ((Finset.range d).filter (fun j => (a + j).Prime)) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hprime⟩
      by_contra hn
      exact hgap j (by omega) hj hprime
    · rintro rfl
      exact ⟨hd, by simpa using hp⟩
  rw [he, Finset.card_singleton]

theorem cpap_nth_indices (a d L : ℕ) (hd : 0 < d)
    (hp : ∀ i < L, (a + i * d).Prime)
    (hgap : ∀ i, i + 1 < L → ∀ j, 0 < j → j < d → ¬ (a + i * d + j).Prime) :
    ∀ i < L, Nat.nth Nat.Prime (Nat.count Nat.Prime a + i) = a + i * d := by
  have hc : ∀ i < L, Nat.count Nat.Prime (a + i * d) = Nat.count Nat.Prime a + i := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ i ih =>
      intro hi
      rw [show a + (i + 1) * d = a + i * d + d by ring,
        cpap_count_step _ d hd (hp i (by omega)) (hgap i hi), ih (by omega)]
      omega
  intro i hi
  rw [← hc i hi]
  exact Nat.nth_count (hp i hi)

theorem cpap_from_certificates (a d L : ℕ) (hd : 0 < d)
    (hp : ∀ i < L, (a + i * d).Prime)
    (hgap : ∀ i, i + 1 < L → ∀ j, 0 < j → j < d → ¬ (a + i * d + j).Prime)
    (k : ℕ) (hk : k ≤ L) :
    ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  let s : Set ℕ := Set.range (fun i : Fin k => a + i.val * d)
  have hAP : s.IsAPOfLength k :=
    OpenProofs.Lib.VanDerWaerdenNumbers.vdw_ap_range a d k hd
  refine ⟨s, hAP, Nat.count Nat.Prime a, hAP.card, ?_⟩
  have hn := cpap_nth_indices a d L hd hp hgap
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by exact_mod_cast i.isLt, hn i.val (lt_of_lt_of_le i.isLt hk)⟩
  · rintro ⟨i, hi, rfl⟩
    have hik : i < k := by exact_mod_cast hi
    exact ⟨⟨i, hik⟩, (hn i (lt_of_lt_of_le hik hk)).symm⟩

end OpenProofs.Lib.ConsecutivePrimeProgressions
