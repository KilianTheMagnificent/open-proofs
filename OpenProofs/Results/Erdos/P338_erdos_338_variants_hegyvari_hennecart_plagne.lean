import FormalConjectures.ErdosProblems.«338»

/-!
# `Erdos338.erdos_338.variants.hegyvari_hennecart_plagne`

Upstream: `Erdos338.erdos_338.variants.hegyvari_hennecart_plagne` (category research solved), `FormalConjectures/ErdosProblems/338.lean` line 213.
Proof idea: For `k = 2`, the set `{x | x % 3 = 0 ∨ x % 3 = 1}` has both basis order and
restricted order equal to `2`, since every integer `m ≥ 3` with `m % 3 = 2` splits as `1 + (m - 1)`
with `1 ≠ m - 1`, while no single element covers `2 (mod 3)`. For `k ≥ 3`, set `r = k - 2 ≥ 1`,
`M = 3 * 2 ^ r`, and `A = {x | x % M = 0 ∨ x % M = 1} ∪ {2 ^ j | 1 ≤ j ≤ r}`. Every natural
number `m = q * M + s` (`0 ≤ s < M`) is a sum of at most `r + 2 = k` elements of `A`: for
`s < 2 ^ (r + 1)` we write `s` in binary using `q * M + b0` and at most `r` powers of two, and for
`2 ^ (r + 1) ≤ s < 3 * 2 ^ r` we use two copies of `2 ^ r` plus `q * M + b0` and at most `r - 1`
smaller powers of two. For restricted representations of large `m`, when `s ≥ 2 ^ (r + 1)` we take
all `r` powers `2 ^ 1, ..., 2 ^ r` (summing to `2 ^ (r + 1) - 2`) together with
`u = s - (2 ^ (r + 1) - 2) ≤ 2 ^ r + 1` distinct elements congruent to `1 (mod M)` of the form
`i * M + 1`, giving at most `2 ^ r + r + 1 = 2 ^ (k - 2) + k - 1` distinct summands. Conversely,
for arbitrarily large `m ≡ 3 * 2 ^ r - 1 (mod M)`: any multiset sum from `A` reduces to a
nonnegative combination `∑ c_j * 2 ^ j = (3 * q' + 2) * 2 ^ r + (2 ^ r - 1)`, which forces
`∑ c_j ≥ r + 2` by induction on `r` via halving the odd coefficient `c_0`; and any finset `S ⊆ A`
satisfies `(∑ x ∈ S, x % M) + r + 2 ≤ 2 ^ (r + 1) + S.card`, so `S.card ≤ 2 ^ r + r` forces
`∑ x ∈ S, x % M ≤ 3 * 2 ^ r - 2 < M - 1`, contradicting `(∑ x ∈ S, x) % M = M - 1`.
-/

open Filter
open Erdos338

namespace OpenProofs.Erdos338

private def hhpMod (r : ℕ) : ℕ := 3 * 2 ^ r

private def hhpPowSet (r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r).image (fun j => 2 ^ j)

private def hhpSet (r : ℕ) : Set ℕ :=
  {x : ℕ | x % hhpMod r = 0 ∨ x % hhpMod r = 1 ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ x = 2 ^ j}

private lemma hhp_finset_val_sum (S : Finset ℕ) : S.val.sum = ∑ x ∈ S, x := by
  change S.val.sum = (S.val.map fun x => x).sum
  rw [Multiset.map_id']

private lemma hhp_hasOrder_of_hasRestrictedOrder {A : Set ℕ} {t : ℕ}
    (h : HasRestrictedOrder A t) : HasOrder A t :=
  h.mono fun _ ⟨S, hSA, hcard, hsum⟩ =>
    ⟨S.val, fun x hx => hSA x hx, hcard, (hhp_finset_val_sum S).trans hsum⟩

private lemma hhp_basisOrder_eq {A : Set ℕ} {k : ℕ}
    (hle : HasOrder A k) (hge : ∀ h, HasOrder A h → k ≤ h) :
    basisOrder A = k := by
  apply le_antisymm
  · exact iInf₂_le k hle
  · refine le_iInf₂ fun h hh => ?_
    exact Nat.cast_le.mpr (hge h hh)

private lemma hhp_restrictedOrder_eq {A : Set ℕ} {t : ℕ}
    (hle : HasRestrictedOrder A t) (hge : ∀ s, HasRestrictedOrder A s → t ≤ s) :
    restrictedOrder A = t := by
  apply le_antisymm
  · exact iInf₂_le t hle
  · refine le_iInf₂ fun s hs => ?_
    exact Nat.cast_le.mpr (hge s hs)

private lemma hhp_case_two :
    ∃ A : Set ℕ, basisOrder A = (2 : ℕ) ∧ restrictedOrder A = (2 : ℕ) := by
  let A : Set ℕ := {x : ℕ | x % 3 = 0 ∨ x % 3 = 1}
  have hRes : HasRestrictedOrder A 2 := by
    refine Filter.eventually_atTop.mpr ⟨3, fun m hm => ?_⟩
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨{m}, ?_, by simp, by simp⟩
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact Or.inl h0
    · refine ⟨{m}, ?_, by simp, by simp⟩
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact Or.inr h1
    · have hne : (1 : ℕ) ≠ m - 1 := by omega
      refine ⟨{1, m - 1}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · rw [Finset.card_pair hne]
      · rw [Finset.sum_pair hne]
        omega
  have hOrd : HasOrder A 2 := hhp_hasOrder_of_hasRestrictedOrder hRes
  have hGe : ∀ h, HasOrder A h → 2 ≤ h := by
    intro h hh
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hh
    let m := 3 * (N + 1) + 2
    obtain ⟨S, hSA, hScard, hSsum⟩ := hN m (by dsimp only [m]; omega)
    by_contra hlt
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hSsum
      dsimp only [m] at hSsum
      omega
    · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp h1
      simp only [Multiset.sum_singleton] at hSsum
      have hxA : x ∈ A := hSA x (Multiset.mem_singleton_self x)
      rcases hxA with h0 | h1 <;> dsimp only [m] at hSsum <;> omega
  refine ⟨A, hhp_basisOrder_eq hOrd hGe, hhp_restrictedOrder_eq hRes ?_⟩
  intro s hs
  exact hGe s (hhp_hasOrder_of_hasRestrictedOrder hs)

private lemma hhp_binary_finset :
    ∀ (n s : ℕ), s < 2 ^ (n + 1) →
      ∃ (b0 : ℕ) (U : Finset ℕ),
        b0 ≤ 1 ∧
        (∀ x ∈ U, ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ x = 2 ^ j) ∧
        U.card ≤ n ∧
        b0 + ∑ x ∈ U, x = s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    exact ⟨s, ∅, by simp at hs; omega, by simp, by simp, by simp⟩
  | succ n ih =>
    intro s hs
    by_cases hlt : s < 2 ^ (n + 1)
    · obtain ⟨b0, U, hb0, hU, hcard, hsum⟩ := ih s hlt
      refine ⟨b0, U, hb0, ?_, by omega, hsum⟩
      intro x hx
      obtain ⟨j, hj1, hjn, rfl⟩ := hU x hx
      exact ⟨j, hj1, by omega, rfl⟩
    · have hs' : s - 2 ^ (n + 1) < 2 ^ (n + 1) := by
        rw [pow_succ'] at hs
        omega
      obtain ⟨b0, U, hb0, hU, hcard, hsum⟩ := ih (s - 2 ^ (n + 1)) hs'
      have hnotmem : 2 ^ (n + 1) ∉ U := by
        intro hmem
        obtain ⟨j, _, hjn, hjeq⟩ := hU (2 ^ (n + 1)) hmem
        have hpow_le : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hjn
        have hpow_lt : 2 ^ n < 2 ^ (n + 1) := by
          rw [pow_succ']
          have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
          omega
        omega
      refine ⟨b0, insert (2 ^ (n + 1)) U, hb0, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact ⟨n + 1, by omega, le_rfl, rfl⟩
        · obtain ⟨j, hj1, hjn, rfl⟩ := hU x hxU
          exact ⟨j, hj1, by omega, rfl⟩
      · rw [Finset.card_insert_of_notMem hnotmem]
        omega
      · rw [Finset.sum_insert hnotmem]
        omega

private lemma hhp_pow_two_injective : Function.Injective (fun j : ℕ => 2 ^ j) := by
  intro a b hab
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) hab

private lemma hhp_powSet_card (r : ℕ) : (hhpPowSet r).card = r := by
  unfold hhpPowSet
  rw [Finset.card_image_of_injective _ hhp_pow_two_injective, Nat.card_Icc]
  omega

private lemma hhp_powSet_sum (r : ℕ) : (∑ x ∈ hhpPowSet r, x) + 2 = 2 ^ (r + 1) := by
  unfold hhpPowSet
  rw [Finset.sum_image (fun a _ b _ h => hhp_pow_two_injective h)]
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Icc 1 r := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, pow_succ']
    omega

private lemma hhp_mem_mod (r q b : ℕ) (hb : b ≤ 1) :
    q * hhpMod r + b ∈ hhpSet r := by
  have hM : 3 ≤ hhpMod r := by
    unfold hhpMod
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    omega
  have hmod : (q * hhpMod r + b) % hhpMod r = b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl
  · exact Or.inl hmod
  · exact Or.inr (Or.inl hmod)

private lemma hhp_hasOrder (r : ℕ) (hr : 1 ≤ r) : HasOrder (hhpSet r) (r + 2) := by
  refine Eventually.of_forall fun m => ?_
  let M := hhpMod r
  have hMpos : 0 < M := by
    dsimp only [M, hhpMod]
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by omega)
    omega
  let q := m / M
  let s := m % M
  have hms : q * M + s = m := by
    have := Nat.div_add_mod m M
    dsimp only [q, s]
    linarith
  have hs_lt : s < 3 * 2 ^ r := Nat.mod_lt m hMpos
  by_cases hs1 : s < 2 ^ (r + 1)
  · obtain ⟨b0, U, hb0, hU, hUcard, hUsum⟩ := hhp_binary_finset r s hs1
    refine ⟨(q * M + b0) ::ₘ U.val, ?_, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hxU
      · exact hhp_mem_mod r q b0 hb0
      · obtain ⟨j, hj1, hjr, rfl⟩ := hU x hxU
        exact Or.inr (Or.inr ⟨j, hj1, hjr, rfl⟩)
    · simp only [Multiset.card_cons, Finset.card_val]
      omega
    · simp only [Multiset.sum_cons]
      rw [hhp_finset_val_sum U]
      omega
  · have hsr : s - 2 * 2 ^ r < 2 ^ ((r - 1) + 1) := by
      have h1 : (r - 1) + 1 = r := by omega
      rw [h1]
      rw [pow_succ'] at hs1
      omega
    obtain ⟨b0, U, hb0, hU, hUcard, hUsum⟩ := hhp_binary_finset (r - 1) (s - 2 * 2 ^ r) hsr
    refine ⟨(q * M + b0) ::ₘ (2 ^ r) ::ₘ (2 ^ r) ::ₘ U.val, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hxU
      · exact hhp_mem_mod r q b0 hb0
      · exact Or.inr (Or.inr ⟨r, hr, le_rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨r, hr, le_rfl, rfl⟩)
      · obtain ⟨j, hj1, hjr, rfl⟩ := hU x hxU
        exact Or.inr (Or.inr ⟨j, hj1, by omega, rfl⟩)
    · simp only [Multiset.card_cons, Finset.card_val]
      omega
    · simp only [Multiset.sum_cons]
      rw [hhp_finset_val_sum U]
      rw [pow_succ'] at hs1
      omega

private lemma hhp_hasRestrictedOrder (r : ℕ) :
    HasRestrictedOrder (hhpSet r) (2 ^ r + r + 1) := by
  let M := hhpMod r
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hMpos : 0 < M := by dsimp only [M, hhpMod]; omega
  refine Filter.eventually_atTop.mpr ⟨(2 ^ r + 2) ^ 2 * M, fun m hm => ?_⟩
  let q := m / M
  let s := m % M
  have hms : q * M + s = m := by
    have := Nat.div_add_mod m M
    dsimp only [q, s]
    linarith
  have hq_ge : (2 ^ r + 2) ^ 2 ≤ q := by
    have hdiv : ((2 ^ r + 2) ^ 2 * M) / M ≤ m / M := Nat.div_le_div_right hm
    rw [Nat.mul_div_cancel _ hMpos] at hdiv
    exact hdiv
  have hs_lt : s < 3 * 2 ^ r := Nat.mod_lt m hMpos
  by_cases hs1 : s < 2 ^ (r + 1)
  · obtain ⟨b0, U, hb0, hU, hUcard, hUsum⟩ := hhp_binary_finset r s hs1
    have hq_pos : 1 ≤ q := by nlinarith
    have hnotmem : q * M + b0 ∉ U := by
      intro hmem
      obtain ⟨j, _, hjr, hjeq⟩ := hU (q * M + b0) hmem
      have hpow_le : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hjr
      have hM_le : M ≤ q * M := Nat.le_mul_of_pos_left M (by omega)
      dsimp only [M, hhpMod] at hM_le hjeq
      omega
    refine ⟨insert (q * M + b0) U, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact hhp_mem_mod r q b0 hb0
      · obtain ⟨j, hj1, hjr, rfl⟩ := hU x hxU
        exact Or.inr (Or.inr ⟨j, hj1, hjr, rfl⟩)
    · rw [Finset.card_insert_of_notMem hnotmem]
      omega
    · rw [Finset.sum_insert hnotmem]
      omega
  · have hs_ge : 2 ^ (r + 1) ≤ s := by omega
    let u := s + 2 - 2 ^ (r + 1)
    have hu_ge : 2 ≤ u := by dsimp only [u]; omega
    have hu_le : u ≤ 2 ^ r + 1 := by
      dsimp only [u]
      rw [pow_succ'] at hs_ge ⊢
      omega
    let I := Finset.Icc 1 (u - 1)
    let T := ∑ i ∈ I, i
    have hT_le : T ≤ (u - 1) * (u - 1) := by
      have hle : ∑ i ∈ I, i ≤ ∑ _i ∈ I, (u - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact (Finset.mem_Icc.mp hi).2
      rw [Finset.sum_const, smul_eq_mul] at hle
      have hIcard : I.card = u - 1 := by
        dsimp only [I]
        rw [Nat.card_Icc]
        omega
      rw [hIcard] at hle
      exact hle
    have hTu_le : T + u ≤ q := by
      have h1 : (u - 1) * (u - 1) ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    let qLast := q - T
    have hqLast_ge : u ≤ qLast := by dsimp only [qLast]; omega
    have hqLast_notmem : qLast ∉ I := by
      intro hmem
      have := (Finset.mem_Icc.mp hmem).2
      omega
    let idx := insert qLast I
    let f : ℕ → ℕ := fun i => i * M + 1
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      have hmul : a * M = b * M := by omega
      exact Nat.eq_of_mul_eq_mul_right hMpos hmul
    let G := idx.image f
    have hG_card : G.card = u := by
      dsimp only [G, idx]
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_insert_of_notMem hqLast_notmem]
      have hIcard : I.card = u - 1 := by
        dsimp only [I]
        rw [Nat.card_Icc]
        omega
      omega
    have hG_sum : ∑ x ∈ G, x = q * M + u := by
      dsimp only [G, idx]
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h), Finset.sum_insert hqLast_notmem]
      dsimp only [f]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_one]
      have hIcard : I.card = u - 1 := by
        dsimp only [I]
        rw [Nat.card_Icc]
        omega
      rw [hIcard]
      change qLast * M + 1 + (T * M + (u - 1)) = q * M + u
      have hqeq : qLast * M + T * M = q * M := by
        rw [← add_mul]
        congr 1
        dsimp only [qLast]
        omega
      omega
    have hdisj : Disjoint (hhpPowSet r) G := by
      rw [Finset.disjoint_left]
      intro x hxF hxG
      unfold hhpPowSet at hxF
      obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hxF
      have hjr : j ≤ r := (Finset.mem_Icc.mp hjI).2
      have hpow_le : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hjr
      obtain ⟨i, hi_idx, hfi⟩ := Finset.mem_image.mp hxG
      have hi1 : 1 ≤ i := by
        rcases Finset.mem_insert.mp hi_idx with rfl | hiI
        · omega
        · exact (Finset.mem_Icc.mp hiI).1
      have hM_le : M ≤ i * M := Nat.le_mul_of_pos_left M (by omega)
      dsimp only [f, M, hhpMod] at hfi hM_le
      omega
    refine ⟨hhpPowSet r ∪ G, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxF | hxG
      · unfold hhpPowSet at hxF
        obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hxF
        have ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hjI
        exact Or.inr (Or.inr ⟨j, hj1, hjr, rfl⟩)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxG
        exact hhp_mem_mod r i 1 le_rfl
    · rw [Finset.card_union_of_disjoint hdisj, hhp_powSet_card r, hG_card]
      omega
    · rw [Finset.sum_union hdisj, hG_sum]
      have hFsum := hhp_powSet_sum r
      dsimp only [u] at hms ⊢
      omega

private lemma hhp_pow_two_combo_ge :
    ∀ (r : ℕ) (c : Fin (r + 1) → ℕ) (K : ℕ), 2 ≤ K →
      ∑ j : Fin (r + 1), c j * 2 ^ (j : ℕ) = K * 2 ^ r + (2 ^ r - 1) →
      r + 2 ≤ ∑ j : Fin (r + 1), c j := by
  intro r
  induction r with
  | zero =>
    intro c K hK hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum ⊢
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_self, add_zero] at hsum ⊢
    omega
  | succ r ih =>
    intro c K hK hsum
    rw [Fin.sum_univ_succ] at hsum ⊢
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hfactor :
        ∑ x : Fin (r + 1), c x.succ * (2 * 2 ^ (x : ℕ)) =
          2 * ∑ x : Fin (r + 1), c x.succ * 2 ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hK2 : K * (2 * 2 ^ r) = 2 * (K * 2 ^ r) := by ring
    rw [hfactor, hK2] at hsum
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    let d := c 0 / 2
    have hc0 : c 0 = 2 * d + 1 := by
      dsimp only [d]
      omega
    have hdiv :
        d + ∑ x : Fin (r + 1), c x.succ * 2 ^ (x : ℕ) = K * 2 ^ r + (2 ^ r - 1) := by
      omega
    let c' : Fin (r + 1) → ℕ := fun x => c x.succ + if x = 0 then d else 0
    have hc'_sum :
        ∑ x : Fin (r + 1), c' x * 2 ^ (x : ℕ) = K * 2 ^ r + (2 ^ r - 1) := by
      dsimp only [c']
      have h1 :
          ∑ x : Fin (r + 1), (c x.succ + if x = 0 then d else 0) * 2 ^ (x : ℕ) =
            (∑ x : Fin (r + 1), c x.succ * 2 ^ (x : ℕ)) +
              ∑ x : Fin (r + 1), (if x = 0 then d else 0) * 2 ^ (x : ℕ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1]
      have h2 : ∑ x : Fin (r + 1), (if x = 0 then d else 0) * 2 ^ (x : ℕ) = d := by
        rw [Finset.sum_eq_single (0 : Fin (r + 1))]
        · simp
        · intro x _ hx
          simp [hx]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h2]
      omega
    have hih := ih c' K hK hc'_sum
    have hc'_card : ∑ x : Fin (r + 1), c' x = (∑ x : Fin (r + 1), c x.succ) + d := by
      dsimp only [c']
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp
      · intro x _ hx
        simp [hx]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hc'_card] at hih
    omega

private lemma hhp_multiset_decomp (r : ℕ) (S : Multiset ℕ)
    (hS : ∀ x ∈ S, x ∈ hhpSet r) :
    ∃ (q : ℕ) (c : Fin (r + 1) → ℕ),
      S.sum = q * hhpMod r + ∑ j : Fin (r + 1), c j * 2 ^ (j : ℕ) ∧
      ∑ j : Fin (r + 1), c j ≤ S.card := by
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨0, fun _ => 0, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, c, hsum, hcard⟩ := ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    have ha := hS a (Multiset.mem_cons_self a s)
    have hdivmod : a / hhpMod r * hhpMod r + a % hhpMod r = a := by
      have := Nat.div_add_mod a (hhpMod r)
      linarith
    rcases ha with h0 | h1 | ⟨j, hj1, hjr, rfl⟩
    · refine ⟨q + a / hhpMod r, c, ?_, ?_⟩
      · rw [Multiset.sum_cons, hsum, add_mul]
        omega
      · rw [Multiset.card_cons]
        omega
    · let c' : Fin (r + 1) → ℕ := fun i => c i + if i = 0 then 1 else 0
      refine ⟨q + a / hhpMod r, c', ?_, ?_⟩
      · rw [Multiset.sum_cons, hsum, add_mul]
        have hc'_sum :
            ∑ i : Fin (r + 1), c' i * 2 ^ (i : ℕ) =
              (∑ i : Fin (r + 1), c i * 2 ^ (i : ℕ)) + 1 := by
          dsimp only [c']
          have h1' :
              ∑ i : Fin (r + 1), (c i + if i = 0 then 1 else 0) * 2 ^ (i : ℕ) =
                (∑ i : Fin (r + 1), c i * 2 ^ (i : ℕ)) +
                  ∑ i : Fin (r + 1), (if i = 0 then 1 else 0) * 2 ^ (i : ℕ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1']
          congr 1
          rw [Finset.sum_eq_single (0 : Fin (r + 1))]
          · simp
          · intro i _ hi
            simp [hi]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hc'_sum]
        omega
      · rw [Multiset.card_cons]
        have hc'_card : ∑ i : Fin (r + 1), c' i = (∑ i : Fin (r + 1), c i) + 1 := by
          dsimp only [c']
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single (0 : Fin (r + 1))]
          · simp
          · intro i _ hi
            simp [hi]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hc'_card]
        omega
    · let j0 : Fin (r + 1) := ⟨j, by omega⟩
      let c' : Fin (r + 1) → ℕ := fun i => c i + if i = j0 then 1 else 0
      refine ⟨q, c', ?_, ?_⟩
      · rw [Multiset.sum_cons, hsum]
        have hc'_sum :
            ∑ i : Fin (r + 1), c' i * 2 ^ (i : ℕ) =
              (∑ i : Fin (r + 1), c i * 2 ^ (i : ℕ)) + 2 ^ j := by
          dsimp only [c']
          have h1' :
              ∑ i : Fin (r + 1), (c i + if i = j0 then 1 else 0) * 2 ^ (i : ℕ) =
                (∑ i : Fin (r + 1), c i * 2 ^ (i : ℕ)) +
                  ∑ i : Fin (r + 1), (if i = j0 then 1 else 0) * 2 ^ (i : ℕ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1']
          congr 1
          rw [Finset.sum_eq_single j0]
          · simp [j0]
          · intro i _ hi
            simp [hi]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hc'_sum]
        ring
      · rw [Multiset.card_cons]
        have hc'_card : ∑ i : Fin (r + 1), c' i = (∑ i : Fin (r + 1), c i) + 1 := by
          dsimp only [c']
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single j0]
          · simp
          · intro i _ hi
            simp [hi]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hc'_card]
        omega

private lemma hhp_basisOrder_ge (r : ℕ) :
    ∀ h : ℕ, HasOrder (hhpSet r) h → r + 2 ≤ h := by
  intro h hh
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hh
  let M := hhpMod r
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hM3 : 3 ≤ M := by dsimp only [M, hhpMod]; omega
  let m := (N + 1) * M + (M - 1)
  have hmN : N ≤ m := by dsimp only [m]; nlinarith
  obtain ⟨S, hSA, hScard, hSsum⟩ := hN m hmN
  obtain ⟨q, c, hc_sum, hc_card⟩ := hhp_multiset_decomp r S hSA
  let L := ∑ j : Fin (r + 1), c j * 2 ^ (j : ℕ)
  have hL_eq : q * M + L = m := by
    dsimp only [L, M]
    rw [← hc_sum, hSsum]
  have hm_mod : m % M = M - 1 := by
    dsimp only [m]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hL_mod : L % M = M - 1 := by
    have h1 : (q * M + L) % M = L % M := Nat.mul_add_mod_self_right q M L
    rw [← h1, hL_eq, hm_mod]
  have hL_decomp : L = (3 * (L / M) + 2) * 2 ^ r + (2 ^ r - 1) := by
    have hdm := Nat.div_add_mod L M
    rw [hL_mod] at hdm
    have h1 : M * (L / M) = 3 * (L / M) * 2 ^ r := by
      change (3 * 2 ^ r) * (L / M) = 3 * (L / M) * 2 ^ r
      ring
    have h2 : M - 1 = 2 * 2 ^ r + (2 ^ r - 1) := by
      change 3 * 2 ^ r - 1 = 2 * 2 ^ r + (2 ^ r - 1)
      omega
    have h3 : (3 * (L / M) + 2) * 2 ^ r = 3 * (L / M) * 2 ^ r + 2 * 2 ^ r := by ring
    rw [h1, h2] at hdm
    omega
  have hge := hhp_pow_two_combo_ge r c (3 * (L / M) + 2) (by omega) hL_decomp
  omega

private lemma hhp_finset_sum_split (A B : Finset ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ A, f x = (∑ x ∈ A ∩ B, f x) + (∑ x ∈ A \ B, f x) := by
  have hu : A ∩ B ∪ A \ B = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  rw [← Finset.sum_union hd, hu]

private lemma hhp_restrictedOrder_ge (r : ℕ) :
    ∀ t : ℕ, HasRestrictedOrder (hhpSet r) t → 2 ^ r + r + 1 ≤ t := by
  intro t ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
  let M := hhpMod r
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hM_eq : M = 3 * 2 ^ r := rfl
  have hM3 : 3 ≤ M := by omega
  let m := (N + 1) * M + (M - 1)
  have hmN : N ≤ m := by dsimp only [m]; nlinarith
  obtain ⟨S, hSA, hScard, hSsum⟩ := hN m hmN
  let F := hhpPowSet r
  have hS_split : (∑ x ∈ S, x % M) = (∑ x ∈ S ∩ F, x % M) + (∑ x ∈ S \ F, x % M) :=
    hhp_finset_sum_split S F (fun x => x % M)
  have hS_card_split : S.card = (S ∩ F).card + (S \ F).card := by
    rw [Finset.card_inter_add_card_sdiff S F]
  have hinter_eq : ∑ x ∈ S ∩ F, x % M = ∑ x ∈ S ∩ F, x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxF : x ∈ F := (Finset.mem_inter.mp hx).2
    unfold F hhpPowSet at hxF
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hxF
    have hjr : j ≤ r := (Finset.mem_Icc.mp hjI).2
    have hpow_le : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hjr
    exact Nat.mod_eq_of_lt (by omega)
  have hsdiff_le : ∑ x ∈ S \ F, x % M ≤ (S \ F).card := by
    calc
      ∑ x ∈ S \ F, x % M ≤ ∑ _x ∈ S \ F, 1 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have ⟨hxS, hxF⟩ := Finset.mem_sdiff.mp hx
        rcases hSA x hxS with h0 | h1 | ⟨j, hj1, hjr, rfl⟩
        · dsimp only [M]; omega
        · dsimp only [M]; omega
        · exfalso
          apply hxF
          unfold F hhpPowSet
          exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, rfl⟩
      _ = (S \ F).card := by simp
  have hF_split : (∑ x ∈ S ∩ F, x) + (∑ x ∈ F \ S, x) = ∑ x ∈ F, x := by
    rw [Finset.inter_comm]
    exact (hhp_finset_sum_split F S (fun x => x)).symm
  have hF_card_split : (S ∩ F).card + (F \ S).card = r := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff F S, hhp_powSet_card r]
  have hFsdiff_le : (F \ S).card ≤ ∑ x ∈ F \ S, x := by
    calc
      (F \ S).card = ∑ _x ∈ F \ S, 1 := by simp
      _ ≤ ∑ x ∈ F \ S, x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxF : x ∈ F := (Finset.mem_sdiff.mp hx).1
        unfold F hhpPowSet at hxF
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxF
        exact Nat.one_le_pow j 2 (by omega)
  have hF_sum : (∑ x ∈ F, x) + 2 = 2 ^ (r + 1) := hhp_powSet_sum r
  have hbound : (∑ x ∈ S, x % M) + r + 2 ≤ 2 ^ (r + 1) + S.card := by
    omega
  by_contra hlt
  have hScard_le : S.card ≤ 2 ^ r + r := by omega
  have hsum_mod_lt : ∑ x ∈ S, x % M < M - 1 := by
    have hpow2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    omega
  have hmod_eq : (∑ x ∈ S, x % M) % M = M - 1 := by
    rw [← Finset.sum_nat_mod, hSsum]
    dsimp only [m]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)] at hmod_eq
  omega

theorem erdos_338.variants.hegyvari_hennecart_plagne :
    ∀ k : ℕ, 2 ≤ k → ∃ A : Set ℕ,
      basisOrder A = k ∧ restrictedOrder A = (2 ^ (k - 2) + k - 1 : ℕ) := by
  intro k hk
  by_cases hk2 : k = 2
  · subst hk2
    simpa using hhp_case_two
  · let r := k - 2
    have hr : 1 ≤ r := by omega
    have hkr : r + 2 = k := by omega
    have htr : 2 ^ r + r + 1 = 2 ^ (k - 2) + k - 1 := by
      have hpos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow (k - 2) 2 (by omega)
      dsimp only [r]
      omega
    refine ⟨hhpSet r, ?_, ?_⟩
    · rw [← hkr]
      exact hhp_basisOrder_eq (hhp_hasOrder r hr) (hhp_basisOrder_ge r)
    · rw [← htr]
      exact hhp_restrictedOrder_eq (hhp_hasRestrictedOrder r) (hhp_restrictedOrder_ge r)

end OpenProofs.Erdos338
