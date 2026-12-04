import FormalConjectures.OEIS.«237271»
import OpenProofs.Results.OEIS.P237271_conjecture_2

/-!
# `OeisA237271.conjecture_5`

Upstream: `OeisA237271.conjecture_5` (category research solved), `FormalConjectures/OEIS/237271.lean` line 180.
Proof idea: For `n = 1`, `n * (2 * n - 1) = 1` and `a 1 = 1` is odd. For `n ≥ 2`, by `conjecture_2`,
`a N = 1 + |S|`, where `S` is the set of consecutive divisor pairs `(x, y)` of `N = n * (2 * n - 1)`
with `y > 2 * x`. The map `(x, y) ↦ (N / y, N / x)` is an involution on `S`. A fixed point would
satisfy `x * y = N` and `y > 2 * x`; since `n` and `2 * n - 1` both divide `N`, consecutiveness
forces `n ≤ x` and `y ≤ 2 * n - 1`, contradicting `y > 2 * x`. Thus `|S|` is even and `a N` is odd.
-/

open Nat Finset List
open OeisA237271

namespace OpenProofs.OeisA237271

private lemma o237271c5_even_card_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  suffices ∀ k : ℕ, ∀ S : Finset α, S.card = k →
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) → (∀ x ∈ S, f x ≠ x) → Even S.card from
    this S.card S rfl hmem hinv hne
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard hmem hinv hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let T : Finset α := (S.erase x).erase (f x)
      have hfx_S : f x ∈ S := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      have hfx_er : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx_S⟩
      have hT_card : T.card + 2 = S.card := by
        have h1 : T.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_er
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hT_mem : ∀ y ∈ T, f y ∈ T := by
        intro y hy
        simp only [T, Finset.mem_erase] at hy ⊢
        obtain ⟨hy_ne_fx, hy_ne_x, hy_S⟩ := hy
        refine ⟨?_, ?_, hmem y hy_S⟩
        · intro heq
          have : y = x := by rw [← hinv y hy_S, heq, hinv x hx]
          exact hy_ne_x this
        · intro heq
          have : y = f x := by rw [← hinv y hy_S, heq]
          exact hy_ne_fx this
      have hT_inv : ∀ y ∈ T, f (f y) = y := by
        intro y hy
        simp only [T, Finset.mem_erase] at hy
        exact hinv y hy.2.2
      have hT_ne : ∀ y ∈ T, f y ≠ y := by
        intro y hy
        simp only [T, Finset.mem_erase] at hy
        exact hne y hy.2.2
      have hEvT : Even T.card := ih T.card (by omega) T rfl hT_mem hT_inv hT_ne
      obtain ⟨m, hm⟩ := hEvT
      exact ⟨m + 1, by omega⟩

private lemma o237271c5_mem_zip_tail {L : List ℕ} {x y : ℕ} (h : (x, y) ∈ L.zip L.tail) :
    ∃ l₁ l₂ : List ℕ, L = l₁ ++ x :: y :: l₂ := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with heq | hmem
      · cases heq; exact ⟨[], t', rfl⟩
      · obtain ⟨l₁, l₂, hl⟩ := ih hmem
        exact ⟨a :: l₁, l₂, by simp [hl]⟩

private lemma o237271c5_mem_zip_tail_iff {L : List ℕ} (hsorted : L.Pairwise (· < ·)) (x y : ℕ) :
    (x, y) ∈ L.zip L.tail ↔ x ∈ L ∧ y ∈ L ∧ x < y ∧ ∀ z ∈ L, z ≤ x ∨ y ≤ z := by
  constructor
  · intro hxy
    obtain ⟨l₁, l₂, rfl⟩ := o237271c5_mem_zip_tail hxy
    rw [List.pairwise_append] at hsorted
    obtain ⟨_, h2, hrel⟩ := hsorted
    rw [List.pairwise_cons] at h2
    obtain ⟨hx_tail, h3⟩ := h2
    rw [List.pairwise_cons] at h3
    obtain ⟨hy_l2, _⟩ := h3
    refine ⟨by simp, by simp, hx_tail y (by simp), ?_⟩
    intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz1 | rfl | rfl | hz2
    · exact Or.inl (le_of_lt (hrel z hz1 x (by simp)))
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    · exact Or.inr (le_of_lt (hy_l2 z hz2))
  · rintro ⟨hx, hy, hlt, hno⟩
    induction L with
    | nil => simp at hx
    | cons a t ih =>
      cases t with
      | nil =>
        simp only [List.mem_singleton] at hx hy
        omega
      | cons b t' =>
        rw [List.pairwise_cons] at hsorted
        obtain ⟨ha_lt, hbt_sorted⟩ := hsorted
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        rw [List.mem_cons] at hx hy
        rcases hx with rfl | hx'
        · left
          have hy' : y ∈ b :: t' := by
            rcases hy with rfl | hy'
            · omega
            · exact hy'
          have hby : b ≤ y := by
            rw [List.mem_cons] at hy'
            rcases hy' with rfl | hy''
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hbt_sorted).1 y hy'')
          have hb_no := hno b (by simp)
          have hxb : x < b := ha_lt b (by simp)
          have hyb : y = b := by omega
          rw [hyb]
        · right
          have hax : a < x := ha_lt x hx'
          have hy' : y ∈ b :: t' := by
            rcases hy with rfl | hy'
            · omega
            · exact hy'
          exact ih hbt_sorted hx' hy' (fun z hz => hno z (List.mem_cons_of_mem a hz))

private lemma o237271c5_nodup_zip_tail {L : List ℕ} (hnd : L.Nodup) : (L.zip L.tail).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ha_not, hbt_nd⟩ := hnd
      simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
      refine ⟨?_, ih hbt_nd⟩
      intro hmem
      exact ha_not (List.of_mem_zip hmem).1

private lemma o237271c5_odd_a_of_no_fixed_jump (N : ℕ) (hN : 0 < N)
    (hfix : ∀ x y : ℕ, x ∣ N → y ∣ N → x * y = N → y > 2 * x →
      ∃ z : ℕ, z ∣ N ∧ x < z ∧ z < y) : Odd (a N) := by
  rw [OpenProofs.OeisA237271.conjecture_2 N]
  let L : List ℕ := N.divisors.sort (· ≤ ·)
  let pairs : List (ℕ × ℕ) := L.zip L.tail
  change Odd (1 + pairs.countP (fun pair => decide (pair.2 > 2 * pair.1)))
  have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort N.divisors (· ≤ ·)
  have hnd : L.Nodup := Finset.sort_nodup N.divisors (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) :=
    (hle.and (List.nodup_iff_pairwise_ne.mp hnd)).imp (fun h => lt_of_le_of_ne h.1 h.2)
  let S : Finset (ℕ × ℕ) := pairs.toFinset.filter (fun p => p.2 > 2 * p.1)
  have hcount : pairs.countP (fun pair => decide (pair.2 > 2 * pair.1)) = S.card := by
    rw [List.countP_eq_length_filter]
    have hnd_f : (pairs.filter (fun pair => decide (pair.2 > 2 * pair.1))).Nodup :=
      (o237271c5_nodup_zip_tail hnd).filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext p
    simp [S]
  rw [hcount]
  have hN0 : N ≠ 0 := by omega
  have hmemL : ∀ d : ℕ, d ∈ L ↔ d ∣ N := by
    intro d
    rw [Finset.mem_sort, Nat.mem_divisors]
    exact ⟨fun h => h.1, fun h => ⟨h, hN0⟩⟩
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (N / p.2, N / p.1)
  have hEv : Even S.card := by
    refine o237271c5_even_card_of_involution S f ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [S, Finset.mem_filter, List.mem_toFinset] at hp ⊢
      obtain ⟨hxy, hgt⟩ := hp
      rw [o237271c5_mem_zip_tail_iff hsorted] at hxy
      obtain ⟨hxL, hyL, hlt, hno⟩ := hxy
      have hx_dvd : x ∣ N := (hmemL x).mp hxL
      have hy_dvd : y ∣ N := (hmemL y).mp hyL
      have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_dvd hN
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos hy_dvd hN
      have hmul_x : N / x * x = N := Nat.div_mul_cancel hx_dvd
      have hmul_y : N / y * y = N := Nat.div_mul_cancel hy_dvd
      have hdiv_x_dvd : N / x ∣ N := Nat.div_dvd_of_dvd hx_dvd
      have hdiv_y_dvd : N / y ∣ N := Nat.div_dvd_of_dvd hy_dvd
      have hdiv_y_pos : 0 < N / y := Nat.pos_of_dvd_of_pos hdiv_y_dvd hN
      have hlt' : N / y < N / x := by nlinarith
      have hgt' : N / x > 2 * (N / y) := by nlinarith
      refine ⟨?_, hgt'⟩
      rw [o237271c5_mem_zip_tail_iff hsorted]
      refine ⟨(hmemL _).mpr hdiv_y_dvd, (hmemL _).mpr hdiv_x_dvd, hlt', ?_⟩
      intro z hzL
      have hz_dvd : z ∣ N := (hmemL z).mp hzL
      have hz_pos : 0 < z := Nat.pos_of_dvd_of_pos hz_dvd hN
      have hmul_z : N / z * z = N := Nat.div_mul_cancel hz_dvd
      have hwL : N / z ∈ L := (hmemL _).mpr (Nat.div_dvd_of_dvd hz_dvd)
      rcases hno (N / z) hwL with hle_x | hge_y
      · right; nlinarith
      · left; nlinarith
    · rintro ⟨x, y⟩ hp
      simp only [S, Finset.mem_filter, List.mem_toFinset] at hp
      rw [o237271c5_mem_zip_tail_iff hsorted] at hp
      have hx_dvd : x ∣ N := (hmemL x).mp hp.1.1
      have hy_dvd : y ∣ N := (hmemL y).mp hp.1.2.1
      dsimp only [f]
      rw [Nat.div_div_self hx_dvd hN0, Nat.div_div_self hy_dvd hN0]
    · rintro ⟨x, y⟩ hp heq
      simp only [S, Finset.mem_filter, List.mem_toFinset] at hp
      obtain ⟨hxy, hgt⟩ := hp
      rw [o237271c5_mem_zip_tail_iff hsorted] at hxy
      obtain ⟨hxL, hyL, _, hno⟩ := hxy
      have hx_dvd : x ∣ N := (hmemL x).mp hxL
      have hy_dvd : y ∣ N := (hmemL y).mp hyL
      have hdiv_eq : N / y = x := congrArg Prod.fst heq
      have hmul : x * y = N := by rw [← hdiv_eq, Nat.div_mul_cancel hy_dvd]
      obtain ⟨z, hz_dvd, hxz, hzy⟩ := hfix x y hx_dvd hy_dvd hmul hgt
      rcases hno z ((hmemL z).mpr hz_dvd) with hle_x | hge_y <;> omega
  obtain ⟨m, hm⟩ := hEv
  exact ⟨m, by omega⟩

theorem conjecture_5 (n : ℕ) (hn : 0 < n) : Odd (a (n * (2 * n - 1))) := by
  have hNpos : 0 < n * (2 * n - 1) := Nat.mul_pos hn (by omega)
  refine o237271c5_odd_a_of_no_fixed_jump (n * (2 * n - 1)) hNpos ?_
  intro x y hx hy hmul hgt
  by_cases hxn : x < n
  · refine ⟨n, dvd_mul_right n (2 * n - 1), hxn, ?_⟩
    by_contra hyn
    have h1 : y ≤ n := Nat.le_of_not_lt hyn
    have h2n : n ≤ 2 * n - 1 := by omega
    nlinarith
  · refine ⟨2 * n - 1, dvd_mul_left (2 * n - 1) n, ?_, ?_⟩
    · have hnx : n ≤ x := Nat.le_of_not_lt hxn
      by_contra hge
      have h1 : 2 * n - 1 ≤ x := Nat.le_of_not_lt hge
      nlinarith
    · have hnx : n ≤ x := Nat.le_of_not_lt hxn
      omega

end OpenProofs.OeisA237271
