import FormalConjectures.ErdosProblems.«338»

/-!
# `Erdos338.erdos_338.variants.squares`

Upstream: `Erdos338.erdos_338.variants.squares` (category research solved), `FormalConjectures/ErdosProblems/338.lean` line 187.
Proof idea: By Lagrange's four-square theorem (`Nat.sum_four_squares`), every natural number is a
sum of at most 4 squares, giving `basisOrder ≤ 4`, while numbers congruent to `7 mod 8` cannot be
sums of at most 3 squares, giving `basisOrder = 4`. For the restricted order, infinite descent by
factors of `4` shows that `2 * 4 ^ k` is never a sum of at most 4 distinct squares (since modulo 8
the sum of at most 4 squares is divisible by 8 only when every summand is divisible by 4, reducing
to `2`), so `restrictedOrder ≥ 5`. Conversely, for any `n ≥ 57 ^ 2`, write `k = Nat.sqrt n / 3 ≥ 19`
and decompose `n - (3 * k) ^ 2` into four sorted squares `a ≥ b ≥ c ≥ d` via Lagrange's theorem.
Since `a ^ 2 ≤ n - (3 * k) ^ 2 < 18 * k + 9 ≤ k ^ 2`, we have `a < k`. Any duplicate pair among
`a, b, c, d` is resolved using `(3 * k) ^ 2 + 2 * x ^ 2 = (2 * k + x) ^ 2 + (2 * k - x) ^ 2 + k ^ 2`
(or `2 * a ^ 2 + 2 * c ^ 2 = (a + c) ^ 2 + (a - c) ^ 2`, or `4 * a ^ 2 = (2 * a) ^ 2`), yielding
strictly decreasing square roots and at most 5 distinct squares summing to `n`.
-/

open Filter
open Erdos338

namespace OpenProofs.Erdos338

private abbrev e338Sq : Set ℕ := Set.range fun k : ℕ ↦ k ^ 2

private lemma e338Sq_mod_eight {x : ℕ} (hx : x ∈ e338Sq) :
    x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 4 := by
  obtain ⟨k, rfl⟩ := hx
  have h : (k ^ 2) % 8 = ((k % 8) ^ 2) % 8 := by
    rw [sq, sq, Nat.mul_mod]
  rw [h]
  have hk : k % 8 < 8 := Nat.mod_lt k (by decide)
  interval_cases (k % 8) <;> decide

private lemma e338Sq_not_sum_three_mod_eight (S : Multiset ℕ)
    (hS : ∀ x ∈ S, x ∈ e338Sq) (hcard : S.card ≤ 3) :
    S.sum % 8 ≠ 7 := by
  rcases Quotient.exists_rep S with ⟨L, rfl⟩
  change L.length ≤ 3 at hcard
  change L.sum % 8 ≠ 7
  have hL : ∀ x ∈ L, x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 4 := fun x hx =>
    e338Sq_mod_eight (hS x (Multiset.mem_coe.mpr hx))
  match L with
  | [] => simp
  | [x] =>
    have hx := hL x (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  | [x, y] =>
    have hx := hL x (by simp)
    have hy := hL y (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  | [x, y, z] =>
    have hx := hL x (by simp)
    have hy := hL y (by simp)
    have hz := hL z (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  | _ :: _ :: _ :: _ :: _ =>
    simp at hcard
    omega

private lemma e338Sq_four_dvd_of_sum_mod_eight {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ∈ e338Sq) (hcard : S.card ≤ 4)
    (hmod : (∑ x ∈ S, x) % 8 = 0) :
    ∀ x ∈ S, 4 ∣ x := by
  have hLlen : S.toList.length ≤ 4 := by
    simpa [Finset.length_toList] using hcard
  have hLsum : S.toList.sum % 8 = 0 := by
    simpa [Finset.sum_toList] using hmod
  have hLmem : ∀ x ∈ S.toList, x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 4 := fun x hx =>
    e338Sq_mod_eight (hS x (Finset.mem_toList.mp hx))
  suffices h : ∀ x ∈ S.toList, 4 ∣ x from fun x hx => h x (Finset.mem_toList.mpr hx)
  generalize hL : S.toList = L at hLlen hLsum hLmem
  match L with
  | [] => intro x hx; cases hx
  | [x] =>
    have hx := hLmem x (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    omega
  | [x, y] =>
    have hx := hLmem x (by simp)
    have hy := hLmem y (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> omega
  | [x, y, z] =>
    have hx := hLmem x (by simp)
    have hy := hLmem y (by simp)
    have hz := hLmem z (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> omega
  | [x, y, z, w] =>
    have hx := hLmem x (by simp)
    have hy := hLmem y (by simp)
    have hz := hLmem z (by simp)
    have hw := hLmem w (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hLlen
    omega

private lemma e338Sq_not_four_distinct_two_mul_four_pow :
    ∀ (k : ℕ) (S : Finset ℕ),
      (∀ x ∈ S, x ∈ e338Sq) → S.card ≤ 4 → ∑ x ∈ S, x = 2 * 4 ^ k → False := by
  intro k
  induction k with
  | zero =>
    intro S hS _ hsum
    simp only [pow_zero, mul_one] at hsum
    have hsub : S ⊆ {0, 1} := by
      intro x hx
      have hle : x ≤ 2 := by
        calc
          x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
          _ = 2 := hsum
      obtain ⟨r, rfl⟩ := hS x hx
      have hr : r ≤ 1 := by nlinarith
      interval_cases r <;> simp
    have hsum_le : ∑ x ∈ S, x ≤ ∑ x ∈ ({0, 1} : Finset ℕ), x :=
      Finset.sum_le_sum_of_subset hsub
    simp at hsum_le
    omega
  | succ k ih =>
    intro S hS hcard hsum
    have hmod8 : (∑ x ∈ S, x) % 8 = 0 := by
      rw [hsum, pow_succ]
      omega
    have h4 : ∀ x ∈ S, 4 ∣ x := e338Sq_four_dvd_of_sum_mod_eight hS hcard hmod8
    let S' : Finset ℕ := S.image (· / 4)
    have hS'mem : ∀ y ∈ S', y ∈ e338Sq := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
      obtain ⟨r, rfl⟩ := hS x hxS
      have h4r : 4 ∣ r ^ 2 := h4 (r ^ 2) hxS
      have hr2 : 2 ∣ r := by
        by_contra hodd
        have hrmod : r % 2 = 1 := by omega
        have hsq : (r ^ 2) % 4 = 1 := by
          have : r = 2 * (r / 2) + 1 := by omega
          rw [this]
          ring_nf
          omega
        omega
      obtain ⟨q, rfl⟩ := hr2
      refine ⟨q, ?_⟩
      dsimp only
      have : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
      rw [this]
      omega
    have hS'card : S'.card ≤ 4 := le_trans Finset.card_image_le hcard
    have hinj : Set.InjOn (· / 4) (S : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      have h1 := h4 x₁ hx₁
      have h2 := h4 x₂ hx₂
      omega
    have hS'sum : ∑ y ∈ S', y = 2 * 4 ^ k := by
      have hsum_img : ∑ y ∈ S', y = ∑ x ∈ S, x / 4 := Finset.sum_image hinj
      have hmul : 4 * ∑ x ∈ S, x / 4 = ∑ x ∈ S, x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have := h4 x hx
        omega
      rw [hsum_img]
      rw [hsum, pow_succ] at hmul
      omega
    exact ih S' hS'mem hS'card hS'sum

private lemma e338Sq_max_sq_add_min_sq (x y : ℕ) :
    (max x y) ^ 2 + (min x y) ^ 2 = x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

private lemma e338Sq_sort4 (a₀ b₀ c₀ d₀ : ℕ) :
    ∃ a b c d : ℕ, d ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = a₀ ^ 2 + b₀ ^ 2 + c₀ ^ 2 + d₀ ^ 2 := by
  let a₁ := max a₀ b₀
  let b₁ := min a₀ b₀
  let c₁ := max c₀ d₀
  let d₁ := min c₀ d₀
  let a₂ := max a₁ c₁
  let c₂ := min a₁ c₁
  let b₂ := max b₁ d₁
  let d₂ := min b₁ d₁
  let b₃ := max b₂ c₂
  let c₃ := min b₂ c₂
  refine ⟨a₂, b₃, c₃, d₂, by omega, by omega, by omega, ?_⟩
  have e1 : a₁ ^ 2 + b₁ ^ 2 = a₀ ^ 2 + b₀ ^ 2 := e338Sq_max_sq_add_min_sq a₀ b₀
  have e2 : c₁ ^ 2 + d₁ ^ 2 = c₀ ^ 2 + d₀ ^ 2 := e338Sq_max_sq_add_min_sq c₀ d₀
  have e3 : a₂ ^ 2 + c₂ ^ 2 = a₁ ^ 2 + c₁ ^ 2 := e338Sq_max_sq_add_min_sq a₁ c₁
  have e4 : b₂ ^ 2 + d₂ ^ 2 = b₁ ^ 2 + d₁ ^ 2 := e338Sq_max_sq_add_min_sq b₁ d₁
  have e5 : b₃ ^ 2 + c₃ ^ 2 = b₂ ^ 2 + c₂ ^ 2 := e338Sq_max_sq_add_min_sq b₂ c₂
  linarith

private lemma e338Sq_of_list (L : List ℕ) (hnd : L.Nodup) (hlen : L.length ≤ 5) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Sq) ∧
      S.card ≤ 5 ∧ ∑ s ∈ S, s = (L.map (fun k => k ^ 2)).sum := by
  have hinj : Function.Injective (fun k : ℕ => k ^ 2) := by
    intro x y hxy
    nlinarith
  have hnd_map : (L.map (fun k => k ^ 2)).Nodup := hnd.map hinj
  refine ⟨(L.map (fun k => k ^ 2)).toFinset, ?_, ?_, ?_⟩
  · intro s hs
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨k, _, rfl⟩ := hs
    exact ⟨k, rfl⟩
  · calc
      (L.map (fun k => k ^ 2)).toFinset.card ≤ (L.map (fun k => k ^ 2)).length :=
        List.toFinset_card_le _
      _ = L.length := List.length_map _
      _ ≤ 5 := hlen
  · rw [List.sum_toFinset _ hnd_map]
    simp only [List.map_id']

private lemma e338Sq_rep1 (x : ℕ) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Sq) ∧ S.card ≤ 5 ∧ ∑ s ∈ S, s = x ^ 2 := by
  obtain ⟨S, h1, h2, h3⟩ := e338Sq_of_list [x] (by simp) (by simp)
  exact ⟨S, h1, h2, by simpa using h3⟩

private lemma e338Sq_rep2 {x₁ x₂ : ℕ} (h1 : x₂ < x₁) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Sq) ∧ S.card ≤ 5 ∧ ∑ s ∈ S, s = x₁ ^ 2 + x₂ ^ 2 := by
  have hnd : [x₁, x₂].Nodup := by simp; omega
  obtain ⟨S, h1, h2, h3⟩ := e338Sq_of_list [x₁, x₂] hnd (by simp)
  exact ⟨S, h1, h2, by simpa [add_assoc] using h3⟩

private lemma e338Sq_rep3 {x₁ x₂ x₃ : ℕ} (h1 : x₂ < x₁) (h2 : x₃ < x₂) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Sq) ∧ S.card ≤ 5 ∧
      ∑ s ∈ S, s = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
  have hnd : [x₁, x₂, x₃].Nodup := by
    simp
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  obtain ⟨S, h1, h2, h3⟩ := e338Sq_of_list [x₁, x₂, x₃] hnd (by simp)
  exact ⟨S, h1, h2, by simpa [add_assoc] using h3⟩

private lemma e338Sq_rep5 {x₁ x₂ x₃ x₄ x₅ : ℕ}
    (h1 : x₂ < x₁) (h2 : x₃ < x₂) (h3 : x₄ < x₃) (h4 : x₅ < x₄) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Sq) ∧ S.card ≤ 5 ∧
      ∑ s ∈ S, s = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 := by
  have hnd : [x₁, x₂, x₃, x₄, x₅].Nodup := by
    simp
    exact ⟨⟨by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  obtain ⟨S, h1, h2, h3⟩ := e338Sq_of_list [x₁, x₂, x₃, x₄, x₅] hnd (by simp)
  exact ⟨S, h1, h2, by simpa [add_assoc] using h3⟩

private lemma e338Sq_id_split {k x : ℕ} (hx : x ≤ 2 * k) :
    (2 * k + x) ^ 2 + (2 * k - x) ^ 2 + k ^ 2 = (3 * k) ^ 2 + 2 * x ^ 2 := by
  zify [hx]
  ring

private lemma e338Sq_id_pair {a c : ℕ} (hc : c ≤ a) :
    (a + c) ^ 2 + (a - c) ^ 2 = 2 * a ^ 2 + 2 * c ^ 2 := by
  zify [hc]
  ring

private lemma e338Sq_from_four {n k a b c d : ℕ}
    (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha_lt : a < k)
    (hsum_n : (3 * k) ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Sq) ∧ S.card ≤ 5 ∧ ∑ s ∈ S, s = n := by
  by_cases hab_cd : a = b ∧ c = d
  · rcases hab_cd with ⟨rfl, rfl⟩
    by_cases hac : a = c
    · subst hac
      by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨S, h1, h2, h3⟩ := e338Sq_rep1 (3 * k)
        exact ⟨S, h1, h2, by linarith⟩
      · obtain ⟨S, h1, h2, h3⟩ := e338Sq_rep2 (x₁ := 3 * k) (x₂ := 2 * a) (by omega)
        have : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
        exact ⟨S, h1, h2, by linarith⟩
    · by_cases hc0 : c = 0
      · subst hc0
        obtain ⟨S, h1, h2, h3⟩ :=
          e338Sq_rep3 (x₁ := 2 * k + a) (x₂ := 2 * k - a) (x₃ := k) (by omega) (by omega)
        have hid := e338Sq_id_split (k := k) (x := a) (by omega)
        exact ⟨S, h1, h2, by linarith⟩
      · obtain ⟨S, h1, h2, h3⟩ :=
          e338Sq_rep3 (x₁ := 3 * k) (x₂ := a + c) (x₃ := a - c) (by omega) (by omega)
        have hid := e338Sq_id_pair (a := a) (c := c) (by omega)
        exact ⟨S, h1, h2, by linarith⟩
  · by_cases hab : a = b
    · subst hab
      have hcd : c ≠ d := fun h => hab_cd ⟨rfl, h⟩
      obtain ⟨S, h1, h2, h3⟩ :=
        e338Sq_rep5 (x₁ := 2 * k + a) (x₂ := 2 * k - a) (x₃ := k) (x₄ := c) (x₅ := d)
          (by omega) (by omega) (by omega) (by omega)
      have hid := e338Sq_id_split (k := k) (x := a) (by omega)
      exact ⟨S, h1, h2, by linarith⟩
    · by_cases hbc : b = c
      · subst hbc
        by_cases hb0 : b = 0
        · subst hb0
          have hd0 : d = 0 := by omega
          subst hd0
          obtain ⟨S, h1, h2, h3⟩ := e338Sq_rep2 (x₁ := 3 * k) (x₂ := a) (by omega)
          exact ⟨S, h1, h2, by linarith⟩
        · obtain ⟨S, h1, h2, h3⟩ :=
            e338Sq_rep5 (x₁ := 2 * k + b) (x₂ := 2 * k - b) (x₃ := k) (x₄ := a) (x₅ := d)
              (by omega) (by omega) (by omega) (by omega)
          have hid := e338Sq_id_split (k := k) (x := b) (by omega)
          exact ⟨S, h1, h2, by linarith⟩
      · by_cases hcd : c = d
        · subst hcd
          by_cases hc0 : c = 0
          · subst hc0
            obtain ⟨S, h1, h2, h3⟩ :=
              e338Sq_rep3 (x₁ := 3 * k) (x₂ := a) (x₃ := b) (by omega) (by omega)
            exact ⟨S, h1, h2, by linarith⟩
          · obtain ⟨S, h1, h2, h3⟩ :=
              e338Sq_rep5 (x₁ := 2 * k + c) (x₂ := 2 * k - c) (x₃ := k) (x₄ := a) (x₅ := b)
                (by omega) (by omega) (by omega) (by omega)
            have hid := e338Sq_id_split (k := k) (x := c) (by omega)
            exact ⟨S, h1, h2, by linarith⟩
        · obtain ⟨S, h1, h2, h3⟩ :=
            e338Sq_rep5 (x₁ := 3 * k) (x₂ := a) (x₃ := b) (x₄ := c) (x₅ := d)
              (by omega) (by omega) (by omega) (by omega)
          exact ⟨S, h1, h2, by linarith⟩

private lemma e338Sq_rep_large {n : ℕ} (hn : 3249 ≤ n) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Sq) ∧ S.card ≤ 5 ∧ ∑ s ∈ S, s = n := by
  let s := Nat.sqrt n
  let k := s / 3
  have hs57 : 57 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hk19 : 19 ≤ k := by dsimp only [k]; omega
  have h3k_le : 3 * k ≤ s := by dsimp only [k]; omega
  have h3k_sq : (3 * k) ^ 2 ≤ n := by
    calc
      (3 * k) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h3k_le 2
      _ ≤ n := by simpa [sq, s] using Nat.sqrt_le n
  have hn_lt : n < (3 * k + 3) ^ 2 := by
    have hs_lt : s + 1 ≤ 3 * k + 3 := by dsimp only [k]; omega
    calc
      n < (s + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt n
      _ ≤ (3 * k + 3) ^ 2 := Nat.pow_le_pow_left hs_lt 2
  let m := n - (3 * k) ^ 2
  have hm_eq : (3 * k) ^ 2 + m = n := Nat.add_sub_of_le h3k_sq
  have hm_lt : m < k ^ 2 := by
    have hm1 : m < 18 * k + 9 := by nlinarith
    have hm2 : 18 * k + 9 ≤ k ^ 2 := by nlinarith
    omega
  obtain ⟨a₀, b₀, c₀, d₀, h4sq⟩ := Nat.sum_four_squares m
  obtain ⟨a, b, c, d, hdc, hcb, hba, hsort⟩ := e338Sq_sort4 a₀ b₀ c₀ d₀
  have hsum_n : (3 * k) ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by linarith
  have ha_lt : a < k := by
    have : a ^ 2 < k ^ 2 := by nlinarith
    nlinarith
  exact e338Sq_from_four hdc hcb hba ha_lt hsum_n

theorem erdos_338.variants.squares :
    basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k ^ 2) = 5 := by
  constructor
  · have hHas4 : HasOrder e338Sq 4 := by
      refine Filter.eventually_atTop.mpr ⟨0, fun m _ => ?_⟩
      obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares m
      refine ⟨(a ^ 2 ::ₘ b ^ 2 ::ₘ c ^ 2 ::ₘ d ^ 2 ::ₘ 0), ?_, by simp, ?_⟩
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨a, rfl⟩
        · exact ⟨b, rfl⟩
        · exact ⟨c, rfl⟩
        · exact ⟨d, rfl⟩
      · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
        linarith
    apply le_antisymm
    · exact iInf₂_le (4 : ℕ) hHas4
    · refine le_iInf₂ fun h hh => ?_
      change ((4 : ℕ) : ℕ∞) ≤ (h : ℕ∞)
      rw [Nat.cast_le]
      by_contra hlt
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hh
      let m := 8 * N + 7
      obtain ⟨S, hS, hcard, hsum⟩ := hN m (by dsimp only [m]; omega)
      have hne := e338Sq_not_sum_three_mod_eight S hS (by omega)
      rw [hsum] at hne
      dsimp only [m] at hne
      omega
  · have hHas5 : HasRestrictedOrder e338Sq 5 :=
      Filter.eventually_atTop.mpr ⟨3249, fun n hn => e338Sq_rep_large hn⟩
    apply le_antisymm
    · exact iInf₂_le (5 : ℕ) hHas5
    · refine le_iInf₂ fun t ht => ?_
      change ((5 : ℕ) : ℕ∞) ≤ (t : ℕ∞)
      rw [Nat.cast_le]
      by_contra hlt
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
      have hge : N ≤ 2 * 4 ^ N := by
        have hlt_pow : N < 4 ^ N := Nat.lt_pow_self (by decide : 1 < 4)
        omega
      obtain ⟨S, hS, hcard, hsum⟩ := hN (2 * 4 ^ N) hge
      exact e338Sq_not_four_distinct_two_mul_four_pow N S hS (by omega) hsum

end OpenProofs.Erdos338
