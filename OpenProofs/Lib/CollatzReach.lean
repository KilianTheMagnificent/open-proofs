import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Many numbers reach `1` under the Collatz map

A Crandall-type lower bound: at least `2 ^ d` of the numbers up to `22 ^ d` reach `1`.

Every odd `n` not divisible by `3` that reaches `1` has two odd predecessors
`c = (2 ^ j * n - 1) / 3` (so that `3 c + 1 = 2 ^ j * n`), again not divisible by `3`, with
`c ≤ 22 n`.  The exponent `j` is read off from `n` modulo `9`.  Since `n` is the odd part of
`3 c + 1`, the predecessors of distinct numbers are distinct, so the binary tree rooted at `1` has
`2 ^ d` distinct nodes at depth `d`, all at most `22 ^ d`.
-/

namespace OpenProofs.Lib.CollatzReach

open CollatzConjecture

/-- The exponent `j` of the two chosen predecessors of `n`, by the residue of `n` modulo `9`. -/
def crJ (b : Bool) (n : ℕ) : ℕ :=
  if n % 9 = 1 then (if b then 4 else 2)
  else if n % 9 = 4 then (if b then 6 else 2)
  else if n % 9 = 7 then (if b then 6 else 4)
  else if n % 9 = 2 then (if b then 3 else 1)
  else if n % 9 = 5 then (if b then 5 else 3)
  else (if b then 5 else 1)

/-- The chosen odd predecessor of `n`. -/
def crChild (b : Bool) (n : ℕ) : ℕ := (2 ^ crJ b n * n - 1) / 3

lemma crChild_spec (b : Bool) (n : ℕ) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    3 * crChild b n + 1 = 2 ^ crJ b n * n ∧ crChild b n % 2 = 1 ∧ crChild b n % 3 ≠ 0 ∧
      crChild b n ≤ 22 * n ∧ 1 ≤ crJ b n := by
  have h9 : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h9 with h | h | h | h | h | h <;> cases b <;> simp [crChild, crJ, h] <;> omega

lemma cr_reach_double (n : ℕ) (h : ∃ m, collatzStep^[m] n = 1) :
    ∃ m, collatzStep^[m] (2 * n) = 1 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have hstep : collatzStep (2 * n) = n := by
    rw [collatzStep, if_pos (even_two_mul n)]
    omega
  rw [hstep]
  exact hm

lemma cr_reach_pow (j n : ℕ) (h : ∃ m, collatzStep^[m] n = 1) :
    ∃ m, collatzStep^[m] (2 ^ j * n) = 1 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have e : 2 ^ (j + 1) * n = 2 * (2 ^ j * n) := by ring
    rw [e]
    exact cr_reach_double _ ih

lemma cr_reach_child (b : Bool) (n : ℕ) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0)
    (h : ∃ m, collatzStep^[m] n = 1) : ∃ m, collatzStep^[m] (crChild b n) = 1 := by
  obtain ⟨hs, hc2, -, -, -⟩ := crChild_spec b n hodd h3
  obtain ⟨m, hm⟩ := cr_reach_pow (crJ b n) n h
  refine ⟨m + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have hstep : collatzStep (crChild b n) = 2 ^ crJ b n * n := by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega), hs]
  rw [hstep]
  exact hm

lemma cr_two_adic_lt (j t n n' : ℕ) (hn : n % 2 = 1)
    (h : 2 ^ j * n = 2 ^ (j + (t + 1)) * n') : False := by
  rw [pow_add, mul_assoc] at h
  have h' : n = 2 ^ (t + 1) * n' := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have e : 2 ^ (t + 1) * n' = 2 * (2 ^ t * n') := by ring
  have heven : n % 2 = 0 := by rw [h', e, Nat.mul_mod_right]
  omega

/-- Uniqueness of the decomposition into a power of two and an odd number. -/
lemma cr_two_adic (j j' n n' : ℕ) (hn : n % 2 = 1) (hn' : n' % 2 = 1)
    (h : 2 ^ j * n = 2 ^ j' * n') : j = j' ∧ n = n' := by
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, j' = j + (t + 1) := ⟨j' - j - 1, by omega⟩
    exact cr_two_adic_lt j t n n' hn h
  · subst heq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, j = j' + (t + 1) := ⟨j - j' - 1, by omega⟩
    exact cr_two_adic_lt j' t n' n hn' h.symm

lemma cr_child_inj (b b' : Bool) (n n' : ℕ) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0)
    (hodd' : n' % 2 = 1) (h3' : n' % 3 ≠ 0) (h : crChild b n = crChild b' n') :
    b = b' ∧ n = n' := by
  obtain ⟨hs, -, -, -, -⟩ := crChild_spec b n hodd h3
  obtain ⟨hs', -, -, -, -⟩ := crChild_spec b' n' hodd' h3'
  rw [h] at hs
  obtain ⟨hj, hn⟩ := cr_two_adic _ _ n n' hodd hodd' (hs.symm.trans hs')
  subst hn
  refine ⟨?_, rfl⟩
  have h9 : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h9 with r | r | r | r | r | r <;> cases b <;> cases b' <;>
    first | rfl | (exfalso; simp [crJ, r] at hj)

/-- The node of the predecessor tree addressed by a binary word. -/
def crNode (w : List Bool) : ℕ := w.foldr crChild 1

lemma crNode_cons (b : Bool) (w : List Bool) : crNode (b :: w) = crChild b (crNode w) := rfl

lemma crNode_good (w : List Bool) :
    crNode w % 2 = 1 ∧ crNode w % 3 ≠ 0 ∧ crNode w ≤ 22 ^ w.length ∧
      ∃ m, collatzStep^[m] (crNode w) = 1 := by
  induction w with
  | nil => exact ⟨by decide, by decide, by simp [crNode], ⟨0, rfl⟩⟩
  | cons b w ih =>
    obtain ⟨h2, h3, hle, hr⟩ := ih
    obtain ⟨-, c2, c3, cle, -⟩ := crChild_spec b (crNode w) h2 h3
    rw [crNode_cons]
    refine ⟨c2, c3, ?_, cr_reach_child b _ h2 h3 hr⟩
    rw [List.length_cons, pow_succ]
    calc crChild b (crNode w) ≤ 22 * crNode w := cle
      _ ≤ 22 * 22 ^ w.length := Nat.mul_le_mul_left _ hle
      _ = 22 ^ w.length * 22 := by ring

lemma crNode_inj : ∀ w w' : List Bool, w.length = w'.length → crNode w = crNode w' →
    w = w' := by
  intro w
  induction w with
  | nil =>
    intro w' hl _
    cases w' with
    | nil => rfl
    | cons b' w' => simp at hl
  | cons b w ih =>
    intro w' hl h
    cases w' with
    | nil => simp at hl
    | cons b' w' =>
      obtain ⟨h2, h3, -, -⟩ := crNode_good w
      obtain ⟨h2', h3', -, -⟩ := crNode_good w'
      rw [crNode_cons, crNode_cons] at h
      obtain ⟨hb, hn⟩ := cr_child_inj b b' _ _ h2 h3 h2' h3' h
      rw [hb, ih w' (by simpa using hl) hn]

/-- At least `2 ^ d` of the numbers up to `22 ^ d` reach `1`. -/
theorem cr_many (d : ℕ) :
    2 ^ d ≤ {n : ℕ | n ≤ 22 ^ d ∧ ∃ m, collatzStep^[m] n = 1}.ncard := by
  have hinj : Function.Injective (fun f : Fin d → Bool => crNode (List.ofFn f)) := by
    intro f g h
    apply List.ofFn_injective
    exact crNode_inj _ _ (by simp) h
  have hcard : (Finset.univ.image (fun f : Fin d → Bool => crNode (List.ofFn f))).card =
      2 ^ d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp
  have hsub : (↑(Finset.univ.image (fun f : Fin d → Bool => crNode (List.ofFn f))) : Set ℕ) ⊆
      {n : ℕ | n ≤ 22 ^ d ∧ ∃ m, collatzStep^[m] n = 1} := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_image] at hn
    obtain ⟨f, -, rfl⟩ := hn
    obtain ⟨-, -, hle, hr⟩ := crNode_good (List.ofFn f)
    rw [List.length_ofFn] at hle
    exact ⟨hle, hr⟩
  have hfin : {n : ℕ | n ≤ 22 ^ d ∧ ∃ m, collatzStep^[m] n = 1}.Finite :=
    (Set.finite_Iic (22 ^ d)).subset (fun n hn => hn.1)
  calc 2 ^ d = (Finset.univ.image (fun f : Fin d → Bool => crNode (List.ofFn f))).card :=
        hcard.symm
    _ = (↑(Finset.univ.image (fun f : Fin d → Bool => crNode (List.ofFn f))) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ {n : ℕ | n ≤ 22 ^ d ∧ ∃ m, collatzStep^[m] n = 1}.ncard :=
        Set.ncard_le_ncard hsub hfin

end OpenProofs.Lib.CollatzReach
