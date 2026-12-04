import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# Stack-Based Resolution UNSAT Verifier for `Green14.W 3 r`

Non-recursive, kernel-decidable verifier for resolution refutations (and chunked derived-clause
proofs) of the 2-coloring van der Waerden problem `(3, r)` on `{1, ..., N}`. Uses only
`List.foldl`/`List.foldr` helpers declared inside `OpenProofs.Lib` to avoid external `match`
splitters, and combines with `W_three_gt_of_cert` to prove exact `Green14.W 3 r = N`.
-/

open Set

namespace OpenProofs.Lib

/-- A Boolean coloring `c : ℕ → Bool` (`false` = red / color `0`, `true` = blue / color `1`)
avoids red 3-APs and blue `r`-APs in `{1, ..., N}`. -/
def NoMonoAP3 (N r : ℕ) (c : ℕ → Bool) : Prop :=
  (∀ a d, 1 ≤ a → 1 ≤ d → a + 2 * d ≤ N →
    c a = true ∨ c (a + d) = true ∨ c (a + 2 * d) = true) ∧
  (∀ a d, 1 ≤ a → 1 ≤ d → a + (r - 1) * d ≤ N →
    ∃ i < r, c (a + i * d) = false)

/-- Clause satisfaction: at least one literal `(v, b)` in `cl` satisfies `c v = b`. -/
def clauseSat (c : ℕ → Bool) (cl : List (ℕ × Bool)) : Prop :=
  ∃ p ∈ cl, c p.1 = p.2

/-- Local filter via `List.foldr` (avoids `List.filter` match splitters). -/
def keepLits (p : ℕ × Bool → Bool) (l : List (ℕ × Bool)) : List (ℕ × Bool) :=
  l.foldr (fun x acc => if p x then x :: acc else acc) []

private lemma mem_keepLits (p : ℕ × Bool → Bool) (l : List (ℕ × Bool)) (x : ℕ × Bool) :
    x ∈ keepLits p l ↔ x ∈ l ∧ p x = true := by
  unfold keepLits
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a = true
    · rw [if_pos hpa]
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hmem, hpx⟩)
        · exact ⟨Or.inl rfl, hpa⟩
        · exact ⟨Or.inr hmem, hpx⟩
      · rintro ⟨rfl | hmem, hpx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hmem, hpx⟩
    · rw [if_neg hpa]
      simp only [List.mem_cons, ih]
      constructor
      · rintro ⟨hmem, hpx⟩
        exact ⟨Or.inr hmem, hpx⟩
      · rintro ⟨rfl | hmem, hpx⟩
        · exact absurd hpx hpa
        · exact ⟨hmem, hpx⟩

/-- Local membership check via `List.foldl`. -/
def hasLit (p : ℕ × Bool) (l : List (ℕ × Bool)) : Bool :=
  l.foldl (fun acc q => acc || (q.1 == p.1 && q.2 == p.2)) false

private lemma exists_mem_of_hasLit (p : ℕ × Bool) (l : List (ℕ × Bool))
    (h : hasLit p l = true) : ∃ q ∈ l, q = p := by
  unfold hasLit at h
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.foldl_cons, Bool.false_or] at h
    cases ha : (a.1 == p.1 && a.2 == p.2)
    · rw [ha] at h
      obtain ⟨q, hq, hqp⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem a hq, hqp⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at ha
      exact ⟨a, List.mem_cons_self .., Prod.ext ha.1 ha.2⟩

/-- Local indexed lookup via `List.foldl` (avoids `List.getElem?` match splitters). -/
def getAt? {α : Type*} (l : List α) (idx : ℕ) : Option α :=
  (l.foldl (fun (st : ℕ × Option α) x =>
    if st.1 == idx then (st.1 + 1, some x) else (st.1 + 1, st.2)) (0, none)).2

private lemma getAt?_foldl_mem {α : Type*} (l : List α) (idx : ℕ) :
    ∀ (k : ℕ) (acc : Option α) (x : α),
      (l.foldl (fun (st : ℕ × Option α) y =>
        if st.1 == idx then (st.1 + 1, some y) else (st.1 + 1, st.2)) (k, acc)).2 = some x →
      acc = some x ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc x h
    exact Or.inl h
  | cons a as ih =>
    intro k acc x h
    simp only [List.foldl_cons] at h
    by_cases hEq : (k == idx) = true
    · rw [if_pos hEq] at h
      rcases ih (k + 1) (some a) x h with heq | hmem
      · cases heq
        exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem a hmem)
    · rw [if_neg hEq] at h
      rcases ih (k + 1) acc x h with heq | hmem
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem a hmem)

private lemma mem_of_getAt?_eq_some {α : Type*} {l : List α} {idx : ℕ} {x : α}
    (h : getAt? l idx = some x) : x ∈ l := by
  rcases getAt?_foldl_mem l idx 0 none x h with hnone | hmem
  · cases hnone
  · exact hmem

/-- Resolve `c1` (dropping `(v, true)`) with `c2` (dropping `(v, false)`), deduplicating `c2`
against `c1`. -/
def resolveClause (v : ℕ) (c1 c2 : List (ℕ × Bool)) : List (ℕ × Bool) :=
  let l1 := keepLits (fun p => !(p.1 == v && p.2 == true)) c1
  let l2 := keepLits (fun p => !(p.1 == v && p.2 == false)) c2
  l1 ++ keepLits (fun p => !(hasLit p l1)) l2

lemma resolveClause_sound {c : ℕ → Bool} {v : ℕ} {c1 c2 : List (ℕ × Bool)}
    (h1 : clauseSat c c1) (h2 : clauseSat c c2) :
    clauseSat c (resolveClause v c1 c2) := by
  unfold resolveClause
  dsimp only
  cases hcv : c v
  · obtain ⟨p, hp, hcp⟩ := h1
    have hp1 : p ∈ keepLits (fun p => !(p.1 == v && p.2 == true)) c1 := by
      refine (mem_keepLits _ c1 p).mpr ⟨hp, ?_⟩
      cases hb : (p.1 == v && p.2 == true)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb
        rw [hb.1, hb.2, hcv] at hcp
        exact absurd hcp (by decide)
    exact ⟨p, List.mem_append_left _ hp1, hcp⟩
  · obtain ⟨p, hp, hcp⟩ := h2
    have hp2 : p ∈ keepLits (fun p => !(p.1 == v && p.2 == false)) c2 := by
      refine (mem_keepLits _ c2 p).mpr ⟨hp, ?_⟩
      cases hb : (p.1 == v && p.2 == false)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb
        rw [hb.1, hb.2, hcv] at hcp
        exact absurd hcp (by decide)
    cases hdup : hasLit p (keepLits (fun p => !(p.1 == v && p.2 == true)) c1)
    · refine ⟨p, List.mem_append_right _ ((mem_keepLits _ _ p).mpr ⟨hp2, ?_⟩), hcp⟩
      rw [hdup]; rfl
    · obtain ⟨q, hq, rfl⟩ := exists_mem_of_hasLit p _ hdup
      exact ⟨q, List.mem_append_left _ hq, hcp⟩

/-- One stack-resolution step:
- `(0, a, d)`: push red 3-AP clause `[(a, true), (a+d, true), (a+2*d, true)]`
- `(1, a, d)`: push blue `r`-AP clause `[(a, false), ..., (a+(r-1)*d, false)]`
- `(2, v, _)`: pop `c1` (`+v`) and `c2` (`-v`), push `resolveClause v c1 c2`
- `(3, idx, _)`: push `extra[idx]` (previously verified derived clause) -/
def stepResOp (N r : ℕ) (extra : List (List (ℕ × Bool)))
    (st : Option (List (List (ℕ × Bool)))) (op : ℕ × ℕ × ℕ) :
    Option (List (List (ℕ × Bool))) :=
  match st with
  | none => none
  | some stk =>
    let tag := op.1
    let a := op.2.1
    let d := op.2.2
    if tag = 0 then
      if decide (1 ≤ a) && decide (1 ≤ d) && decide (a + 2 * d ≤ N) then
        some ([(a, true), (a + d, true), (a + 2 * d, true)] :: stk)
      else none
    else if tag = 1 then
      if decide (1 ≤ a) && decide (1 ≤ d) && decide (1 ≤ r) && decide (a + (r - 1) * d ≤ N) then
        some (((List.range r).map (fun i => (a + i * d, false))) :: stk)
      else none
    else if tag = 2 then
      match stk with
      | c1 :: c2 :: rest => some (resolveClause a c1 c2 :: rest)
      | _ => none
    else if tag = 3 then
      match getAt? extra a with
      | some cl => some (cl :: stk)
      | none => none
    else none

private lemma stepResOp_none (N r : ℕ) (extra : List (List (ℕ × Bool)))
    (ops : List (ℕ × ℕ × ℕ)) :
    ops.foldl (stepResOp N r extra) none = none := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => exact ih

private lemma stepResOp_sound {N r : ℕ} {c : ℕ → Bool} (hc : NoMonoAP3 N r c)
    {extra : List (List (ℕ × Bool))} (hextra : ∀ cl ∈ extra, clauseSat c cl)
    {stk stk' : List (List (ℕ × Bool))} (hstk : ∀ cl ∈ stk, clauseSat c cl)
    {op : ℕ × ℕ × ℕ} (hstep : stepResOp N r extra (some stk) op = some stk') :
    ∀ cl ∈ stk', clauseSat c cl := by
  unfold stepResOp at hstep
  dsimp only at hstep
  by_cases h0 : op.1 = 0
  · rw [if_pos h0] at hstep
    by_cases hcond0 : (decide (1 ≤ op.2.1) && decide (1 ≤ op.2.2) && decide (op.2.1 + 2 * op.2.2 ≤ N)) = true
    · rw [if_pos hcond0] at hstep
      cases hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond0
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hmem
      · rcases hc.1 op.2.1 op.2.2 hcond0.1.1 hcond0.1.2 hcond0.2 with ha0 | ha1 | ha2
        · exact ⟨(op.2.1, true), by simp, ha0⟩
        · exact ⟨(op.2.1 + op.2.2, true), by simp, ha1⟩
        · exact ⟨(op.2.1 + 2 * op.2.2, true), by simp, ha2⟩
      · exact hstk cl hmem
    · rw [if_neg hcond0] at hstep; cases hstep
  · rw [if_neg h0] at hstep
    by_cases h1 : op.1 = 1
    · rw [if_pos h1] at hstep
      by_cases hcond1 : (decide (1 ≤ op.2.1) && decide (1 ≤ op.2.2) && decide (1 ≤ r) &&
          decide (op.2.1 + (r - 1) * op.2.2 ≤ N)) = true
      · rw [if_pos hcond1] at hstep
        cases hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
        intro cl hcl
        rcases List.mem_cons.mp hcl with rfl | hmem
        · obtain ⟨i, hi, hci⟩ := hc.2 op.2.1 op.2.2 hcond1.1.1.1 hcond1.1.1.2 hcond1.2
          exact ⟨(op.2.1 + i * op.2.2, false),
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hci⟩
        · exact hstk cl hmem
      · rw [if_neg hcond1] at hstep; cases hstep
    · rw [if_neg h1] at hstep
      by_cases h2 : op.1 = 2
      · rw [if_pos h2] at hstep
        cases stk with
        | nil => cases hstep
        | cons c1 rest1 =>
          cases rest1 with
          | nil => cases hstep
          | cons c2 rest =>
            cases hstep
            intro cl hcl
            rcases List.mem_cons.mp hcl with rfl | hmem
            · exact resolveClause_sound (hstk c1 (by simp)) (hstk c2 (by simp))
            · exact hstk cl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      · rw [if_neg h2] at hstep
        by_cases h3 : op.1 = 3
        · rw [if_pos h3] at hstep
          cases hget : getAt? extra op.2.1 with
          | none => rw [hget] at hstep; cases hstep
          | some cl0 =>
            rw [hget] at hstep
            cases hstep
            intro cl hcl
            rcases List.mem_cons.mp hcl with rfl | hmem
            · exact hextra cl (mem_of_getAt?_eq_some hget)
            · exact hstk cl hmem
        · rw [if_neg h3] at hstep; cases hstep

private lemma foldl_stepResOp_sound {N r : ℕ} {c : ℕ → Bool} (hc : NoMonoAP3 N r c)
    {extra : List (List (ℕ × Bool))} (hextra : ∀ cl ∈ extra, clauseSat c cl)
    (ops : List (ℕ × ℕ × ℕ)) :
    ∀ (stk stk' : List (List (ℕ × Bool))),
      (∀ cl ∈ stk, clauseSat c cl) →
      ops.foldl (stepResOp N r extra) (some stk) = some stk' →
      ∀ cl ∈ stk', clauseSat c cl := by
  induction ops with
  | nil =>
    intro stk stk' hstk hfold
    cases hfold
    exact hstk
  | cons op rest ih =>
    intro stk stk' hstk hfold
    simp only [List.foldl_cons] at hfold
    cases hstep : stepResOp N r extra (some stk) op with
    | none =>
      rw [hstep, stepResOp_none] at hfold
      cases hfold
    | some stk1 =>
      rw [hstep] at hfold
      exact ih stk1 stk' (stepResOp_sound hc hextra hstk hstep) hfold

/-- Verify that `ops` derives `target` on an empty initial stack using initial AP clauses and `extra`. -/
def checkResDerives (N r : ℕ) (extra : List (List (ℕ × Bool)))
    (ops : List (ℕ × ℕ × ℕ)) (target : List (ℕ × Bool)) : Bool :=
  match ops.foldl (stepResOp N r extra) (some []) with
  | some [cl] => decide (cl = target)
  | _ => false

theorem clauseSat_of_checkResDerives {N r : ℕ} {c : ℕ → Bool} (hc : NoMonoAP3 N r c)
    {extra : List (List (ℕ × Bool))} (hextra : ∀ cl ∈ extra, clauseSat c cl)
    {ops : List (ℕ × ℕ × ℕ)} {target : List (ℕ × Bool)}
    (hok : checkResDerives N r extra ops target = true) :
    clauseSat c target := by
  unfold checkResDerives at hok
  cases hfold : ops.foldl (stepResOp N r extra) (some []) with
  | none => rw [hfold] at hok; cases hok
  | some stk =>
    rw [hfold] at hok
    cases stk with
    | nil => cases hok
    | cons cl rest =>
      cases rest with
      | nil =>
        have hcl_eq : cl = target := of_decide_eq_true hok
        subst hcl_eq
        exact foldl_stepResOp_sound hc hextra ops [] [cl] (by simp) hfold cl (by simp)
      | cons _ _ => cases hok

theorem not_noMonoAP3_of_checkResDerives {N r : ℕ} {c : ℕ → Bool}
    {extra : List (List (ℕ × Bool))}
    (hextra : NoMonoAP3 N r c → ∀ cl ∈ extra, clauseSat c cl)
    {ops : List (ℕ × ℕ × ℕ)}
    (hok : checkResDerives N r extra ops [] = true) :
    ¬ NoMonoAP3 N r c := by
  intro hc
  obtain ⟨_, hp, _⟩ := clauseSat_of_checkResDerives hc (hextra hc) hok
  simp at hp

theorem mem_mixedMonoAPGuaranteeSet_of_noMonoAP3_false {N r : ℕ} (hr : 1 ≤ r)
    (hunsat : ∀ c : ℕ → Bool, ¬ NoMonoAP3 N r c) :
    N ∈ Green14.mixedMonoAPGuaranteeSet 3 r := by
  intro coloring
  let c : ℕ → Bool := fun x =>
    if h : x ∈ Icc 1 N then decide (coloring ⟨x, h⟩ = 1) else false
  have buildAP : ∀ (m a d : ℕ), 1 ≤ d → 1 ≤ a → a + (m - 1) * d ≤ N →
      ∀ (col : Fin 2),
        (∀ i < m, ∀ hmem : a + i * d ∈ Icc 1 N, coloring ⟨a + i * d, hmem⟩ = col) →
        ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s} : Set ℕ).IsAPOfLength m ∧
          ∀ x ∈ s, coloring x = col := by
    intro m a d hd ha hlast col hcol
    let mkEl : (i : ℕ) → i < m → Icc 1 N := fun i hi =>
      ⟨a + i * d, ⟨by omega, by
        have : i * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega⟩⟩
    let s : Finset (Icc 1 N) :=
      (Finset.range m).attach.image (fun x => mkEl x.1 (Finset.mem_range.mp x.2))
    let T : Finset ℕ := (Finset.range m).image (fun i => a + i * d)
    have hset : ({(s' : ℕ) | s' ∈ s} : Set ℕ) = (T : Set ℕ) := by
      ext x
      constructor
      · rintro ⟨s', hs', rfl⟩
        obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hs'
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        refine ⟨mkEl i (Finset.mem_range.mp hi), ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      dsimp only at hij
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)
    have hTcard : T.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    refine ⟨s, ⟨a, d, ?_, ?_⟩, ?_⟩
    · haveI : Finite (T : Set ℕ) := T.finite_toSet.to_subtype
      rw [hset, ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, Set.ncard_coe_finset, hTcard]
    · rw [hset]
      ext x
      simp only [Finset.mem_coe, T, Finset.mem_image, Finset.mem_range, Set.mem_setOf_eq,
        Nat.cast_lt, smul_eq_mul, exists_prop]
    · intro x hx
      obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hx
      exact hcol i (Finset.mem_range.mp hi) _
  have hnot := hunsat c
  unfold NoMonoAP3 at hnot
  rw [not_and_or] at hnot
  rcases hnot with hred | hblue
  · push_neg at hred
    obtain ⟨a, d, ha, hd, hle, h0, h1, h2⟩ := hred
    left
    refine buildAP 3 a d hd ha (by omega) 0 fun i hi hmem => ?_
    have hci : c (a + i * d) ≠ true := by
      interval_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
    dsimp only [c] at hci
    rw [dif_pos hmem] at hci
    have hne1 : coloring ⟨a + i * d, hmem⟩ ≠ 1 := by
      intro heq
      exact hci (by simp [heq])
    have hv := (coloring ⟨a + i * d, hmem⟩).isLt
    have hne1' : (coloring ⟨a + i * d, hmem⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
    apply Fin.ext
    show (coloring ⟨a + i * d, hmem⟩).val = 0
    omega
  · push_neg at hblue
    obtain ⟨a, d, ha, hd, hle, hall⟩ := hblue
    right
    refine buildAP r a d hd ha hle 1 fun i hi hmem => ?_
    have hci : c (a + i * d) ≠ false := hall i hi
    dsimp only [c] at hci
    rw [dif_pos hmem] at hci
    have hdec : decide (coloring ⟨a + i * d, hmem⟩ = 1) = true := by
      cases h : decide (coloring ⟨a + i * d, hmem⟩ = 1)
      · exact absurd h hci
      · rfl
    exact of_decide_eq_true hdec

/-- Combine a lower-bound certificate for `N - 1` and an UNSAT proof for `N` to get `W 3 r = N`. -/
theorem W_three_eq_of_certs {N r : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {red : List ℕ} (hlo : validVdW3Cert (N - 1) r red = true)
    (hhi : ∀ c : ℕ → Bool, ¬ NoMonoAP3 N r c) :
    Green14.W 3 r = N := by
  have hgt : N - 1 < Green14.W 3 r := W_three_gt_of_cert hlo
  have hle : Green14.W 3 r ≤ N :=
    Nat.sInf_le (mem_mixedMonoAPGuaranteeSet_of_noMonoAP3_false hr hhi)
  omega

end OpenProofs.Lib
