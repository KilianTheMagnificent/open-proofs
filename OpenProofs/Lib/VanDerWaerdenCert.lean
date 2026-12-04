import FormalConjectures.GreensOpenProblems.«14»

/-!
# Reusable van der Waerden lower-bound certificate library (`Green14`)

Provides:
1. A self-contained proof of van der Waerden's theorem (colour-focusing induction), yielding
   `mixedMonoAPGuaranteeSet_nonempty (k r : ℕ) : (Green14.mixedMonoAPGuaranteeSet k r).Nonempty`.
2. A fast kernel-decidable verifier `validVdW3Cert (N r : ℕ) (red : List ℕ) : Bool` built purely
   from non-recursive standard combinators (`List.foldl`, `List.all`, `List.tails`, `List.range`,
   `List.dropWhile`) checking:
   - `2 ≤ r`
   - `red` is strictly increasing
   - `red` contains no 3-term arithmetic progression (two-pointer sweep over midpoints)
   - every residue class modulo `d` (`1 ≤ d ≤ (N - 1) / (r - 1)`) has no `r` consecutive elements
     of `{1, ..., N} \ red`
3. Soundness theorem `W_three_gt_of_cert : validVdW3Cert N r red = true → N < Green14.W 3 r`.
-/

open Set
open Green14

namespace OpenProofs.Lib

/- ### Part 1: Self-contained van der Waerden theorem -/

private def HasMonoAP {κ : Type} (χ : ℕ → κ) (l N : ℕ) : Prop :=
  ∃ a d, 0 < d ∧ a + (l - 1) * d < N ∧ ∃ col, ∀ i < l, χ (a + i * d) = col

private def HasFan {κ : Type} (χ : ℕ → κ) (l m N : ℕ) : Prop :=
  ∃ f < N, ∃ cols : Fin m → κ, Function.Injective cols ∧ ∃ ds : Fin m → ℕ,
    ∀ j : Fin m, 0 < ds j ∧ (l - 1) * ds j ≤ f ∧
      ∀ t, 1 ≤ t → t < l → χ (f - t * ds j) = cols j

private lemma vdw_two (κ : Type) [Fintype κ] [DecidableEq κ] :
    ∃ N, ∀ χ : ℕ → κ, HasMonoAP χ 2 N := by
  refine ⟨Fintype.card κ + 1, fun χ => ?_⟩
  have hcard : Fintype.card κ < Fintype.card (Fin (Fintype.card κ + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (Fintype.card κ + 1) => χ x.val) hcard
  have hvalne : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hvalne with hlt | hgt
  · refine ⟨i.val, j.val - i.val, by omega, by omega, χ i.val, fun t ht => ?_⟩
    interval_cases t
    · simp
    · have h1 : i.val + 1 * (j.val - i.val) = j.val := by omega
      rw [h1]
      exact heq.symm
  · refine ⟨j.val, i.val - j.val, by omega, by omega, χ j.val, fun t ht => ?_⟩
    interval_cases t
    · simp
    · have h1 : j.val + 1 * (i.val - j.val) = i.val := by omega
      rw [h1]
      exact heq

private lemma vdw_fan_step {l : ℕ} (hl : 3 ≤ l)
    (hl_prev : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'], ∃ K, ∀ Ψ : ℕ → κ', HasMonoAP Ψ (l - 1) K)
    (κ : Type) [Fintype κ] [DecidableEq κ] :
    ∀ m : ℕ, ∃ N, ∀ χ : ℕ → κ, HasMonoAP χ l N ∨ HasFan χ l m N := by
  intro m
  induction m with
  | zero =>
    exact ⟨1, fun _ => Or.inr ⟨0, by omega, Fin.elim0, fun i => i.elim0, Fin.elim0, fun j => j.elim0⟩⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨K, hK⟩ := hl_prev (Fin M → κ)
    refine ⟨2 * M * K, fun χ => ?_⟩
    let Ψ : ℕ → (Fin M → κ) := fun b x => χ (b * M + x.val)
    obtain ⟨b₀, D, hD, hb, Bcol, hB⟩ := hK Ψ
    have hDlt : D < K := by
      have h1 : 1 * D ≤ (l - 1 - 1) * D := Nat.mul_le_mul_right D (by omega)
      omega
    have hbK : b₀ < K := by omega
    have hb_ext : b₀ + (l - 1) * D < 2 * K := by
      have hmul : (l - 1) * D = (l - 1 - 1) * D + D := by
        have h1 : l - 1 = (l - 1 - 1) + 1 := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mul, one_mul]
      omega
    rcases hM (fun x => χ (b₀ * M + x)) with ⟨a, d, hd, ha, col, hcol⟩ | ⟨x₀, hx₀, cols, hcols_inj, ds, hds⟩
    · refine Or.inl ⟨b₀ * M + a, d, hd, ?_, col, fun i hi => by simpa [Nat.add_assoc] using hcol i hi⟩
      have : (b₀ + 1) * M ≤ 2 * M * K := by nlinarith
      nlinarith
    · have hMpos : 0 < M := by omega
      let cnew : κ := χ (b₀ * M + x₀)
      by_cases hex : ∃ j : Fin m, cols j = cnew
      · obtain ⟨j, hj⟩ := hex
        have hdj := (hds j).1
        have hfx := (hds j).2.1
        refine Or.inl ⟨b₀ * M + (x₀ - (l - 1) * ds j), ds j, hdj, ?_, cols j, fun i hi => ?_⟩
        · have : (b₀ + 1) * M ≤ 2 * M * K := by nlinarith
          have : b₀ * M + (x₀ - (l - 1) * ds j) + (l - 1) * ds j = b₀ * M + x₀ := by omega
          nlinarith
        · by_cases hil : i = l - 1
          · rw [hil]
            have : b₀ * M + (x₀ - (l - 1) * ds j) + (l - 1) * ds j = b₀ * M + x₀ := by omega
            rw [this]
            exact hj.symm
          · let t := l - 1 - i
            have ht1 : 1 ≤ t := by omega
            have htl : t < l := by omega
            have hidx : b₀ * M + (x₀ - (l - 1) * ds j) + i * ds j = b₀ * M + (x₀ - t * ds j) := by
              have hmul : (l - 1) * ds j = t * ds j + i * ds j := by
                rw [← Nat.add_mul, show t + i = l - 1 by omega]
              omega
            rw [hidx]
            exact (hds j).2.2 t ht1 htl
      · push_neg at hex
        let F : ℕ := (b₀ + (l - 1) * D) * M + x₀
        have hF : F < 2 * M * K := by
          have h1 : (b₀ + (l - 1) * D + 1) * M ≤ (2 * K) * M :=
            Nat.mul_le_mul_right M (by omega)
          have h2 : (b₀ + (l - 1) * D + 1) * M = (b₀ + (l - 1) * D) * M + M := by ring
          have h3 : (2 * K) * M = 2 * M * K := by ring
          dsimp [F]
          omega
        have hblock : ∀ r < l - 1, ∀ y : Fin M, χ ((b₀ + r * D) * M + y.val) = χ (b₀ * M + y.val) := by
          intro r hr y
          have h1 := congr_fun (hB r hr) y
          have h0 := congr_fun (hB 0 (by omega)) y
          simpa [Ψ] using h1.trans h0.symm
        let cols' : Fin (m + 1) → κ := Fin.snoc cols cnew
        let ds' : Fin (m + 1) → ℕ := Fin.snoc (fun j => D * M + ds j) (D * M)
        have hcols'_inj : Function.Injective cols' := by
          intro i₁
          refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
          · intro i₂
            refine Fin.lastCases (fun _ => rfl) (fun j₂ h => ?_) i₂
            simp only [cols', Fin.snoc_last, Fin.snoc_castSucc] at h
            exact (hex j₂ h.symm).elim
          · intro i₂
            refine Fin.lastCases (fun h => ?_) (fun j₂ h => ?_) i₂
            · simp only [cols', Fin.snoc_last, Fin.snoc_castSucc] at h
              exact (hex j₁ h).elim
            · simp only [cols', Fin.snoc_castSucc] at h
              exact congr_arg Fin.castSucc (hcols_inj h)
        refine Or.inr ⟨F, hF, cols', hcols'_inj, ds', fun j => ?_⟩
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [cols', ds', Fin.snoc_last]
          refine ⟨Nat.mul_pos hD hMpos, ?_, fun t ht1 htl => ?_⟩
          · have : (l - 1) * (D * M) = ((l - 1) * D) * M := by ring
            have : ((l - 1) * D) * M ≤ (b₀ + (l - 1) * D) * M := Nat.mul_le_mul_right M (by omega)
            omega
          · have hsub : F - t * (D * M) = (b₀ + (l - 1 - t) * D) * M + x₀ := by
              have h1 : (l - 1) * D = (l - 1 - t) * D + t * D := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have h2 : F = (b₀ + (l - 1 - t) * D) * M + x₀ + t * (D * M) := by
                dsimp [F]; rw [h1]; ring
              omega
            rw [hsub, hblock (l - 1 - t) (by omega) ⟨x₀, hx₀⟩]
        · simp only [cols', ds', Fin.snoc_castSucc]
          have hdi := (hds i).1
          have hfi := (hds i).2.1
          refine ⟨by positivity, ?_, fun t ht1 htl => ?_⟩
          · have h1 : (l - 1) * (D * M + ds i) = ((l - 1) * D) * M + (l - 1) * ds i := by ring
            have h2 : ((l - 1) * D) * M ≤ (b₀ + (l - 1) * D) * M := Nat.mul_le_mul_right M (by omega)
            omega
          · have htx : t * ds i ≤ x₀ :=
              (Nat.mul_le_mul_right (ds i) (by omega : t ≤ l - 1)).trans hfi
            have hsub : F - t * (D * M + ds i) = (b₀ + (l - 1 - t) * D) * M + (x₀ - t * ds i) := by
              have h1 : (l - 1) * D = (l - 1 - t) * D + t * D := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have hx : x₀ = (x₀ - t * ds i) + t * ds i := (Nat.sub_add_cancel htx).symm
              have h2 : F = (b₀ + (l - 1 - t) * D) * M + (x₀ - t * ds i) + t * (D * M + ds i) := by
                dsimp [F]; rw [h1]; conv_lhs => rw [hx]
                ring
              omega
            rw [hsub, hblock (l - 1 - t) (by omega) ⟨x₀ - t * ds i, by omega⟩]
            exact (hds i).2.2 t ht1 htl

private theorem vdw_exists :
    ∀ l : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∃ N, ∀ χ : ℕ → κ, HasMonoAP χ l N := by
  intro l
  induction l with
  | zero =>
    intro κ _ _
    exact ⟨1, fun χ => ⟨0, 1, by omega, by simp, χ 0, fun i hi => by omega⟩⟩
  | succ l ih =>
    intro κ _ _
    rcases lt_or_ge l 2 with hl2 | hl2
    · interval_cases l
      · exact ⟨1, fun χ => ⟨0, 1, by omega, by simp, χ 0, fun i hi => by
          have : i = 0 := by omega
          subst this; simp⟩⟩
      · exact vdw_two κ
    · have hl3 : 3 ≤ l + 1 := by omega
      have hih : ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'],
          ∃ K, ∀ Ψ : ℕ → κ', HasMonoAP Ψ (l + 1 - 1) K := by
        simpa using ih
      obtain ⟨N, hN⟩ := vdw_fan_step hl3 hih κ (Fintype.card κ)
      refine ⟨N, fun χ => ?_⟩
      rcases hN χ with hAP | ⟨f, hf, cols, hcols_inj, ds, hds⟩
      · exact hAP
      · have hbij : Function.Bijective cols :=
          (Fintype.bijective_iff_injective_and_card cols).mpr ⟨hcols_inj, Fintype.card_fin _⟩
        obtain ⟨j, hj⟩ := hbij.2 (χ f)
        have hdj := (hds j).1
        have hfj := (hds j).2.1
        refine ⟨f - (l + 1 - 1) * ds j, ds j, hdj, by omega, cols j, fun i hi => ?_⟩
        by_cases hil : i = l
        · rw [hil]
          have hsub : f - (l + 1 - 1) * ds j + l * ds j = f := by
            have : l + 1 - 1 = l := by omega
            rw [this] at hfj ⊢
            omega
          rw [hsub, hj]
        · let t := l - i
          have hidx : f - (l + 1 - 1) * ds j + i * ds j = f - t * ds j := by
            have hmul : (l + 1 - 1) * ds j = t * ds j + i * ds j := by
              rw [← Nat.add_mul, show t + i = l + 1 - 1 by omega]
            omega
          rw [hidx]
          exact (hds j).2.2 t (by omega) (by omega)

/-- Van der Waerden's theorem: `mixedMonoAPGuaranteeSet k r` is nonempty for all `k, r`. -/
theorem mixedMonoAPGuaranteeSet_nonempty (k r : ℕ) :
    (Green14.mixedMonoAPGuaranteeSet k r).Nonempty := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, fun _ => Or.inl ⟨∅, ?_, fun _ hx => by simp at hx⟩⟩
    have hset : ({(s' : ℕ) | s' ∈ (∅ : Finset (Icc 1 0))} : Set ℕ) = ∅ := by ext; simp
    rw [hset]
    exact Set.IsAPOfLength.zero.mpr rfl
  by_cases hr : r = 0
  · subst hr
    refine ⟨0, fun _ => Or.inr ⟨∅, ?_, fun _ hx => by simp at hx⟩⟩
    have hset : ({(s' : ℕ) | s' ∈ (∅ : Finset (Icc 1 0))} : Set ℕ) = ∅ := by ext; simp
    rw [hset]
    exact Set.IsAPOfLength.zero.mpr rfl
  let l := max k r
  obtain ⟨N, hN⟩ := vdw_exists l (Fin 2)
  refine ⟨N, fun coloring => ?_⟩
  let χ : ℕ → Fin 2 := fun i =>
    if h : i + 1 ∈ Icc 1 N then coloring ⟨i + 1, h⟩ else 0
  obtain ⟨a, d, hd, ha, col, hcol⟩ := hN χ
  have hbuild : ∀ (m : ℕ), m ≤ l →
      ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s} : Set ℕ).IsAPOfLength m ∧
        ∀ x ∈ s, coloring x = col := by
    intro m hm
    let mkEl : (i : ℕ) → i < m → Icc 1 N := fun i hi =>
      ⟨(a + 1) + i * d, ⟨by omega, by
        have : i * d ≤ (l - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega⟩⟩
    let s : Finset (Icc 1 N) :=
      (Finset.range m).attach.image (fun x => mkEl x.1 (Finset.mem_range.mp x.2))
    let T : Finset ℕ := (Finset.range m).image (fun i => (a + 1) + i * d)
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
    have hinj : Function.Injective (fun i : ℕ => (a + 1) + i * d) := by
      intro i j hij
      dsimp only at hij
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have hTcard : T.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    refine ⟨s, ⟨a + 1, d, ?_, ?_⟩, ?_⟩
    · haveI : Finite (T : Set ℕ) := T.finite_toSet.to_subtype
      rw [hset, ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, Set.ncard_coe_finset, hTcard]
    · rw [hset]
      ext x
      simp only [Finset.mem_coe, T, Finset.mem_image, Finset.mem_range, Set.mem_setOf_eq,
        Nat.cast_lt, smul_eq_mul, exists_prop]
    · intro x hx
      obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i < m := Finset.mem_range.mp hi
      have hmem : (a + i * d) + 1 ∈ Icc 1 N := by
        have : i * d ≤ (l - 1) * d := Nat.mul_le_mul_right d (by omega)
        exact ⟨by omega, by omega⟩
      have hχ := hcol i (by omega)
      simp only [χ, dif_pos hmem] at hχ
      have hsubeq : mkEl i hi' = ⟨(a + i * d) + 1, hmem⟩ := by
        apply Subtype.ext
        dsimp [mkEl]
        omega
      rw [hsubeq]
      exact hχ
  fin_cases col
  · exact Or.inl (hbuild k (le_max_left k r))
  · exact Or.inr (hbuild r (le_max_right k r))

/- ### Part 2: Non-recursive kernel-decidable certificate verifier for `W 3 r > N` -/

/-- Check that a list of positive natural numbers is strictly increasing. -/
def isStrictlySorted (red : List ℕ) : Bool :=
  (red.foldl (fun (acc : Bool × ℕ) x => (acc.1 && decide (acc.2 < x), x)) (true, 0)).1

private lemma isStrictlySorted_false (l : List ℕ) (prev : ℕ) :
    (l.foldl (fun (acc : Bool × ℕ) x => (acc.1 && decide (acc.2 < x), x)) (false, prev)).1 = false := by
  induction l generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_and]
    exact ih x

private lemma isStrictlySorted_fold_sound (l : List ℕ) (prev : ℕ)
    (h : (l.foldl (fun (acc : Bool × ℕ) x => (acc.1 && decide (acc.2 < x), x)) (true, prev)).1 = true) :
    (∀ x ∈ l, prev < x) ∧ l.Pairwise (· < ·) := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.true_and] at h
    cases hlt : decide (prev < x)
    · rw [hlt, isStrictlySorted_false] at h
      exact absurd h (by decide)
    · rw [hlt] at h
      have hpx : prev < x := of_decide_eq_true hlt
      obtain ⟨hxs_gt, hxs_pw⟩ := ih x h
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨hxs_gt, hxs_pw⟩⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hpx
      · exact lt_trans hpx (hxs_gt y hy')

private lemma dropWhile_spec (p : ℕ → Bool) (l : List ℕ) :
    (∀ x ∈ l, x ∉ l.dropWhile p → p x = true) ∧
    (∀ x ∈ l.dropWhile p, x ∈ l) ∧
    (l.Pairwise (· > ·) → (l.dropWhile p).Pairwise (· > ·)) ∧
    (∀ a rest, l.dropWhile p = a :: rest → p a = false) := by
  induction l with
  | nil =>
    rw [List.dropWhile_nil]
    exact ⟨fun _ hx => (List.not_mem_nil hx).elim, fun _ hx => hx, fun h => h,
      fun _ _ h => by cases h⟩
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    cases hpx : p x
    · change (∀ y ∈ x :: xs, y ∉ (if false = true then xs.dropWhile p else x :: xs) → p y = true) ∧
        (∀ y ∈ (if false = true then xs.dropWhile p else x :: xs), y ∈ x :: xs) ∧
        ((x :: xs).Pairwise (· > ·) → (if false = true then xs.dropWhile p else x :: xs).Pairwise (· > ·)) ∧
        (∀ a rest, (if false = true then xs.dropWhile p else x :: xs) = a :: rest → p a = false)
      rw [if_neg Bool.false_ne_true]
      refine ⟨fun y hy hnot => absurd hy hnot, fun y hy => hy, fun h => h,
        fun a rest h => by cases h; exact hpx⟩
    · change (∀ y ∈ x :: xs, y ∉ (if true = true then xs.dropWhile p else x :: xs) → p y = true) ∧
        (∀ y ∈ (if true = true then xs.dropWhile p else x :: xs), y ∈ x :: xs) ∧
        ((x :: xs).Pairwise (· > ·) → (if true = true then xs.dropWhile p else x :: xs).Pairwise (· > ·)) ∧
        (∀ a rest, (if true = true then xs.dropWhile p else x :: xs) = a :: rest → p a = false)
      rw [if_pos rfl]
      refine ⟨fun y hy hnot => ?_, fun y hy => List.mem_cons_of_mem x (ih.2.1 y hy),
        fun h => ih.2.2.1 (List.pairwise_cons.mp h).2, ih.2.2.2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hpx
      · exact ih.1 y hy' hnot

/-- Two-pointer fold: no `a ∈ left` (decreasing) and `c ∈ right` (increasing) satisfy `a + c = target`. -/
def twoPointerFold (target : ℕ) (left right : List ℕ) : Bool :=
  (right.foldl (fun (st : Bool × List ℕ) c =>
    let rem := st.2.dropWhile (fun a => decide (target < a + c))
    match rem with
    | [] => (st.1, [])
    | a :: _ => (st.1 && decide (a + c ≠ target), rem)) (true, left)).1

private lemma twoPointerFold_false (target : ℕ) (left right : List ℕ) :
    (right.foldl (fun (st : Bool × List ℕ) c =>
      let rem := st.2.dropWhile (fun a => decide (target < a + c))
      match rem with
      | [] => (st.1, [])
      | a :: _ => (st.1 && decide (a + c ≠ target), rem)) (false, left)).1 = false := by
  induction right generalizing left with
  | nil => rfl
  | cons c rs ih =>
    simp only [List.foldl_cons]
    cases hrem : left.dropWhile (fun a => decide (target < a + c)) with
    | nil => exact ih []
    | cons a rest => simp only [Bool.false_and]; exact ih (a :: rest)

private lemma twoPointerFold_sound (target : ℕ) (left right : List ℕ)
    (hL : left.Pairwise (· > ·)) (hR : right.Pairwise (· < ·))
    (h : twoPointerFold target left right = true) :
    ∀ a ∈ left, ∀ c ∈ right, a + c ≠ target := by
  unfold twoPointerFold at h
  induction right generalizing left with
  | nil => intro _ _ _ hc; simp at hc
  | cons c rs ih =>
    have hR' := List.pairwise_cons.mp hR
    simp only [List.foldl_cons] at h
    have hspec := dropWhile_spec (fun a => decide (target < a + c)) left
    cases hrem : left.dropWhile (fun a => decide (target < a + c)) with
    | nil =>
      rw [hrem] at h
      intro a ha y hy
      have hgt : target < a + c := of_decide_eq_true (hspec.1 a ha (by rw [hrem]; simp))
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · have hcy := hR'.1 y hy'; omega
    | cons a0 rest =>
      rw [hrem] at h
      simp only [Bool.true_and] at h
      cases hne : decide (a0 + c ≠ target)
      · rw [hne, twoPointerFold_false] at h
        exact absurd h (by decide)
      · rw [hne] at h
        have ha0_ne : a0 + c ≠ target := of_decide_eq_true hne
        have ha0_le : a0 + c ≤ target := by
          have hf := hspec.2.2.2 a0 rest hrem
          simp only [decide_eq_false_iff_not, not_lt] at hf
          exact hf
        have hrem_pw : (a0 :: rest).Pairwise (· > ·) := hrem ▸ hspec.2.2.1 hL
        have hih := ih (a0 :: rest) hrem_pw hR'.2 h
        intro a ha y hy
        by_cases hmem : a ∈ a0 :: rest
        · rcases List.mem_cons.mp hy with rfl | hy'
          · rcases List.mem_cons.mp hmem with rfl | ha'
            · exact ha0_ne
            · have ha_lt := (List.pairwise_cons.mp hrem_pw).1 a ha'; omega
          · exact hih a hmem y hy'
        · have hgt : target < a + c := of_decide_eq_true (hspec.1 a ha (hrem ▸ hmem))
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have hcy := hR'.1 y hy'; omega

/-- Sweep midpoints across a strictly sorted list using `List.tails` and `List.foldl`. -/
def scanNo3AP (red : List ℕ) : Bool :=
  (red.tails.foldl (fun (st : Bool × List ℕ) tail =>
    match tail with
    | [] => st
    | b :: right => (st.1 && twoPointerFold (2 * b) st.2 right, b :: st.2)) (true, [])).1

private lemma scanNo3AP_false (left right : List ℕ) :
    (right.tails.foldl (fun (st : Bool × List ℕ) tail =>
      match tail with
      | [] => st
      | b :: r => (st.1 && twoPointerFold (2 * b) st.2 r, b :: st.2)) (false, left)).1 = false := by
  induction right generalizing left with
  | nil => rfl
  | cons m rs ih =>
    simp only [List.tails_cons, List.foldl_cons, Bool.false_and]
    exact ih (m :: left)

private lemma scanNo3AP_fold_sound (left right : List ℕ)
    (hL : left.Pairwise (· > ·)) (hR : right.Pairwise (· < ·))
    (hLR : ∀ x ∈ left, ∀ y ∈ right, x < y)
    (h : (right.tails.foldl (fun (st : Bool × List ℕ) tail =>
      match tail with
      | [] => st
      | b :: r => (st.1 && twoPointerFold (2 * b) st.2 r, b :: st.2)) (true, left)).1 = true) :
    ∀ a ∈ left ++ right, ∀ b ∈ right, ∀ c ∈ right, a < b → b < c → a + c ≠ 2 * b := by
  induction right generalizing left with
  | nil => intro _ _ _ hb; simp at hb
  | cons m rs ih =>
    simp only [List.tails_cons, List.foldl_cons, Bool.true_and] at h
    have hR' := List.pairwise_cons.mp hR
    cases htpb : twoPointerFold (2 * m) left rs
    · rw [htpb, scanNo3AP_false] at h
      exact absurd h (by decide)
    · rw [htpb] at h
      have htp := twoPointerFold_sound (2 * m) left rs hL hR'.2 htpb
      have hLnew : (m :: left).Pairwise (· > ·) :=
        List.pairwise_cons.mpr ⟨fun x hx => hLR x hx m (by simp), hL⟩
      have hLRnew : ∀ x ∈ m :: left, ∀ y ∈ rs, x < y := by
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hR'.1 y hy
        · exact hLR x hx' y (by simp [hy])
      have hih := ih (m :: left) hLnew hR'.2 hLRnew h
      intro a ha b hb c hc hab hbc
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hc' : c ∈ rs := by
          rcases List.mem_cons.mp hc with rfl | hcr
          · omega
          · exact hcr
        have ha_left : a ∈ left := by
          rcases List.mem_append.mp ha with hal | har
          · exact hal
          · rcases List.mem_cons.mp har with rfl | har'
            · omega
            · have := hR'.1 a har'; omega
        exact htp a ha_left c hc'
      · have ha' : a ∈ (m :: left) ++ rs := by
          rcases List.mem_append.mp ha with hal | har
          · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem m hal))
          · rcases List.mem_cons.mp har with rfl | har'
            · exact List.mem_append.mpr (Or.inl (List.mem_cons_self ..))
            · exact List.mem_append.mpr (Or.inr har')
        have hc' : c ∈ rs := by
          rcases List.mem_cons.mp hc with rfl | hcr
          · have := hR'.1 b hb'; omega
          · exact hcr
        exact hih a ha' b hb' c hc' hab hbc

/-- Check that every blue run modulo `d` in `{1, ..., N}` has length `< r` via `List.foldl`. -/
def checkBlueRem (N r d remMod initLimit : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  let res := pairs.foldl (fun (st : Bool × ℕ) (p : ℕ × ℕ) =>
    if p.2 = remMod then
      (st.1 && decide (p.1 ≤ st.2), p.1 + r * d)
    else st) (true, initLimit)
  res.1 && decide (N < res.2)

private lemma checkBlueRem_false (r d remMod limit : ℕ) (pairs : List (ℕ × ℕ)) :
    (pairs.foldl (fun (st : Bool × ℕ) (p : ℕ × ℕ) =>
      if p.2 = remMod then
        (st.1 && decide (p.1 ≤ st.2), p.1 + r * d)
      else st) (false, limit)).1 = false := by
  induction pairs generalizing limit with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · simp only [Bool.false_and]; exact ih (p.1 + r * d)
    · exact ih limit

private lemma checkBlueRem_sound (N r d remMod initLimit : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (pairs : List (ℕ × ℕ)) (hpairs : ∀ p ∈ pairs, p.2 = p.1 % d)
    (h : checkBlueRem N r d remMod initLimit pairs = true) :
    ∀ a : ℕ, a % d = remMod → initLimit ≤ a + (r - 1) * d → a + (r - 1) * d ≤ N →
      ∃ p ∈ pairs, p.1 % d = remMod ∧ a ≤ p.1 ∧ p.1 ≤ a + (r - 1) * d := by
  unfold checkBlueRem at h
  dsimp only at h
  induction pairs generalizing initLimit with
  | nil =>
    intro a _ hlim hN
    change (true && decide (N < initLimit)) = true at h
    simp only [Bool.true_and, decide_eq_true_eq] at h
    omega
  | cons p xs ih =>
    rcases p with ⟨x, xm⟩
    have hxm : xm = x % d := hpairs (x, xm) (by simp)
    have hxs : ∀ q ∈ xs, q.2 = q.1 % d := fun q hq => hpairs q (by simp [hq])
    simp only [List.foldl_cons] at h
    split_ifs at h with hmod
    · simp only [Bool.true_and] at h
      cases hle : decide (x ≤ initLimit)
      · rw [hle] at h
        have hf := checkBlueRem_false r d remMod (x + r * d) xs
        simp only [Bool.and_eq_true] at h
        rw [hf] at h
        exact absurd h.1 (by decide)
      · rw [hle] at h
        have hxle : x ≤ initLimit := of_decide_eq_true hle
        intro a ham hlim hN
        by_cases hax : a ≤ x
        · exact ⟨(x, xm), by simp, hxm ▸ hmod, hax, by omega⟩
        · have hxa : x + d ≤ a := by
            have hxmod : x % d = a % d := by rw [← hxm, hmod, ham]
            have hdiv1 := Nat.div_add_mod x d
            have hdiv2 := Nat.div_add_mod a d
            have hqlt : x / d < a / d := by
              by_contra hge
              push_neg at hge
              have : d * (a / d) ≤ d * (x / d) := Nat.mul_le_mul_left d hge
              omega
            have : d * (x / d + 1) ≤ d * (a / d) := Nat.mul_le_mul_left d hqlt
            linarith
          have hlim' : x + r * d ≤ a + (r - 1) * d := by
            have hmul : r * d = d + (r - 1) * d := by
              have h1 : r = 1 + (r - 1) := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mul, one_mul]
            omega
          obtain ⟨q, hq, hq1, hq2, hq3⟩ := ih (x + r * d) hxs h a ham hlim' hN
          exact ⟨q, by simp [hq], hq1, hq2, hq3⟩
    · intro a ham hlim hN
      obtain ⟨q, hq, hq1, hq2, hq3⟩ := ih initLimit hxs h a ham hlim hN
      exact ⟨q, by simp [hq], hq1, hq2, hq3⟩

/-- Check all residue classes `1..d` for fixed difference `d`. -/
def checkBlueForD (N r d : ℕ) (red : List ℕ) : Bool :=
  let pairs := red.map (fun x => (x, x % d))
  (List.range d).all (fun k =>
    checkBlueRem N r d ((k + 1) % d) ((k + 1) + (r - 1) * d) pairs)

/-- Check that `{1, ..., N} \ red` has no `r`-term arithmetic progression. -/
def checkBlueAll (N r : ℕ) (red : List ℕ) : Bool :=
  if r ≤ 1 then false
  else (List.range ((N - 1) / (r - 1))).all (fun k => checkBlueForD N r (k + 1) red)

/-- Full kernel-decidable certificate check for `N < Green14.W 3 r`. -/
def validVdW3Cert (N r : ℕ) (red : List ℕ) : Bool :=
  decide (2 ≤ r) && isStrictlySorted red && scanNo3AP red && checkBlueAll N r red

/-- Soundness: a passing certificate certifies `N < Green14.W 3 r` (equivalently `Green14.W 3 r ≥ N + 1`). -/
theorem W_three_gt_of_cert {N r : ℕ} {red : List ℕ}
    (h : validVdW3Cert N r red = true) :
    N < Green14.W 3 r := by
  simp only [validVdW3Cert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr2, hsort⟩, hred⟩, hblue⟩ := h
  have hpair : red.Pairwise (· < ·) := (isStrictlySorted_fold_sound red 0 hsort).2
  have hno3 : ∀ a ∈ red, ∀ b ∈ red, ∀ c ∈ red, a < b → b < c → a + c ≠ 2 * b := by
    have hs := scanNo3AP_fold_sound [] red List.Pairwise.nil hpair (fun _ hx => by simp at hx) hred
    simpa using hs
  have hblueAll : (List.range ((N - 1) / (r - 1))).all (fun k => checkBlueForD N r (k + 1) red) = true := by
    unfold checkBlueAll at hblue
    rwa [if_neg (by omega)] at hblue
  have hnoBlue : ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a + (r - 1) * d ≤ N →
      ∃ x ∈ red, x % d = a % d ∧ a ≤ x ∧ x ≤ a + (r - 1) * d := by
    intro a d ha hd haN
    have hd_le : d ≤ (N - 1) / (r - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < r - 1)]
      have : d * (r - 1) = (r - 1) * d := Nat.mul_comm d (r - 1)
      omega
    have hD : checkBlueForD N r d red = true := by
      have hk := List.all_eq_true.mp hblueAll (d - 1) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel hd] using hk
    unfold checkBlueForD at hD
    let rem := if a % d = 0 then d else a % d
    have hrem1 : 1 ≤ rem := by
      dsimp [rem]; split_ifs with h0
      · exact hd
      · omega
    have hremd : rem ≤ d := by
      dsimp [rem]; split_ifs with h0
      · exact le_refl d
      · exact le_of_lt (Nat.mod_lt a hd)
    have hrem_mod : rem % d = a % d := by
      dsimp [rem]; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_eq_of_lt (Nat.mod_lt a hd)
    have hrem_le_a : rem ≤ a := by
      dsimp [rem]; split_ifs with h0
      · exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
      · exact Nat.mod_le a d
    have hRem : checkBlueRem N r d (rem % d) (rem + (r - 1) * d) (red.map fun x => (x, x % d)) = true := by
      have hk := List.all_eq_true.mp hD (rem - 1) (List.mem_range.mpr (by omega))
      simpa [Nat.sub_add_cancel hrem1] using hk
    have hpairs : ∀ p ∈ red.map (fun x => (x, x % d)), p.2 = p.1 % d := by
      intro p hp
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
      rfl
    obtain ⟨p, hp, hp1, hp2, hp3⟩ := checkBlueRem_sound N r d (rem % d) (rem + (r - 1) * d)
      hd (by omega) (red.map fun x => (x, x % d)) hpairs hRem a hrem_mod.symm (by omega) haN
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact ⟨x, hx, hp1.trans hrem_mod, hp2, hp3⟩
  have hgt : ∀ M ∈ Green14.mixedMonoAPGuaranteeSet 3 r, N + 1 ≤ M := by
    intro M hM
    by_contra hMN
    push_neg at hMN
    have hMle : M ≤ N := by omega
    let coloring : Icc 1 M → Fin 2 := fun x => if x.1 ∈ red then 0 else 1
    rcases hM coloring with ⟨s, hAP, hcol⟩ | ⟨s, hAP, hcol⟩
    · obtain ⟨a, d, hcard, heq⟩ := hAP
      have hd : d ≠ 0 := by
        intro hd0
        have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {a} := by
          rw [heq]
          rintro x ⟨n, -, rfl⟩
          simp [hd0]
        have hle := ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
        rw [hcard] at hle
        simp at hle
      have hmem0 : a ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [heq]; exact ⟨0, by norm_num, by simp⟩
      have hmem1 : a + d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [heq]; exact ⟨1, by norm_num, by simp⟩
      have hmem2 : a + 2 * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [heq]; exact ⟨2, by norm_num, by simp⟩
      obtain ⟨x0, hx0, hx0eq⟩ := hmem0
      obtain ⟨x1, hx1, hx1eq⟩ := hmem1
      obtain ⟨x2, hx2, hx2eq⟩ := hmem2
      have hred_of : ∀ x ∈ s, x.1 ∈ red := by
        intro x hx
        have hc := hcol x hx
        dsimp [coloring] at hc
        split_ifs at hc with hmem
        · exact hmem
        · exact absurd hc (by decide)
      have ha_red : a ∈ red := hx0eq ▸ hred_of x0 hx0
      have had_red : a + d ∈ red := hx1eq ▸ hred_of x1 hx1
      have ha2d_red : a + 2 * d ∈ red := hx2eq ▸ hred_of x2 hx2
      exact hno3 a ha_red (a + d) had_red (a + 2 * d) ha2d_red (by omega) (by omega) (by omega)
    · obtain ⟨a, d, hcard, heq⟩ := hAP
      have hd : d ≠ 0 := by
        intro hd0
        have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {a} := by
          rw [heq]
          rintro x ⟨n, -, rfl⟩
          simp [hd0]
        have hle := ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
        rw [hcard] at hle
        have h1 : ENat.card ({a} : Set ℕ) = 1 := by simp
        rw [h1] at hle
        have hr1 : r ≤ 1 := by exact_mod_cast hle
        omega
      have hmem0 : a ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [heq]; exact ⟨0, by exact_mod_cast (by omega : 0 < r), by simp⟩
      have hmemLast : a + (r - 1) * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [heq]; exact ⟨r - 1, by exact_mod_cast (by omega : r - 1 < r), by simp⟩
      obtain ⟨x0, -, hx0eq⟩ := hmem0
      obtain ⟨xL, -, hxLeq⟩ := hmemLast
      have ha1 : 1 ≤ a := hx0eq ▸ x0.2.1
      have haN : a + (r - 1) * d ≤ N := (hxLeq ▸ xL.2.2).trans hMle
      obtain ⟨x, hxred, hxmod, hax, hxle⟩ := hnoBlue a d ha1 (by omega) haN
      have hdiva := Nat.div_add_mod a d
      have hdivx := Nat.div_add_mod x d
      have hqle : a / d ≤ x / d := by
        by_contra hlt
        push_neg at hlt
        have h1 : d * (x / d + 1) ≤ d * (a / d) := Nat.mul_le_mul_left d hlt
        have h2 : d * (x / d + 1) = d * (x / d) + d := by ring
        have hmodlt : x % d < d := Nat.mod_lt x (by omega)
        omega
      let i := x / d - a / d
      have hxeq : a + i • d = x := by
        rw [smul_eq_mul]
        have : d * (x / d) = d * (a / d) + i * d := by
          have : x / d = a / d + i := by omega
          rw [this, Nat.mul_add, Nat.mul_comm d i]
        omega
      have hilt : i < r := by
        have hxeq' : a + i * d = x := by simpa [smul_eq_mul] using hxeq
        have hid : i * d ≤ (r - 1) * d := by omega
        have hi_le : i ≤ r - 1 := Nat.le_of_mul_le_mul_right hid (by omega)
        omega
      have hxmem : x ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hilt, hxeq⟩
      obtain ⟨z, hz, hzeq⟩ := hxmem
      have hc := hcol z hz
      dsimp [coloring] at hc
      rw [hzeq, if_pos hxred] at hc
      exact absurd hc (by decide)
  exact Nat.lt_of_succ_le (le_csInf (mixedMonoAPGuaranteeSet_nonempty 3 r) hgt)

end OpenProofs.Lib
