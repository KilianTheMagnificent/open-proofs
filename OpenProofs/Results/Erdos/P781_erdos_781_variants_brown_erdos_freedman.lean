import FormalConjectures.ErdosProblems.«781»

/-!
# `Erdos781.erdos_781.variants.brown_erdos_freedman`

Upstream: `Erdos781.erdos_781.variants.brown_erdos_freedman` (category research solved), `FormalConjectures/ErdosProblems/781.lean` line 75.
Proof idea: For the upper bound we prove a stronger statement by induction on `k ≥ 2`: every
2-coloring of `Fin (V k)` contains a monochromatic `k`-term descending wave with initial gap at
most `G k`, where `G 2 = 2`, `G (m + 1) = G m + m`, `V 2 = 3`, and `V (m + 1) = V m + G (m + 1)`
(giving `6 * V k = k ^ 3 + 5 * k`). Given a coloring of `Fin (V m + M)` with `M = G (m + 1)`, the
induction hypothesis on the suffix `M, ..., V m + M - 1` produces a `γ`-colored `m`-term descending
wave `z` with first gap `d ≤ G m`. Setting `B = z 0 - d ≥ m`, if the prefix `0, ..., B` has no
`γ`-colored element or has `m + 1` consecutive non-`γ` elements right before `B`, those form an
opposite-color `(m + 1)`-term wave of gap `1`; otherwise prepending the largest `γ`-colored element
`a ≤ B` extends `z` to a `γ`-colored `(m + 1)`-term descending wave with first gap
`d + (B - a) ≤ G m + m = G (m + 1)`. Since `k ^ 3 + 5 * k ≤ 2 * (k ^ 3 - 4 * k + 9)` for all
`k ≥ 1`, this yields `f k ≤ V k ≤ (k ^ 3 - 4 * k + 9) / 3` and shows the defining set of `f k` is
nonempty. For the lower bound `k ^ 2 - k + 1 ≤ f k`, we color `Fin (k ^ 2 - k)` in reverse via
`e781_col u` (alternating blocks of lengths `1, 1, 2, 2, ..., k - 1, k - 1` partitioned by
`s^2 ≤ u < s^2 + s` vs `s^2 + s ≤ u < (s + 1)^2` where `s = Nat.sqrt u`). Reversing any
monochromatic `k`-term descending wave yields a monochromatic `k`-term ascending wave `y` whose
block index `b i = e781_blk (y i)` lies in `[1, k - 1]`, is monotone, and satisfies `i < b i` for
every `i < k` (since once `b` leaves `b 0`, crossing into a block `r` creates a gap `≥ r` while
any two points inside block `r` have gap `< r`, preventing repeats), contradicting `k - 1 < b (k - 1) ≤ k - 1`.
-/

open Filter Asymptotics
open Erdos781

namespace OpenProofs.Erdos781

/- ### Helper functions and lemmas for the upper bound -/

private def e781_G (m : ℕ) : ℕ := m * (m - 1) / 2 + 1

private def e781_V (m : ℕ) : ℕ := (m ^ 3 + 5 * m) / 6

private lemma e781_two_dvd_mul_succ (m : ℕ) : 2 ∣ m * (m + 1) := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + (m + 1), by linarith⟩

private lemma e781_G_formula (m : ℕ) :
    2 * e781_G m = m * (m - 1) + 2 := by
  unfold e781_G
  have hdvd : 2 ∣ m * (m - 1) := by
    cases m with
    | zero => exact ⟨0, rfl⟩
    | succ m =>
      have h := e781_two_dvd_mul_succ m
      simpa [Nat.mul_comm] using h
  have hmul := Nat.mul_div_cancel' hdvd
  omega

private lemma e781_V_formula (m : ℕ) :
    6 * e781_V m = m ^ 3 + 5 * m := by
  unfold e781_V
  have hdvd : 6 ∣ m ^ 3 + 5 * m := by
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      rcases ih with ⟨q, hq⟩
      rcases e781_two_dvd_mul_succ m with ⟨r, hr⟩
      exact ⟨q + r + 1, by nlinarith⟩
  exact Nat.mul_div_cancel' hdvd

private lemma e781_G_step (m : ℕ) (hm : 1 ≤ m) :
    e781_G (m + 1) = e781_G m + m := by
  have h1 := e781_G_formula (m + 1)
  have h0 := e781_G_formula m
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1' : 2 * e781_G (k + 2) = (k + 2) * (k + 1) + 2 := h1
  have h0' : 2 * e781_G (k + 1) = (k + 1) * k + 2 := h0
  nlinarith

private lemma e781_V_step (m : ℕ) :
    e781_V (m + 1) = e781_V m + e781_G (m + 1) := by
  have hV1 := e781_V_formula (m + 1)
  have hV0 := e781_V_formula m
  have hG1 := e781_G_formula (m + 1)
  have hG1' : 2 * e781_G (m + 1) = (m + 1) * m + 2 := hG1
  nlinarith

private def e781_opp (γ : Fin 2) : Fin 2 := ⟨1 - γ.val, by omega⟩

private lemma e781_eq_opp_of_ne {a γ : Fin 2} (h : a ≠ γ) : a = e781_opp γ := by
  ext
  have ha := a.isLt
  have hg := γ.isLt
  have hne : a.val ≠ γ.val := fun heq => h (Fin.ext heq)
  simp only [e781_opp]
  omega

private lemma e781_exists_max_le (P : ℕ → Prop) (B : ℕ) :
    (∀ t ≤ B, ¬ P t) ∨ ∃ a ≤ B, P a ∧ ∀ t, a < t → t ≤ B → ¬ P t := by
  induction B with
  | zero =>
    by_cases h0 : P 0
    · exact Or.inr ⟨0, le_rfl, h0, fun t ht hle => by omega⟩
    · exact Or.inl (fun t ht => by
        have ht0 : t = 0 := by omega
        subst ht0
        exact h0)
  | succ B ih =>
    by_cases hB : P (B + 1)
    · exact Or.inr ⟨B + 1, le_rfl, hB, fun t ht hle => by omega⟩
    · rcases ih with hnone | ⟨a, haB, hPa, hmax⟩
      · exact Or.inl (fun t ht => by
          rcases Nat.eq_or_lt_of_le ht with rfl | hlt
          · exact hB
          · exact hnone t (by omega))
      · exact Or.inr ⟨a, by omega, hPa, fun t hta htB => by
          rcases Nat.eq_or_lt_of_le htB with rfl | hlt
          · exact hB
          · exact hmax t hta (by omega)⟩

private lemma e781_consec_wave {k n : ℕ} (s : ℕ) (hs : s + k ≤ n) :
    IsDescendingWave (fun i : Fin k ↦ ((⟨s + i.val, by omega⟩ : Fin n) : ℕ)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    change s + i.val < s + j.val
    exact Nat.add_lt_add_left hij s
  · intro i j l hij hjl
    change (s + i.val) + (s + l.val) ≤ 2 * (s + j.val)
    omega

private lemma e781_upper_step (m : ℕ) (hm : 2 ≤ m)
    (ih : ∀ c : Fin (e781_V m) → Fin 2,
      ∃ x : Fin m → Fin (e781_V m),
        IsDescendingWave (fun i ↦ (x i : ℕ)) ∧
        (∃ γ, ∀ i, c (x i) = γ) ∧
        (x ⟨1, by omega⟩ : ℕ) - (x ⟨0, by omega⟩ : ℕ) ≤ e781_G m)
    (c : Fin (e781_V (m + 1)) → Fin 2) :
    ∃ x : Fin (m + 1) → Fin (e781_V (m + 1)),
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧
      (∃ γ, ∀ i, c (x i) = γ) ∧
      (x ⟨1, by omega⟩ : ℕ) - (x ⟨0, by omega⟩ : ℕ) ≤ e781_G (m + 1) := by
  have hG_step : e781_G (m + 1) = e781_G m + m := e781_G_step m (by omega)
  have hV_step : e781_V (m + 1) = e781_V m + e781_G (m + 1) := e781_V_step m
  let M := e781_G (m + 1)
  have hM_def : M = e781_G (m + 1) := rfl
  let c' : Fin (e781_V m) → Fin 2 := fun t => c ⟨M + t.val, by omega⟩
  obtain ⟨y, ⟨hy_mono, hy_wave⟩, ⟨γ, hy_col⟩, hy_gap⟩ := ih c'
  let z : Fin m → Fin (e781_V (m + 1)) := fun i => ⟨M + (y i).val, by omega⟩
  have hz_col : ∀ i : Fin m, c (z i) = γ := fun i => hy_col i
  have hz0_ge : M ≤ (z ⟨0, by omega⟩ : ℕ) := Nat.le_add_right M (y ⟨0, by omega⟩).val
  have hz01 : (z ⟨0, by omega⟩ : ℕ) < (z ⟨1, by omega⟩ : ℕ) := by
    have h01 : (y ⟨0, by omega⟩ : ℕ) < (y ⟨1, by omega⟩ : ℕ) :=
      hy_mono (Fin.mk_lt_mk.mpr (by omega))
    change M + (y ⟨0, by omega⟩).val < M + (y ⟨1, by omega⟩).val
    omega
  let d := (z ⟨1, by omega⟩ : ℕ) - (z ⟨0, by omega⟩ : ℕ)
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ e781_G m := by
    have hd_eq : d = (y ⟨1, by omega⟩ : ℕ) - (y ⟨0, by omega⟩ : ℕ) := by
      change (M + (y ⟨1, by omega⟩).val) - (M + (y ⟨0, by omega⟩).val) = _
      omega
    omega
  let B := (z ⟨0, by omega⟩ : ℕ) - d
  have hB_ge : m ≤ B := by omega
  have hB_lt : B < e781_V (m + 1) := by
    have hz0_lt : (z ⟨0, by omega⟩ : ℕ) < e781_V (m + 1) := (z ⟨0, by omega⟩).isLt
    omega
  let P : ℕ → Prop := fun t => ∃ ht : t < e781_V (m + 1), c ⟨t, ht⟩ = γ
  rcases e781_exists_max_le P B with hnone | ⟨a, haB, ⟨ha_lt, hca⟩, hmax⟩
  · let x : Fin (m + 1) → Fin (e781_V (m + 1)) := fun i => ⟨0 + i.val, by omega⟩
    refine ⟨x, e781_consec_wave 0 (by omega), ⟨e781_opp γ, ?_⟩, ?_⟩
    · intro i
      apply e781_eq_opp_of_ne
      intro hEq
      exact hnone (0 + i.val) (by omega) ⟨by omega, hEq⟩
    · change (0 + 1) - (0 + 0) ≤ e781_G (m + 1)
      omega
  · by_cases hrun : a + m + 1 ≤ B
    · let x : Fin (m + 1) → Fin (e781_V (m + 1)) := fun i => ⟨(a + 1) + i.val, by omega⟩
      refine ⟨x, e781_consec_wave (a + 1) (by omega), ⟨e781_opp γ, ?_⟩, ?_⟩
      · intro i
        apply e781_eq_opp_of_ne
        intro hEq
        exact hmax ((a + 1) + i.val) (by omega) (by omega) ⟨by omega, hEq⟩
      · change ((a + 1) + 1) - ((a + 1) + 0) ≤ e781_G (m + 1)
        omega
    · let x : Fin (m + 1) → Fin (e781_V (m + 1)) := fun i =>
        if h : i.val = 0 then ⟨a, ha_lt⟩ else z ⟨i.val - 1, by omega⟩
      refine ⟨x, ⟨?_, ?_⟩, ⟨γ, ?_⟩, ?_⟩
      · intro i j hij
        have hj0 : j.val ≠ 0 := by omega
        by_cases hi0 : i.val = 0
        · simp only [x, hi0, hj0, ↓reduceDIte]
          have hle : (y ⟨0, by omega⟩ : ℕ) ≤ (y ⟨j.val - 1, by omega⟩ : ℕ) :=
            hy_mono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ ⟨j.val - 1, by omega⟩ by
              exact Nat.zero_le _)
          change a < M + (y ⟨j.val - 1, by omega⟩).val
          have hz0_val : (z ⟨0, by omega⟩ : ℕ) = M + (y ⟨0, by omega⟩).val := rfl
          omega
        · simp only [x, hi0, hj0, ↓reduceDIte]
          have hlt : (y ⟨i.val - 1, by omega⟩ : ℕ) < (y ⟨j.val - 1, by omega⟩ : ℕ) :=
            hy_mono (Fin.mk_lt_mk.mpr (by omega))
          change M + (y ⟨i.val - 1, by omega⟩).val < M + (y ⟨j.val - 1, by omega⟩).val
          omega
      · intro i j l hij hjl
        have hj0 : j.val ≠ 0 := by omega
        have hl0 : l.val ≠ 0 := by omega
        by_cases hi0 : i.val = 0
        · simp only [x, hi0, hj0, hl0, ↓reduceDIte]
          have hzj : (z ⟨j.val - 1, by omega⟩ : ℕ) = (z ⟨0, by omega⟩ : ℕ) :=
            congrArg (fun t => (z t : ℕ)) (Fin.ext (by change j.val - 1 = 0; omega))
          have hzl : (z ⟨l.val - 1, by omega⟩ : ℕ) = (z ⟨1, by omega⟩ : ℕ) :=
            congrArg (fun t => (z t : ℕ)) (Fin.ext (by change l.val - 1 = 1; omega))
          rw [hzj, hzl]
          omega
        · simp only [x, hi0, hj0, hl0, ↓reduceDIte]
          have hw := hy_wave ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
            (by change (i.val - 1) + 1 = j.val - 1; omega)
            (by change (j.val - 1) + 1 = l.val - 1; omega)
          dsimp only at hw
          change (M + (y ⟨i.val - 1, by omega⟩).val) + (M + (y ⟨l.val - 1, by omega⟩).val) ≤
            2 * (M + (y ⟨j.val - 1, by omega⟩).val)
          omega
      · intro i
        by_cases hi0 : i.val = 0
        · simp only [x, hi0, ↓reduceDIte]
          exact hca
        · simp only [x, hi0, ↓reduceDIte]
          exact hz_col ⟨i.val - 1, by omega⟩
      · simp only [x, one_ne_zero, ↓reduceDIte]
        change (z ⟨0, by omega⟩ : ℕ) - a ≤ e781_G (m + 1)
        omega

private lemma e781_upper_aux (n : ℕ) :
    ∀ c : Fin (e781_V (n + 2)) → Fin 2,
      ∃ x : Fin (n + 2) → Fin (e781_V (n + 2)),
        IsDescendingWave (fun i ↦ (x i : ℕ)) ∧
        (∃ γ, ∀ i, c (x i) = γ) ∧
        (x ⟨1, by omega⟩ : ℕ) - (x ⟨0, by omega⟩ : ℕ) ≤ e781_G (n + 2) := by
  induction n with
  | zero =>
    change ∀ c : Fin (e781_V 2) → Fin 2,
      ∃ x : Fin 2 → Fin (e781_V 2),
        IsDescendingWave (fun i ↦ (x i : ℕ)) ∧
        (∃ γ, ∀ i, c (x i) = γ) ∧
        (x ⟨1, by omega⟩ : ℕ) - (x ⟨0, by omega⟩ : ℕ) ≤ e781_G 2
    intro c
    have hV2 : e781_V 2 = 3 := rfl
    have hG2 : e781_G 2 = 2 := rfl
    have h012 :
        c ⟨0, by omega⟩ = c ⟨1, by omega⟩ ∨
        c ⟨0, by omega⟩ = c ⟨2, by omega⟩ ∨
        c ⟨1, by omega⟩ = c ⟨2, by omega⟩ := by
      have h0 := (c ⟨0, by omega⟩).isLt
      have h1 := (c ⟨1, by omega⟩).isLt
      have h2 := (c ⟨2, by omega⟩).isLt
      by_cases h01 : (c ⟨0, by omega⟩).val = (c ⟨1, by omega⟩).val
      · exact Or.inl (Fin.ext h01)
      · by_cases h02 : (c ⟨0, by omega⟩).val = (c ⟨2, by omega⟩).val
        · exact Or.inr (Or.inl (Fin.ext h02))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    have mk2 : ∀ (u v : Fin (e781_V 2)), (u : ℕ) < (v : ℕ) → c u = c v →
        ∃ x : Fin 2 → Fin (e781_V 2),
          IsDescendingWave (fun i ↦ (x i : ℕ)) ∧
          (∃ γ, ∀ i, c (x i) = γ) ∧
          (x ⟨1, by omega⟩ : ℕ) - (x ⟨0, by omega⟩ : ℕ) ≤ e781_G 2 := by
      intro u v huv hcuv
      let x : Fin 2 → Fin (e781_V 2) := fun i => if i.val = 0 then u else v
      refine ⟨x, ⟨?_, ?_⟩, ⟨c u, ?_⟩, ?_⟩
      · intro i j hij
        have hi : i.val = 0 := by omega
        have hj : j.val = 1 := by omega
        dsimp only [x]
        rw [if_pos hi, if_neg (by omega : j.val ≠ 0)]
        exact huv
      · intro i j l hij hjl
        omega
      · intro i
        dsimp only [x]
        by_cases hi : i.val = 0
        · rw [if_pos hi]
        · rw [if_neg hi, hcuv]
      · dsimp only [x]
        rw [if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl]
        have hv : (v : ℕ) < 3 := v.isLt
        omega
    rcases h012 with h | h | h
    · exact mk2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) h
    · exact mk2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) h
    · exact mk2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) h
  | succ n ih =>
    exact e781_upper_step (n + 2) (by omega) ih

private lemma e781_upper_mem (k : ℕ) (hk : 1 ≤ k) :
    ∀ c : Fin (e781_V k) → Fin 2, ∃ x : Fin k → Fin (e781_V k),
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · intro c
    refine ⟨fun _ => ⟨0, by decide⟩, ⟨?_, ?_⟩, ⟨c ⟨0, by decide⟩, fun _ => rfl⟩⟩
    · intro i j hij; omega
    · intro i j l hij hjl; omega
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    intro c
    obtain ⟨x, hwave, hcol, _⟩ := e781_upper_aux n c
    exact ⟨x, hwave, hcol⟩

/- ### Helper functions and lemmas for the lower bound -/

private def e781_col (u : ℕ) : Fin 2 :=
  let s := Nat.sqrt u
  if u < s * s + s then 0 else 1

private def e781_blk (u : ℕ) : ℕ :=
  let s := Nat.sqrt u
  if u < s * s + s then s else s + 1

private lemma e781_blk_pos (u : ℕ) : 1 ≤ e781_blk u := by
  unfold e781_blk
  dsimp only
  split_ifs with h
  · have : 0 < Nat.sqrt u := by
      by_contra h0
      have hs0 : Nat.sqrt u = 0 := by omega
      rw [hs0] at h
      omega
    omega
  · omega

private lemma e781_blk_le {m u : ℕ} (hu : u < m * (m + 1)) : e781_blk u ≤ m := by
  unfold e781_blk
  dsimp only
  have hsq : Nat.sqrt u * Nat.sqrt u ≤ u := Nat.sqrt_le u
  split_ifs with h
  · by_contra hgt
    have : m + 1 ≤ Nat.sqrt u := by omega
    nlinarith
  · by_contra hgt
    have : m ≤ Nat.sqrt u := by omega
    nlinarith

private lemma e781_blk_mono {u v : ℕ} (huv : u ≤ v) (hcol : e781_col u = e781_col v) :
    e781_blk u ≤ e781_blk v := by
  have hsq : Nat.sqrt u ≤ Nat.sqrt v := Nat.sqrt_le_sqrt huv
  unfold e781_col at hcol
  unfold e781_blk
  dsimp only at hcol ⊢
  split_ifs at hcol ⊢ with hu hv hv
  · exact hsq
  · exfalso; exact absurd hcol (by decide)
  · exfalso; exact absurd hcol (by decide)
  · omega

private lemma e781_same_blk {u v : ℕ} (hcol : e781_col u = e781_col v)
    (hblk : e781_blk u = e781_blk v) : v - u < e781_blk u := by
  have hu_le : Nat.sqrt u * Nat.sqrt u ≤ u := Nat.sqrt_le u
  have hv_lt : v < (Nat.sqrt v + 1) * (Nat.sqrt v + 1) := Nat.lt_succ_sqrt v
  unfold e781_col at hcol
  unfold e781_blk at hblk ⊢
  dsimp only at hcol hblk ⊢
  split_ifs at hcol hblk ⊢ with hv hu hu
  · have hpos : 0 < Nat.sqrt v := by nlinarith
    have hlt : v < u + Nat.sqrt v := by rw [hblk] at hu_le; linarith
    rw [hblk]
    omega
  · exfalso; exact absurd hcol (by decide)
  · exfalso; exact absurd hcol (by decide)
  · have hEq : Nat.sqrt u = Nat.sqrt v := by omega
    have hlt : v < u + (Nat.sqrt u + 1) := by rw [hEq] at hv ⊢; nlinarith
    omega

private lemma e781_diff_blk {u v : ℕ} (hcol : e781_col u = e781_col v)
    (hblk : e781_blk u < e781_blk v) : e781_blk v ≤ v - u := by
  have hu_lt : u < (Nat.sqrt u + 1) * (Nat.sqrt u + 1) := Nat.lt_succ_sqrt u
  have hv_le : Nat.sqrt v * Nat.sqrt v ≤ v := Nat.sqrt_le v
  unfold e781_col at hcol
  unfold e781_blk at hblk ⊢
  dsimp only at hcol hblk ⊢
  split_ifs at hcol hblk ⊢ with hv hu hu
  · have hlt : Nat.sqrt u + 1 ≤ Nat.sqrt v := by omega
    have hadd : u + Nat.sqrt v ≤ v := by nlinarith
    omega
  · exfalso; exact absurd hcol (by decide)
  · exfalso; exact absurd hcol (by decide)
  · have hlt : Nat.sqrt u + 1 ≤ Nat.sqrt v := by omega
    have hadd : u + (Nat.sqrt v + 1) ≤ v := by nlinarith
    omega

private lemma e781_first_step_of_gt {m : ℕ} (g : Fin (m + 1) → ℕ)
    (hmono : ∀ i j : Fin (m + 1), i ≤ j → g i ≤ g j) :
    ∀ (i : ℕ) (hi : i < m + 1), g ⟨0, by omega⟩ < g ⟨i, hi⟩ →
      ∃ (p : ℕ) (hp : p < m + 1), 0 < p ∧ p ≤ i ∧
        g ⟨p - 1, by omega⟩ < g ⟨p, hp⟩ ∧ g ⟨p, hp⟩ = g ⟨i, hi⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi hlt
    exact absurd hlt (lt_irrefl _)
  | succ i ih =>
    intro hi hlt
    have hle : g ⟨i, by omega⟩ ≤ g ⟨i + 1, hi⟩ :=
      hmono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (show i ≤ i + 1 by omega)
    rcases lt_or_eq_of_le hle with hstep | heq
    · exact ⟨i + 1, hi, by omega, le_rfl, hstep, rfl⟩
    · obtain ⟨p, hp, hp0, hpi, hstep, hpEq⟩ := ih (by omega) (by omega)
      exact ⟨p, hp, hp0, by omega, hstep, hpEq.trans heq⟩

private lemma e781_strictMono_sub {k : ℕ} {y : Fin k → ℕ} (hy : StrictMono y) :
    ∀ (i : ℕ) (hi : i < k), y ⟨0, by omega⟩ + i ≤ y ⟨i, hi⟩ := by
  intro i
  induction i with
  | zero => intro hi; omega
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hstep : y ⟨i, by omega⟩ < y ⟨i + 1, hi⟩ :=
      hy (Fin.mk_lt_mk.mpr (by omega))
    omega

private lemma e781_no_wave_below (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : Fin (k ^ 2 - k) → Fin 2, ∀ x : Fin k → Fin (k ^ 2 - k),
      IsDescendingWave (fun i ↦ (x i : ℕ)) → ∀ γ, ¬ ∀ i, c (x i) = γ := by
  set m := k - 1 with hm_def
  have hk_eq : k = m + 1 := by omega
  have hN_eq : k ^ 2 - k = m * (m + 1) := by
    rw [hk_eq]
    zify [show m + 1 ≤ (m + 1) ^ 2 by nlinarith]
    ring
  let c : Fin (k ^ 2 - k) → Fin 2 := fun t => e781_col (k ^ 2 - k - 1 - t.val)
  refine ⟨c, ?_⟩
  intro x ⟨hx_mono, hx_wave⟩ γ hx_col
  let y : Fin (m + 1) → ℕ := fun i => k ^ 2 - k - 1 - (x ⟨m - i.val, by omega⟩).val
  have hy_lt : ∀ i : Fin (m + 1), y i < m * (m + 1) := by
    intro i
    have hlt := (x ⟨m - i.val, by omega⟩).isLt
    change k ^ 2 - k - 1 - (x ⟨m - i.val, by omega⟩).val < m * (m + 1)
    omega
  have hy_col : ∀ i : Fin (m + 1), e781_col (y i) = γ := by
    intro i
    exact hx_col ⟨m - i.val, by omega⟩
  have hy_mono : StrictMono y := by
    intro i j hij
    have hxij : (x ⟨m - j.val, by omega⟩ : ℕ) < (x ⟨m - i.val, by omega⟩ : ℕ) :=
      hx_mono (Fin.mk_lt_mk.mpr (by omega))
    have hlti := (x ⟨m - i.val, by omega⟩).isLt
    change k ^ 2 - k - 1 - (x ⟨m - i.val, by omega⟩).val <
      k ^ 2 - k - 1 - (x ⟨m - j.val, by omega⟩).val
    omega
  have hy_asc : ∀ i j l : Fin (m + 1),
      (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → 2 * y j ≤ y i + y l := by
    intro i j l hij hjl
    have hw := hx_wave ⟨m - l.val, by omega⟩ ⟨m - j.val, by omega⟩ ⟨m - i.val, by omega⟩
      (by change (m - l.val) + 1 = m - j.val; omega)
      (by change (m - j.val) + 1 = m - i.val; omega)
    dsimp only at hw
    have hli := (x ⟨m - i.val, by omega⟩).isLt
    have hlj := (x ⟨m - j.val, by omega⟩).isLt
    have hll := (x ⟨m - l.val, by omega⟩).isLt
    change 2 * (k ^ 2 - k - 1 - (x ⟨m - j.val, by omega⟩).val) ≤
      (k ^ 2 - k - 1 - (x ⟨m - i.val, by omega⟩).val) +
      (k ^ 2 - k - 1 - (x ⟨m - l.val, by omega⟩).val)
    omega
  let b : Fin (m + 1) → ℕ := fun i => e781_blk (y i)
  have hb_mono : ∀ i j : Fin (m + 1), i ≤ j → b i ≤ b j := by
    intro i j hij
    exact e781_blk_mono (hy_mono.monotone hij) ((hy_col i).trans (hy_col j).symm)
  have hb_gt : ∀ (i : ℕ) (hi : i < m + 1), i < b ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact e781_blk_pos (y ⟨0, hi⟩)
    | succ i ih =>
      intro hi
      have hbi_prev : i < b ⟨i, by omega⟩ := ih (by omega)
      have hb0_le : b ⟨0, by omega⟩ ≤ b ⟨i + 1, hi⟩ :=
        hb_mono ⟨0, by omega⟩ ⟨i + 1, hi⟩ (Nat.zero_le _)
      rcases eq_or_lt_of_le hb0_le with hsame0 | hgt0
      · have hdiff : y ⟨i + 1, hi⟩ - y ⟨0, by omega⟩ < b ⟨0, by omega⟩ :=
          e781_same_blk ((hy_col ⟨0, by omega⟩).trans (hy_col ⟨i + 1, hi⟩).symm) hsame0
        have hstep := e781_strictMono_sub hy_mono (i + 1) hi
        omega
      · have hle_step : b ⟨i, by omega⟩ ≤ b ⟨i + 1, hi⟩ :=
          hb_mono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (show i ≤ i + 1 by omega)
        rcases lt_or_eq_of_le hle_step with hstrict | hrepeat
        · omega
        · exfalso
          obtain ⟨p, hp, hp0, hpi, hstep, hpEq⟩ :=
            e781_first_step_of_gt b hb_mono i (by omega) (by omega)
          have hbp_next : b ⟨p, hp⟩ = b ⟨p + 1, by omega⟩ := by
            have h1 : b ⟨p, hp⟩ ≤ b ⟨p + 1, by omega⟩ :=
              hb_mono ⟨p, hp⟩ ⟨p + 1, by omega⟩ (show p ≤ p + 1 by omega)
            have h2 : b ⟨p + 1, by omega⟩ ≤ b ⟨i + 1, hi⟩ :=
              hb_mono ⟨p + 1, by omega⟩ ⟨i + 1, hi⟩ (show p + 1 ≤ i + 1 by omega)
            omega
          have hgap_left : b ⟨p, hp⟩ ≤ y ⟨p, hp⟩ - y ⟨p - 1, by omega⟩ :=
            e781_diff_blk ((hy_col ⟨p - 1, by omega⟩).trans (hy_col ⟨p, hp⟩).symm) hstep
          have hgap_right : y ⟨p + 1, by omega⟩ - y ⟨p, hp⟩ < b ⟨p, hp⟩ :=
            e781_same_blk ((hy_col ⟨p, hp⟩).trans (hy_col ⟨p + 1, by omega⟩).symm) hbp_next
          have hasc := hy_asc ⟨p - 1, by omega⟩ ⟨p, hp⟩ ⟨p + 1, by omega⟩
            (by change (p - 1) + 1 = p; omega)
            (by change p + 1 = p + 1; rfl)
          have hylt1 : y ⟨p - 1, by omega⟩ < y ⟨p, hp⟩ :=
            hy_mono (Fin.mk_lt_mk.mpr (by omega))
          have hylt2 : y ⟨p, hp⟩ < y ⟨p + 1, by omega⟩ :=
            hy_mono (Fin.mk_lt_mk.mpr (by omega))
          omega
  have hm_lt : m < b ⟨m, by omega⟩ := hb_gt m (by omega)
  have hm_le : b ⟨m, by omega⟩ ≤ m := e781_blk_le (hy_lt ⟨m, by omega⟩)
  omega

theorem erdos_781.variants.brown_erdos_freedman (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 - k + 1 ≤ f k ∧ (f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3 := by
  let S : Set ℕ := {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}
  have hmem : e781_V k ∈ S := e781_upper_mem k hk
  have hne : S.Nonempty := ⟨e781_V k, hmem⟩
  have hf_mem : f k ∈ S := Nat.sInf_mem hne
  have hf_le_V : f k ≤ e781_V k := Nat.sInf_le hmem
  constructor
  · by_contra hlt
    have hle : f k ≤ k ^ 2 - k := by omega
    obtain ⟨c₀, hc₀⟩ := e781_no_wave_below k hk
    let c : Fin (f k) → Fin 2 := fun i => c₀ ⟨i.val, by omega⟩
    obtain ⟨x, hx_wave, γ, hx_col⟩ := hf_mem c
    let x' : Fin k → Fin (k ^ 2 - k) := fun i => ⟨(x i).val, by omega⟩
    exact hc₀ x' hx_wave γ hx_col
  · have hV_eq : 6 * e781_V k = k ^ 3 + 5 * k := e781_V_formula k
    have hpoly : k ^ 3 + 5 * k + 8 * k ≤ 2 * k ^ 3 + 18 := by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | hk4
      · decide
      · decide
      · decide
      · have hsq : 13 ≤ k * k := by nlinarith
        nlinarith
    have hle_nat : 3 * f k + 4 * k ≤ k ^ 3 + 9 := by omega
    have hle_rat : (3 : ℚ) * (f k : ℚ) + 4 * (k : ℚ) ≤ (k : ℚ) ^ 3 + 9 := by
      exact_mod_cast hle_nat
    linarith

end OpenProofs.Erdos781
