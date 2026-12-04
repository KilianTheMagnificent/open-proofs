import FormalConjectures.ErdosProblems.«872»
import OpenProofs.Lib.Erdos872Cones

/-!
# Extended 4-Action Saturation Game & Quotient-Cone Reduction (Erdős Problem #872)

Defines the 4-action upward-deletion game predicate `CanHold` and its minimax value `F n b`,
proves `Erdos872.L n ≤ F n 1`, and establishes the quotient-cone recursion bound
`F_one_quotient_cone_bound` using the weighted potential
`pot n A O = 2 ∑_{r ∈ O} (n / r) + ∑_{r ∈ A} (n / r) + max_{r ∈ A} (n / r)`.
-/

namespace OpenProofs.Lib.Erdos872Game

open Finset OpenProofs.Lib.Erdos872Cones

/-- Legal moves from `(claimed, pool)` on `{2, ..., n}` (matches `Erdos872.legalMoves`). -/
noncomputable def legal (n : ℕ) (claimed pool : Finset ℕ) : Finset ℕ :=
  open scoped Classical in
  pool.filter fun x => _root_.Erdos872.IsPrimitive n (insert x claimed)

lemma mem_legal {n : ℕ} {claimed pool : Finset ℕ} {x : ℕ} :
    x ∈ legal n claimed pool ↔ x ∈ pool ∧ _root_.Erdos872.IsPrimitive n (insert x claimed) := by
  classical simp [legal]

/-- Extended 4-action saturation game predicate: Shortener can hold the final claimed size to at
most `k` against Prolonger holding `b` extra-move tokens, unlimited forced-Shortener turns, and
unlimited upward-closed multiple deletions from `pool`. -/
def CanHold (n : ℕ) : ℕ → ℕ → Finset ℕ → Finset ℕ → ℕ → Prop :=
  Nat.rec (motive := fun _ => ℕ → Finset ℕ → Finset ℕ → ℕ → Prop)
    (fun _ claimed _ k => claimed.card ≤ k)
    (fun _ next b claimed pool k =>
      let L := legal n claimed pool
      if L = ∅ then
        claimed.card ≤ k
      else
        (∀ x ∈ L,
          let c' := insert x claimed
          let p' := pool.erase x
          let L' := legal n c' p'
          if L' = ∅ then c'.card ≤ k
          else ∃ y ∈ L', next b (insert y c') (p'.erase y) k) ∧
        (0 < b → ∀ x ∈ L, next (b - 1) (insert x claimed) (pool.erase x) k) ∧
        (∃ y ∈ L, next b (insert y claimed) (pool.erase y) k) ∧
        (∀ d ≥ 2, (∃ z ∈ pool, d ∣ z) →
          next b claimed (pool.filter (fun z => ¬ d ∣ z)) k))

private theorem hold872_succ (n fuel b : ℕ) (claimed pool : Finset ℕ) (k : ℕ) :
    CanHold n (fuel + 1) b claimed pool k =
      let L := legal n claimed pool
      if L = ∅ then
        claimed.card ≤ k
      else
        (∀ x ∈ L,
          let c' := insert x claimed
          let p' := pool.erase x
          let L' := legal n c' p'
          if L' = ∅ then c'.card ≤ k
          else ∃ y ∈ L', CanHold n fuel b (insert y c') (p'.erase y) k) ∧
        (0 < b → ∀ x ∈ L, CanHold n fuel (b - 1) (insert x claimed) (pool.erase x) k) ∧
        (∃ y ∈ L, CanHold n fuel b (insert y claimed) (pool.erase y) k) ∧
        (∀ d ≥ 2, (∃ z ∈ pool, d ∣ z) →
          CanHold n fuel b claimed (pool.filter (fun z => ¬ d ∣ z)) k) := rfl

lemma canHold_claimed_le {n fuel b k : ℕ} {claimed pool : Finset ℕ}
    (h : CanHold n fuel b claimed pool k) : claimed.card ≤ k := by
  induction fuel generalizing b claimed pool with
  | zero => exact h
  | succ fuel ih =>
    simp only [hold872_succ] at h
    split_ifs at h with hL
    · exact h
    · obtain ⟨y, _, hy⟩ := h.2.2.1
      exact le_trans (Finset.card_le_card (Finset.subset_insert y claimed)) (ih hy)

lemma canHold_of_legal_empty {n fuel b k : ℕ} {claimed pool : Finset ℕ}
    (hL : legal n claimed pool = ∅) (hc : claimed.card ≤ k) :
    CanHold n fuel b claimed pool k := by
  cases fuel with
  | zero => exact hc
  | succ _ => simp [hold872_succ, hL, hc]

lemma canHold_mono_k {n fuel b k₁ k₂ : ℕ} {claimed pool : Finset ℕ}
    (hk : k₁ ≤ k₂) (h : CanHold n fuel b claimed pool k₁) :
    CanHold n fuel b claimed pool k₂ := by
  induction fuel generalizing b claimed pool with
  | zero => exact le_trans h hk
  | succ fuel ih =>
    simp only [hold872_succ] at h ⊢
    split_ifs at h ⊢ with hL
    · exact le_trans h hk
    · refine ⟨fun x hx => ?_, fun hb x hx => ih (h.2.1 hb x hx), ?_,
        fun d hd hex => ih (h.2.2.2 d hd hex)⟩
      · have hx' := h.1 x hx
        split_ifs at hx' ⊢ with hL'
        · exact le_trans hx' hk
        · obtain ⟨y, hy, hcy⟩ := hx'; exact ⟨y, hy, ih hcy⟩
      · obtain ⟨y, hy, hcy⟩ := h.2.2.1; exact ⟨y, hy, ih hcy⟩

lemma canHold_trivial (n fuel b : ℕ) (claimed pool : Finset ℕ) :
    CanHold n fuel b claimed pool (claimed.card + pool.card) := by
  induction fuel generalizing b claimed pool with
  | zero => exact Nat.le_add_right _ _
  | succ fuel ih =>
    simp only [hold872_succ]
    split_ifs with hL
    · exact Nat.le_add_right _ _
    · have hne : (legal n claimed pool).Nonempty := Finset.nonempty_iff_ne_empty.mpr hL
      refine ⟨fun x hx => ?_, fun _ x hx => ?_, ?_, fun d _ _ => ?_⟩
      · have hxp : x ∈ pool := (mem_legal.mp hx).1
        have h1 : (insert x claimed).card ≤ claimed.card + 1 := Finset.card_insert_le _ _
        have h2 : (pool.erase x).card = pool.card - 1 := Finset.card_erase_of_mem hxp
        have h3 : 0 < pool.card := Finset.card_pos.mpr ⟨x, hxp⟩
        split_ifs with hL'
        · omega
        · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hL'
          have hyp : y ∈ pool.erase x := (mem_legal.mp hy).1
          have h4 : (insert y (insert x claimed)).card ≤ (insert x claimed).card + 1 := Finset.card_insert_le _ _
          have h5 : ((pool.erase x).erase y).card = (pool.erase x).card - 1 := Finset.card_erase_of_mem hyp
          have h6 : 0 < (pool.erase x).card := Finset.card_pos.mpr ⟨y, hyp⟩
          exact ⟨y, hy, canHold_mono_k (by omega) (ih b (insert y (insert x claimed)) ((pool.erase x).erase y))⟩
      · have hxp : x ∈ pool := (mem_legal.mp hx).1
        have h1 : (insert x claimed).card ≤ claimed.card + 1 := Finset.card_insert_le _ _
        have h2 : (pool.erase x).card = pool.card - 1 := Finset.card_erase_of_mem hxp
        have h3 : 0 < pool.card := Finset.card_pos.mpr ⟨x, hxp⟩
        exact canHold_mono_k (by omega) (ih (b - 1) (insert x claimed) (pool.erase x))
      · obtain ⟨y, hy⟩ := hne
        have hyp : y ∈ pool := (mem_legal.mp hy).1
        have h1 : (insert y claimed).card ≤ claimed.card + 1 := Finset.card_insert_le _ _
        have h2 : (pool.erase y).card = pool.card - 1 := Finset.card_erase_of_mem hyp
        have h3 : 0 < pool.card := Finset.card_pos.mpr ⟨y, hyp⟩
        exact ⟨y, hy, canHold_mono_k (by omega) (ih b (insert y claimed) (pool.erase y))⟩
      · exact canHold_mono_k (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
          (ih b claimed (pool.filter (fun z => ¬ d ∣ z)))

lemma canHold_fuel_indep {n fuel₁ fuel₂ b k : ℕ} {claimed pool : Finset ℕ}
    (hf₁ : pool.card ≤ fuel₁) (hf₂ : pool.card ≤ fuel₂)
    (h : CanHold n fuel₁ b claimed pool k) :
    CanHold n fuel₂ b claimed pool k := by
  induction fuel₁ generalizing fuel₂ b claimed pool with
  | zero =>
    have hp0 : pool = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf₁)
    have hL : legal n claimed pool = ∅ := by subst hp0; classical simp [legal]
    exact canHold_of_legal_empty hL h
  | succ f₁ ih =>
    by_cases hL : legal n claimed pool = ∅
    · exact canHold_of_legal_empty hL (canHold_claimed_le h)
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hL
      have hp_pos : 0 < pool.card := Finset.card_pos.mpr ⟨w, (mem_legal.mp hw).1⟩
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        simp only [hold872_succ, hL, ite_false] at h ⊢
        refine ⟨fun x hx => ?_, fun hb x hx => ?_, ?_, fun d hd hex => ?_⟩
        · have hx' := h.1 x hx
          have hpx : (pool.erase x).card < pool.card := Finset.card_erase_lt_of_mem (mem_legal.mp hx).1
          split_ifs at hx' ⊢ with hL'
          · exact hx'
          · obtain ⟨y, hy, hcy⟩ := hx'
            have hpy : ((pool.erase x).erase y).card < (pool.erase x).card :=
              Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
            exact ⟨y, hy, ih (by omega) (by omega) hcy⟩
        · have hpx : (pool.erase x).card < pool.card := Finset.card_erase_lt_of_mem (mem_legal.mp hx).1
          exact ih (by omega) (by omega) (h.2.1 hb x hx)
        · obtain ⟨y, hy, hcy⟩ := h.2.2.1
          have hpy : (pool.erase y).card < pool.card := Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
          exact ⟨y, hy, ih (by omega) (by omega) hcy⟩
        · obtain ⟨z, hzp, hdz⟩ := hex
          have hlt : (pool.filter (fun u => ¬ d ∣ u)).card < pool.card :=
            Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z, hzp, not_not.mpr hdz⟩)
          exact ih (by omega) (by omega) (h.2.2.2 d hd ⟨z, hzp, hdz⟩)

private lemma exists_canHold_start (n b : ℕ) :
    ∃ k, CanHold n (Icc 2 n).card b ∅ (Icc 2 n) k :=
  ⟨(∅ : Finset ℕ).card + (Icc 2 n).card, canHold_trivial n (Icc 2 n).card b ∅ (Icc 2 n)⟩

/-- Minimax value of the extended 4-action game on `{2, ..., n}` with `b` extra Prolonger tokens. -/
noncomputable def F (n b : ℕ) : ℕ :=
  open scoped Classical in Nat.find (exists_canHold_start n b)

lemma F_spec (n b : ℕ) : CanHold n (Icc 2 n).card b ∅ (Icc 2 n) (F n b) := by
  classical exact Nat.find_spec (exists_canHold_start n b)

lemma F_le_of_canHold {n b k : ℕ} (h : CanHold n (Icc 2 n).card b ∅ (Icc 2 n) k) :
    F n b ≤ k := by
  classical exact Nat.find_min' (exists_canHold_start n b) h

lemma F_le_n (n b : ℕ) : F n b ≤ n := by
  have h := F_le_of_canHold (canHold_trivial n (Icc 2 n).card b ∅ (Icc 2 n))
  simp only [Finset.card_empty, zero_add, Nat.card_Icc] at h
  omega

private lemma gameValueAux_le_of_canHold {n m fuel b k : ℕ} {claimed pool : Finset ℕ}
    (hm : pool.card ≤ m) (hf : pool.card ≤ fuel) (h : CanHold n fuel b claimed pool k) :
    _root_.Erdos872.gameValueAux (n := n) m true ⟨claimed, pool⟩ ≤ k := by
  induction m using Nat.strong_induction_on generalizing fuel b claimed pool with
  | h m ih =>
    cases m with
    | zero =>
      simp only [_root_.Erdos872.gameValueAux]; exact canHold_claimed_le h
    | succ m' =>
      simp only [_root_.Erdos872.gameValueAux]
      split_ifs with hL
      · have hLne : legal n claimed pool ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hL
        obtain ⟨w, hw⟩ := hL
        have hp_pos : 0 < pool.card := Finset.card_pos.mpr ⟨w, (mem_legal.mp hw).1⟩
        cases fuel with
        | zero => omega
        | succ f =>
          simp only [hold872_succ, hLne, ite_false] at h
          apply Finset.max'_le
          intro v hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          have hx' := h.1 x hx
          have hpx_card : (pool.erase x).card = pool.card - 1 := Finset.card_erase_of_mem (mem_legal.mp hx).1
          cases m' with
          | zero =>
            simp only [_root_.Erdos872.gameValueAux, _root_.Erdos872.applyMove]
            have hp0 : pool.erase x = ∅ := Finset.card_eq_zero.mp (by omega)
            have hL' : legal n (insert x claimed) (pool.erase x) = ∅ := by rw [hp0]; classical simp [legal]
            simp only [hL', ite_true] at hx'; exact hx'
          | succ m'' =>
            simp only [_root_.Erdos872.gameValueAux, _root_.Erdos872.applyMove, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false]
            split_ifs with hL'
            · have hL'ne : legal n (insert x claimed) (pool.erase x) ≠ ∅ :=
                Finset.nonempty_iff_ne_empty.mp hL'
              simp only [hL'ne, ite_false] at hx'
              obtain ⟨y, hy, hcy⟩ := hx'
              have hpy_card : ((pool.erase x).erase y).card = (pool.erase x).card - 1 :=
                Finset.card_erase_of_mem (mem_legal.mp hy).1
              have hpy_pos : 0 < (pool.erase x).card := Finset.card_pos.mpr ⟨y, (mem_legal.mp hy).1⟩
              have hmem : _root_.Erdos872.gameValueAux (n := n) m'' true ⟨insert y (insert x claimed), (pool.erase x).erase y⟩ ∈
                  (_root_.Erdos872.legalMoves ⟨insert x claimed, pool.erase x⟩).image
                    (fun z => _root_.Erdos872.gameValueAux (n := n) m'' true (_root_.Erdos872.applyMove ⟨insert x claimed, pool.erase x⟩ z)) :=
                Finset.mem_image.mpr ⟨y, hy, rfl⟩
              exact le_trans (Finset.min'_le _ _ hmem) (ih m'' (by omega) (by omega) (by omega) hcy)
            · have hL'e : legal n (insert x claimed) (pool.erase x) = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp hL'
              simp only [hL'e, ite_true] at hx'; exact hx'
      · exact canHold_claimed_le h

/-- The upstream game value `Erdos872.L n` is bounded above by `F n 1`. -/
lemma L_le_F_one (n : ℕ) : _root_.Erdos872.L n ≤ F n 1 :=
  gameValueAux_le_of_canHold le_rfl le_rfl (F_spec n 1)

private lemma dvd_mul_iff_div_gcd_dvd {a r m : ℕ} (ha : 0 < a) (_hr : 0 < r) :
    a ∣ r * m ↔ a / Nat.gcd a r ∣ m := by
  set g := Nat.gcd a r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r ha
  have hag : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a r)).symm
  have hrg : r = g * (r / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a r)).symm
  have hcop : Nat.Coprime (a / g) (r / g) := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro hd
    have h1 : g * (a / g) ∣ g * ((r / g) * m) := by rw [← hag, ← mul_assoc, ← hrg]; exact hd
    exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg).mp h1)
  · intro hd
    rw [hag, hrg, mul_assoc]; exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_right hd _)

/-- Local claimed set inside cone `r` projected to `{2, ..., n / r}`. -/
def projClaimed (n r : ℕ) (claimed : Finset ℕ) : Finset ℕ :=
  (Icc 2 (n / r)).filter fun m => r * m ∈ claimed

/-- Local remaining pool inside cone `r` projected to `{2, ..., n / r}`. -/
def projPool (n r : ℕ) (claimed pool : Finset ℕ) : Finset ℕ :=
  (Icc 2 (n / r)).filter fun m => r * m ∈ pool ∧ ∀ w ∈ claimed, ¬ (r ∣ w) → ¬ (w ∣ r * m)

private lemma mem_legal_of_insert_erase {n x z : ℕ} {claimed pool : Finset ℕ}
    (hprim : _root_.Erdos872.IsPrimitive n claimed)
    (hz : z ∈ legal n (insert x claimed) (pool.erase x)) :
    z ∈ legal n claimed pool := by
  rw [mem_legal] at hz ⊢
  refine ⟨mem_of_mem_erase hz.1, Finset.insert_subset (hz.2.1 (mem_insert_self _ _)) hprim.1, ?_⟩
  intro a ha b hb hab hd
  have ha' : a ∈ insert z (insert x claimed) := by
    rcases mem_insert.mp ha with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem h)
  have hb' : b ∈ insert z (insert x claimed) := by
    rcases mem_insert.mp hb with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem h)
  exact hz.2.2 a ha' b hb' hab hd

private lemma mem_legal_other_cone_root {n K r r₀ y : ℕ} {claimed pool : Finset ℕ}
    (hK : 1 ≤ K) (hpool_sub : pool ⊆ Icc 2 n)
    (hr : r ∈ canonicalRoots n K) (hr₀ : r₀ ∈ canonicalRoots n K) (hne : r ≠ r₀)
    (hrleg : r ∈ legal n claimed pool) (hy : y ∈ legal n claimed pool) (hyc : y ∈ cone n r₀) :
    r ∈ legal n (insert y claimed) (pool.erase y) := by
  have hrc := mem_cone_self hK hr
  have hne_ry : r ≠ y := fun h => Finset.disjoint_left.mp (cone_disjoint hr hr₀ hne) hrc (h ▸ hyc)
  rw [mem_legal]
  refine ⟨mem_erase.mpr ⟨hne_ry, (mem_legal.mp hrleg).1⟩,
    Finset.insert_subset (hpool_sub (mem_legal.mp hrleg).1) (mem_legal.mp hy).2.1, ?_⟩
  intro a ha b hb hab hdvd
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact hab rfl
  · rcases mem_insert.mp hb' with rfl | hb''
    · exact cone_incomparable hr hr₀ hne hrc hyc hdvd
    · exact (mem_legal.mp hrleg).2.2 _ (mem_insert_self _ _) b (mem_insert_of_mem hb'') hab hdvd
  · rcases mem_insert.mp ha' with rfl | ha''
    · exact cone_incomparable hr₀ hr hne.symm hyc hrc hdvd
    · exact (mem_legal.mp hrleg).2.2 a (mem_insert_of_mem ha'') _ (mem_insert_self _ _) hab hdvd
  · exact (mem_legal.mp hy).2.2 a ha' b hb' hab hdvd

private lemma mem_legal_proj_iff {n K r m : ℕ} {claimed pool : Finset ℕ}
    (hprim : _root_.Erdos872.IsPrimitive n claimed)
    (hr : r ∈ canonicalRoots n K) (hm : m ∈ Icc 2 (n / r))
    (hr_not : r ∉ claimed) (_hr_nodvd : ∀ w ∈ claimed, ¬ (w ∣ r)) :
    m ∈ legal (n / r) (projClaimed n r claimed) (projPool n r claimed pool) ↔
      r * m ∈ legal n claimed pool := by
  have hrc := mem_canonicalRoots.mp hr
  have hrpos : 0 < r := by have := hrc.1; omega
  have hrm_cone : r * m ∈ cone n r :=
    mem_image.mpr ⟨m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega, (mem_Icc.mp hm).2⟩, rfl⟩
  have hrm_Icc : r * m ∈ Icc 2 n := cone_subset_Icc hrc.1 hrm_cone
  rw [mem_legal, mem_legal]
  constructor
  · rintro ⟨hmp, _, hprim_loc⟩
    obtain ⟨_, hrm_pool, hrm_ext⟩ := mem_filter.mp hmp
    refine ⟨hrm_pool, Finset.insert_subset hrm_Icc hprim.1, ?_⟩
    intro a ha b hb hab hdvd
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact hab rfl
    · obtain ⟨m', rfl⟩ := dvd_trans (dvd_mul_right r m) hdvd
      have hb_Icc := hprim.1 hb'
      have hm'2 : 2 ≤ m' := by
        by_contra hlt; push Not at hlt; interval_cases m'
        · simp at hb_Icc
        · simp only [mul_one] at hb'; exact hr_not hb'
      have hm'_mem : m' ∈ projClaimed n r claimed := mem_filter.mpr ⟨mem_Icc.mpr ⟨hm'2,
        (Nat.le_div_iff_mul_le hrpos).mpr (by rw [mul_comm]; exact (mem_Icc.mp hb_Icc).2)⟩, hb'⟩
      exact hprim_loc m (mem_insert_self _ _) m' (mem_insert_of_mem hm'_mem)
        (fun h => hab (by rw [h])) ((Nat.mul_dvd_mul_iff_left hrpos).mp hdvd)
    · by_cases hra : r ∣ a
      · obtain ⟨m', rfl⟩ := hra
        have ha_Icc := hprim.1 ha'
        have hm'2 : 2 ≤ m' := by
          by_contra hlt; push Not at hlt; interval_cases m'
          · simp at ha_Icc
          · simp only [mul_one] at ha'; exact hr_not ha'
        have hm'_mem : m' ∈ projClaimed n r claimed := mem_filter.mpr ⟨mem_Icc.mpr ⟨hm'2,
          (Nat.le_div_iff_mul_le hrpos).mpr (by rw [mul_comm]; exact (mem_Icc.mp ha_Icc).2)⟩, ha'⟩
        exact hprim_loc m' (mem_insert_of_mem hm'_mem) m (mem_insert_self _ _)
          (fun h => hab (by rw [h])) ((Nat.mul_dvd_mul_iff_left hrpos).mp hdvd)
      · exact hrm_ext a ha' hra hdvd
    · exact hprim.2 a ha' b hb' hab hdvd
  · rintro ⟨hrm_pool, _, hprim_glob⟩
    refine ⟨mem_filter.mpr ⟨hm, hrm_pool, fun w hw hnrw hdvd =>
      hprim_glob w (mem_insert_of_mem hw) (r * m) (mem_insert_self _ _)
        (fun h => hnrw (h ▸ dvd_mul_right r m)) hdvd⟩,
      Finset.insert_subset hm (filter_subset _ _), ?_⟩
    intro a ha b hb hab hdvd
    have ha' : r * a ∈ insert (r * m) claimed :=
      (mem_insert.mp ha).elim (fun h => h ▸ mem_insert_self _ _) (fun h => mem_insert_of_mem (mem_filter.mp h).2)
    have hb' : r * b ∈ insert (r * m) claimed :=
      (mem_insert.mp hb).elim (fun h => h ▸ mem_insert_self _ _) (fun h => mem_insert_of_mem (mem_filter.mp h).2)
    exact hprim_glob (r * a) ha' (r * b) hb' (fun h => hab (mul_left_cancel₀ hrpos.ne' h))
      (Nat.mul_dvd_mul_left r hdvd)

/-- Maximum quotient `n / r` over alive untouched cones `A`. -/
def maxQ (n : ℕ) (A : Finset ℕ) : ℕ :=
  A.sup fun r => n / r

/-- Weighted cone potential `2 ∑_{r ∈ O} (n / r) + ∑_{r ∈ A} (n / r) + max_{r ∈ A} (n / r)`. -/
def pot (n : ℕ) (A O : Finset ℕ) : ℕ :=
  2 * (∑ r ∈ O, n / r) + (∑ r ∈ A, n / r) + maxQ n A

private lemma pot_mono_A {n : ℕ} {A₁ A₂ O : Finset ℕ} (hsub : A₁ ⊆ A₂) :
    pot n A₁ O ≤ pot n A₂ O := by
  unfold pot maxQ
  have h1 := Finset.sum_le_sum_of_subset (f := fun r => n / r) hsub
  have h2 := Finset.sup_mono (f := fun r => n / r) hsub
  omega

private lemma pot_open_empty {n r₁ : ℕ} {A O : Finset ℕ}
    (hr₁A : r₁ ∈ A) (hr₁O : r₁ ∉ O) (hemp : A.erase r₁ = ∅) :
    pot n ∅ (insert r₁ O) ≤ pot n A O := by
  have hAeq : A = {r₁} := by
    ext x; constructor
    · intro hx; rw [mem_singleton]; by_contra hne; exact Finset.notMem_empty x (hemp ▸ mem_erase.mpr ⟨hne, hx⟩)
    · intro hx; rw [mem_singleton.mp hx]; exact hr₁A
  subst hAeq
  simp only [pot, maxQ, Finset.sum_insert hr₁O, Finset.sum_empty, Finset.sum_singleton,
    Finset.sup_empty, Finset.sup_singleton, bot_eq_zero]
  omega

private lemma pot_open_kill {n r₁ r₂ : ℕ} {A O : Finset ℕ}
    (hr₁A : r₁ ∈ A) (hr₁O : r₁ ∉ O) (hr₂ : r₂ ∈ A.erase r₁)
    (hmax : ∀ r ∈ A.erase r₁, n / r ≤ n / r₂) :
    pot n ((A.erase r₁).erase r₂) (insert r₁ O) ≤ pot n A O := by
  have hsumA : ∑ r ∈ A, n / r = n / r₁ + n / r₂ + ∑ r ∈ (A.erase r₁).erase r₂, n / r := by
    rw [← Finset.add_sum_erase A (fun r => n / r) hr₁A,
      ← Finset.add_sum_erase (A.erase r₁) (fun r => n / r) hr₂, add_assoc]
  have hsumO : ∑ r ∈ insert r₁ O, n / r = n / r₁ + ∑ r ∈ O, n / r := Finset.sum_insert hr₁O
  have hle1 : n / r₁ ≤ maxQ n A := Finset.le_sup (f := fun r => n / r) hr₁A
  have hle2 : maxQ n ((A.erase r₁).erase r₂) ≤ n / r₂ :=
    Finset.sup_le fun r hr => hmax r (mem_of_mem_erase hr)
  unfold pot; omega

/-- Inductive simulation state for the quotient-cone strategy on `{2, ..., n}`. -/
structure SimState (n K b : ℕ) (claimed pool : Finset ℕ) where
  T : Finset ℕ
  A : Finset ℕ
  O : Finset ℕ
  hprim : _root_.Erdos872.IsPrimitive n claimed
  hpool_sub : pool ⊆ Icc 2 n
  hT_sub : T ⊆ canonicalRoots n K
  hA_sub : A ⊆ canonicalRoots n K
  hO_sub : O ⊆ canonicalRoots n K
  hdisj_TA : Disjoint T A
  hdisj_TO : Disjoint T O
  hdisj_AO : Disjoint A O
  hTb : T.card + b ≤ 1
  hA_spec : ∀ r ∈ A, r ∈ legal n claimed pool ∧ Disjoint claimed (cone n r) ∧
    CanHold (n / r) (projPool n r claimed pool).card 1
      (projClaimed n r claimed) (projPool n r claimed pool) (F (n / r) 1)
  hO_spec : ∀ r ∈ O, (projClaimed n r claimed).Nonempty ∧
    CanHold (n / r) (projPool n r claimed pool).card 0
      (projClaimed n r claimed) (projPool n r claimed pool) (F (n / r) 1)
  hD_spec : ∀ r ∈ canonicalRoots n K, r ∉ T → r ∉ A → r ∉ O →
    (claimed ∩ cone n r).card ≤ 1 ∧ Disjoint (legal n claimed pool) (cone n r)

private lemma sim_O_nodvd {n K b r : ℕ} {claimed pool : Finset ℕ}
    (S : SimState n K b claimed pool) (hrO : r ∈ S.O) :
    r ∉ claimed ∧ ∀ w ∈ claimed, ¬ (w ∣ r) := by
  obtain ⟨m₀, hm₀⟩ := (S.hO_spec r hrO).1
  obtain ⟨hm₀Icc, hrm₀⟩ := mem_filter.mp hm₀
  have hm₀2 : 2 ≤ m₀ := (mem_Icc.mp hm₀Icc).1
  have hr2 : 2 ≤ r := (mem_canonicalRoots.mp (S.hO_sub hrO)).1
  refine ⟨fun hrc => S.hprim.2 r hrc (r * m₀) hrm₀ (by nlinarith) (dvd_mul_right r m₀), ?_⟩
  intro w hw hwr
  have hle : w ≤ r := Nat.le_of_dvd (by omega) hwr
  exact S.hprim.2 w hw (r * m₀) hrm₀ (by nlinarith) (dvd_trans hwr (dvd_mul_right r m₀))

private lemma sim_A_nodvd {n K b r : ℕ} {claimed pool : Finset ℕ}
    (hK : 1 ≤ K) (S : SimState n K b claimed pool) (hrA : r ∈ S.A) :
    r ∉ claimed ∧ ∀ w ∈ claimed, ¬ (w ∣ r) := by
  have hrleg := (S.hA_spec r hrA).1
  have hdisj := (S.hA_spec r hrA).2.1
  have hnot : r ∉ claimed := fun hrc =>
    Finset.disjoint_left.mp hdisj hrc (mem_cone_self hK (S.hA_sub hrA))
  refine ⟨hnot, fun w hw hwr =>
    (mem_legal.mp hrleg).2.2 w (mem_insert_of_mem hw) r (mem_insert_self _ _) (fun h => hnot (h ▸ hw)) hwr⟩

private lemma proj_step_other_cone {n K r r₀ y : ℕ} {claimed pool : Finset ℕ}
    (hr : r ∈ canonicalRoots n K) (hr₀ : r₀ ∈ canonicalRoots n K) (hne : r ≠ r₀)
    (hy : y ∈ cone n r₀) :
    projClaimed n r (insert y claimed) = projClaimed n r claimed ∧
    projPool n r (insert y claimed) (pool.erase y) = projPool n r claimed pool := by
  have hdisj := cone_disjoint hr hr₀ hne
  constructor
  · ext m; simp only [projClaimed, mem_filter, mem_insert]
    exact ⟨fun ⟨hm, h⟩ => ⟨hm, h.elim (fun heq => absurd (heq ▸ hy)
      (Finset.disjoint_left.mp hdisj (mem_image.mpr ⟨m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega, (mem_Icc.mp hm).2⟩, rfl⟩))) id⟩,
      fun ⟨hm, h⟩ => ⟨hm, Or.inr h⟩⟩
  · ext m; simp only [projPool, mem_filter, mem_erase, mem_insert]
    constructor
    · rintro ⟨hm, ⟨_, hpool⟩, hnodvd⟩; exact ⟨hm, hpool, fun w hw hnr => hnodvd w (Or.inr hw) hnr⟩
    · rintro ⟨hm, hpool, hnodvd⟩
      have hrm : r * m ∈ cone n r := mem_image.mpr ⟨m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega, (mem_Icc.mp hm).2⟩, rfl⟩
      refine ⟨hm, ⟨fun h => Finset.disjoint_left.mp hdisj hrm (h ▸ hy), hpool⟩, fun w hw hnr => ?_⟩
      rcases hw with rfl | hw'
      · exact cone_incomparable hr₀ hr hne.symm hy hrm
      · exact hnodvd w hw' hnr

private lemma proj_step_same_cone {n K r m₀ : ℕ} {claimed pool : Finset ℕ}
    (hr : r ∈ canonicalRoots n K) (hm₀ : m₀ ∈ Icc 2 (n / r)) :
    projClaimed n r (insert (r * m₀) claimed) = insert m₀ (projClaimed n r claimed) ∧
    projPool n r (insert (r * m₀) claimed) (pool.erase (r * m₀)) = (projPool n r claimed pool).erase m₀ := by
  have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hr).1; omega
  constructor
  · ext m; simp only [projClaimed, mem_filter, mem_insert]
    exact ⟨fun ⟨hm, h⟩ => h.elim (fun heq => Or.inl (mul_left_cancel₀ hrpos.ne' heq)) (fun h' => Or.inr ⟨hm, h'⟩),
      fun h => h.elim (fun heq => by subst m; exact ⟨hm₀, Or.inl rfl⟩) (fun ⟨hm, h'⟩ => ⟨hm, Or.inr h'⟩)⟩
  · ext m; simp only [projPool, mem_filter, mem_erase, mem_insert]
    exact ⟨fun ⟨hm, ⟨hne, hpool⟩, hnodvd⟩ => ⟨fun h => hne (by rw [h]), hm, hpool, fun w hw hnr => hnodvd w (Or.inr hw) hnr⟩,
      fun ⟨hne, hm, hpool, hnodvd⟩ => ⟨hm, ⟨fun h => hne (mul_left_cancel₀ hrpos.ne' h), hpool⟩,
        fun w hw hnr => hw.elim (fun heq => absurd (heq ▸ dvd_mul_right r m₀) hnr) (fun hw' => hnodvd w hw' hnr)⟩⟩

private lemma canHold_step_filter_dvd {q b k d : ℕ} {claimed pool : Finset ℕ}
    (h : CanHold q pool.card b claimed pool k) (hd : 2 ≤ d) :
    CanHold q (pool.filter (fun z => ¬ d ∣ z)).card b claimed (pool.filter (fun z => ¬ d ∣ z)) k := by
  by_cases hex : ∃ z ∈ pool, d ∣ z
  · by_cases hL : legal q claimed pool = ∅
    · refine canHold_of_legal_empty ?_ (canHold_claimed_le h)
      ext x; simp only [mem_legal, Finset.notMem_empty, iff_false, not_and]
      intro hx hp; have : x ∈ legal q claimed pool := mem_legal.mpr ⟨(mem_filter.mp hx).1, hp⟩
      rw [hL] at this; exact Finset.notMem_empty _ this
    · obtain ⟨z, hzp, hdz⟩ := hex
      have hp_pos : 0 < pool.card := Finset.card_pos.mpr ⟨z, hzp⟩
      have hcard_lt : (pool.filter (fun u => ¬ d ∣ u)).card < pool.card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z, hzp, not_not.mpr hdz⟩)
      have h1 : CanHold q (pool.card - 1 + 1) b claimed pool k := by rwa [Nat.sub_add_cancel hp_pos]
      simp only [hold872_succ, hL, ite_false] at h1
      exact canHold_fuel_indep (by omega) le_rfl (h1.2.2.2 d hd ⟨z, hzp, hdz⟩)
  · have heq : pool.filter (fun z => ¬ d ∣ z) = pool :=
      Finset.filter_eq_self.mpr fun z hz hdz => hex ⟨z, hz, hdz⟩
    simpa [heq] using h

private lemma proj_step_W {n K r y : ℕ} {claimed pool : Finset ℕ}
    (hr : r ∈ canonicalRoots n K) (hy_Icc : y ∈ Icc 2 n) (hy_not : y ∉ cone n r) :
    projClaimed n r (insert y claimed) = projClaimed n r claimed ∧
    projPool n r (insert y claimed) (pool.erase y) =
      (projPool n r claimed pool).filter (fun m => ¬ (y / Nat.gcd y r) ∣ m) := by
  have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hr).1; omega
  have hypos : 0 < y := by have := (mem_Icc.mp hy_Icc).1; omega
  have hnot_ry : ¬ (r ∣ y) := fun h =>
    hy_not ((mem_cone_iff hrpos).mpr ⟨h, by have := (mem_Icc.mp hy_Icc).1; omega, (mem_Icc.mp hy_Icc).2⟩)
  constructor
  · ext m; simp only [projClaimed, mem_filter, mem_insert]
    exact ⟨fun ⟨hm, h⟩ => ⟨hm, h.elim (fun heq => absurd
      (heq ▸ mem_image.mpr ⟨m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega, (mem_Icc.mp hm).2⟩, rfl⟩) hy_not) id⟩,
      fun ⟨hm, h⟩ => ⟨hm, Or.inr h⟩⟩
  · ext m; simp only [projPool, mem_filter, mem_erase, mem_insert]
    constructor
    · rintro ⟨hm, ⟨_, hpool⟩, hnodvd⟩
      refine ⟨⟨hm, hpool, fun w hw hnr => hnodvd w (Or.inr hw) hnr⟩, ?_⟩
      rw [← dvd_mul_iff_div_gcd_dvd hypos hrpos]; exact hnodvd y (Or.inl rfl) hnot_ry
    · rintro ⟨⟨hm, hpool, hnodvd⟩, hnd⟩
      refine ⟨hm, ⟨fun h => hnot_ry (h ▸ dvd_mul_right r m), hpool⟩, fun w hw hnr => ?_⟩
      rcases hw with rfl | hw'
      · rwa [dvd_mul_iff_div_gcd_dvd hypos hrpos]
      · exact hnodvd w hw' hnr

private lemma div_gcd_ge_two {a r : ℕ} (ha : 0 < a) (hnd : ¬ (a ∣ r)) : 2 ≤ a / Nat.gcd a r := by
  have hpos : 0 < a / Nat.gcd a r := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a r))
    (Nat.gcd_pos_of_pos_left r ha)
  by_contra hlt; push Not at hlt
  have heq1 : a / Nat.gcd a r = 1 := by omega
  have ha_eq : a = Nat.gcd a r := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_left a r); rw [heq1, mul_one] at this; exact this.symm
  exact hnd (ha_eq ▸ Nat.gcd_dvd_right a r)

private lemma sim_step_W {n K b y : ℕ} {claimed pool : Finset ℕ}
    (S : SimState n K b claimed pool)
    (hy : y ∈ legal n claimed pool) (hyW : ∀ r ∈ canonicalRoots n K, y ∉ cone n r) :
    ∃ S' : SimState n K b (insert y claimed) (pool.erase y),
      pot n S'.A S'.O ≤ pot n S.A S.O := by
  classical
  have hy_prim := (mem_legal.mp hy).2
  have hy_Icc : y ∈ Icc 2 n := S.hpool_sub (mem_legal.mp hy).1
  have hypos : 0 < y := by have := (mem_Icc.mp hy_Icc).1; omega
  set A' := S.A.filter fun r => ¬ (y ∣ r)
  have hA'_sub : A' ⊆ S.A := filter_subset _ _
  refine ⟨{
    T := S.T, A := A', O := S.O, hprim := hy_prim
    hpool_sub := Subset.trans (erase_subset _ _) S.hpool_sub
    hT_sub := S.hT_sub, hA_sub := Subset.trans hA'_sub S.hA_sub, hO_sub := S.hO_sub
    hdisj_TA := S.hdisj_TA.mono_right hA'_sub, hdisj_TO := S.hdisj_TO
    hdisj_AO := S.hdisj_AO.mono_left hA'_sub, hTb := S.hTb
    hA_spec := fun r hr => by
      obtain ⟨hrA, hnyr⟩ := mem_filter.mp hr
      have hrR := S.hA_sub hrA
      have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hrR).1; omega
      obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
      have hnot_ry : ¬ (r ∣ y) := fun h =>
        hyW r hrR ((mem_cone_iff hrpos).mpr ⟨h, by have := (mem_Icc.mp hy_Icc).1; omega, (mem_Icc.mp hy_Icc).2⟩)
      have hrleg' : r ∈ legal n (insert y claimed) (pool.erase y) := by
        rw [mem_legal]
        refine ⟨mem_erase.mpr ⟨fun h => hnot_ry (h ▸ dvd_rfl), (mem_legal.mp hrleg).1⟩,
          Finset.insert_subset (S.hpool_sub (mem_legal.mp hrleg).1) hy_prim.1, ?_⟩
        intro a ha b hb hab hdvd
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact hab rfl
        · rcases mem_insert.mp hb' with rfl | hb''
          · exact hnot_ry hdvd
          · exact (mem_legal.mp hrleg).2.2 _ (mem_insert_self _ _) b (mem_insert_of_mem hb'') hab hdvd
        · rcases mem_insert.mp ha' with rfl | ha''
          · exact hnyr hdvd
          · exact (mem_legal.mp hrleg).2.2 a (mem_insert_of_mem ha'') _ (mem_insert_self _ _) hab hdvd
        · exact hy_prim.2 a ha' b hb' hab hdvd
      obtain ⟨hprojC, hprojP⟩ := proj_step_W hrR hy_Icc (hyW r hrR) (claimed := claimed) (pool := pool)
      refine ⟨hrleg', Finset.disjoint_insert_left.mpr ⟨hyW r hrR, hdisj⟩, ?_⟩
      rw [hprojC, hprojP]; exact canHold_step_filter_dvd hch (div_gcd_ge_two hypos hnyr)
    hO_spec := fun r hrO => by
      have hrR := S.hO_sub hrO
      obtain ⟨hne, hch⟩ := S.hO_spec r hrO
      obtain ⟨hprojC, hprojP⟩ := proj_step_W hrR hy_Icc (hyW r hrR) (claimed := claimed) (pool := pool)
      have hnyr : ¬ (y ∣ r) := by
        obtain ⟨m₀, hm₀⟩ := hne; obtain ⟨hm₀Icc, hrm₀⟩ := mem_filter.mp hm₀
        intro hdvd
        have hne' : y ≠ r * m₀ := fun h => hyW r hrR (h ▸ mem_image.mpr ⟨m₀,
          mem_Icc.mpr ⟨by have := (mem_Icc.mp hm₀Icc).1; omega, (mem_Icc.mp hm₀Icc).2⟩, rfl⟩)
        exact hy_prim.2 y (mem_insert_self _ _) (r * m₀) (mem_insert_of_mem hrm₀) hne'
          (dvd_trans hdvd (dvd_mul_right r m₀))
      refine ⟨by rw [hprojC]; exact hne, ?_⟩
      rw [hprojC, hprojP]; exact canHold_step_filter_dvd hch (div_gcd_ge_two hypos hnyr)
    hD_spec := fun r hrR hrT hrA' hrO => by
      by_cases hrA : r ∈ S.A
      · have hyr : y ∣ r := by by_contra hny; exact hrA' (mem_filter.mpr ⟨hrA, hny⟩)
        have hdisj := (S.hA_spec r hrA).2.1
        have hcap : insert y claimed ∩ cone n r = ∅ := by
          ext z; simp only [mem_inter, mem_insert, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | hz) hzc
          · exact hyW r hrR hzc
          · exact Finset.disjoint_left.mp hdisj hz hzc
        refine ⟨by rw [hcap]; simp, Finset.disjoint_left.mpr fun z hz hzc => ?_⟩
        have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hrR).1; omega
        exact (mem_legal.mp hz).2.2 y (mem_insert_of_mem (mem_insert_self _ _)) z (mem_insert_self _ _)
          (fun h => hyW r hrR (h ▸ hzc)) (dvd_trans hyr ((mem_cone_iff hrpos).mp hzc).1)
      · obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT hrA hrO
        have hcap : insert y claimed ∩ cone n r = claimed ∩ cone n r := by
          ext z; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (hyW r hrR)) id, h2⟩,
            fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        exact ⟨by rw [hcap]; exact hcard,
          Finset.disjoint_left.mpr fun z hz hzc => Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim hz) hzc⟩
  }, pot_mono_A hA'_sub⟩

private lemma sim_step_T {n K b r₀ y : ℕ} {claimed pool : Finset ℕ}
    (hK : 1 ≤ K) (S : SimState n K b claimed pool)
    (hy : y ∈ legal n claimed pool) (hr₀ : r₀ ∈ S.T) (hyc : y ∈ cone n r₀) :
    ∃ S' : SimState n K b (insert y claimed) (pool.erase y),
      pot n S'.A S'.O ≤ pot n S.A S.O := by
  have hr₀R := S.hT_sub hr₀
  refine ⟨{
    T := S.T, A := S.A, O := S.O, hprim := (mem_legal.mp hy).2
    hpool_sub := Subset.trans (erase_subset _ _) S.hpool_sub
    hT_sub := S.hT_sub, hA_sub := S.hA_sub, hO_sub := S.hO_sub
    hdisj_TA := S.hdisj_TA, hdisj_TO := S.hdisj_TO, hdisj_AO := S.hdisj_AO, hTb := S.hTb
    hA_spec := fun r hrA => by
      have hrR := S.hA_sub hrA
      have hne : r ≠ r₀ := fun h => Finset.disjoint_left.mp S.hdisj_TA hr₀ (h ▸ hrA)
      obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
      obtain ⟨hprojC, hprojP⟩ := proj_step_other_cone hrR hr₀R hne hyc (claimed := claimed) (pool := pool)
      refine ⟨mem_legal_other_cone_root hK S.hpool_sub hrR hr₀R hne hrleg hy hyc,
        Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h hyc, hdisj⟩, ?_⟩
      rw [hprojC, hprojP]; exact hch
    hO_spec := fun r hrO => by
      have hne : r ≠ r₀ := fun h => Finset.disjoint_left.mp S.hdisj_TO hr₀ (h ▸ hrO)
      obtain ⟨hprojC, hprojP⟩ := proj_step_other_cone (S.hO_sub hrO) hr₀R hne hyc (claimed := claimed) (pool := pool)
      rw [hprojC, hprojP]; exact S.hO_spec r hrO
    hD_spec := fun r hrR hrT hrA hrO => by
      have hne : r ≠ r₀ := fun h => hrT (h ▸ hr₀)
      obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT hrA hrO
      have hcap : insert y claimed ∩ cone n r = claimed ∩ cone n r := by
        ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (fun h' => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h' hyc)) id, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
      exact ⟨by rw [hcap]; exact hcard,
        Finset.disjoint_left.mpr fun z hz hzc => Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim hz) hzc⟩
  }, le_rfl⟩

private lemma sim_kill_root {n K b r₂ : ℕ} {claimed pool : Finset ℕ}
    (hK : 1 ≤ K) (S : SimState n K b claimed pool) (hr₂ : r₂ ∈ S.A) :
    r₂ ∈ legal n claimed pool ∧
    ∃ S' : SimState n K b (insert r₂ claimed) (pool.erase r₂),
      S'.A = S.A.erase r₂ ∧ S'.O = S.O ∧ S'.T = S.T := by
  have hr₂R := S.hA_sub hr₂
  have hr₂leg := (S.hA_spec r₂ hr₂).1
  have hr₂c : r₂ ∈ cone n r₂ := mem_cone_self hK hr₂R
  refine ⟨hr₂leg, {
    T := S.T, A := S.A.erase r₂, O := S.O, hprim := (mem_legal.mp hr₂leg).2
    hpool_sub := Subset.trans (erase_subset _ _) S.hpool_sub
    hT_sub := S.hT_sub, hA_sub := Subset.trans (erase_subset _ _) S.hA_sub, hO_sub := S.hO_sub
    hdisj_TA := S.hdisj_TA.mono_right (erase_subset _ _), hdisj_TO := S.hdisj_TO
    hdisj_AO := S.hdisj_AO.mono_left (erase_subset _ _), hTb := S.hTb
    hA_spec := fun r hrA' => by
      obtain ⟨hne, hrA⟩ := mem_erase.mp hrA'
      have hrR := S.hA_sub hrA
      obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
      obtain ⟨hprojC, hprojP⟩ := proj_step_other_cone hrR hr₂R hne hr₂c (claimed := claimed) (pool := pool)
      refine ⟨mem_legal_other_cone_root hK S.hpool_sub hrR hr₂R hne hrleg hr₂leg hr₂c,
        Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp (cone_disjoint hrR hr₂R hne) h hr₂c, hdisj⟩, ?_⟩
      rw [hprojC, hprojP]; exact hch
    hO_spec := fun r hrO => by
      have hne : r ≠ r₂ := fun h => Finset.disjoint_left.mp S.hdisj_AO hr₂ (h ▸ hrO)
      obtain ⟨hprojC, hprojP⟩ := proj_step_other_cone (S.hO_sub hrO) hr₂R hne hr₂c (claimed := claimed) (pool := pool)
      rw [hprojC, hprojP]; exact S.hO_spec r hrO
    hD_spec := fun r hrR hrT hrA' hrO => by
      by_cases heq : r = r₂
      · subst heq
        have hdisj := (S.hA_spec r hr₂).2.1
        have hcap : insert r claimed ∩ cone n r = {r} := by
          ext z; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => absurd h2 (Finset.disjoint_left.mp hdisj h)),
            fun h => ⟨Or.inl h, h ▸ hr₂c⟩⟩
        refine ⟨by rw [hcap]; simp, Finset.disjoint_left.mpr fun z hz hzc => ?_⟩
        have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hrR).1; omega
        exact (mem_legal.mp hz).2.2 r (mem_insert_of_mem (mem_insert_self _ _)) z (mem_insert_self _ _)
          (fun h => (mem_erase.mp (mem_legal.mp hz).1).1 h.symm) ((mem_cone_iff hrpos).mp hzc).1
      · have hrA : r ∉ S.A := fun h => hrA' (mem_erase.mpr ⟨heq, h⟩)
        obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT hrA hrO
        have hcap : insert r₂ claimed ∩ cone n r = claimed ∩ cone n r := by
          ext z; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (fun h' => Finset.disjoint_left.mp (cone_disjoint hrR hr₂R heq) h' hr₂c)) id, h2⟩,
            fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        exact ⟨by rw [hcap]; exact hcard,
          Finset.disjoint_left.mpr fun z hz hzc => Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim hz) hzc⟩
  }, rfl, rfl, rfl⟩

/-- Shortener's global reply rule (S1 -> S2 -> S3). -/
private lemma sim_shortener_reply {n K b : ℕ} {claimed pool : Finset ℕ}
    (hK : 1 ≤ K) (S : SimState n K b claimed pool)
    (hL : (legal n claimed pool).Nonempty) :
    ∃ y ∈ legal n claimed pool,
      ∃ S' : SimState n K b (insert y claimed) (pool.erase y),
        pot n S'.A S'.O ≤ pot n S.A S.O := by
  by_cases hA : S.A.Nonempty
  · obtain ⟨r₂, hr₂A, _⟩ := Finset.exists_max_image S.A (fun r => n / r) hA
    obtain ⟨hr₂leg, S', hA', hO', _⟩ := sim_kill_root hK S hr₂A
    exact ⟨r₂, hr₂leg, S', by rw [hA', hO']; exact pot_mono_A (erase_subset _ _)⟩
  · have hA_emp : S.A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    by_cases hW : ∃ y ∈ legal n claimed pool, ∀ r ∈ canonicalRoots n K, y ∉ cone n r
    · obtain ⟨y, hy, hyW⟩ := hW; obtain ⟨S', hpot⟩ := sim_step_W S hy hyW; exact ⟨y, hy, S', hpot⟩
    · by_cases hT : ∃ y ∈ legal n claimed pool, ∃ r₀ ∈ S.T, y ∈ cone n r₀
      · obtain ⟨y, hy, r₀, hr₀T, hyc⟩ := hT; obtain ⟨S', hpot⟩ := sim_step_T hK S hy hr₀T hyc
        exact ⟨y, hy, S', hpot⟩
      · obtain ⟨y₀, hy₀⟩ := hL; push Not at hW hT
        obtain ⟨r₀, hr₀R, hy₀c⟩ := hW y₀ hy₀
        have hr₀T : r₀ ∉ S.T := fun h => hT y₀ hy₀ r₀ h hy₀c
        have hr₀A : r₀ ∉ S.A := by rw [hA_emp]; exact Finset.notMem_empty _
        have hr₀O : r₀ ∈ S.O := by
          by_contra hr₀O; exact Finset.disjoint_left.mp (S.hD_spec r₀ hr₀R hr₀T hr₀A hr₀O).2 hy₀ hy₀c
        obtain ⟨hr₀_not, hr₀_nodvd⟩ := sim_O_nodvd S hr₀O
        obtain ⟨hne_loc, hch₀⟩ := S.hO_spec r₀ hr₀O
        obtain ⟨m₀, hm₀Icc, hm₀eq⟩ := mem_image.mp hy₀c
        have hm₀2 : 2 ≤ m₀ := by
          by_contra hlt; push Not at hlt
          have h1 : m₀ = 1 := by have := (mem_Icc.mp hm₀Icc).1; omega
          subst h1; simp only [mul_one] at hm₀eq; subst hm₀eq
          obtain ⟨m₁, hm₁⟩ := hne_loc; obtain ⟨hm₁Icc, hrm₁⟩ := mem_filter.mp hm₁
          have h2 : 2 ≤ m₁ := (mem_Icc.mp hm₁Icc).1; have hr2 : 2 ≤ r₀ := (mem_canonicalRoots.mp hr₀R).1
          exact (mem_legal.mp hy₀).2.2 r₀ (mem_insert_self _ _) (r₀ * m₁) (mem_insert_of_mem hrm₁)
            (by nlinarith) (dvd_mul_right r₀ m₁)
        have hm₀_leg : m₀ ∈ legal (n / r₀) (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) :=
          (mem_legal_proj_iff S.hprim hr₀R (mem_Icc.mpr ⟨hm₀2, (mem_Icc.mp hm₀Icc).2⟩) hr₀_not hr₀_nodvd).mpr
            (hm₀eq.symm ▸ hy₀)
        have hLloc_ne : legal (n / r₀) (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨m₀, hm₀_leg⟩
        have hp_pos : 0 < (projPool n r₀ claimed pool).card := Finset.card_pos.mpr ⟨m₀, (mem_legal.mp hm₀_leg).1⟩
        have hch1 : CanHold (n / r₀) ((projPool n r₀ claimed pool).card - 1 + 1) 0
            (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) (F (n / r₀) 1) := by
          rwa [Nat.sub_add_cancel hp_pos]
        simp only [hold872_succ, hLloc_ne, ite_false] at hch1
        obtain ⟨m', hm'_leg, hch'⟩ := hch1.2.2.1
        have hm'_Icc : m' ∈ Icc 2 (n / r₀) := (mem_filter.mp (mem_legal.mp hm'_leg).1).1
        have hy'_leg : r₀ * m' ∈ legal n claimed pool :=
          (mem_legal_proj_iff S.hprim hr₀R hm'_Icc hr₀_not hr₀_nodvd).mp hm'_leg
        have hy'_c : r₀ * m' ∈ cone n r₀ :=
          mem_image.mpr ⟨m', mem_Icc.mpr ⟨by have := (mem_Icc.mp hm'_Icc).1; omega, (mem_Icc.mp hm'_Icc).2⟩, rfl⟩
        have hcard_er : ((projPool n r₀ claimed pool).erase m').card = (projPool n r₀ claimed pool).card - 1 :=
          Finset.card_erase_of_mem (mem_legal.mp hm'_leg).1
        refine ⟨r₀ * m', hy'_leg, {
          T := S.T, A := ∅, O := S.O, hprim := (mem_legal.mp hy'_leg).2
          hpool_sub := Subset.trans (erase_subset _ _) S.hpool_sub
          hT_sub := S.hT_sub, hA_sub := empty_subset _, hO_sub := S.hO_sub
          hdisj_TA := disjoint_empty_right _, hdisj_TO := S.hdisj_TO, hdisj_AO := disjoint_empty_left _
          hTb := S.hTb, hA_spec := fun _ h => absurd h (Finset.notMem_empty _)
          hO_spec := fun r hrO => by
            by_cases heq : r = r₀
            · subst heq; obtain ⟨hC, hP⟩ := proj_step_same_cone hr₀R hm'_Icc (claimed := claimed) (pool := pool)
              refine ⟨by rw [hC]; exact ⟨m', mem_insert_self _ _⟩, ?_⟩; rw [hC, hP, hcard_er]; exact hch'
            · obtain ⟨hC, hP⟩ := proj_step_other_cone (S.hO_sub hrO) hr₀R heq hy'_c (claimed := claimed) (pool := pool)
              rw [hC, hP]; exact S.hO_spec r hrO
          hD_spec := fun r hrR hrT _ hrO => by
            have hne : r ≠ r₀ := fun h => hrO (h ▸ hr₀O)
            obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT (by rw [hA_emp]; exact Finset.notMem_empty _) hrO
            have hcap : insert (r₀ * m') claimed ∩ cone n r = claimed ∩ cone n r := by
              ext z; simp only [mem_inter, mem_insert]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (fun h' => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h' hy'_c)) id, h2⟩,
                fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
            exact ⟨by rw [hcap]; exact hcard,
              Finset.disjoint_left.mpr fun z hz hzc => Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim hz) hzc⟩
        }, by change pot n ∅ S.O ≤ pot n S.A S.O; rw [hA_emp]⟩

private lemma terminal_card_le {n K p Q pot0 b : ℕ} {claimed pool : Finset ℕ}
    (hQ : 0 < Q) (hF_bound : ∀ r ∈ canonicalRoots n K, Q * F (n / r) 1 ≤ p * (n / r))
    (S : SimState n K b claimed pool)
    (hL : legal n claimed pool = ∅) (hpot : pot n S.A S.O ≤ pot0) :
    claimed.card ≤ ((Icc 2 n) \ (canonicalRoots n K).biUnion (cone n)).card +
      (canonicalRoots n K).card + Nat.sqrt n + (p * pot0) / (2 * Q) := by
  classical
  set R := canonicalRoots n K; set U := R.biUnion (cone n); set W := (Icc 2 n) \ U
  have hA_emp : S.A = ∅ := by
    ext r; simp only [Finset.notMem_empty, iff_false]
    intro hrA; have := (S.hA_spec r hrA).1; rw [hL] at this; exact Finset.notMem_empty _ this
  have hsplit : claimed ⊆ (claimed ∩ W) ∪ R.biUnion (fun r => claimed ∩ cone n r) := fun x hx => by
    by_cases hxU : x ∈ U
    · obtain ⟨r, hrR, hxr⟩ := mem_biUnion.mp hxU
      exact mem_union_right _ (mem_biUnion.mpr ⟨r, hrR, mem_inter.mpr ⟨hx, hxr⟩⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨S.hprim.1 hx, hxU⟩⟩)
  have hcard_le : claimed.card ≤ W.card + ∑ r ∈ R, (claimed ∩ cone n r).card :=
    le_trans (Finset.card_le_card hsplit) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (Finset.card_le_card inter_subset_right) Finset.card_biUnion_le))
  set D := R \ (S.T ∪ S.O)
  have hR_eq : R = S.T ∪ S.O ∪ D := by
    ext r; simp only [D, mem_union, mem_sdiff]
    exact ⟨fun hr => by by_cases h : r ∈ S.T ∨ r ∈ S.O; exact Or.inl h; exact Or.inr ⟨hr, h⟩,
      fun h => by rcases h with (hT | hO) | ⟨hr, _⟩; exact S.hT_sub hT; exact S.hO_sub hO; exact hr⟩
  have hsum_R : ∑ r ∈ R, (claimed ∩ cone n r).card =
      (∑ r ∈ S.T, (claimed ∩ cone n r).card) + (∑ r ∈ S.O, (claimed ∩ cone n r).card) +
      (∑ r ∈ D, (claimed ∩ cone n r).card) := by
    conv_lhs => rw [hR_eq]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1),
      Finset.sum_union S.hdisj_TO]
  have hsum_T : ∑ r ∈ S.T, (claimed ∩ cone n r).card ≤ Nat.sqrt n := by
    calc ∑ r ∈ S.T, (claimed ∩ cone n r).card
        ≤ ∑ _r ∈ S.T, Nat.sqrt n := Finset.sum_le_sum fun r hrT => by
          have hrR := S.hT_sub hrT
          have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hrR).1; omega
          exact le_trans (Finset.card_le_card inter_subset_right)
            (by rw [cone_card hrpos]; exact div_le_sqrt_of_mem_canonicalRoots hrR)
      _ = S.T.card * Nat.sqrt n := by simp
      _ ≤ 1 * Nat.sqrt n := Nat.mul_le_mul_right _ (by have := S.hTb; omega)
      _ = Nat.sqrt n := one_mul _
  have hsum_D : ∑ r ∈ D, (claimed ∩ cone n r).card ≤ R.card := by
    calc ∑ r ∈ D, (claimed ∩ cone n r).card
        ≤ ∑ _r ∈ D, 1 := Finset.sum_le_sum fun r hrD => by
          obtain ⟨hrR, hnot⟩ := mem_sdiff.mp hrD; simp only [mem_union, not_or] at hnot
          exact (S.hD_spec r hrR hnot.1 (by rw [hA_emp]; exact Finset.notMem_empty _) hnot.2).1
      _ = D.card := by simp
      _ ≤ R.card := Finset.card_le_card sdiff_subset
  have hsum_O : ∑ r ∈ S.O, (claimed ∩ cone n r).card ≤ (p * pot0) / (2 * Q) := by
    have hO_each : ∀ r ∈ S.O, (claimed ∩ cone n r).card ≤ F (n / r) 1 := fun r hrO => by
      have hnot := (sim_O_nodvd S hrO).1
      have hsub : claimed ∩ cone n r ⊆ (projClaimed n r claimed).image (fun m => r * m) := fun z hz => by
        obtain ⟨hzc, hzc_cone⟩ := mem_inter.mp hz; obtain ⟨m, hmIcc, rfl⟩ := mem_image.mp hzc_cone
        have hm2 : 2 ≤ m := by
          by_contra hlt; push Not at hlt; have : m = 1 := by have := (mem_Icc.mp hmIcc).1; omega
          subst this; simp only [mul_one] at hzc; exact hnot hzc
        exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm2, (mem_Icc.mp hmIcc).2⟩, hzc⟩, rfl⟩
      exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
        (canHold_claimed_le (S.hO_spec r hrO).2)
    have hmul : (∑ r ∈ S.O, (claimed ∩ cone n r).card) * (2 * Q) ≤ p * pot0 := by
      calc (∑ r ∈ S.O, (claimed ∩ cone n r).card) * (2 * Q)
          = 2 * ∑ r ∈ S.O, Q * (claimed ∩ cone n r).card := by
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ 2 * ∑ r ∈ S.O, Q * F (n / r) 1 :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun r hrO => Nat.mul_le_mul_left Q (hO_each r hrO))
        _ ≤ 2 * ∑ r ∈ S.O, p * (n / r) :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun r hrO => hF_bound r (S.hO_sub hrO))
        _ = p * (2 * ∑ r ∈ S.O, n / r) := by rw [← Finset.mul_sum]; ring
        _ ≤ p * pot n S.A S.O := Nat.mul_le_mul_left p (by unfold pot; omega)
        _ ≤ p * pot0 := Nat.mul_le_mul_left p hpot
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * Q)).mpr hmul
  omega

private lemma sim_canHold {n K p Q pot0 : ℕ}
    (hK : 2 ≤ K) (hQ : 0 < Q)
    (hF_bound : ∀ r ∈ canonicalRoots n K, Q * F (n / r) 1 ≤ p * (n / r)) :
    ∀ fuel b (claimed pool : Finset ℕ), pool.card ≤ fuel →
      ∀ (S : SimState n K b claimed pool), pot n S.A S.O ≤ pot0 →
      CanHold n fuel b claimed pool
        (((Icc 2 n) \ (canonicalRoots n K).biUnion (cone n)).card +
          (canonicalRoots n K).card + Nat.sqrt n + (p * pot0) / (2 * Q)) := by
  classical
  intro fuel; induction fuel with
  | zero =>
    intro b claimed pool hpc S hpot
    have hp0 : pool = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hpc)
    exact terminal_card_le hQ hF_bound S (by subst hp0; simp [legal]) hpot
  | succ fuel ih =>
    intro b claimed pool hpc S hpot
    simp only [hold872_succ]
    split_ifs with hL
    · exact terminal_card_le hQ hF_bound S hL hpot
    · have hLne : (legal n claimed pool).Nonempty := Finset.nonempty_iff_ne_empty.mpr hL
      refine ⟨fun x hx => ?_, fun hb x hx => ?_, ?_, fun d hd hex => ?_⟩
      · have hpx_lt : (pool.erase x).card < pool.card := Finset.card_erase_lt_of_mem (mem_legal.mp hx).1
        by_cases hxW : ∀ r ∈ canonicalRoots n K, x ∉ cone n r
        · obtain ⟨S₁, hpot₁⟩ := sim_step_W S hx hxW
          split_ifs with hL'
          · exact terminal_card_le hQ hF_bound S₁ hL' (le_trans hpot₁ hpot)
          · obtain ⟨y, hy, S₂, hpot₂⟩ := sim_shortener_reply (by omega) S₁ (Finset.nonempty_iff_ne_empty.mpr hL')
            have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
            exact ⟨y, hy, ih b _ _ (by omega) S₂ (le_trans hpot₂ (le_trans hpot₁ hpot))⟩
        · push Not at hxW; obtain ⟨r₀, hr₀R, hxc⟩ := hxW
          by_cases hr₀T : r₀ ∈ S.T
          · obtain ⟨S₁, hpot₁⟩ := sim_step_T (by omega) S hx hr₀T hxc
            split_ifs with hL'
            · exact terminal_card_le hQ hF_bound S₁ hL' (le_trans hpot₁ hpot)
            · obtain ⟨y, hy, S₂, hpot₂⟩ := sim_shortener_reply (by omega) S₁ (Finset.nonempty_iff_ne_empty.mpr hL')
              have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
              exact ⟨y, hy, ih b _ _ (by omega) S₂ (le_trans hpot₂ (le_trans hpot₁ hpot))⟩
          · by_cases hr₀A : r₀ ∈ S.A
            · by_cases hxr₀ : x = r₀
              · subst hxr₀; obtain ⟨_, S₁, hA₁, hO₁, _⟩ := sim_kill_root (by omega) S hr₀A
                have hpot₁ : pot n S₁.A S₁.O ≤ pot n S.A S.O := by rw [hA₁, hO₁]; exact pot_mono_A (erase_subset _ _)
                split_ifs with hL'
                · exact terminal_card_le hQ hF_bound S₁ hL' (le_trans hpot₁ hpot)
                · obtain ⟨y, hy, S₂, hpot₂⟩ := sim_shortener_reply (by omega) S₁ (Finset.nonempty_iff_ne_empty.mpr hL')
                  have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
                  exact ⟨y, hy, ih b _ _ (by omega) S₂ (le_trans hpot₂ (le_trans hpot₁ hpot))⟩
              · obtain ⟨m₀, hm₀Icc, hm₀eq⟩ := mem_image.mp hxc
                have hm₀2 : 2 ≤ m₀ := by
                  by_contra hlt; push Not at hlt; have h1 : m₀ = 1 := by have := (mem_Icc.mp hm₀Icc).1; omega
                  subst h1; simp only [mul_one] at hm₀eq; exact hxr₀ hm₀eq.symm
                have hm₀_mem : m₀ ∈ Icc 2 (n / r₀) := mem_Icc.mpr ⟨hm₀2, (mem_Icc.mp hm₀Icc).2⟩
                obtain ⟨hr₀_not, hr₀_nodvd⟩ := sim_A_nodvd (by omega) S hr₀A
                have hm₀_leg : m₀ ∈ legal (n / r₀) (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) :=
                  (mem_legal_proj_iff S.hprim hr₀R hm₀_mem hr₀_not hr₀_nodvd).mpr (hm₀eq.symm ▸ hx)
                have hch₀ := (S.hA_spec r₀ hr₀A).2.2
                have hp_pos : 0 < (projPool n r₀ claimed pool).card := Finset.card_pos.mpr ⟨m₀, (mem_legal.mp hm₀_leg).1⟩
                have hLloc_ne : legal (n / r₀) (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) ≠ ∅ :=
                  Finset.nonempty_iff_ne_empty.mp ⟨m₀, hm₀_leg⟩
                have hch1 : CanHold (n / r₀) ((projPool n r₀ claimed pool).card - 1 + 1) 1
                    (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) (F (n / r₀) 1) := by
                  rwa [Nat.sub_add_cancel hp_pos]
                simp only [hold872_succ, hLloc_ne, ite_false] at hch1
                have hch_open := hch1.2.1 (by omega) m₀ hm₀_leg
                have hcard_er : ((projPool n r₀ claimed pool).erase m₀).card = (projPool n r₀ claimed pool).card - 1 :=
                  Finset.card_erase_of_mem (mem_legal.mp hm₀_leg).1
                have hr₀O_not : r₀ ∉ S.O := fun h => Finset.disjoint_left.mp S.hdisj_AO hr₀A h
                let S₁ : SimState n K b (insert x claimed) (pool.erase x) := {
                  T := S.T, A := S.A.erase r₀, O := insert r₀ S.O, hprim := (mem_legal.mp hx).2
                  hpool_sub := Subset.trans (erase_subset _ _) S.hpool_sub
                  hT_sub := S.hT_sub, hA_sub := Subset.trans (erase_subset _ _) S.hA_sub
                  hO_sub := Finset.insert_subset hr₀R S.hO_sub
                  hdisj_TA := S.hdisj_TA.mono_right (erase_subset _ _)
                  hdisj_TO := Finset.disjoint_insert_right.mpr ⟨hr₀T, S.hdisj_TO⟩
                  hdisj_AO := Finset.disjoint_insert_right.mpr ⟨notMem_erase _ _, S.hdisj_AO.mono_left (erase_subset _ _)⟩
                  hTb := S.hTb
                  hA_spec := fun r hrA' => by
                    obtain ⟨hne, hrA⟩ := mem_erase.mp hrA'; have hrR := S.hA_sub hrA
                    obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
                    obtain ⟨hC, hP⟩ := proj_step_other_cone hrR hr₀R hne hxc (claimed := claimed) (pool := pool)
                    refine ⟨mem_legal_other_cone_root (by omega) S.hpool_sub hrR hr₀R hne hrleg hx hxc,
                      Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h hxc, hdisj⟩, ?_⟩
                    rw [hC, hP]; exact hch
                  hO_spec := fun r hrO' => by
                    rcases mem_insert.mp hrO' with rfl | hrO
                    · obtain ⟨hC, hP⟩ := proj_step_same_cone hr₀R hm₀_mem (claimed := claimed) (pool := pool)
                      rw [← hm₀eq, hC, hP, hcard_er]; exact ⟨⟨m₀, mem_insert_self _ _⟩, hch_open⟩
                    · have hne : r ≠ r₀ := fun h => hr₀O_not (h ▸ hrO)
                      obtain ⟨hC, hP⟩ := proj_step_other_cone (S.hO_sub hrO) hr₀R hne hxc (claimed := claimed) (pool := pool)
                      rw [hC, hP]; exact S.hO_spec r hrO
                  hD_spec := fun r hrR hrT hrA' hrO' => by
                    have hne : r ≠ r₀ := fun h => hrO' (h ▸ mem_insert_self _ _)
                    obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT (fun h => hrA' (mem_erase.mpr ⟨hne, h⟩))
                      (fun h => hrO' (mem_insert_of_mem h))
                    have hcap : insert x claimed ∩ cone n r = claimed ∩ cone n r := by
                      ext z; simp only [mem_inter, mem_insert]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (fun h' => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h' hxc)) id, h2⟩,
                        fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                    exact ⟨by rw [hcap]; exact hcard,
                      Finset.disjoint_left.mpr fun z hz hzc => Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim hz) hzc⟩
                }
                by_cases hAer : (S.A.erase r₀).Nonempty
                · obtain ⟨r₂, hr₂, hmax⟩ := Finset.exists_max_image (S.A.erase r₀) (fun r => n / r) hAer
                  obtain ⟨hr₂leg, S₂, hA₂, hO₂, _⟩ := sim_kill_root (by omega) S₁ hr₂
                  have hL'ne : legal n (insert x claimed) (pool.erase x) ≠ ∅ :=
                    Finset.nonempty_iff_ne_empty.mp ⟨r₂, hr₂leg⟩
                  simp only [hL'ne, ite_false]
                  have hpot₂ : pot n S₂.A S₂.O ≤ pot n S.A S.O := by
                    rw [hA₂, hO₂]; exact pot_open_kill hr₀A hr₀O_not hr₂ hmax
                  have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hr₂leg).1
                  exact ⟨r₂, hr₂leg, ih b _ _ (by omega) S₂ (le_trans hpot₂ hpot)⟩
                · have hemp : S.A.erase r₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAer
                  have hpot₁ : pot n S₁.A S₁.O ≤ pot n S.A S.O := by
                    change pot n (S.A.erase r₀) (insert r₀ S.O) ≤ pot n S.A S.O
                    rw [hemp]; exact pot_open_empty hr₀A hr₀O_not hemp
                  split_ifs with hL'
                  · exact terminal_card_le hQ hF_bound S₁ hL' (le_trans hpot₁ hpot)
                  · obtain ⟨y, hy, S₂, hpot₂⟩ := sim_shortener_reply (by omega) S₁ (Finset.nonempty_iff_ne_empty.mpr hL')
                    have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
                    exact ⟨y, hy, ih b _ _ (by omega) S₂ (le_trans hpot₂ (le_trans hpot₁ hpot))⟩
            · have hr₀O : r₀ ∈ S.O := by
                by_contra hnotO; exact Finset.disjoint_left.mp (S.hD_spec r₀ hr₀R hr₀T hr₀A hnotO).2 hx hxc
              obtain ⟨hr₀_not, hr₀_nodvd⟩ := sim_O_nodvd S hr₀O
              obtain ⟨hne_loc, hch₀⟩ := S.hO_spec r₀ hr₀O
              obtain ⟨m₀, hm₀Icc, hm₀eq⟩ := mem_image.mp hxc
              have hm₀2 : 2 ≤ m₀ := by
                by_contra hlt; push Not at hlt; have h1 : m₀ = 1 := by have := (mem_Icc.mp hm₀Icc).1; omega
                subst h1; simp only [mul_one] at hm₀eq; subst hm₀eq
                obtain ⟨m₁, hm₁⟩ := hne_loc; obtain ⟨hm₁Icc, hrm₁⟩ := mem_filter.mp hm₁
                have h2 : 2 ≤ m₁ := (mem_Icc.mp hm₁Icc).1; have hr2 : 2 ≤ r₀ := (mem_canonicalRoots.mp hr₀R).1
                exact (mem_legal.mp hx).2.2 r₀ (mem_insert_self _ _) (r₀ * m₁) (mem_insert_of_mem hrm₁)
                  (by nlinarith) (dvd_mul_right r₀ m₁)
              have hm₀_mem : m₀ ∈ Icc 2 (n / r₀) := mem_Icc.mpr ⟨hm₀2, (mem_Icc.mp hm₀Icc).2⟩
              have hm₀_leg : m₀ ∈ legal (n / r₀) (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) :=
                (mem_legal_proj_iff S.hprim hr₀R hm₀_mem hr₀_not hr₀_nodvd).mpr (hm₀eq.symm ▸ hx)
              have hp_pos : 0 < (projPool n r₀ claimed pool).card := Finset.card_pos.mpr ⟨m₀, (mem_legal.mp hm₀_leg).1⟩
              have hLloc_ne : legal (n / r₀) (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) ≠ ∅ :=
                Finset.nonempty_iff_ne_empty.mp ⟨m₀, hm₀_leg⟩
              have hch1 : CanHold (n / r₀) ((projPool n r₀ claimed pool).card - 1 + 1) 0
                  (projClaimed n r₀ claimed) (projPool n r₀ claimed pool) (F (n / r₀) 1) := by
                rwa [Nat.sub_add_cancel hp_pos]
              simp only [hold872_succ, hLloc_ne, ite_false] at hch1
              have hact1 := hch1.1 m₀ hm₀_leg
              by_cases hLloc' : legal (n / r₀) (insert m₀ (projClaimed n r₀ claimed))
                  ((projPool n r₀ claimed pool).erase m₀) = ∅
              · simp only [hLloc', ite_true] at hact1
                let S₁ : SimState n K b (insert x claimed) (pool.erase x) := {
                  T := S.T, A := S.A, O := S.O, hprim := (mem_legal.mp hx).2
                  hpool_sub := Subset.trans (erase_subset _ _) S.hpool_sub
                  hT_sub := S.hT_sub, hA_sub := S.hA_sub, hO_sub := S.hO_sub
                  hdisj_TA := S.hdisj_TA, hdisj_TO := S.hdisj_TO, hdisj_AO := S.hdisj_AO, hTb := S.hTb
                  hA_spec := fun r hrA => by
                    have hrR := S.hA_sub hrA
                    have hne : r ≠ r₀ := fun h => Finset.disjoint_left.mp S.hdisj_AO hrA (h ▸ hr₀O)
                    obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
                    obtain ⟨hC, hP⟩ := proj_step_other_cone hrR hr₀R hne hxc (claimed := claimed) (pool := pool)
                    refine ⟨mem_legal_other_cone_root (by omega) S.hpool_sub hrR hr₀R hne hrleg hx hxc,
                      Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h hxc, hdisj⟩, ?_⟩
                    rw [hC, hP]; exact hch
                  hO_spec := fun r hrO => by
                    by_cases heq : r = r₀
                    · subst heq; obtain ⟨hC, hP⟩ := proj_step_same_cone hr₀R hm₀_mem (claimed := claimed) (pool := pool)
                      rw [← hm₀eq, hC, hP]; exact ⟨⟨m₀, mem_insert_self _ _⟩, canHold_of_legal_empty hLloc' hact1⟩
                    · obtain ⟨hC, hP⟩ := proj_step_other_cone (S.hO_sub hrO) hr₀R heq hxc (claimed := claimed) (pool := pool)
                      rw [hC, hP]; exact S.hO_spec r hrO
                  hD_spec := fun r hrR hrT hrA hrO => by
                    have hne : r ≠ r₀ := fun h => hrO (h ▸ hr₀O)
                    obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT hrA hrO
                    have hcap : insert x claimed ∩ cone n r = claimed ∩ cone n r := by
                      ext z; simp only [mem_inter, mem_insert]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (fun h' => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h' hxc)) id, h2⟩,
                        fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                    exact ⟨by rw [hcap]; exact hcard,
                      Finset.disjoint_left.mpr fun z hz hzc => Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim hz) hzc⟩
                }
                split_ifs with hL'
                · exact terminal_card_le hQ hF_bound S₁ hL' hpot
                · obtain ⟨y, hy, S₂, hpot₂⟩ := sim_shortener_reply (by omega) S₁ (Finset.nonempty_iff_ne_empty.mpr hL')
                  have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
                  exact ⟨y, hy, ih b _ _ (by omega) S₂ (le_trans hpot₂ hpot)⟩
              · simp only [hLloc', ite_false] at hact1
                obtain ⟨m₁, hm₁_leg, hch₂⟩ := hact1
                have hm₁_Icc : m₁ ∈ Icc 2 (n / r₀) := (mem_filter.mp (mem_of_mem_erase (mem_legal.mp hm₁_leg).1)).1
                obtain ⟨hprojC₁, hprojP₁⟩ := proj_step_same_cone hr₀R hm₀_mem (claimed := claimed) (pool := pool)
                have hprim₁ := (mem_legal.mp hx).2
                have hr₀_not₁ : r₀ ∉ insert x claimed := fun hmem => (mem_insert.mp hmem).elim
                  (fun h => by have hr2 : 2 ≤ r₀ := (mem_canonicalRoots.mp hr₀R).1; rw [← hm₀eq] at h; nlinarith) hr₀_not
                have hr₀_nodvd₁ : ∀ w ∈ insert x claimed, ¬ (w ∣ r₀) := fun w hw => (mem_insert.mp hw).elim
                  (fun h => by subst h; have hr2 : 2 ≤ r₀ := (mem_canonicalRoots.mp hr₀R).1
                               intro hd; have := Nat.le_of_dvd (by omega) hd; rw [← hm₀eq] at this; nlinarith)
                  (hr₀_nodvd w)
                have hy_leg : r₀ * m₁ ∈ legal n (insert x claimed) (pool.erase x) := by
                  rw [← mem_legal_proj_iff hprim₁ hr₀R hm₁_Icc hr₀_not₁ hr₀_nodvd₁, ← hm₀eq, hprojC₁, hprojP₁]
                  exact hm₁_leg
                have hL'ne : legal n (insert x claimed) (pool.erase x) ≠ ∅ :=
                  Finset.nonempty_iff_ne_empty.mp ⟨r₀ * m₁, hy_leg⟩
                simp only [hL'ne, ite_false]
                have hyc : r₀ * m₁ ∈ cone n r₀ :=
                  mem_image.mpr ⟨m₁, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm₁_Icc).1; omega, (mem_Icc.mp hm₁_Icc).2⟩, rfl⟩
                have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hy_leg).1
                have hcard_er₂ : (((projPool n r₀ claimed pool).erase m₀).erase m₁).card ≤
                    (projPool n r₀ claimed pool).card - 1 := by
                  have h1 := Finset.card_erase_le (s := (projPool n r₀ claimed pool).erase m₀) (a := m₁)
                  have h2 := Finset.card_erase_of_mem (mem_legal.mp hm₀_leg).1; omega
                let S₂ : SimState n K b (insert (r₀ * m₁) (insert x claimed)) ((pool.erase x).erase (r₀ * m₁)) := {
                  T := S.T, A := S.A, O := S.O, hprim := (mem_legal.mp hy_leg).2
                  hpool_sub := Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) S.hpool_sub)
                  hT_sub := S.hT_sub, hA_sub := S.hA_sub, hO_sub := S.hO_sub
                  hdisj_TA := S.hdisj_TA, hdisj_TO := S.hdisj_TO, hdisj_AO := S.hdisj_AO, hTb := S.hTb
                  hA_spec := fun r hrA => by
                    have hrR := S.hA_sub hrA
                    have hne : r ≠ r₀ := fun h => Finset.disjoint_left.mp S.hdisj_AO hrA (h ▸ hr₀O)
                    obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
                    obtain ⟨hC1, hP1⟩ := proj_step_other_cone hrR hr₀R hne hxc (claimed := claimed) (pool := pool)
                    obtain ⟨hC2, hP2⟩ := proj_step_other_cone hrR hr₀R hne hyc (claimed := insert x claimed) (pool := pool.erase x)
                    have hrleg₁ := mem_legal_other_cone_root (by omega) S.hpool_sub hrR hr₀R hne hrleg hx hxc
                    have hrleg₂ := mem_legal_other_cone_root (by omega) (Subset.trans (erase_subset _ _) S.hpool_sub) hrR hr₀R hne hrleg₁ hy_leg hyc
                    refine ⟨hrleg₂, Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h hyc,
                      Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h hxc, hdisj⟩⟩, ?_⟩
                    rw [hC2, hP2, hC1, hP1]; exact hch
                  hO_spec := fun r hrO => by
                    by_cases heq : r = r₀
                    · subst heq
                      obtain ⟨hC2, hP2⟩ := proj_step_same_cone hr₀R hm₁_Icc (claimed := insert x claimed) (pool := pool.erase x)
                      rw [hC2, hP2, ← hm₀eq, hprojC₁, hprojP₁]
                      exact ⟨⟨m₁, mem_insert_self _ _⟩, canHold_fuel_indep hcard_er₂ le_rfl hch₂⟩
                    · obtain ⟨hC1, hP1⟩ := proj_step_other_cone (S.hO_sub hrO) hr₀R heq hxc (claimed := claimed) (pool := pool)
                      obtain ⟨hC2, hP2⟩ := proj_step_other_cone (S.hO_sub hrO) hr₀R heq hyc (claimed := insert x claimed) (pool := pool.erase x)
                      rw [hC2, hP2, hC1, hP1]; exact S.hO_spec r hrO
                  hD_spec := fun r hrR hrT hrA hrO => by
                    have hne : r ≠ r₀ := fun h => hrO (h ▸ hr₀O)
                    obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT hrA hrO
                    have hcap : insert (r₀ * m₁) (insert x claimed) ∩ cone n r = claimed ∩ cone n r := by
                      ext z; simp only [mem_inter, mem_insert]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (fun h' => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h' hyc))
                        (fun h => h.elim (fun h' => absurd (h' ▸ h2) (fun h'' => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h'' hxc)) id), h2⟩,
                        fun ⟨h1, h2⟩ => ⟨Or.inr (Or.inr h1), h2⟩⟩
                    exact ⟨by rw [hcap]; exact hcard,
                      Finset.disjoint_left.mpr fun z hz hzc =>
                        Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim (mem_legal_of_insert_erase hprim₁ hz)) hzc⟩
                }
                exact ⟨r₀ * m₁, hy_leg, ih b _ _ (by omega) S₂ hpot⟩
      · have hpx_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hx).1
        have hT0 : S.T = ∅ := Finset.card_eq_zero.mp (by have := S.hTb; omega)
        by_cases hxW : ∀ r ∈ canonicalRoots n K, x ∉ cone n r
        · obtain ⟨S₁, hpot₁⟩ := sim_step_W S hx hxW
          let S₁' : SimState n K (b - 1) (insert x claimed) (pool.erase x) := {
            T := S₁.T, A := S₁.A, O := S₁.O, hprim := S₁.hprim, hpool_sub := S₁.hpool_sub,
            hT_sub := S₁.hT_sub, hA_sub := S₁.hA_sub, hO_sub := S₁.hO_sub,
            hdisj_TA := S₁.hdisj_TA, hdisj_TO := S₁.hdisj_TO, hdisj_AO := S₁.hdisj_AO,
            hTb := by have := S₁.hTb; omega, hA_spec := S₁.hA_spec, hO_spec := S₁.hO_spec, hD_spec := S₁.hD_spec }
          exact ih (b - 1) _ _ (by omega) S₁' (le_trans hpot₁ hpot)
        · push Not at hxW; obtain ⟨r₀, hr₀R, hxc⟩ := hxW
          let S₁ : SimState n K (b - 1) (insert x claimed) (pool.erase x) := {
            T := {r₀}, A := S.A.erase r₀, O := S.O.erase r₀, hprim := (mem_legal.mp hx).2
            hpool_sub := Subset.trans (erase_subset _ _) S.hpool_sub
            hT_sub := Finset.singleton_subset_iff.mpr hr₀R
            hA_sub := Subset.trans (erase_subset _ _) S.hA_sub
            hO_sub := Subset.trans (erase_subset _ _) S.hO_sub
            hdisj_TA := Finset.disjoint_singleton_left.mpr (notMem_erase _ _)
            hdisj_TO := Finset.disjoint_singleton_left.mpr (notMem_erase _ _)
            hdisj_AO := S.hdisj_AO.mono (erase_subset _ _) (erase_subset _ _)
            hTb := by have := S.hTb; rw [hT0] at this; simp at this ⊢; omega
            hA_spec := fun r hrA' => by
              obtain ⟨hne, hrA⟩ := mem_erase.mp hrA'; have hrR := S.hA_sub hrA
              obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
              obtain ⟨hC, hP⟩ := proj_step_other_cone hrR hr₀R hne hxc (claimed := claimed) (pool := pool)
              refine ⟨mem_legal_other_cone_root (by omega) S.hpool_sub hrR hr₀R hne hrleg hx hxc,
                Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h hxc, hdisj⟩, ?_⟩
              rw [hC, hP]; exact hch
            hO_spec := fun r hrO' => by
              obtain ⟨hne, hrO⟩ := mem_erase.mp hrO'
              obtain ⟨hC, hP⟩ := proj_step_other_cone (S.hO_sub hrO) hr₀R hne hxc (claimed := claimed) (pool := pool)
              rw [hC, hP]; exact S.hO_spec r hrO
            hD_spec := fun r hrR hrT' hrA' hrO' => by
              have hne : r ≠ r₀ := fun h => hrT' (mem_singleton.mpr h)
              obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR (by rw [hT0]; exact Finset.notMem_empty _)
                (fun h => hrA' (mem_erase.mpr ⟨hne, h⟩)) (fun h => hrO' (mem_erase.mpr ⟨hne, h⟩))
              have hcap : insert x claimed ∩ cone n r = claimed ∩ cone n r := by
                ext z; simp only [mem_inter, mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => absurd (h ▸ h2) (fun h' => Finset.disjoint_left.mp (cone_disjoint hrR hr₀R hne) h' hxc)) id, h2⟩,
                  fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
              exact ⟨by rw [hcap]; exact hcard,
                Finset.disjoint_left.mpr fun z hz hzc => Finset.disjoint_left.mp hdisj (mem_legal_of_insert_erase S.hprim hz) hzc⟩
          }
          have hpot₁ : pot n S₁.A S₁.O ≤ pot n S.A S.O := by
            change pot n (S.A.erase r₀) (S.O.erase r₀) ≤ pot n S.A S.O
            unfold pot maxQ
            have h1 := Finset.sum_le_sum_of_subset (f := fun r => n / r) (erase_subset r₀ S.O)
            have h2 := Finset.sum_le_sum_of_subset (f := fun r => n / r) (erase_subset r₀ S.A)
            have h3 := Finset.sup_mono (f := fun r => n / r) (erase_subset r₀ S.A); omega
          exact ih (b - 1) _ _ (by omega) S₁ (le_trans hpot₁ hpot)
      · obtain ⟨y, hy, S₁, hpot₁⟩ := sim_shortener_reply (by omega) S hLne
        have hpy_lt := Finset.card_erase_lt_of_mem (mem_legal.mp hy).1
        exact ⟨y, hy, ih b _ _ (by omega) S₁ (le_trans hpot₁ hpot)⟩
      · obtain ⟨z, hzp, hdz⟩ := hex
        set pool' := pool.filter (fun u => ¬ d ∣ u)
        have hlt_card : pool'.card < pool.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z, hzp, not_not.mpr hdz⟩)
        set A' := S.A.filter fun r => ¬ (d ∣ r)
        have hA'_sub : A' ⊆ S.A := filter_subset _ _
        have hproj_del : ∀ r ∈ canonicalRoots n K,
            projPool n r claimed pool' = (projPool n r claimed pool).filter (fun m => ¬ (d / Nat.gcd d r) ∣ m) := by
          intro r hrR; have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hrR).1; omega
          ext m; simp only [projPool, pool', mem_filter]
          rw [← dvd_mul_iff_div_gcd_dvd (by omega : 0 < d) hrpos]; tauto
        let S₁ : SimState n K b claimed pool' := {
          T := S.T, A := A', O := S.O, hprim := S.hprim
          hpool_sub := Subset.trans (filter_subset _ _) S.hpool_sub
          hT_sub := S.hT_sub, hA_sub := Subset.trans hA'_sub S.hA_sub, hO_sub := S.hO_sub
          hdisj_TA := S.hdisj_TA.mono_right hA'_sub, hdisj_TO := S.hdisj_TO
          hdisj_AO := S.hdisj_AO.mono_left hA'_sub, hTb := S.hTb
          hA_spec := fun r hrA' => by
            obtain ⟨hrA, hndr⟩ := mem_filter.mp hrA'; have hrR := S.hA_sub hrA
            obtain ⟨hrleg, hdisj, hch⟩ := S.hA_spec r hrA
            refine ⟨mem_legal.mpr ⟨mem_filter.mpr ⟨(mem_legal.mp hrleg).1, hndr⟩, (mem_legal.mp hrleg).2⟩, hdisj, ?_⟩
            rw [hproj_del r hrR]; exact canHold_step_filter_dvd hch (div_gcd_ge_two (by omega) hndr)
          hO_spec := fun r hrO => by
            have hrR := S.hO_sub hrO; obtain ⟨hne, hch⟩ := S.hO_spec r hrO
            refine ⟨hne, ?_⟩; rw [hproj_del r hrR]
            by_cases hdr : d ∣ r
            · have hemp : (projPool n r claimed pool).filter (fun m => ¬ (d / Nat.gcd d r) ∣ m) = ∅ := by
                have heq1 : d / Nat.gcd d r = 1 := by rw [Nat.gcd_eq_left hdr, Nat.div_self (by omega)]
                simp [heq1]
              rw [hemp]; exact canHold_of_legal_empty (by simp [legal]) (canHold_claimed_le hch)
            · exact canHold_step_filter_dvd hch (div_gcd_ge_two (by omega) hdr)
          hD_spec := fun r hrR hrT hrA' hrO => by
            by_cases hrA : r ∈ S.A
            · have hdr : d ∣ r := by by_contra hnd; exact hrA' (mem_filter.mpr ⟨hrA, hnd⟩)
              have hcap : claimed ∩ cone n r = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (S.hA_spec r hrA).2.1
              refine ⟨by rw [hcap]; simp, Finset.disjoint_left.mpr fun u hu huc => ?_⟩
              have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hrR).1; omega
              exact (mem_filter.mp (mem_legal.mp hu).1).2 (dvd_trans hdr ((mem_cone_iff hrpos).mp huc).1)
            · obtain ⟨hcard, hdisj⟩ := S.hD_spec r hrR hrT hrA hrO
              exact ⟨hcard, Finset.disjoint_left.mpr fun u hu huc =>
                Finset.disjoint_left.mp hdisj (mem_legal.mpr ⟨(mem_filter.mp (mem_legal.mp hu).1).1, (mem_legal.mp hu).2⟩) huc⟩
        }
        exact ih b _ _ (by omega) S₁ (le_trans (pot_mono_A hA'_sub) hpot)

/-- Quotient-cone recursion bound for `F n 1`. -/
theorem F_one_quotient_cone_bound {n K p Q : ℕ} (hK : 2 ≤ K) (hQ : 0 < Q)
    (hF_bound : ∀ r ∈ canonicalRoots n K, Q * F (n / r) 1 ≤ p * (n / r)) :
    F n 1 ≤ ((Icc 2 n) \ (canonicalRoots n K).biUnion (cone n)).card +
      (canonicalRoots n K).card + Nat.sqrt n + (p * (n + Nat.sqrt n)) / (2 * Q) := by
  classical
  set R := canonicalRoots n K
  let hS0 : SimState n K 1 ∅ (Icc 2 n) := {
    T := ∅, A := R, O := ∅
    hprim := ⟨empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    hpool_sub := Subset.rfl, hT_sub := empty_subset _, hA_sub := Subset.rfl, hO_sub := empty_subset _
    hdisj_TA := disjoint_empty_left _, hdisj_TO := disjoint_empty_left _, hdisj_AO := disjoint_empty_right _
    hTb := by simp
    hA_spec := fun r hrR => by
      have hrc := mem_canonicalRoots.mp hrR
      have hrIcc : r ∈ Icc 2 n := mem_Icc.mpr ⟨hrc.1, le_trans hrc.2.1 (Nat.div_le_self n K)⟩
      have hprojC : projClaimed n r ∅ = ∅ := by simp [projClaimed]
      have hprojP : projPool n r ∅ (Icc 2 n) = Icc 2 (n / r) := by
        ext m; simp only [projPool, mem_filter, Finset.notMem_empty, false_implies, implies_true, and_true,
          and_iff_left_iff_imp]
        intro hm
        exact cone_subset_Icc hrc.1 (mem_image.mpr ⟨m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega, (mem_Icc.mp hm).2⟩, rfl⟩)
      refine ⟨mem_legal.mpr ⟨hrIcc, Finset.singleton_subset_iff.mpr hrIcc, fun a ha b hb hab => by
        rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab; exact absurd rfl hab⟩,
        disjoint_empty_left _, ?_⟩
      rw [hprojC, hprojP]; exact F_spec (n / r) 1
    hO_spec := fun _ h => absurd h (Finset.notMem_empty _)
    hD_spec := fun _ hrR _ hrA _ => absurd hrR hrA
  }
  have hpot0 : pot n R ∅ ≤ n + Nat.sqrt n := by
    unfold pot maxQ
    have h1 : ∑ r ∈ R, n / r ≤ n := sum_div_canonicalRoots_le
    have h2 : R.sup (fun r => n / r) ≤ Nat.sqrt n := Finset.sup_le fun r hr => div_le_sqrt_of_mem_canonicalRoots hr
    simp only [Finset.sum_empty, mul_zero, zero_add]; omega
  exact F_le_of_canHold (sim_canHold hK hQ hF_bound (Icc 2 n).card 1 ∅ (Icc 2 n) le_rfl hS0 hpot0)

end OpenProofs.Lib.Erdos872Game
