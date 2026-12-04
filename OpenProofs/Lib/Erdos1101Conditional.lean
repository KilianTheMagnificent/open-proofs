import OpenProofs.Lib.Erdos1101Sieve
import OpenProofs.Lib.Erdos1101Counting

/-! Counting intervals covered by selected primes after fixing the smaller blocks. -/

/- Counting all finite choices after fixing the blocks which can remove short-interval targets. -/

namespace OpenProofs.Lib.Erdos1101

open Finset

noncomputable instance slotFintype (d : ℕ) : Fintype (Slot d) := inferInstanceAs (Fintype ↥((primeBlock (20+d)).powersetCard (20+d)))

private theorem slot_card (d : ℕ) : Fintype.card (Slot d) = ((primeBlock (20+d)).powersetCard (20+d)).card :=
  Fintype.card_coe _

def coveredWindow {R : ℕ} (v : Prefix (R+2)) (q r m : ℕ) : Prop :=
  ¬ ∃ a : ℕ, m < a ∧ a < m+gapLength (extend v) r (threshold R) (1/((q:ℝ)+1)) ∧
    ∀ d : Fin (R+2), ∀ p ∈ (v d).1, ¬p ∣ a

noncomputable def badWindows (n q R r : ℕ) : Finset (Prefix n) := by
  classical
  exact if h : R+2 ≤ n then univ.filter
    (fun v => ∃ m < 2^(R+1), coveredWindow (restrictPrefix h v) q r m) else ∅

theorem failed_subset_windows (n q R r : ℕ) (hn : R+2 ≤ n) (hr : r ≤ R+2)
    (hx : 4*threshold R ≤ 2^(R+1)) : failed n q R ⊆ badWindows n q R r := by
  classical
  intro v hv
  simp only [failed, badWindows, dif_pos hn, mem_filter, mem_univ, true_and] at hv ⊢
  by_contra! h
  apply hv
  intro m hm
  let y := restrictPrefix hn v
  let s := extend y
  let t := threshold R
  let δ : ℝ := 1/((q:ℝ)+1)
  let L := gapLength s r t δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hw := h m hm
  change ¬ ¬ ∃ a : ℕ, m < a ∧ a < m+L ∧ ∀ d : Fin (R+2), ∀ p ∈ (y d).1, ¬p ∣ a at hw
  obtain ⟨a,ham,ha,hf⟩ := not_not.mp hw
  have hL : L ≤ 4*t := (gapLength_bounds s r t hδ.le hδ1).2
  change 4*t ≤ _ at hx
  refine ⟨a, ham, (by rw [show R+2 = (R+1)+1 by omega, pow_succ]; omega), hf, ?_⟩
  let P := prefixDensity s (blockStart r)
  have hp : 0 < P := lt_of_lt_of_le (by norm_num) (prefixDensity_bounds s _).1
  have hn' : (m:ℝ) < a := by exact_mod_cast ham
  have ha' : (a:ℝ) < m+(L:ℝ) := by exact_mod_cast ha
  have hfloor : (L:ℝ) ≤ (1+δ)*t/P := Nat.floor_le (by positivity)
  change ((a:ℝ)-m)*prefixDensity s (blockStart (R+2)) < (1+δ)*t
  calc
    _ ≤ ((a:ℝ)-m)*P := mul_le_mul_of_nonneg_left
      (prefix_antitone s (start_increasing.monotone hr)) (by linarith)
    _ < L*P := by gcongr; linarith
    _ ≤ _ := (le_div_iff₀ hp).mp hfloor

private def active (K R : ℕ) {n : ℕ} (d : Fin n) : Prop := K ≤ d.val ∧ 20+d.val ≤ R+1

private instance (K R : ℕ) {n : ℕ} (d : Fin n) : Decidable (active K R d) :=
  inferInstanceAs (Decidable (_ ∧ _))

noncomputable def countBase (R : ℕ) : ℝ := 8*((R:ℝ)+2)^3

theorem exact_window_bound (n q R r : ℕ) (hn : R+2 ≤ n)
    (ht : 1 ≤ threshold R) (hr : r ≤ middleEnd (threshold R))
    (hK : middleEnd (threshold R) ≤ R+2)
    (hx : 4*threshold R ≤ 2^(R+1))
    (htail : tailBound r ≤ (1/((q:ℝ)+1))/200)
    (hperiod : ((2 : ℝ)^(mass (blockStart r)+blockStart r))+2 ≤
      (1/((q:ℝ)+1))*threshold R/10)
    (hmid : (blockStart (middleEnd (threshold R)) : ℝ) ≤
      (1/((q:ℝ)+1))*threshold R/50) :
    ((badWindows n q R r).card : ℝ)*2^mass (targetCount (threshold R) (1/((q:ℝ)+1))) ≤
      Fintype.card (Prefix n) * ((2:ℝ)^(R+1) * sharpCost R (targetCount (threshold R) (1/((q:ℝ)+1)))) := by
  classical
  let t := threshold R
  let K := middleEnd t
  let δ : ℝ := 1/((q:ℝ)+1)
  let M := targetCount t δ
  let Hi := {d : Fin n // active K R d}
  let Lo := {d : Fin n // ¬active K R d}
  let Big := (i : Hi) → Slot i.1
  let Small := (i : Lo) → Slot i.1
  let e : Prefix n ≃ Big × Small := Equiv.piEquivPiSubtypeProd (active K R) _
  let o (i : Hi) : ℕ := i.1.val
  have oi : Function.Injective o := fun _ _ h => Subtype.ext (Fin.ext h)
  have hb (i : Hi) : 20+o i ≤ R+2 := (i.2.2).trans (by omega)
  let mixed (v : Big) (w : Small) := restrictPrefix hn (e.symm (v,w))
  let event (m : ℕ) (w : Small) : Finset Big := univ.filter fun v => coveredWindow (mixed v w) q r m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hE (m : ℕ) (hm : m < 2^(R+1)) (w : Small) :
      ((event m w).card : ℝ)*2^mass M ≤ Fintype.card Big * sharpCost R M := by
    let defaultBig (i : Hi) : Slot i.1 := Classical.choice (slot_nonempty i.1)
    let s := extend (mixed defaultBig w)
    have hp : (period s (blockStart r) : ℝ)+2 ≤ δ*t/10 := by
      have hp' : (period s (blockStart r) : ℝ) ≤ (2:ℝ)^(mass (blockStart r)+blockStart r) := by
        exact_mod_cast (chosen_products s (blockStart r)).2
      change _ ≤ δ*t/10 at hperiod
      linarith only [hp',hperiod]
    obtain ⟨T, hT, hsurv⟩ := survivor_set s m r t hδ hδ1 ht hr htail hp hmid
    let L := gapLength s r t δ
    have hL : L ≤ 4*t := (gapLength_bounds s r t hδ.le hδ1).2
    have hxT (j : ↥T) : j.val < 2^(R+2) := by
      have h := (hsurv j j.2).1.2
      change j.val < m+L at h
      rw [show R+2 = (R+1)+1 by omega, pow_succ]
      omega
    let D (i : Hi) (j : ↥T) := divisorsInBlock (20+o i) j.val
    have hdis (i : Hi) : Pairwise (fun j k : ↥T => Disjoint (D i j) (D i k)) := by
      intro j k hjk
      have hdiff (a b : ↥T) (hl : a.val < b.val) : Disjoint (D i a) (D i b) := by
        apply divisor_sets_disjoint hl
        have ha := (hsurv a a.2).1.1
        have hb' := (hsurv b b.2).1.2
        change b.val < m+L at hb'
        have hKi : K ≤ o i := i.2.1
        have hbig : 4*t < 2^K := Nat.lt_pow_succ_log_self (by decide) _
        have hbig' := Nat.pow_le_pow_right (by decide : 0 < 2) (show K ≤ 20+o i by omega)
        omega
      rcases lt_or_gt_of_ne (Subtype.val_injective.ne hjk) with h | h
      · exact hdiff _ _ h
      · exact (hdiff _ _ h).symm
    have htcard : Fintype.card ↥T = M := (Fintype.card_coe _).trans hT
    have hfull := sharp_full_cover R o oi hb D (fun _ _ => filter_subset _ _) hdis
      (fun i j => (divisor_card_bound (b := 20+o i) (by have := (hsurv j j.2).1.1; omega) (hxT j)).le)
    let ff (v : Big) : Hi → Finset ℕ := fun i => (v i).1
    have hcard : (event m w).card ≤ (fullCovers (fun i => primeBlock (20+o i)) (fun i => 20+o i) D).card := by
      refine card_le_card_of_injOn ff ?_ (fun _ _ _ _ h => funext fun i => Subtype.ext (congrFun h i))
      intro v hv
      have hbad := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (v i).2), fun j => ?_⟩
      let y := mixed v w
      have hag (d : ℕ) (hd : d < K) : extend y d = s d := by
        have hd' : d < R+2 := hd.trans_le hK
        have hna : ¬ active K R (⟨d,hd'.trans_le hn⟩ : Fin n) := fun h => hd.not_ge h.1
        simp [s, y, mixed, extend, e, restrictPrefix, Equiv.piEquivPiSubtypeProd, hd', hna]
      have hfree (d : Fin (R+2)) (hd : d.val < K) (p : ℕ) (hp : p ∈ (y d).1) : ¬p ∣ j.val := by
        have he : y d = s d := by simpa [extend,d.isLt] using hag d hd
        rw [he] at hp
        obtain ⟨i,hi,hpi⟩ := block_occurs s hp
        have hidx := (index_upper i).trans_le (start_increasing.monotone (show blockIndex i+1 ≤ K by omega))
        exact hpi ▸ (hsurv j j.2).2 i hidx
      have hprefix : prefixDensity (extend y) (blockStart r) = prefixDensity s (blockStart r) := by
        apply prod_congr rfl
        intro i hi
        rw [agrees_chosen (N := K) hag ((mem_range.mp hi).trans_le (start_increasing.monotone hr))]
      have hsame : gapLength (extend y) r t δ = L := by
        change ⌊(1+δ)*t/prefixDensity (extend y) (blockStart r)⌋₊ = _
        rw [hprefix]
        rfl
      by_contra! hnD
      apply hbad
      refine ⟨j.val, (hsurv j j.2).1.1, ?_, ?_⟩
      · change j.val < m + gapLength (extend y) r t δ
        rw [hsame]
        exact (hsurv j j.2).1.2
      intro d p hp hdiv
      by_cases hd : d.val < K
      · exact hfree d hd p hp hdiv
      have hB := (mem_powersetCard.mp (y d).2).1 hp
      have hlo := (mem_Ico.mp (mem_filter.mp hB).1).1
      have hle := Nat.le_of_dvd (by have := (hsurv j j.2).1.1; omega : 0 < j.val) hdiv
      have exp : 20+d.val < R+2 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_lt (hle.trans_lt (hxT j)))
      let ii : Hi := ⟨d.castLE hn, ⟨(show K ≤ d.val by omega), (show 20+d.val ≤ R+1 by omega)⟩⟩
      have hact : active K R (d.castLE hn) := ii.2
      have he : y d = v ii := by simp [y, mixed, e, restrictPrefix, Equiv.piEquivPiSubtypeProd, hact, ii]
      exact hnD ii p (mem_filter.mpr ⟨hB,hdiv⟩) (by change p ∈ (v ii).1; rwa [← he])
    have hprod : (∏ i : Hi, (((primeBlock (20+o i)).powersetCard (20+o i)).card : ℝ)) = Fintype.card Big := by
      change _ = (Fintype.card ((i : Hi) → Slot i.1) : ℝ)
      simp only [Fintype.card_pi, Nat.cast_prod, slot_card, o]
    rw [htcard, hprod] at hfull
    exact (mul_le_mul_of_nonneg_right (show ((event m w).card:ℝ) ≤ _ by exact_mod_cast hcard)
      (show 0 ≤ (2:ℝ)^mass M by positivity)).trans hfull
  let E := (range (2^(R+1))).biUnion (fun m => (univ : Finset Small).biUnion
    (fun w => ((event m w) ×ˢ {w}).image e.symm))
  have sub : badWindows n q R r ⊆ E := by
    intro v hv
    obtain ⟨m, hm, h⟩ : ∃ m < 2^(R+1), coveredWindow (restrictPrefix hn v) q r m := by
      simpa [badWindows, hn] using hv
    refine mem_biUnion.mpr ⟨m, mem_range.mpr hm, mem_biUnion.mpr ⟨(e v).2, mem_univ _, ?_⟩⟩
    apply mem_image.mpr
    refine ⟨e v, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩, e.symm_apply_apply _⟩
    simpa [mixed] using h
  have hsum : (badWindows n q R r).card ≤ ∑ m ∈ range (2^(R+1)), ∑ w : Small, (event m w).card := by
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun m _ => ?_)))
    refine card_biUnion_le.trans (sum_le_sum (fun w _ => ?_))
    simp only [card_image_of_injective _ e.symm.injective, card_product, card_singleton, mul_one, le_refl]
  have hecard : Fintype.card (Prefix n) = Fintype.card Big * Fintype.card Small := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  calc
    _ ≤ (∑ m ∈ range (2^(R+1)), ∑ w : Small, ((event m w).card:ℝ))*2^mass M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by positivity)
    _ = ∑ m ∈ range (2^(R+1)), ∑ w : Small, ((event m w).card:ℝ)*2^mass M := by
      simp only [sum_mul]
    _ ≤ ∑ _m ∈ range (2^(R+1)), ∑ _w : Small, (Fintype.card Big : ℝ)*sharpCost R M :=
      sum_le_sum (fun m hm => sum_le_sum (fun w _ => hE m (mem_range.mp hm) w))
    _ = _ := by rw [hecard]; simp [M, t, δ]; ring

end OpenProofs.Lib.Erdos1101
