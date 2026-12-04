import FormalConjectures.ErdosProblems.«1066»
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degeneracy
/-! Independent sets from low-degree deletion, for minimum-distance graphs. -/
open Finset SimpleGraph Erdos1066
open scoped EuclideanGeometry
namespace OpenProofs.Lib.PennyGraphs

theorem degenerate_independent {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (hdeg : G.IsDegenerate r) (s : Finset V) :
    ∃ t : Finset V, t ⊆ s ∧ G.IsIndepSet (t : Set V) ∧ s.card ≤ (r + 1) * t.card := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv, hvdeg⟩ := hdeg s hs
    let N := G.neighborsWithin s v
    let R := s \ insert v N
    have hvR : v ∉ R := by simp [R]
    have hRs : R ⊆ s := sdiff_subset
    have hRproper : R ⊂ s := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨hRs, ?_⟩
      intro heq
      exact hvR (heq.symm ▸ hv)
    obtain ⟨t, ht, hit, hcount⟩ := ih R hRproper
    have hvt : v ∉ t := fun h => hvR (ht h)
    have hnotadj : ∀ a ∈ t, ¬G.Adj v a := by
      intro a ha hadj
      have haR := mem_sdiff.mp (ht ha)
      apply haR.2
      apply mem_insert_of_mem
      exact mem_filter.mpr ⟨haR.1, hadj⟩
    have hind : G.IsIndepSet ((insert v t : Finset V) : Set V) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with ha | ha
      · subst a
        rcases mem_insert.mp hb with hb | hb
        · subst b
          exact False.elim (hab rfl)
        · exact hnotadj b hb
      · rcases mem_insert.mp hb with hb | hb
        · subst b
          exact fun h => hnotadj a ha h.symm
        · exact hit ha hb hab
    have hcover : s ⊆ R ∪ insert v N := by
      intro a ha
      by_cases h : a ∈ insert v N
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, h⟩)
    have hclosed : (insert v N).card ≤ r + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right hvdeg 1)
    have hsize : s.card ≤ R.card + (r + 1) :=
      (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left hclosed _))
    refine ⟨insert v t, insert_subset hv (ht.trans hRs), hind, ?_⟩
    rw [card_insert_of_notMem hvt]
    nlinarith
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨∅, by simp, by simp [SimpleGraph.isIndepSet_iff], by simp⟩
theorem degenerate_card_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (hdeg : G.IsDegenerate r) : Fintype.card V ≤ (r + 1) * G.indepNum := by
  obtain ⟨t, _, hit, hcard⟩ := degenerate_independent G r hdeg univ
  have hc : Fintype.card V ≤ (r + 1) * t.card := by simpa using hcard
  exact hc.trans (Nat.mul_le_mul_left (r + 1) hit.card_le_indepNum)


theorem separated_configuration (n : ℕ) : ∃ X : Finset ℝ², X.card = n ∧
    (X : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) := by
  classical
  let p (i : Fin n) : ℝ² := EuclideanSpace.single 0 (2 * (i.val : ℝ))
  have hp : Function.Injective p := by
    intro i j hij
    have hh := congrArg (fun x : ℝ² => x 0) hij
    have he : 2 * (i.val : ℝ) = 2 * (j.val : ℝ) := by simpa [p] using hh
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)
  refine ⟨univ.image p, by simp [card_image_of_injective _ hp], ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have hij : i.val ≠ j.val := fun h => hxy (congrArg p (Fin.ext h))
  change 1 ≤ dist (EuclideanSpace.single 0 (2 * (i.val : ℝ)))
    (EuclideanSpace.single 0 (2 * (j.val : ℝ)))
  simp only [PiLp.dist_single_same, Real.dist_eq]
  rcases lt_or_gt_of_ne hij with h | h
  · have hr : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hr : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem g_bounded (n : ℕ) : BddAbove {m : ℕ | ∀ X : Finset ℝ², X.card = n →
    (X : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) →
      m ≤ (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum} := by
  classical
  obtain ⟨X, hcard, hsep⟩ := separated_configuration n
  refine ⟨n, ?_⟩
  intro m hm
  have h := hm X hcard hsep
  obtain ⟨t, ht⟩ := (UnitDistancePlaneGraph (X : Set ℝ²)).exists_isNIndepSet_indepNum
  have hmax : (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum ≤ X.card := by
    rw [← ht.card_eq]
    simpa using card_le_univ t
  exact h.trans (hmax.trans_eq hcard)

theorem g_lower_of_independent_bound (c : ℝ)
    (hc : ∀ X : Finset ℝ², (X : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) →
      c * (X.card : ℝ) ≤ ((UnitDistancePlaneGraph (X : Set ℝ²)).indepNum : ℝ)) (n : ℕ) :
    c * (n : ℝ) ≤ (g n : ℝ) := by
  have hceil : ⌈c * (n : ℝ)⌉₊ ≤ g n := by
    apply le_csSup (g_bounded n)
    intro X hX hsep
    apply Nat.ceil_le.mpr
    simpa only [hX] using hc X hsep
  exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)

theorem pollack_of_degeneracy
    (hdeg : ∀ X : Finset ℝ², (X : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) →
      (UnitDistancePlaneGraph (X : Set ℝ²)).IsDegenerate 3) (n : ℕ) :
    (n : ℝ) / 4 ≤ (g n : ℝ) := by
  have h := g_lower_of_independent_bound (1 / 4) (fun X hX => by
    have hd := degenerate_card_bound (UnitDistancePlaneGraph (X : Set ℝ²)) 3 (hdeg X hX)
    have hd' : X.card ≤ 4 * (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum := by simpa using hd
    have hr : (X.card : ℝ) ≤ 4 * ((UnitDistancePlaneGraph (X : Set ℝ²)).indepNum : ℝ) := by
      exact_mod_cast hd' 
    linarith) n
  linarith





 theorem quadrant_dot {x y u z : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hy : 0 ≤ y) (hyz : y ≤ z)
    (hxy : x^2 + y^2 = 1) (huz : u^2 + z^2 = 1) :
    y ≤ x*u + y*z := by
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hz1 : z ≤ 1 := by nlinarith [sq_nonneg u]
  have hc : 0 ≤ 1 + z - 2*y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (show 0 ≤ 1 + 2*y by linarith)]
  have hp : 0 ≤ (1-z)*(1+z-2*y^2) := mul_nonneg (sub_nonneg.mpr hz1) hc
  have he : (x*u)^2 - (y*(1-z))^2 = (1-z)*(1+z-2*y^2) := by
    nlinarith [congrArg (fun a : ℝ => a * u^2) hxy,
      congrArg (fun a : ℝ => a * y^2) huz]
  have hs : (y*(1-z))^2 ≤ (x*u)^2 := by linarith
  have hl := (sq_le_sq₀ (mul_nonneg hy (sub_nonneg.mpr hz1)) (mul_nonneg hx hu)).mp hs
  nlinarith

 theorem quadrant_dot_strict {x y u z : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hy : 1/2 ≤ y) (hyz : y ≤ z)
    (hxy : x^2 + y^2 = 1) (huz : u^2 + z^2 = 1) :
    1/2 < x*u + y*z := by
  by_cases h : 1/2 < y
  · exact h.trans_le (quadrant_dot hx.le hu.le (by linarith) hyz hxy huz)
  have heq : y = 1/2 := by linarith
  have hz1 : z < 1 := by nlinarith [sq_pos_of_pos hu]
  have hc : 0 < 1 + z - 2*y^2 := by rw [heq]; nlinarith
  have hp : 0 < (1-z)*(1+z-2*y^2) := mul_pos (sub_pos.mpr hz1) hc
  have he : (x*u)^2 - (y*(1-z))^2 = (1-z)*(1+z-2*y^2) := by
    nlinarith [congrArg (fun a : ℝ => a * u^2) hxy,
      congrArg (fun a : ℝ => a * y^2) huz]
  have hs : (y*(1-z))^2 < (x*u)^2 := by linarith
  have hl := (sq_lt_sq₀ (mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ 1-z))
    (mul_nonneg hx.le hu.le)).mp hs
  nlinarith

 theorem upper_sector {x y u z : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hy : 1/2 < y) (hz : 1/2 < z)
    (hxy : x^2 + y^2 = 1) (huz : u^2 + z^2 = 1) :
    (x-u)^2 + (y-z)^2 < 1 := by
  have hd : 1/2 < x*u + y*z := by
    rcases le_total y z with h | h
    · exact hy.trans_le (quadrant_dot hx hu (by linarith) h hxy huz)
    · have hh := hz.trans_le (quadrant_dot hu hx (by linarith) h huz hxy)
      nlinarith
  nlinarith

 theorem lower_sector {x y u z : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hy : y ≤ -(1/2)) (hz : z ≤ -(1/2))
    (hxy : x^2 + y^2 = 1) (huz : u^2 + z^2 = 1) :
    (x-u)^2 + (y-z)^2 < 1 := by
  have hxy' : x^2 + (-y)^2 = 1 := by nlinarith
  have huz' : u^2 + (-z)^2 = 1 := by nlinarith
  have hd : 1/2 < x*u + y*z := by
    rcases le_total (-y) (-z) with h | h
    · have hh := quadrant_dot_strict hx hu (by linarith) h hxy' huz'
      nlinarith
    · have hh := quadrant_dot_strict hu hx (by linarith) h huz' hxy'
      nlinarith
  nlinarith

 theorem middle_sector {x y u z : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hy0 : -(1/2) < y) (hy1 : y ≤ 1/2) (hz0 : -(1/2) < z) (hz1 : z ≤ 1/2)
    (hxy : x^2 + y^2 = 1) (huz : u^2 + z^2 = 1) :
    (x-u)^2 + (y-z)^2 < 1 := by
  have hysq : y^2 ≤ 1/4 := by nlinarith
  have hzsq : z^2 ≤ 1/4 := by nlinarith
  have hx2 : 3/4 ≤ x^2 := by linarith
  have hu2 : 3/4 ≤ u^2 := by linarith
  have hprod : (3/4 : ℝ)^2 ≤ (x*u)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ x^2 - 3/4 by linarith) (show 0 ≤ u^2 - 3/4 by linarith)]
  have hxu : 3/4 ≤ x*u := (sq_le_sq₀ (by norm_num) (mul_nonneg hx hu)).mp hprod
  have hyz : -(1/4) < y*z := by
    by_cases hy : 0 ≤ y
    · have h := mul_pos (show 0 < y + 1/2 by linarith) (show 0 < z + 1/2 by linarith)
      have h' := mul_nonneg hy (show 0 ≤ z + 1/2 by linarith)
      by_cases hy' : y < 1/2
      · nlinarith
      · have he : y = 1/2 := by linarith
        rw [he]
        nlinarith
    · have hp := mul_nonneg (show 0 ≤ -y by linarith) (show 0 ≤ 1/2-z by linarith)
      nlinarith
  nlinarith


 theorem plane_dist_sq (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using EuclideanSpace.dist_sq_eq x y

 noncomputable def sector (v w : ℝ²) : Fin 3 :=
  if w 1 - v 1 ≤ -(1/2) then 0 else if w 1 - v 1 ≤ 1/2 then 1 else 2

 theorem same_sector_close {v a b : ℝ²}
    (hax : v 0 ≤ a 0) (hbx : v 0 ≤ b 0)
    (haeq : v 0 = a 0 → v 1 ≤ a 1) (hbeq : v 0 = b 0 → v 1 ≤ b 1)
    (ha : dist a v = 1) (hb : dist b v = 1)
    (hc : sector v a = sector v b) : dist a b < 1 := by
  have haunit : (a 0-v 0)^2 + (a 1-v 1)^2 = 1 := by rw [← plane_dist_sq, ha]; norm_num
  have hbunit : (b 0-v 0)^2 + (b 1-v 1)^2 = 1 := by rw [← plane_dist_sq, hb]; norm_num
  have hclose : ((a 0-v 0)-(b 0-v 0))^2 + ((a 1-v 1)-(b 1-v 1))^2 < 1 := by
    by_cases ha0 : a 1-v 1 ≤ -(1/2)
    · have hb0 : b 1-v 1 ≤ -(1/2) := by
        by_contra hn
        simp only [sector, if_pos ha0, if_neg hn] at hc
        split_ifs at hc <;> have hh := congrArg Fin.val hc <;> norm_num at hh
      have hax' : 0 < a 0-v 0 := by
        by_contra hn
        have he : v 0 = a 0 := by linarith
        have := haeq he
        linarith
      have hbx' : 0 < b 0-v 0 := by
        by_contra hn
        have he : v 0 = b 0 := by linarith
        have := hbeq he
        linarith
      exact lower_sector hax' hbx' ha0 hb0 haunit hbunit
    · have hb0 : ¬b 1-v 1 ≤ -(1/2) := by
        intro h
        simp only [sector, if_neg ha0, if_pos h] at hc
        split_ifs at hc <;> have hh := congrArg Fin.val hc <;> norm_num at hh
      by_cases ha1 : a 1-v 1 ≤ 1/2
      · have hb1 : b 1-v 1 ≤ 1/2 := by
          by_contra hn
          simp only [sector, if_neg ha0, if_neg hb0, if_pos ha1, if_neg hn] at hc
          have hh := congrArg Fin.val hc
          norm_num at hh
        exact middle_sector (sub_nonneg.mpr hax) (sub_nonneg.mpr hbx)
          (lt_of_not_ge ha0) ha1 (lt_of_not_ge hb0) hb1 haunit hbunit
      · have hb1 : ¬b 1-v 1 ≤ 1/2 := by
          intro h
          simp only [sector, if_neg ha0, if_neg hb0, if_neg ha1, if_pos h] at hc
          have hh := congrArg Fin.val hc
          norm_num at hh
        exact upper_sector (sub_nonneg.mpr hax) (sub_nonneg.mpr hbx)
          (lt_of_not_ge ha1) (lt_of_not_ge hb1) haunit hbunit
  have hd := plane_dist_sq a b
  nlinarith [dist_nonneg (x := a) (y := b)]

 theorem lex_minimum {V : Type*} (p : V → ℝ²) (s : Finset V) (hs : s.Nonempty) :
    ∃ v ∈ s, (∀ a ∈ s, (p v) 0 ≤ (p a) 0) ∧
      (∀ a ∈ s, (p v) 0 = (p a) 0 → (p v) 1 ≤ (p a) 1) := by
  classical
  obtain ⟨v, hv, hmin⟩ := s.exists_min_image (fun a => (p a) 0) hs
  let t := s.filter (fun a => (p a) 0 = (p v) 0)
  have ht : t.Nonempty := ⟨v, by simp [t, hv]⟩
  obtain ⟨w, hw, hminy⟩ := t.exists_min_image (fun a => (p a) 1) ht
  have hw' := mem_filter.mp hw
  refine ⟨w, hw'.1, ?_, ?_⟩
  · intro a ha
    rw [hw'.2]
    exact hmin a ha
  · intro a ha he
    apply hminy a
    exact mem_filter.mpr ⟨ha, he.symm.trans hw'.2⟩

 theorem penny_degenerate (X : Finset ℝ²)
    (hsep : (X : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y)) :
    (UnitDistancePlaneGraph (X : Set ℝ²)).IsDegenerate 3 := by
  classical
  intro s hs
  obtain ⟨v, hv, hminx, hminy⟩ := lex_minimum (fun a : (X : Set ℝ²) => (a : ℝ²)) s hs
  let G := UnitDistancePlaneGraph (X : Set ℝ²)
  let N := G.neighborsWithin s v
  let f : ↥(X : Set ℝ²) → Fin 3 := fun a => sector (v : ℝ²) (a : ℝ²)
  have hinj : (N : Set (X : Set ℝ²)).InjOn f := by
    intro a ha b hb heq
    by_contra hne
    have ha' : a ∈ s ∧ G.Adj v a := mem_filter.mp ha
    have hb' : b ∈ s ∧ G.Adj v b := mem_filter.mp hb
    have haunit : dist (a : ℝ²) (v : ℝ²) = 1 := by
      have h : dist (v : ℝ²) (a : ℝ²) = 1 := ha'.2
      simpa only [_root_.dist_comm] using h
    have hbunit : dist (b : ℝ²) (v : ℝ²) = 1 := by
      have h : dist (v : ℝ²) (b : ℝ²) = 1 := hb'.2
      simpa only [_root_.dist_comm] using h
    have hlt := same_sector_close (hminx a ha'.1) (hminx b hb'.1)
      (hminy a ha'.1) (hminy b hb'.1) haunit hbunit heq
    have hge := hsep a.property b.property (fun h => hne (Subtype.ext h))
    linarith
  refine ⟨v, hv, ?_⟩
  have hcard := card_le_card_of_injOn f (t := (univ : Finset (Fin 3)))
    (fun _ _ => mem_univ _) hinj
  simpa using hcard


end OpenProofs.Lib.PennyGraphs
