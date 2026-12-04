import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Finset.SuccPred

/-! Balanced ternary windows, their late returns, and the nesting of the right-hand turns. -/

namespace OpenProofs.Lib.RecurrentTube

open Set

/-! ## Balanced ternary windows -/

def bm (n : ℤ) : ℤ := (n + 1) / 3
def bs (n : ℤ) : ℤ := n - 3 * bm n

theorem bm_natAbs_lt {n : ℤ} (hn : n ≠ 0) : (bm n).natAbs < n.natAbs := by
  unfold bm; omega

theorem bs_cases (n : ℤ) : bs n = -1 ∨ bs n = 0 ∨ bs n = 1 := by
  unfold bs bm; omega

/-- (centre, half-length) of the window `J n`. -/
noncomputable def win : ℤ → ℝ × ℝ
  | n => if h : n = 0 then (0, 1) else
      let p := win (bm n)
      ((p.1 + (if bs n = 0 then (if 0 < p.1 then 3 else -3) else 9 * (bs n : ℝ))) / 4, p.2 / 4)
termination_by n => n.natAbs
decreasing_by exact bm_natAbs_lt h

theorem win_zero : win 0 = (0, 1) := by rw [win]; simp

theorem win_one : win 1 = (9/4, 1/4) := by
  rw [win]; simp [bm, bs, win_zero]


noncomputable section

abbrev center (n : ℤ) := (win n).1
abbrev halfWidth (n : ℤ) := (win n).2

def height (n : ℤ) (a : ℝ) := center n + a * halfWidth n

def window (n : ℤ) : Set ℝ := Ioo (center n - halfWidth n) (center n + halfWidth n)

def shift (n : ℤ) : ℝ :=
  if bs n = 0 then (if 0 < center (bm n) then 3 else -3) else 9 * (bs n : ℝ)

theorem win_step {n : ℤ} (hn : n ≠ 0) :
    win n = ((center (bm n) + shift n) / 4, halfWidth (bm n) / 4) := by
  conv_lhs => rw [win]
  simp [hn,shift]

theorem center_zero : center 0 = 0 := congrArg Prod.fst win_zero
theorem width_zero : halfWidth 0 = 1 := congrArg Prod.snd win_zero
theorem center_step {n : ℤ} (hn : n ≠ 0) : center n = (center (bm n) + shift n) / 4 :=
  congrArg Prod.fst (win_step hn)
theorem width_step {n : ℤ} (hn : n ≠ 0) : halfWidth n = halfWidth (bm n) / 4 :=
  congrArg Prod.snd (win_step hn)

theorem win_bounds (n : ℤ) :
    0 < halfWidth n ∧ -3 < center n - halfWidth n ∧ center n + halfWidth n < 3 ∧
    (n = 0 ∨ center n + halfWidth n < -1 ∨ 1 < center n - halfWidth n) := by
  by_cases hn : n = 0
  · subst n; norm_num [center_zero,width_zero]
  obtain ⟨hp,hl,hr,hs⟩ := win_bounds (bm n)
  rcases bs_cases n with hd | hd | hd
  · simp [center_step hn,width_step hn,shift,hd]; grind
  · have hm : bm n ≠ 0 := by unfold bs at hd; omega
    have hs' := hs.resolve_left hm
    simp only [center_step hn,width_step hn,shift,hd]
    split <;> grind
  · simp [center_step hn,width_step hn,shift,hd]; grind
termination_by n.natAbs
decreasing_by exact bm_natAbs_lt hn

theorem height_zero (a : ℝ) : height 0 a = a := by simp [height,center_zero,width_zero]

theorem height_step {n : ℤ} (hn : n ≠ 0) (a : ℝ) :
    height n a = (height (bm n) a + shift n) / 4 := by
  unfold height
  rw [center_step hn,width_step hn]
  ring

theorem height_mem {n : ℤ} {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    center n - halfWidth n ≤ height n a ∧ height n a ≤ center n + halfWidth n := by
  have hp := (win_bounds n).1
  unfold height
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right ha.1 hp.le, mul_le_mul_of_nonneg_right ha.2 hp.le]

theorem height_in_bounds {n : ℤ} {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    -3 < height n a ∧ height n a < 3 :=
  ⟨(win_bounds n).2.1.trans_le (height_mem ha).1, (height_mem ha).2.trans_lt (win_bounds n).2.2.1⟩

theorem bm_neg (n : ℤ) : bm (-n) = -bm n := by unfold bm; omega

theorem bs_neg (n : ℤ) : bs (-n) = -bs n := by unfold bs; rw [bm_neg]; ring

theorem win_neg (n : ℤ) : center (-n) = -center n ∧ halfWidth (-n) = halfWidth n := by
  by_cases hn : n = 0
  · subst n; simp [center_zero,width_zero]
  obtain ⟨hc,hh⟩ := win_neg (bm n)
  have hs : shift (-n) = -shift n := by
    simp only [shift,bs_neg,bm_neg,hc,neg_eq_zero,Int.cast_neg]
    by_cases hd : bs n = 0
    · have hm : bm n ≠ 0 := by unfold bs at hd; omega
      have hp := (win_bounds (bm n)).1
      have sep := (win_bounds (bm n)).2.2.2.resolve_left hm
      simp only [hd]
      split_ifs <;> grind
    · simp [hd]
  constructor
  · rw [center_step (neg_ne_zero.mpr hn), center_step hn, bm_neg, hc, hs]
    ring
  · rw [width_step (neg_ne_zero.mpr hn), width_step hn, bm_neg, hh]
termination_by n.natAbs
decreasing_by exact bm_natAbs_lt hn

/-- The first digit can be recovered from any point of the closed window. -/
def zone (y : ℝ) : ℝ :=
  if y < -3/2 then -9 else if y < -1 then -3 else if y ≤ 1 then 0 else if y < 3/2 then 3 else 9

theorem zone_height {n : ℤ} (hn : n ≠ 0) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    zone (height n a) = shift n := by
  obtain ⟨hl,hr⟩ := height_in_bounds (n := bm n) ha
  rw [height_step hn]
  rcases bs_cases n with hd | hd | hd
  · have hs : shift n = -9 := by norm_num [shift,hd]
    rw [hs]; unfold zone; split_ifs <;> linarith
  · have hm : bm n ≠ 0 := by unfold bs at hd; omega
    obtain ⟨hp,_,_,hs⟩ := win_bounds (bm n)
    obtain ⟨hb,ht⟩ := height_mem (n := bm n) ha
    rcases hs.resolve_left hm with h | h
    · have hneg : ¬ 0 < center (bm n) := by linarith
      have hs : shift n = -3 := by simp [shift,hd,hneg]
      rw [hs]; unfold zone; split_ifs <;> linarith
    · have hpos : 0 < center (bm n) := by linarith
      have hs : shift n = 3 := by simp [shift,hd,hpos]
      rw [hs]; unfold zone; split_ifs <;> linarith
  · have hs : shift n = 9 := by norm_num [shift,hd]
    rw [hs]; unfold zone; split_ifs <;> linarith

theorem shift_recovers_digit (n : ℤ) :
    bs n = if shift n = -9 then -1 else if shift n = 9 then 1 else 0 := by
  by_cases hp : 0 < center (bm n) <;> rcases bs_cases n with h | h | h <;> norm_num [shift,h,hp]

theorem height_separates {n m : ℤ} {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (he : height n a = height m b) : n = m ∧ a = b := by
  have central (k : ℤ) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (hk : height k u ∈ Icc (-1 : ℝ) 1) :
      k = 0 := by
    obtain ⟨hl,hr⟩ := height_mem (n := k) hu
    rcases (win_bounds k).2.2.2 with h | h | h
    · exact h
    · linarith [hk.1]
    · linarith [hk.2]
  by_cases hn : n = 0
  · subst n
    rw [height_zero] at he
    obtain rfl : m = 0 := central _ _ hb (he ▸ ha)
    exact ⟨rfl,he.trans (height_zero _)⟩
  have hm : m ≠ 0 := by
    rintro rfl
    exact hn (central _ _ ha ((he.trans (height_zero _)).symm ▸ hb))
  have hs : shift n = shift m := (zone_height hn ha).symm.trans ((congrArg zone he).trans (zone_height hm hb))
  have hd : bs n = bs m := by rw [shift_recovers_digit n, shift_recovers_digit m,hs]
  rw [height_step hn,height_step hm,hs] at he
  obtain ⟨hm',hab⟩ := height_separates ha hb (show height (bm n) a = height (bm m) b by linarith)
  exact ⟨by unfold bs at hd; omega,hab⟩
termination_by n.natAbs
decreasing_by exact bm_natAbs_lt hn

theorem window_image (n : ℤ) :
    height n '' Ioo (-1 : ℝ) 1 = window n := by
  have hp := (win_bounds n).1
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    change _ < center n + a * halfWidth n ∧ center n + a * halfWidth n < _
    constructor <;> nlinarith [mul_lt_mul_of_pos_right ha.1 hp, mul_lt_mul_of_pos_right ha.2 hp]
  · intro hy
    refine ⟨(y - center n) / halfWidth n,
      ⟨(lt_div_iff₀ hp).mpr (by linarith [hy.1]), (div_lt_iff₀ hp).mpr (by linarith [hy.2])⟩, ?_⟩
    simp [height, hp.ne']

theorem width_shrinks (n : ℤ) : halfWidth n * (n.natAbs + 1 : ℝ) ≤ 1 := by
  by_cases hn : n = 0
  · subst n; simp [width_zero]
  have ih := width_shrinks (bm n)
  have hb : n.natAbs + 1 ≤ 4 * ((bm n).natAbs + 1) := by unfold bm; omega
  have hr : (n.natAbs : ℝ) + 1 ≤ 4 * ((bm n).natAbs + 1 : ℝ) := by exact_mod_cast hb
  rw [width_step hn]
  linarith [mul_le_mul_of_nonneg_left hr (win_bounds (bm n)).1.le]
termination_by n.natAbs
decreasing_by exact bm_natAbs_lt hn

end
end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube

open Set

/-! ## Every open interval meets a window -/

theorem height_neg (n : ℤ) (a : ℝ) : height (-n) (-a) = -height n a := by
  unfold height
  rw [(win_neg n).1,(win_neg n).2]
  ring

theorem height_plus (n : ℤ) (a : ℝ) :
    height (3*n+1) a = (height n a + 9)/4 := by
  have hm : bm (3*n+1) = n := by unfold bm; omega
  have hd : bs (3*n+1) = 1 := by unfold bs; omega
  rw [height_step (show 3*n+1 ≠ 0 by omega),hm]
  norm_num [shift,hd]

theorem height_minus (n : ℤ) (a : ℝ) :
    height (3*n-1) a = (height n a - 9)/4 := by
  have hm : bm (3*n-1) = n := by unfold bm; omega
  have hd : bs (3*n-1) = -1 := by unfold bs; omega
  rw [height_step (show 3*n-1 ≠ 0 by omega),hm]
  have hs : shift (3*n-1) = -9 := by norm_num [shift,hd]
  rw [hs]; ring

theorem height_triple {n : ℤ} (hn : n ≠ 0) (a : ℝ) :
    height (3*n) a = (height n a + (if 0 < center n then 3 else -3))/4 := by
  have hm : bm (3*n) = n := by unfold bm; omega
  have hd : bs (3*n) = 0 := by unfold bs; omega
  rw [height_step (mul_ne_zero (by decide) hn),hm]
  simp [shift,hd,hm]

private def Gap (a b : ℝ) := ∀ n : ℤ, ∀ u ∈ Ioo (-1 : ℝ) 1, height n u ∉ Ioo a b

private theorem gap_flip {a b : ℝ} (h : Gap a b) : Gap (-b) (-a) := by
  intro n u hu hh
  apply h (-n) (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [height_neg]
  exact ⟨by linarith [hh.2],by linarith [hh.1]⟩

private theorem expand_positive_gap {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (g : Gap a b) : ∃ c d : ℝ, -3 ≤ c ∧ d ≤ 3 ∧ d-c = 2*(b-a) ∧ Gap c d := by
  let m := (a+b)/2
  have hm : a < m ∧ m < b := by dsimp [m]; constructor <;> linarith
  by_cases h : 3/2 ≤ m
  · refine ⟨4*m-9,4*b-9,by linarith,by linarith,by dsimp [m]; ring,?_⟩
    intro n u hu hh
    apply g (3*n+1) u hu
    rw [height_plus]
    exact ⟨by linarith [hh.1,hm.1],by linarith [hh.2]⟩
  · refine ⟨4*a-3,4*m-3,by linarith,by linarith,by dsimp [m]; ring,?_⟩
    intro n u hu hh
    have hgt : 1 < height n u := by linarith [hh.1]
    have hn : n ≠ 0 := by rintro rfl; rw [height_zero] at hgt; linarith [hu.2]
    have hpos : 0 < center n := by
      have hw := height_mem (n := n) (show u ∈ Icc (-1 : ℝ) 1 from ⟨hu.1.le,hu.2.le⟩)
      rcases (win_bounds n).2.2.2.resolve_left hn with hs | hs <;> linarith [(win_bounds n).1,hw.2]
    apply g (3*n) u hu
    rw [height_triple hn,if_pos hpos]
    exact ⟨by linarith [hh.1],by linarith [hh.2,hm.2]⟩

private theorem expand_gap {a b : ℝ} (ha : -3 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (g : Gap a b) : ∃ c d : ℝ, -3 ≤ c ∧ d ≤ 3 ∧ d-c = 2*(b-a) ∧ Gap c d := by
  by_cases h : 1 ≤ a
  · exact expand_positive_gap h hb hab g
  have hneg : b ≤ -1 := by
    by_contra! h'
    have hm : max a (-1) < min b 1 := max_lt (lt_min hab (lt_of_not_ge h))
      (lt_min h' (by norm_num))
    obtain ⟨u, hl, hr⟩ := exists_between hm
    exact g 0 u ⟨(le_max_right _ _).trans_lt hl,hr.trans_le (min_le_right _ _)⟩
      ((height_zero u).symm ▸ ⟨(le_max_left _ _).trans_lt hl,hr.trans_le (min_le_left _ _)⟩)
  obtain ⟨c,d,hc,hd,he,hg⟩ := expand_positive_gap (a := -b) (b := -a)
    (by linarith) (by linarith) (by linarith) (gap_flip g)
  exact ⟨c,d,hc,hd,by linarith,hg⟩

theorem window_dense {a b : ℝ} (ha : -3 ≤ a) (hb : b ≤ 3) (hab : a < b) :
    ∃ n : ℤ, ∃ u ∈ Ioo (-1 : ℝ) 1, height n u ∈ Ioo a b := by
  by_contra! hg
  have bound (k : ℕ) : ∀ x y : ℝ, -3 ≤ x → y ≤ 3 → x < y → Gap x y →
      (y-x) * (2:ℝ)^k ≤ 6 := by
    induction k with
    | zero => intro x y hx hy _ _; simp; linarith
    | succ k ih =>
      intro x y hx hy hxy h
      obtain ⟨c,d,hc,hd,he,hg'⟩ := expand_gap hx hy hxy h
      have hi := ih c d hc hd (by linarith) hg'
      rw [pow_succ]
      nlinarith only [hi,congrArg (fun t : ℝ => t * 2^k) he]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (6/(b-a)) (by norm_num : (1 : ℝ) < 2)
  have hh := (div_lt_iff₀ (sub_pos.mpr hab)).mp hk
  linarith only [bound k a b ha hb hab hg, hh]

end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set
open scoped Topology

/-! ## Whole late windows near points outside the windows -/

def closedWindow (n : ℤ) : Set ℝ := Icc (center n - halfWidth n) (center n + halfWidth n)

theorem closed_window_image (n : ℤ) : height n '' Icc (-1 : ℝ) 1 = closedWindow n := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact height_mem ha
  · intro y hy
    have hp := (win_bounds n).1
    refine ⟨(y-center n)/halfWidth n, ⟨(le_div_iff₀ hp).mpr (by linarith [hy.1]),
      (div_le_iff₀ hp).mpr (by linarith [hy.2])⟩, ?_⟩
    simp [height,hp.ne']

theorem closed_window_disjoint {n m : ℤ} (h : n ≠ m) : Disjoint (closedWindow n) (closedWindow m) := by
  rw [← closed_window_image,← closed_window_image]
  apply disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  exact h (height_separates ha hb he.symm).1

private theorem finite_window_interior (F : Finset ℤ) :
    interior (⋃ n ∈ F, closedWindow n) = ⋃ n ∈ F, window n := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    have hclosed : IsClosed (⋃ j ∈ s, closedWindow j) := isClosed_biUnion_finset (fun _ _ => isClosed_Icc)
    have h : Disjoint (closedWindow n) (⋃ j ∈ s, closedWindow j) :=
      disjoint_iUnion₂_right.mpr (fun j hj => closed_window_disjoint (by rintro rfl; exact hn hj))
    have hc : IsClosed (closedWindow n) := isClosed_Icc
    have hcdis : Disjoint (closure (closedWindow n)) (closure (⋃ j ∈ s, closedWindow j)) := by
      rw [hc.closure_eq,hclosed.closure_eq]; exact h
    rw [interior_union_of_disjoint_closure hcdis,ih]
    rw [closedWindow,interior_Icc,window]

theorem window_late {y : ℝ} (hy : y ∈ Ioo (-3 : ℝ) 3) (outside : ∀ n, y ∉ window n)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℤ, N ≤ n.natAbs ∧ ∀ a ∈ Icc (-1 : ℝ) 1, |height n a - y| < ε := by
  obtain ⟨M,hM⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  let K := max M N
  let F : Finset ℤ := Finset.Icc (-((K : ℕ) : ℤ)) K
  let U := ⋃ n ∈ F, closedWindow n
  have hU : IsClosed U := isClosed_biUnion_finset (fun _ _ => isClosed_Icc)
  have hyU : y ∈ closure Uᶜ := by
    rw [closure_compl]
    change y ∉ interior (⋃ n ∈ F, closedWindow n)
    rw [finite_window_interior]
    exact fun h => by obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp h; exact outside n hn
  let O := Ioo (-3 : ℝ) 3 ∩ Metric.ball y (ε/2)
  have hO : IsOpen O := isOpen_Ioo.inter Metric.isOpen_ball
  obtain ⟨z,hz,hzU⟩ := mem_closure_iff.mp hyU O hO ⟨hy,Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨l,r,hzlr,hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hO.inter hU.isOpen_compl).mem_nhds (show z ∈ O ∩ Uᶜ from ⟨hz,hzU⟩))
  have hlr' := hzlr.1.trans hzlr.2
  have ⟨hl,hr⟩ := (Ioo_subset_Ioo_iff hlr').mp (show Ioo l r ⊆ Ioo (-3 : ℝ) 3 from fun _ h => (hlr h).1.1)
  obtain ⟨n,u,hu,hn⟩ := window_dense hl hr hlr'
  have hnot : n ∉ F := fun h => (hlr hn).2 (mem_iUnion₂.mpr ⟨n,h,height_mem (n := n) ⟨hu.1.le,hu.2.le⟩⟩)
  have hk : K < n.natAbs := by
    change n ∉ Finset.Icc (-((K : ℕ) : ℤ)) K at hnot
    rw [Finset.mem_Icc] at hnot
    omega
  have hsmall : halfWidth n < ε/4 := by
    have hh : 0 < (n.natAbs : ℝ) + 1 := by positivity
    exact ((le_div_iff₀ hh).mpr (width_shrinks n)).trans_lt
      ((Nat.one_div_le_one_div ((le_max_left M N).trans hk.le)).trans_lt hM)
  have hd : |height n u - y| < ε/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq] using (hlr hn).1.2
  refine ⟨n,(le_max_right M N).trans hk.le, fun a ha => abs_lt.mpr ?_⟩
  have h1 := height_mem (n := n) ha
  have h2 := height_mem (n := n) (show u ∈ Icc (-1 : ℝ) 1 from ⟨hu.1.le,hu.2.le⟩)
  obtain ⟨hu',hu''⟩ := abs_lt.mp hd
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube

open Set

noncomputable section

/-! ## The right-hand blocks and the endpoints of each turn -/

def scale (k : ℕ) (y : ℝ) : ℝ := -3 + (y+3)*(1/4)^k

def upper (g : ℝ) : ℝ := 3/2 + g

def lower (g : ℝ) : ℝ := 3/2 - g - 3 * min (max (g-1/2) 0) (1/2)

theorem lower_first {g : ℝ} (h : g ≤ 1/2) : lower g = 3/2-g := by
  rw [lower,max_eq_right (by linarith),min_eq_left (by norm_num)]
  ring

theorem lower_middle {g : ℝ} (h₁ : 1/2 ≤ g) (h₂ : g ≤ 1) : lower g = 3-4*g := by
  rw [lower,max_eq_left (by linarith),min_eq_left (by linarith)]
  ring

theorem lower_last {g : ℝ} (h : 1 ≤ g) : lower g = -g := by
  rw [lower,max_eq_left (by linarith),min_eq_right (by linarith)]
  ring

theorem lower_decreases : StrictAnti lower := by
  intro a b h
  have hh : min (max (a-1/2) 0) (1/2) ≤ min (max (b-1/2) 0) (1/2) :=
    min_le_min_right _ (max_le_max_right _ (sub_le_sub_right h.le _))
  unfold lower
  linarith

theorem lower_cont : Continuous lower := by unfold lower; fun_prop

theorem scale_zero (y : ℝ) : scale 0 y = y := by simp [scale]

theorem scale_succ (k : ℕ) (y : ℝ) : scale (k+1) y = (scale k y - 9)/4 := by
  unfold scale
  rw [pow_succ]; ring

theorem scale_strict (k : ℕ) : StrictMono (scale k) := by
  intro x y h
  unfold scale
  gcongr

def top (k : ℕ) : ℝ := scale k 3
def block (k : ℕ) : Set ℝ := Ioo (top (k+1)) (top k)
def mid (k : ℕ) : ℝ := scale k (3/2)
def up (k : ℕ) (g : ℝ) := scale k (upper g)
def down (k : ℕ) (g : ℝ) := scale k (lower g)

theorem top_bottom (k : ℕ) : top (k+1) = scale k (-3/2) := by
  unfold top scale; rw [pow_succ]; ring

theorem top_decreases : StrictAnti top := strictAnti_nat_of_succ_lt (fun k => by
  rw [top_bottom]; exact scale_strict _ (by norm_num : (-3:ℝ)/2 < 3))

theorem block_unique {k l : ℕ} {y : ℝ} (h : y ∈ block k) (h' : y ∈ block l) : k = l := by
  rcases lt_trichotomy k l with hh | hh | hh
  · exact False.elim (h.1.not_ge (h'.2.le.trans (top_decreases.antitone (Nat.succ_le_of_lt hh))))
  · exact hh
  · exact False.elim (h'.1.not_ge (h.2.le.trans (top_decreases.antitone (Nat.succ_le_of_lt hh))))

theorem shell_bounds {k : ℕ} {g : ℝ} (hg : 0 < g) (hb : g < 3/2) :
    top (k+1) < down k g ∧ down k g < mid k ∧ mid k < up k g ∧ up k g < top k := by
  have hlo := lower_decreases hb
  have hhi := lower_decreases hg
  rw [lower_last (by norm_num : 1 ≤ (3:ℝ)/2)] at hlo
  rw [lower_first (by norm_num : (0:ℝ) ≤ 1/2),sub_zero] at hhi
  rw [top_bottom]
  refine ⟨scale_strict k (by linarith),scale_strict k hhi,scale_strict k ?_,scale_strict k ?_⟩
  · unfold upper; linarith
  · unfold upper; linarith

theorem blocks_cover {y : ℝ} (hy : y ∈ Ioo (-3 : ℝ) 3) :
    ∃ k : ℕ, y ∈ block k ∨ y = top k := by
  have hx : 0 < (y+3)/6 := by linarith [hy.1]
  have hx' : (y+3)/6 ≤ 1 := by linarith [hy.2]
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near_of_lt_one hx hx' (by norm_num : (0:ℝ)<1/4)
    (by norm_num : (1:ℝ)/4<1)
  have h1 : top (k+1) < y := by unfold top scale; linarith
  have h2 : y ≤ top k := by unfold top scale; linarith
  exact ⟨k,h2.lt_or_eq.imp (fun h => ⟨h1,h⟩) id⟩

theorem up_cont (k : ℕ) : Continuous (up k) := by unfold up scale upper; fun_prop
theorem down_cont (k : ℕ) : Continuous (down k) := by unfold down scale lower; fun_prop

end
end OpenProofs.Lib.RecurrentTube
