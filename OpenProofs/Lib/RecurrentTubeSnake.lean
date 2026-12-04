import OpenProofs.Lib.RecurrentTubeWindows
import Mathlib.Topology.LocallyFinite
import Mathlib.Algebra.Order.Floor.Semiring

/-! Paired windows and the continuous piecewise-affine rectilinear snake. -/

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## Paired windows on the right -/

def side (b : Bool) (k : ℕ) (g : ℝ) := if b then up k g else down k g

theorem side_succ (b : Bool) (k : ℕ) (g : ℝ) :
    side b (k+1) g = (side b k g - 9)/4 := by
  cases b <;> apply scale_succ

structure PairData (n : ℤ) where
  k : ℕ
  startUp : Bool
  depth : ℝ → ℝ
  cont : Continuous depth
  bounds : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < depth a ∧ depth a < 3/2
  start : ∀ a ∈ Icc (-1 : ℝ) 1, height n a = side startUp k (depth a)
  finish : ∀ a ∈ Icc (-1 : ℝ) 1, height (1-n) (-a) = side (!startUp) k (depth a)

private def basePair (m : ℤ) : PairData (3*m) where
  k := 0
  startUp := false
  depth := fun a => (3-height m a)/4
  cont := by unfold height; fun_prop
  bounds := by
    intro a ha
    obtain ⟨hl,hr⟩ := height_in_bounds (n := m) ha
    constructor <;> linarith
  start := by
    intro a ha
    change height (3*m) a = scale 0 (lower _)
    rw [scale_zero]
    by_cases hm : m = 0
    · subst m
      rw [mul_zero,height_zero,lower_middle (by linarith [ha.2]) (by linarith [ha.1])]
      ring
    rw [height_triple hm]
    obtain ⟨hl,hr⟩ := height_mem (n := m) ha
    rcases (win_bounds m).2.2.2.resolve_left hm with h | h
    · rw [if_neg (by linarith [(win_bounds m).1]),lower_last (by linarith)]
      ring
    · rw [if_pos (by linarith [(win_bounds m).1]),lower_first (by linarith)]
      ring
  finish := by
    intro a _
    change height (1-3*m) (-a) = scale 0 (upper _)
    rw [show 1-3*m = 3*(-m)+1 by ring, height_plus,height_neg,scale_zero,upper]
    ring

private def flipPair {n : ℤ} (q : PairData (1-n)) : PairData n where
  k := q.k
  startUp := !q.startUp
  depth := fun a => q.depth (-a)
  cont := q.cont.comp continuous_neg
  bounds := fun a ha => q.bounds (-a) ⟨by linarith [ha.2],by linarith [ha.1]⟩
  start := by
    intro a ha
    simpa using q.finish (-a) ⟨by linarith [ha.2],by linarith [ha.1]⟩
  finish := by
    intro a ha
    simpa using q.start (-a) ⟨by linarith [ha.2],by linarith [ha.1]⟩

private def nextPair {m : ℤ} (q : PairData m) : PairData (3*m-1) where
  k := q.k+1
  startUp := q.startUp
  depth := q.depth
  cont := q.cont
  bounds := q.bounds
  start := fun a ha => by rw [height_minus, q.start a ha, side_succ]
  finish := fun a ha => by
    rw [show 1-(3*m-1) = 3*(1-m)-1 by ring, height_minus, q.finish a ha, side_succ]

def pairData : (n : ℤ) → PairData n :=
  (measure Int.natAbs).wf.fix (C := PairData) fun n previous =>
  if h : bs n = -1 then
    have e : 3*bm n-1 = n := by unfold bs at h; omega
    e ▸ nextPair (previous (bm n) (bm_natAbs_lt (by rintro rfl; norm_num [bs,bm] at h)))
  else if h₀ : bs n = 0 then
    have e : 3*bm n = n := by unfold bs at h₀; omega
    e ▸ basePair (bm n)
  else
    have h₁ : bs n = 1 := ((bs_cases n).resolve_left h).resolve_left h₀
    have e : 3*(-bm n) = 1-n := by unfold bs at h₁; omega
    flipPair (e ▸ basePair (-bm n))

theorem side_in_block {g : ℝ} {k : ℕ} (b : Bool) (hg : 0 < g) (hb : g < 3/2) :
    side b k g ∈ block k := by
  obtain ⟨hl,hm,hM,hr⟩ := shell_bounds (k := k) hg hb
  cases b
  · exact ⟨hl,hm.trans (hM.trans hr)⟩
  · exact ⟨hl.trans (hm.trans hM),hr⟩

theorem PairData.index_at {n : ℤ} (q : PairData n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    height n a ∈ block q.k := by
  rw [q.start a ha]
  exact side_in_block _ (q.bounds a ha).1 (q.bounds a ha).2

theorem PairData.depth_inj {n : ℤ} (q : PairData n) :
    InjOn q.depth (Icc (-1 : ℝ) 1) := by
  intro a ha b hb he
  exact (height_separates ha hb (by rw [q.start a ha,q.start b hb,he])).2

end
end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set

noncomputable section

/-! ## The three segments of a single turn -/

def reach (s : ℝ) : ℝ := min (3*s) (min 1 (3-3*s))
def bend (s : ℝ) : ℝ := min (max (3*s-1) 0) 1

def walk (g v w s : ℝ) : ℝ × ℝ := (g*reach s, (1-bend s)*v + bend s*w)

theorem reach_reverse (s : ℝ) : reach (1-s) = reach s := by
  unfold reach; grind
theorem bend_reverse (s : ℝ) : bend (1-s) = 1 - bend s := by
  unfold bend; grind
theorem walk_reverse (g v w s : ℝ) : walk g w v (1-s) = walk g v w s := by
  rw [walk,walk,reach_reverse,bend_reverse]
  congr 1; ring

theorem walk_start (g v w : ℝ) : walk g v w 0 = (0,v) := by norm_num [walk,reach,bend]
theorem walk_end (g v w : ℝ) : walk g v w 1 = (0,w) := by norm_num [walk,reach,bend]

theorem walk_cont {X : Type*} [TopologicalSpace X] {g v w s : X → ℝ}
    (hg : Continuous g) (hv : Continuous v) (hw : Continuous w) (hs : Continuous s) :
    Continuous (fun x => walk (g x) (v x) (w x) (s x)) := by unfold walk reach bend; fun_prop

theorem walk_first {s : ℝ} (hs : s ≤ 1/3) (g v w : ℝ) :
    walk g v w s = (g*(3*s),v) := by
  have hr : reach s = 3*s := by unfold reach; grind
  have hb : bend s = 0 := by unfold bend; grind
  simp [walk,hr,hb]

theorem walk_middle {s : ℝ} (hl : 1/3 ≤ s) (hr : s ≤ 2/3) (g v w : ℝ) :
    walk g v w s = (g,(1-(3*s-1))*v+(3*s-1)*w) := by
  have hu : reach s = 1 := by unfold reach; grind
  have hb : bend s = 3*s-1 := by unfold bend; grind
  simp [walk,hu,hb]

theorem walk_last {s : ℝ} (hs : 2/3 ≤ s) (g v w : ℝ) :
    walk g v w s = (g*(3-3*s),w) := by
  have hr : reach s = 3-3*s := by unfold reach; grind
  have hb : bend s = 1 := by unfold bend; grind
  simp [walk,hr,hb]

theorem walk_injective {g v w : ℝ} (hg : 0 < g) (hvw : v ≠ w) :
    Function.Injective (walk g v w) := by
  intro s t he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change g * reach s = g * reach t at hx
  change (1-bend s)*v+bend s*w = (1-bend t)*v+bend t*w at hy
  have hr := mul_left_cancel₀ hg.ne' hx
  have hb : bend s = bend t := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (bend s-bend t)*(v-w) = 0 by linarith only [hy])).resolve_right
    exact sub_ne_zero.mpr hvw
  unfold reach at hr
  unfold bend at hb
  grind

theorem reach_zero (s : ℝ) : reach s = 0 ↔ s = 0 ∨ s = 1 := by
  unfold reach
  grind

def OnShell (g v w : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ g ∧ v ≤ p.2 ∧ p.2 ≤ w ∧ (p.1 = g ∨ p.2 = v ∨ p.2 = w)

theorem walk_on_shell {g v w s : ℝ} (hg : 0 ≤ g) (hvw : v ≤ w) (hs : s ∈ Icc (0:ℝ) 1) :
    OnShell g v w (walk g v w s) := by
  rcases le_or_gt s (1/3) with h | h
  · rw [walk_first h]; unfold OnShell; dsimp only
    exact ⟨mul_nonneg hg (by linarith [hs.1]),by nlinarith [mul_nonneg hg (show 0 ≤ 1-3*s by linarith)],
      le_rfl,hvw,Or.inr (Or.inl rfl)⟩
  rcases le_or_gt s (2/3) with h' | h'
  · rw [walk_middle h.le h']; unfold OnShell; dsimp only
    refine ⟨hg,le_rfl,?_,?_,Or.inl rfl⟩
    · nlinarith [mul_nonneg (show 0 ≤ 3*s-1 by linarith) (sub_nonneg.mpr hvw)]
    · nlinarith [mul_nonneg (show 0 ≤ 2-3*s by linarith) (sub_nonneg.mpr hvw)]
  · rw [walk_last h'.le]; unfold OnShell; dsimp only
    exact ⟨mul_nonneg hg (by linarith [hs.2]),by nlinarith [mul_nonneg hg (show 0 ≤ 3*s-2 by linarith)],
      hvw,le_rfl,Or.inr (Or.inr rfl)⟩

theorem shell_walk {g v w : ℝ} {p : ℝ × ℝ} (hg : 0 < g) (hvw : v < w)
    (hp : OnShell g v w p) : ∃ s ∈ Icc (0:ℝ) 1, walk g v w s = p := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx0,hxg,hyv,hyw,h⟩ := hp
  change 0 ≤ x at hx0; change x ≤ g at hxg; change v ≤ y at hyv; change y ≤ w at hyw
  change x = g ∨ y = v ∨ y = w at h
  rcases h with rfl | rfl | rfl
  · let b := (y-v)/(w-v)
    have hpos := sub_pos.mpr hvw
    have hb : 0 ≤ b := div_nonneg (by linarith) hpos.le
    have hb' : b ≤ 1 := (div_le_one hpos).mpr (by linarith)
    refine ⟨(1+b)/3,⟨by linarith,by linarith⟩,?_⟩
    rw [walk_middle (by linarith) (by linarith)]
    have he : b*(w-v) = y-v := div_mul_cancel₀ _ hpos.ne'
    congr 1; linarith only [he]
  · let s := x/g/3
    have h0 : 0 ≤ x/g := div_nonneg hx0 hg.le
    have h1 : x/g ≤ 1 := (div_le_one hg).mpr hxg
    have hfirst : s ≤ 1/3 := by dsimp [s]; linarith
    refine ⟨s, ⟨by dsimp [s]; positivity,by linarith⟩,?_⟩
    rw [walk_first hfirst]; dsimp [s]; field_simp
  · let s := 1-x/g/3
    have h0 : 0 ≤ x/g := div_nonneg hx0 hg.le
    have h1 : x/g ≤ 1 := (div_le_one hg).mpr hxg
    have hlast : 2/3 ≤ s := by dsimp [s]; linarith
    refine ⟨s,⟨by linarith,by dsimp [s]; linarith⟩,?_⟩
    rw [walk_last hlast]; dsimp [s]; congr 1; field_simp; ring

theorem shell_depth_unique {lo hi : ℝ → ℝ} (hl : StrictAnti lo) (hh : StrictMono hi)
    {g g' : ℝ} {p : ℝ × ℝ} (h : OnShell g (lo g) (hi g) p) (h' : OnShell g' (lo g') (hi g') p) :
    g = g' := by
  have key {u v : ℝ} (hu : OnShell u (lo u) (hi u) p) (hv : OnShell v (lo v) (hi v) p)
      (hlt : u < v) : False := by
    obtain ⟨_,hu',hlo,hhi,_⟩ := hu
    rcases hv.2.2.2.2 with he | he | he <;> linarith [hl hlt, hh hlt]
  exact le_antisymm (le_of_not_gt (key h' h)) (le_of_not_gt (key h h'))

end
end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## Joining the turns continuously in time -/

def leftHeight (i : ℕ) (a : ℝ) := height (i+1) (-a)
def rightHeight (i : ℕ) (a : ℝ) := height (-(i:ℤ)) a

def mirror (p : ℝ × ℝ) : ℝ × ℝ := (-p.1,p.2)
theorem mirror_mirror (p : ℝ × ℝ) : mirror (mirror p) = p := by simp [mirror]

def leftTurn (i : ℕ) (a s : ℝ) :=
  mirror (walk |leftHeight i a| (leftHeight i a) (-leftHeight i a) s)

def rp (i : ℕ) := pairData (-(i:ℤ))
def rightTurn (i : ℕ) (a s : ℝ) :=
  walk ((rp i).depth a) (rightHeight i a) (leftHeight i a) s

def stage (j : ℕ) (a s : ℝ) : ℝ × ℝ :=
  if j=0 then (s-1,a) else if j%2=1 then rightTurn (j/2) a s else leftTurn ((j-2)/2) a s

theorem stage_cap (a s : ℝ) : stage 0 a s = (s-1,a) := by simp [stage]

theorem stage_right (i : ℕ) (a s : ℝ) : stage (2*i+1) a s = rightTurn i a s := by
  rw [stage,if_neg (by omega),if_pos (by omega),show (2*i+1)/2 = i by omega]

theorem stage_left (i : ℕ) (a s : ℝ) : stage (2*i+2) a s = leftTurn i a s := by
  rw [stage,if_neg (by omega),if_neg (by omega),show (2*i+2-2)/2 = i by omega]

theorem stage_cases (j : ℕ) : j=0 ∨ (∃ i,j=2*i+1) ∨ (∃ i,j=2*i+2) := by
  by_cases h : j=0
  · exact Or.inl h
  by_cases h' : j%2=1
  · exact Or.inr (Or.inl ⟨j/2,by omega⟩)
  · exact Or.inr (Or.inr ⟨(j-2)/2,by omega⟩)

theorem right_next (i : ℕ) (a : ℝ) : rightHeight (i+1) a = -leftHeight i a := by
  unfold rightHeight leftHeight
  simpa using height_neg (i+1) (-a)

theorem stage_glue (j : ℕ) (a : ℝ) : stage j a 1 = stage (j+1) a 0 := by
  rcases stage_cases j with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [stage_cap,show 0+1 = 2*0+1 by decide,stage_right,rightTurn,walk_start]
    simp [rightHeight,height_zero]
  · rw [stage_right,show 2*i+1+1 = 2*i+2 by omega,stage_left,leftTurn,rightTurn,walk_start,walk_end]
    simp [mirror]
  · rw [stage_left,show 2*i+2+1 = 2*(i+1)+1 by omega,stage_right,leftTurn,rightTurn,walk_start,walk_end,right_next]
    simp [mirror]

def snake (a t : ℝ) : ℝ × ℝ := stage ⌊t⌋₊ a (t-⌊t⌋₊)

theorem snake_stage (j : ℕ) (a : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    snake a (j+s) = stage j a s := by
  rcases hs.2.lt_or_eq with h | h
  · have hf : ⌊(j:ℝ)+s⌋₊ = j := Nat.floor_eq_on_Ico _ _ ⟨by linarith [hs.1], by linarith⟩
    simp [snake,hf]
  · subst s
    have hf : ⌊(j:ℝ)+1⌋₊ = j+1 := by rw [← Nat.cast_succ, Nat.floor_natCast]
    rw [snake,hf,Nat.cast_succ,sub_self,←stage_glue]

theorem stage_cont (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => stage j p.1 p.2) := by
  rcases stage_cases j with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simp only [stage_cap]; fun_prop
  · simp only [stage_right,rightTurn]
    apply walk_cont
    · exact (rp i).cont.comp continuous_fst
    · unfold rightHeight height; fun_prop
    · unfold leftHeight height; fun_prop
    · exact continuous_snd
  · simp only [stage_left,leftTurn]
    have hc : Continuous (fun p : ℝ × ℝ =>
        walk |leftHeight i p.1| (leftHeight i p.1) (-leftHeight i p.1) p.2) := by
      have h : Continuous (fun p : ℝ × ℝ => leftHeight i p.1) := by unfold leftHeight height; fun_prop
      exact walk_cont h.abs h h.neg continuous_snd
    exact (hc.fst.neg).prodMk hc.snd

theorem snake_cont : ContinuousOn (fun p : ℝ × ℝ => snake p.1 p.2) {p | 0 ≤ p.2} := by
  let slabs (j : ℕ) := {p : ℝ × ℝ | (j:ℝ) ≤ p.2 ∧ p.2 ≤ j+1}
  have hloc : LocallyFinite slabs := by
    intro p
    let U := {q : ℝ × ℝ | q.2 < p.2+1}
    have hU : IsOpen U := isOpen_lt continuous_snd continuous_const
    refine ⟨U,hU.mem_nhds (by change p.2 < p.2+1; linarith),
      (finite_Iic ⌈p.2+1⌉₊).subset ?_⟩
    rintro j ⟨z,hz,hz'⟩
    have h : (j:ℝ) ≤ ⌈p.2+1⌉₊ := hz.1.trans ((le_of_lt hz').trans (Nat.le_ceil _))
    exact_mod_cast h
  apply (hloc.continuousOn_iUnion (fun j => (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)) ?_).mono
  · intro p hp
    exact mem_iUnion.mpr ⟨⌊p.2⌋₊,Nat.floor_le hp,(Nat.lt_floor_add_one _).le⟩
  · intro j
    have hc : Continuous (fun p : ℝ × ℝ => stage j p.1 (p.2-j)) :=
      (stage_cont j).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    apply hc.continuousOn.congr
    intro p hp
    have h := snake_stage j p.1 (s := p.2-j) ⟨by linarith [hp.1],by linarith [hp.2]⟩
    simpa using h

end
end OpenProofs.Lib.RecurrentTube
