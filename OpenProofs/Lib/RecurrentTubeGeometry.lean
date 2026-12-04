import OpenProofs.Lib.RecurrentTubeSnake

/-! Shell parametrisations, uniqueness of visits, and the geometry of the rectangular domain. -/

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## Reading the depth of a turn -/

abbrev fullWidth := Icc (-1 : ℝ) 1
abbrev unitTime := Icc (0 : ℝ) 1

theorem neg_width {a : ℝ} (ha : a ∈ fullWidth) : -a ∈ fullWidth :=
  ⟨by linarith [ha.2],by linarith [ha.1]⟩

def orient (b : Bool) (s : ℝ) := if b then 1-s else s

theorem orient_twice (b : Bool) (s : ℝ) : orient b (orient b s) = s := by cases b <;> simp [orient]
theorem orient_mem (b : Bool) {s : ℝ} (hs : s ∈ unitTime) : orient b s ∈ unitTime := by
  cases b
  · exact hs
  · exact ⟨by change 0 ≤ 1-s; linarith [hs.2],by change 1-s ≤ 1; linarith [hs.1]⟩

def leftUp (i : ℕ) : Bool := decide (0 < center (i+1))

theorem left_sign (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) :
    (leftUp i = true ∧ 1 < leftHeight i a) ∨ (leftUp i = false ∧ leftHeight i a < -1) := by
  have hn : (i:ℤ)+1 ≠ 0 := by omega
  have ⟨hl,hr⟩ := height_mem (n := (i:ℤ)+1) (neg_width ha)
  have hp := (win_bounds ((i:ℤ)+1)).1
  rcases (win_bounds ((i:ℤ)+1)).2.2.2.resolve_left hn with h | h
  · exact Or.inr ⟨by simp [leftUp, show ¬0 < center ((i:ℤ)+1) by linarith], hr.trans_lt h⟩
  · exact Or.inl ⟨by simp [leftUp, show 0 < center ((i:ℤ)+1) by linarith], h.trans_le hl⟩

theorem left_depth_bounds (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) :
    1 < |leftHeight i a| ∧ |leftHeight i a| < 3 := by
  refine ⟨?_, abs_lt.mpr (height_in_bounds (neg_width ha))⟩
  rcases left_sign i ha with ⟨_,h⟩ | ⟨_,h⟩ <;> exact lt_abs.mpr (by grind)

theorem left_canonical (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) (s : ℝ) :
    leftTurn i a (orient (leftUp i) s) =
      mirror (walk |leftHeight i a| (-|leftHeight i a|) |leftHeight i a| s) := by
  rcases left_sign i ha with ⟨hu,h⟩ | ⟨hu,h⟩
  · rw [leftTurn,hu,show orient true s = 1-s from rfl,abs_of_pos (by linarith),walk_reverse]
  · simp [leftTurn, hu,orient,abs_of_neg (by linarith : leftHeight i a < 0)]

theorem right_endpoints (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) :
    rightHeight i a = side (rp i).startUp (rp i).k ((rp i).depth a) ∧
    leftHeight i a = side (!(rp i).startUp) (rp i).k ((rp i).depth a) := by
  refine ⟨(rp i).start a ha, ?_⟩
  simpa [leftHeight,add_comm] using (rp i).finish a ha

theorem right_canonical (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) (s : ℝ) :
    rightTurn i a (orient (rp i).startUp s) =
      walk ((rp i).depth a) (down (rp i).k ((rp i).depth a)) (up (rp i).k ((rp i).depth a)) s := by
  obtain ⟨h1,h2⟩ := right_endpoints i ha
  unfold rightTurn
  rw [h1,h2]
  cases h : (rp i).startUp <;> simp [side,orient,walk_reverse]

theorem left_on (i : ℕ) {a s : ℝ} (ha : a ∈ fullWidth) (hs : s ∈ unitTime) :
    OnShell |leftHeight i a| (-|leftHeight i a|) |leftHeight i a| (mirror (leftTurn i a s)) := by
  have h := left_canonical i ha (orient (leftUp i) s)
  rw [orient_twice] at h
  rw [h, mirror_mirror]
  exact walk_on_shell (abs_nonneg _) (by linarith [abs_nonneg (leftHeight i a)]) (orient_mem _ hs)

theorem right_on (i : ℕ) {a s : ℝ} (ha : a ∈ fullWidth) (hs : s ∈ unitTime) :
    OnShell ((rp i).depth a) (down (rp i).k ((rp i).depth a)) (up (rp i).k ((rp i).depth a))
      (rightTurn i a s) := by
  have h := right_canonical i ha (orient (rp i).startUp s)
  rw [orient_twice] at h
  rw [h]
  obtain ⟨hp,hb⟩ := (rp i).bounds a ha
  obtain ⟨_,hlo,hhi,_⟩ := shell_bounds (k := (rp i).k) hp hb
  exact walk_on_shell hp.le (hlo.trans hhi).le (orient_mem _ hs)

theorem right_height_in_block (i : ℕ) {a s : ℝ} (ha : a ∈ fullWidth) (hs : s ∈ unitTime) :
    (rightTurn i a s).2 ∈ block (rp i).k := by
  obtain ⟨_,_,h₁,h₂,_⟩ := right_on i ha hs
  obtain ⟨hp,hb⟩ := (rp i).bounds a ha
  obtain ⟨h,_,_,h'⟩ := shell_bounds (k := (rp i).k) hp hb
  exact ⟨h.trans_le h₁,h₂.trans_lt h'⟩

theorem left_fingerprint {i j : ℕ} {a b : ℝ} (ha : a ∈ fullWidth) (hb : b ∈ fullWidth)
    (he : |leftHeight i a| = |leftHeight j b|) : i = j ∧ a = b := by
  rcases abs_eq_abs.mp he with h | h
  · obtain ⟨hn,hu⟩ := height_separates (neg_width ha) (neg_width hb) h
    exact ⟨by omega,neg_inj.mp hu⟩
  · rw [leftHeight,leftHeight,←height_neg] at h
    have hh := (height_separates (neg_width ha) (neg_width (neg_width hb)) h).1
    omega

theorem right_fingerprint {i j : ℕ} {a b : ℝ} (ha : a ∈ fullWidth) (hb : b ∈ fullWidth)
    (hk : (rp i).k = (rp j).k) (hg : (rp i).depth a = (rp j).depth b) : i = j ∧ a = b := by
  obtain ⟨ai,bi⟩ := right_endpoints i ha
  obtain ⟨aj,bj⟩ := right_endpoints j hb
  rw [hk,hg] at ai bi
  cases hi : (rp i).startUp <;> cases hj : (rp j).startUp <;>
    simp only [hi,hj,Bool.not_false,Bool.not_true,side,if_false,if_true,Bool.false_eq_true] at ai bi aj bj
  · obtain ⟨hn,hu⟩ := height_separates (neg_width ha) (neg_width hb) (bi.trans bj.symm)
    exact ⟨by omega,neg_inj.mp hu⟩
  · have hn := (height_separates (neg_width ha) hb (bi.trans aj.symm)).1
    omega
  · have hn := (height_separates ha (neg_width hb) (ai.trans bj.symm)).1
    omega
  · obtain ⟨hn,hu⟩ := height_separates ha hb (ai.trans aj.symm)
    exact ⟨by omega,hu⟩

end
end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## Uniqueness of the strip parameters -/

abbrev Phase := Ioo (0:ℝ) 1

inductive Visit where
  | cap (s : Phase)
  | axis (n : ℤ)
  | left (i : ℕ) (s : Phase)
  | right (i : ℕ) (s : Phase)

def crossParam (n : ℤ) (a : ℝ) := if n ≤ 0 then a else -a

def place (a : ℝ) : Visit → ℝ × ℝ
  | .cap s => (s.val-1,a)
  | .axis n => (0,height n (crossParam n a))
  | .left i s => leftTurn i a s.val
  | .right i s => rightTurn i a s.val

def visitTime : Visit → ℝ
  | .cap s => s.val
  | .axis n => if n ≤ 0 then -2*(n:ℝ)+1 else 2*(n:ℝ)
  | .left i s => (2*i+2 : ℕ) + s.val
  | .right i s => (2*i+1 : ℕ) + s.val

theorem visit_exists (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ v, visitTime v = t ∧ place a v = snake a t := by
  let j := ⌊t⌋₊
  let s := t-j
  have hs : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ht.le)
  have hs' : s < 1 := Nat.self_sub_floor_lt_one _
  have he : (j:ℝ)+s = t := by dsimp [s]; ring
  have hn : snake a t = stage j a s := by rw [←he]; exact snake_stage j _ ⟨hs,hs'.le⟩
  rcases stage_cases j with h | ⟨i,h⟩ | ⟨i,h⟩
  · rw [h,stage_cap] at hn
    have hst : s=t := by simpa [h] using he
    exact ⟨.cap ⟨s,hst ▸ ht,hs'⟩,hst,hn.symm⟩
  · rw [h,stage_right] at hn
    rcases hs.eq_or_lt with h0 | hpos
    · have ha : s=0 := h0.symm
      rw [ha,rightTurn,walk_start] at hn
      refine ⟨.axis (-(i:ℤ)), ?_,?_⟩
      · rw [visitTime,if_pos (by omega)]
        push_cast at he ⊢
        rw [h,ha] at he
        push_cast at he
        linarith
      · simpa [place,crossParam,show -(i:ℤ) ≤ 0 by omega,rightHeight] using hn.symm
    · exact ⟨.right i ⟨s,hpos,hs'⟩, by simpa only [visitTime,← h] using he, hn.symm⟩
  · rw [h,stage_left] at hn
    rcases hs.eq_or_lt with h0 | hpos
    · have ha : s=0 := h0.symm
      rw [ha,leftTurn,walk_start] at hn
      refine ⟨.axis ((i:ℤ)+1), ?_,?_⟩
      · rw [visitTime,if_neg (by omega)]
        rw [h,ha] at he
        push_cast at he ⊢
        linarith
      · simpa [place,crossParam,show ¬(i:ℤ)+1 ≤ 0 by omega,leftHeight,mirror] using hn.symm
    · exact ⟨.left i ⟨s,hpos,hs'⟩, by simpa only [visitTime,← h] using he, hn.symm⟩

theorem phase_reach (s : Phase) : 0 < reach s.val := by
  unfold reach
  exact lt_min (by linarith [s.property.1]) (lt_min zero_lt_one (by linarith [s.property.2]))

theorem left_negative (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) (s : Phase) :
    (leftTurn i a s.val).1 < 0 := by
  change -(|leftHeight i a| * reach s.val) < 0
  exact neg_lt_zero.mpr (mul_pos (zero_lt_one.trans (left_depth_bounds i ha).1) (phase_reach s))

theorem right_positive (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) (s : Phase) :
    0 < (rightTurn i a s.val).1 :=
  mul_pos ((rp i).bounds a ha).1 (phase_reach s)

theorem left_turn_inj {i j : ℕ} {a b s t : ℝ} (ha : a ∈ fullWidth) (hb : b ∈ fullWidth)
    (hs : s ∈ unitTime) (ht : t ∈ unitTime) (he : leftTurn i a s = leftTurn j b t) :
    i = j ∧ a = b ∧ s = t := by
  have hh := left_on i ha hs
  rw [he] at hh
  have hg := shell_depth_unique (lo := fun g : ℝ => -g) (hi := id)
    (fun _ _ h => neg_lt_neg h) strictMono_id hh (left_on j hb ht)
  obtain ⟨rfl,rfl⟩ := left_fingerprint ha hb hg
  have hp := (left_depth_bounds i ha).1
  have hn : leftHeight i a ≠ -leftHeight i a := by
    intro h; have h' : leftHeight i a = 0 := by linarith
    norm_num [h'] at hp
  have h := congrArg mirror he
  simp only [leftTurn,mirror_mirror] at h
  exact ⟨rfl,rfl,walk_injective (zero_lt_one.trans hp) hn h⟩

theorem right_turn_inj {i j : ℕ} {a b s t : ℝ} (ha : a ∈ fullWidth) (hb : b ∈ fullWidth)
    (hs : s ∈ unitTime) (ht : t ∈ unitTime) (he : rightTurn i a s = rightTurn j b t) :
    i = j ∧ a = b ∧ s = t := by
  have hh := right_height_in_block i ha hs
  rw [he] at hh
  have hk := block_unique hh (right_height_in_block j hb ht)
  have h := right_on i ha hs
  rw [he,hk] at h
  have hl : StrictAnti (down (rp j).k) := (scale_strict _).comp_strictAnti lower_decreases
  have hu : StrictMono (up (rp j).k) := (scale_strict _).comp (fun x y hab => by unfold upper; linarith)
  have hg := shell_depth_unique hl hu h (right_on j hb ht)
  obtain ⟨rfl,rfl⟩ := right_fingerprint ha hb hk hg
  have hn : rightHeight i a ≠ leftHeight i a := fun h =>
    (show -(i:ℤ) ≠ (i:ℤ)+1 by omega) (height_separates ha (neg_width ha) h).1
  exact ⟨rfl,rfl,walk_injective ((rp i).bounds a ha).1 hn he⟩

theorem left_ne_cap {a b : ℝ} (ha : a ∈ fullWidth) (hb : b ∈ fullWidth)
    (i : ℕ) (s t : Phase) : leftTurn i a s.val ≠ (t.val-1,b) := by
  intro he
  have h := left_on i ha (show s.val ∈ unitTime from ⟨s.property.1.le,s.property.2.le⟩)
  rw [he] at h
  have hp := (left_depth_bounds i ha).1
  rcases h.2.2.2.2 with h | h | h
  · change -(t.val-1) = _ at h; linarith [t.property.1]
  · change b = _ at h; linarith [hb.1]
  · change b = _ at h; linarith [hb.2]

theorem place_injective {a b : ℝ} (ha : a ∈ fullWidth) (hb : b ∈ fullWidth)
    (u v : Visit) (he : place a u = place b v) : a = b ∧ u = v := by
  have hc (s : Phase) : s.val-1 < 0 := by linarith [s.property.2]
  have hv (s : Phase) : s.val ∈ unitTime := ⟨s.property.1.le,s.property.2.le⟩
  have hx := congrArg Prod.fst he
  cases u <;> cases v <;> simp only [place, Prod.mk.injEq] at he hx
  all_goals first
    | exact False.elim (absurd hx ((hc _).ne))
    | exact False.elim (absurd hx ((hc _).ne.symm))
    | exact False.elim (absurd hx ((left_negative _ ha _).ne))
    | exact False.elim (absurd hx ((left_negative _ hb _).ne.symm))
    | exact False.elim (absurd hx ((right_positive _ ha _).ne.symm))
    | exact False.elim (absurd hx ((right_positive _ hb _).ne))
    | exact False.elim (absurd hx (((hc _).trans (right_positive _ hb _)).ne))
    | exact False.elim (absurd hx (((hc _).trans (right_positive _ ha _)).ne.symm))
    | exact False.elim (absurd hx (((left_negative _ ha _).trans (right_positive _ hb _)).ne))
    | exact False.elim (absurd hx (((left_negative _ hb _).trans (right_positive _ ha _)).ne.symm))
    | exact False.elim (left_ne_cap ha hb _ _ _ he)
    | exact False.elim (left_ne_cap hb ha _ _ _ he.symm)
    | skip
  case cap.cap s t =>
    exact ⟨he.2,congrArg Visit.cap (Subtype.ext (by linarith [he.1]))⟩
  case axis.axis n m =>
    have hw (k : ℤ) {x : ℝ} (h : x ∈ fullWidth) : crossParam k x ∈ fullWidth := by
      unfold crossParam; split <;> first | exact h | exact neg_width h
    obtain ⟨rfl,hab⟩ := height_separates (hw n ha) (hw m hb) he.2
    exact ⟨by unfold crossParam at hab; split at hab <;> linarith,rfl⟩
  case left.left i s j t =>
    obtain ⟨rfl,rfl,h⟩ := left_turn_inj ha hb (hv s) (hv t) he
    exact ⟨rfl,congrArg (Visit.left i) (Subtype.ext h)⟩
  case right.right i s j t =>
    obtain ⟨rfl,rfl,h⟩ := right_turn_inj ha hb (hv s) (hv t) he
    exact ⟨rfl,congrArg (Visit.right i) (Subtype.ext h)⟩

theorem snake_injective {a b t t' : ℝ} (ha : a ∈ fullWidth) (hb : b ∈ fullWidth)
    (ht : 0 < t) (ht' : 0 < t') (he : snake a t = snake b t') : a = b ∧ t = t' := by
  obtain ⟨u,hu,hu'⟩ := visit_exists a ht
  obtain ⟨v,hv,hv'⟩ := visit_exists b ht'
  obtain ⟨hab,rfl⟩ := place_injective ha hb u v (hu'.trans (he.trans hv'.symm))
  exact ⟨hab,hu.symm.trans hv⟩

end
end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## The rectangle and its upper windows -/

abbrev Box := Ioo (-3 : ℝ) (3/2) ×ˢ Ioo (-3 : ℝ) 3

theorem top_gt (k : ℕ) : -3 < top k := by
  unfold top scale
  have h : 0 < (1/4 : ℝ)^k := by positivity
  linarith

theorem top_le (k : ℕ) : top k ≤ 3 := by
  have h := top_decreases.antitone (Nat.zero_le k)
  simpa [top,scale_zero] using h

theorem snake_box {a t : ℝ} (ha : a ∈ fullWidth) (ht : 0 < t) : snake a t ∈ Box := by
  obtain ⟨v,_,he⟩ := visit_exists a ht
  rw [← he]
  cases v with
  | cap s => exact ⟨⟨by change -3 < s.val-1; linarith [s.property.1],
      by change s.val-1 < 3/2; linarith [s.property.2]⟩,
      by change -3 < a ∧ a < 3; constructor <;> linarith [ha.1,ha.2]⟩
  | axis n =>
    have hh : crossParam n a ∈ fullWidth := by unfold crossParam; split <;> first | exact ha | exact neg_width ha
    exact ⟨by change (-3:ℝ)<0 ∧ (0:ℝ)<3/2; norm_num, height_in_bounds hh⟩
  | left i s =>
    have ⟨hx,hx',hy,hy',_⟩ := left_on i ha (show s.val ∈ unitTime from ⟨s.property.1.le,s.property.2.le⟩)
    change -(leftTurn i a s).1 ≤ _ at hx'
    change _ ≤ (leftTurn i a s).2 at hy
    change (leftTurn i a s).2 ≤ _ at hy'
    have h := (left_depth_bounds i ha).2
    change (leftTurn i a s).1 ∈ Ioo _ _ ∧ (leftTurn i a s).2 ∈ Ioo _ _
    exact ⟨⟨by linarith,by linarith [left_negative i ha s]⟩,by constructor <;> linarith⟩
  | right i s =>
    have hs : s.val ∈ unitTime := ⟨s.property.1.le,s.property.2.le⟩
    have ⟨hx,hx',_,_,_⟩ := right_on i ha hs
    have hh := right_height_in_block i ha hs
    exact ⟨⟨by change -3 < (rightTurn i a s).1; linarith,hx'.trans_lt ((rp i).bounds a ha).2⟩,
      (top_gt _).trans hh.1,hh.2.trans_le (top_le _)⟩

def Outside (p : ℝ × ℝ) := ∀ a ∈ Ioo (-1 : ℝ) 1, ∀ t > 0, snake a t ≠ p

def RecurrentAt (p : ℝ × ℝ) := ∀ ε > 0, ∀ T : ℝ, ∃ t > T, 0 < t ∧
    ∀ a ∈ fullWidth, dist (snake a t) p < ε

theorem left_window_index {n : ℤ} (h : n ≠ 0) : ∃ i : ℕ, i+1 = n.natAbs ∧
    ((∀ a : ℝ, leftHeight i a = height n (-a)) ∨ (∀ a : ℝ, leftHeight i a = -height n a)) := by
  let i := n.natAbs-1
  have hi : i+1 = n.natAbs := by dsimp [i]; omega
  refine ⟨i,hi,?_⟩
  by_cases hn : 0 < n
  · have he : (i:ℤ)+1 = n := by omega
    exact Or.inl (fun a => by rw [leftHeight,he])
  · have he : (i:ℤ)+1 = -n := by omega
    exact Or.inr (fun a => by rw [leftHeight,he,height_neg])

def reflectParam (b : Bool) (a : ℝ) := if b then -a else a

theorem reflect_mem (b : Bool) {a : ℝ} (ha : a ∈ fullWidth) : reflectParam b a ∈ fullWidth := by
  cases b
  · exact ha
  · exact neg_width ha

theorem reflect_open (b : Bool) {a : ℝ} (ha : a ∈ Ioo (-1:ℝ) 1) : reflectParam b a ∈ Ioo (-1:ℝ) 1 := by
  cases b
  · exact ha
  · exact ⟨by change -1 < -a; linarith [ha.2],by change -a < 1; linarith [ha.1]⟩

theorem reflect_twice (b : Bool) (a : ℝ) : reflectParam b (reflectParam b a) = a := by
  cases b <;> simp [reflectParam]

theorem right_window_index (n : ℤ) : ∃ (i : ℕ) (b : Bool), n.natAbs ≤ i+1 ∧
    ∀ a ∈ fullWidth, height n (reflectParam b a) =
      side (if b then !(rp i).startUp else (rp i).startUp) (rp i).k ((rp i).depth a) := by
  by_cases h : n ≤ 0
  · let i := n.natAbs
    have he : -(i:ℤ) = n := by dsimp [i]; omega
    refine ⟨i,false,by omega,fun a ha => ?_⟩
    exact he ▸ (rp i).start a ha
  · let i := n.natAbs-1
    have he : (i:ℤ)+1 = n := by dsimp [i]; omega
    refine ⟨i,true,by dsimp [i]; omega,fun a ha => ?_⟩
    exact he ▸ (right_endpoints i ha).2

theorem find_upper_window {n : ℤ} {k : ℕ} {u : ℝ} (hu : u ∈ fullWidth)
    (hblock : height n u ∈ block k) (hm : mid k < height n u) :
    ∃ (i : ℕ) (b : Bool), n.natAbs ≤ i+1 ∧ (rp i).k = k ∧
      ∀ a ∈ fullWidth, up k ((rp i).depth a) = height n (reflectParam b a) := by
  obtain ⟨i,b,hi,h⟩ := right_window_index n
  let v := reflectParam b u
  have hv := reflect_mem b hu
  have he := h v hv
  rw [show reflectParam b v = u from reflect_twice _ _] at he
  obtain ⟨hp,hD⟩ := (rp i).bounds v hv
  have hk := block_unique (he ▸ hblock) (side_in_block _ hp hD (k := (rp i).k))
  have hor : (if b then !(rp i).startUp else (rp i).startUp) = true := by
    cases hj : (if b then !(rp i).startUp else (rp i).startUp)
    · rw [hj] at he
      have hh := (shell_bounds (k := (rp i).k) hp hD).2.1
      change height n u = down (rp i).k ((rp i).depth v) at he
      rw [hk] at hm
      linarith
    · rfl
  refine ⟨i,b,hi,hk.symm,fun a ha => ?_⟩
  simpa only [hor,side,if_true,hk] using (h a ha).symm

theorem upper_inj (k : ℕ) : Function.Injective (up k) := (scale_strict k).injective.comp
  (fun _ _ h => by unfold upper at h; linarith)

def depthOf (k : ℕ) (y : ℝ) := (y+3)/(1/4)^k - 3 - 3/2

theorem depthOf_up (k : ℕ) (g : ℝ) : depthOf k (up k g) = g := by
  unfold depthOf up scale upper
  field_simp; ring

theorem up_limit (k : ℕ) : up k (3/2) = top k := by unfold up top upper; norm_num
theorem down_limit (k : ℕ) : down k (3/2) = top (k+1) := by
  rw [down,lower_last (by norm_num),top_bottom]; ring_nf

end
end OpenProofs.Lib.RecurrentTube
