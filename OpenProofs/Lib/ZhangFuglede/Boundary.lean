import OpenProofs.Lib.ZhangFuglede.Lift
import OpenProofs.Lib.ZhangFuglede.Slice

namespace OpenProofs.Lib.ZhangFuglede

/-- The perimeter of the 50 by 50 array of aligned cells touched by a bounding rectangle. -/
def zf_frame : Finset (Fin 50 × Fin 50) :=
  Finset.univ.filter fun k => k.1 = 0 ∨ k.1 = 49 ∨ k.2 = 0 ∨ k.2 = 49

theorem zf_frame_card : zf_frame.card = 196 := by decide +kernel

def zf_frameCell (r : Fin 2 → ℤ) (k : ↥zf_frame) : ℤ × ℤ :=
  (r 0 / 60 + k.val.1.val, r 1 / 12 + k.val.2.val)

theorem zf_interior (a : Fin 60 → ZFGroup) (c : ZFGrid) (r : Fin 2 → ℤ)
    (b : ZFGroup) (j : ZFIndex) (h : zf_site c b - r = zf_lift a j)
    (good : ∀ k : ↥zf_frame, zf_frameCell r k ≠ ((c.1.val : ℤ), (c.2.val : ℤ))) :
    (r 0 / 60 < c.1.val ∧ (c.1.val : ℤ) < r 0 / 60 + 49) ∧
    (r 1 / 12 < c.2.val ∧ (c.2.val : ℤ) < r 1 / 12 + 49) := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  change 60 * (c.1.val : ℤ) + b.1.val - r 0 = (a j.1).1.val + 60 * (j.2.1.val : ℤ) at hx
  change 12 * (c.2.val : ℤ) + b.2.val - r 1 = (a j.1).2.val + 12 * (j.2.2.val : ℤ) at hy
  let k : Fin 50 × Fin 50 := (⟨((c.1.val : ℤ) - r 0 / 60).toNat, by omega⟩,
    ⟨((c.2.val : ℤ) - r 1 / 12).toNat, by omega⟩)
  have ek : (k.1.val : ℤ) = c.1.val - r 0 / 60 ∧ (k.2.val : ℤ) = c.2.val - r 1 / 12 := by
    dsimp [k]; omega
  have outside : k ∉ zf_frame := fun hk => good ⟨k,hk⟩ (Prod.ext (by dsimp [zf_frameCell]; omega)
    (by dsimp [zf_frameCell]; omega))
  simp only [zf_frame, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at outside
  norm_num at outside
  omega

theorem zf_res_of_hit (a : Fin 60 → ZFGroup) (c : ZFGrid) (r : Fin 2 → ℤ)
    (b : ZFGroup) (j : ZFIndex) (h : zf_site c b - r = zf_lift a j) :
    a j.1 + zf_res r = b := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  change 60 * (c.1.val : ℤ) + b.1.val - r 0 = (a j.1).1.val + 60 * (j.2.1.val : ℤ) at hx
  change 12 * (c.2.val : ℤ) + b.2.val - r 1 = (a j.1).2.val + 12 * (j.2.2.val : ℤ) at hy
  apply Prod.ext <;> apply Fin.ext
  · change ((a j.1).1.val + (r 0 % 60).toNat) % 60 = b.1.val
    omega
  · change ((a j.1).2.val + (r 1 % 12).toNat) % 12 = b.2.val
    omega

theorem zf_hit_of_res (a : Fin 60 → ZFGroup) (c : ZFGrid) (r : Fin 2 → ℤ)
    (b : ZFGroup) (i : Fin 60) (h : a i + zf_res r = b)
    (hf : (r 0 / 60 < c.1.val ∧ (c.1.val : ℤ) < r 0 / 60 + 49) ∧
      (r 1 / 12 < c.2.val ∧ (c.2.val : ℤ) < r 1 / 12 + 49)) :
    zf_site c b - r ∈ Set.range (zf_lift a) := by
  have hx := congrArg (fun q : ZFGroup => q.1.val) h
  have hy := congrArg (fun q : ZFGroup => q.2.val) h
  change ((a i).1.val + (r 0 % 60).toNat) % 60 = b.1.val at hx
  change ((a i).2.val + (r 1 % 12).toNat) % 12 = b.2.val at hy
  let x := 60 * (c.1.val : ℤ) + b.1.val - r 0 - (a i).1.val
  let y := 12 * (c.2.val : ℤ) + b.2.val - r 1 - (a i).2.val
  refine ⟨(i, ⟨(x / 60).toNat, by dsimp [x]; omega⟩, ⟨(y / 12).toNat, by dsimp [y]; omega⟩), ?_⟩
  funext n
  fin_cases n
  · change (a i).1.val + 60 * (↑(x / 60).toNat : ℤ) = _
    change _ = 60 * (c.1.val : ℤ) + b.1.val - r 0
    dsimp [x]
    omega
  · change (a i).2.val + 12 * (↑(y / 12).toNat : ℤ) = _
    change _ = 12 * (c.2.val : ℤ) + b.2.val - r 1
    dsimp [y]
    omega

/-- An exact lattice tiling would induce a bijective finite-group tiling on one complete cell. -/
theorem no_lattice_tiling_F49 {a : Fin 60 → ZFGroup} (ha : Function.Injective a)
    (noTile : ∀ {ι : Type} [Fintype ι] (t : ι → ZFGroup),
      ¬ Function.Bijective (fun p : Fin 60 × ι => a p.1 + t p.2)) :
    ¬ ∃ R : Set (Fin 2 → ℤ), ∀ g, ∃! r : R, g - r.val ∈ Set.range (zf_lift a) := by
  classical
  rintro ⟨R, til⟩
  choose atSite cover using fun g => (til g).exists
  -- Record only centers which cover a site in the 10,000 by 10,000 test grid.
  let centers := Set.range (fun q : ZFGrid × ZFGroup => atSite (zf_site q.1 q.2))
  let C := ↥centers
  let : Fintype C := (Set.finite_range _).fintype
  have inC (c : ZFGrid) (p : ZFGroup) : atSite (zf_site c p) ∈ centers :=
    ⟨(c,p), rfl⟩
  let pos (q : C × ZFIndex) : Fin 2 → ℤ := (q.1.val : Fin 2 → ℤ) + zf_lift a q.2
  have inside (q : C × ZFIndex) :
      (0 ≤ pos q 0 + 2940 ∧ pos q 0 + 2940 < 605880) ∧
      (0 ≤ pos q 1 + 588 ∧ pos q 1 + 588 < 121176) := by
    obtain ⟨⟨c,b⟩, hc⟩ := q.1.property
    obtain ⟨j,hj⟩ := cover (zf_site c b)
    change atSite (zf_site c b) = q.1.val at hc
    rw [hc] at hj
    have hx := congrFun hj 0
    have hy := congrFun hj 1
    change (a j.1).1.val + 60 * (j.2.1.val : ℤ) = 60 * (c.1.val : ℤ) + b.1.val - q.1.val.val 0 at hx
    change (a j.1).2.val + 12 * (j.2.2.val : ℤ) = 12 * (c.2.val : ℤ) + b.2.val - q.1.val.val 1 at hy
    change (0 ≤ q.1.val.val 0 + ((a q.2.1).1.val + 60 * (q.2.2.1.val : ℤ)) + 2940 ∧
      q.1.val.val 0 + ((a q.2.1).1.val + 60 * (q.2.2.1.val : ℤ)) + 2940 < 605880) ∧
      (0 ≤ q.1.val.val 1 + ((a q.2.1).2.val + 12 * (q.2.2.2.val : ℤ)) + 588 ∧
      q.1.val.val 1 + ((a q.2.1).2.val + 12 * (q.2.2.2.val : ℤ)) + 588 < 121176)
    omega
  -- Unique coverage injects all sites of these tiles into the expanded rectangle.
  let code (q : C × ZFIndex) : Fin 605880 × Fin 121176 :=
    (⟨(pos q 0 + 2940).toNat, by have := inside q; omega⟩,
     ⟨(pos q 1 + 588).toNat, by have := inside q; omega⟩)
  have cinj : Function.Injective code := by
    intro q w h
    have hx := congrArg (fun p : Fin 605880 × Fin 121176 => p.1.val) h
    have hy := congrArg (fun p : Fin 605880 × Fin 121176 => p.2.val) h
    dsimp only [code] at hx hy
    have iq := inside q
    have iw := inside w
    have eqp : pos q = pos w := by
      funext i
      fin_cases i
      · change pos q 0 = pos w 0
        omega
      · change pos q 1 = pos w 1
        omega
    have mem (v : C × ZFIndex) : pos v - v.1.val.val ∈ Set.range (zf_lift a) :=
      ⟨v.2, by simp [pos]⟩
    have eqr := (til (pos q)).unique (mem q) (eqp.symm ▸ mem w)
    have ec : q.1 = w.1 := Subtype.ext eqr
    apply Prod.ext ec
    apply zf_lift_inj ha
    change q.1.val.val + zf_lift a q.2 = w.1.val.val + zf_lift a w.2 at eqp
    rw [ec] at eqp
    exact add_left_cancel eqp
  have packing := Fintype.card_le_of_injective code cinj
  simp only [Fintype.card_prod, Fintype.card_fin] at packing
  -- Each center spoils at most 196 cells. The packing bound leaves a good cell.
  have good : ∃ c : ZFGrid, ∀ (r : C) (k : ↥zf_frame),
      zf_frameCell r.val.val k ≠ ((c.1.val : ℤ), (c.2.val : ℤ)) := by
    by_contra! h
    choose r k he using h
    have inj : Function.Injective (fun c => (r c,k c)) := by
      intro c b eqn
      have hs := congrArg (fun v : C × ↥zf_frame => zf_frameCell v.1.val.val v.2) eqn
      change zf_frameCell (r c).val.val (k c) = zf_frameCell (r b).val.val (k b) at hs
      rw [he c, he b] at hs
      have hx : (c.1.val : ℤ) = b.1.val := congrArg Prod.fst hs
      have hy : (c.2.val : ℤ) = b.2.val := congrArg Prod.snd hs
      exact Prod.ext (Fin.ext (by exact_mod_cast hx)) (Fin.ext (by exact_mod_cast hy))
    have budget := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, zf_frame_card] at budget
    change Fintype.card C * (60 * (49 * 49)) ≤ 605880 * 121176 at packing
    change 10000 * 10000 ≤ Fintype.card C * 196 at budget
    apply (Nat.not_le_of_lt boundary_budget_49.1)
    calc
      60 * 49 * 10000^2 ≤ 60 * 49 * (Fintype.card C * 196) :=
        Nat.mul_le_mul_left _ (by simpa only [pow_two] using budget)
      _ = 4 * (Fintype.card C * (60 * (49 * 49))) := by ring
      _ ≤ 4 * (605880 * 121176) := Nat.mul_le_mul_left 4 packing
      _ = 4 * 720 * (10000 + 2*49)^2 := by decide
  obtain ⟨c,good⟩ := good
  -- On that cell every active tile covers its entire residue pattern.
  let active := Set.range (fun b : ZFGroup => atSite (zf_site c b))
  let : Fintype ↥active := (Set.finite_range _).fintype
  let t (r : ↥active) := zf_res r.val.val
  have full (r : ↥active) (i : Fin 60) :
      zf_site c (a i + t r) - r.val.val ∈ Set.range (zf_lift a) := by
    obtain ⟨b, hb⟩ := r.property
    change atSite (zf_site c b) = r.val at hb
    obtain ⟨j,hj⟩ := cover (zf_site c b)
    rw [hb] at hj
    have hr := inC c b
    rw [hb] at hr
    exact zf_hit_of_res a c _ _ i rfl (zf_interior a c _ b j hj.symm (good ⟨_,hr⟩))
  apply noTile t
  constructor
  · rintro ⟨i,r⟩ ⟨j,s⟩ h
    change a i + t r = a j + t s at h
    have er : r.val = s.val := (til _).unique (full r i) (h.symm ▸ full s j)
    have e : r = s := Subtype.ext er
    subst s
    exact Prod.ext (ha (add_right_cancel h)) rfl
  · intro b
    let r : ↥active := ⟨atSite (zf_site c b), ⟨b,rfl⟩⟩
    obtain ⟨j,hj⟩ := cover (zf_site c b)
    exact ⟨(j.1,r), zf_res_of_hit a c _ b j hj.symm⟩

end OpenProofs.Lib.ZhangFuglede
