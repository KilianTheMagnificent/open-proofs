import OpenProofs.Lib.MonochromaticQuantumGraph6x3Nine
import FormalConjectures.Paper.MonochromaticQuantumGraph

/-! Algebra at a fixed root vector with three single-column edges. -/

noncomputable section

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

private abbrev Color := Fin 3
private abbrev Test := Color → ℂ

/-- Contracted edge data. The first three neighbors correspond to their forced colours.
The last two neighbors receive the independent test vectors `y` and `z`. -/
structure StarData where
  root : Color → ℂ
  alpha : Color → ℂ
  left : Test → ℂ
  right : Test → ℂ
  A : Test → Test → ℂ
  p : Color → Color → Test → ℂ
  q : Color → Color → Test → ℂ
  edge : Color → Color → Color → Color → ℂ

namespace StarData

def four (s : StarData) (u v a b : Color) (y z : Test) :=
  s.edge u v a b * s.A y z + s.p u a y * s.q v b z + s.p v b y * s.q u a z

def three (s : StarData) (side : Color → Color → Test → ℂ) (i j k a b c : Color) (y : Test) :=
  s.edge i j a b * side k c y + s.edge i k a c * side j b y + s.edge j k b c * side i a y

/-- Expansion of the five possible root partners after fixing the root test vector. -/
def equations (s : StarData) : Prop :=
  ∀ i j k : Color, i ≠ j → i ≠ k → j ≠ k → ∀ a b c : Color, ∀ y z : Test,
    (if a = i then s.alpha i * s.four j k b c y z else 0) +
    (if b = j then s.alpha j * s.four i k a c y z else 0) +
    (if c = k then s.alpha k * s.four i j a b y z else 0) +
    s.left y * s.three s.q i j k a b c z + s.right z * s.three s.p i j k a b c y =
      if a = b ∧ a = c then s.root a * y a * z a else 0

private theorem offAxis (s : StarData) (eqn : s.equations) {i j k : Color}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b c : Color}
    (hai : a ≠ i) (hbj : b ≠ j) (hck : c ≠ k) (y z : Test) :
    s.left y * s.three s.q i j k a b c z + s.right z * s.three s.p i j k a b c y = 0 := by
  have hn : ¬ (a = b ∧ a = c) := by
    rintro ⟨rfl,rfl⟩
    have exhaust : ∀ i j k d : Fin 3, i ≠ j → i ≠ k → j ≠ k → d ≠ i → d ≠ j → d ≠ k → False := by decide
    exact exhaust i j k a hij hik hjk hai hbj hck
  simpa [hai, hbj, hck, hn] using eqn i j k hij hik hjk a b c y z

private theorem onePartner (s : StarData) (eqn : s.equations) {i j k a b : Color}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (haj : a ≠ j) (hbk : b ≠ k)
    (y z : Test) (hy : s.left y = 0) (hz : s.right z = 0) :
    s.alpha i * s.four j k a b y z = if i = a ∧ i = b then s.root i * y i * z i else 0 := by
  simpa [hy, hz, haj, hbk] using eqn i j k hij hik hjk i a b y z

/-- An off-axis left edge leaves a test vector preserving all three colours. When the right
edge is nonzero, two test vectors distinguish two of the right colours separately. -/
theorem nonzeroPairImpossible (s : StarData) (eqn : s.equations)
    (hr : ∀ d, s.root d ≠ 0) (y y' z' : Test)
    (hy : s.left y = 0) (hyc : ∀ d, y d ≠ 0)
    (hyl : s.left y' ≠ 0) (hzr : s.right z' ≠ 0)
    (i j k : Color) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hαk : s.alpha k ≠ 0)
    (zᵢ zⱼ : Test) (hzi : s.right zᵢ = 0) (hzj : s.right zⱼ = 0)
    (hii : zᵢ i ≠ 0) (hij' : zᵢ j = 0) (hji : zⱼ i = 0) (hjj : zⱼ j ≠ 0) : False := by
  let R := {z : Test // s.right z = 0}
  let zi : R := ⟨zᵢ, hzi⟩
  let zj : R := ⟨zⱼ, hzj⟩
  have hi (z : R) := s.onePartner eqn hij hik hjk hij hik y z hy z.property
  have hj (z : R) := s.onePartner eqn hij.symm hjk hik hij.symm hjk y z hy z.property
  have hαi : s.alpha i ≠ 0 := by
    intro h
    have hn := mul_ne_zero (mul_ne_zero (hr i) (hyc i)) hii
    exact hn (by simpa [h, zi] using (hi zi).symm)
  have hαj : s.alpha j ≠ 0 := by
    intro h
    exact mul_ne_zero (mul_ne_zero (hr j) (hyc j)) hjj
      (by simpa [h, zj] using (hj zj).symm)
  have hzFour {u v w a b : Color} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hav : a ≠ v) (hbw : b ≠ w) (hdiff : ¬ (u = a ∧ u = b)) (z : R)
      (hα : s.alpha u ≠ 0) : s.four v w a b y z = 0 :=
    (mul_eq_zero.mp (by simpa [hdiff] using s.onePartner eqn huv huw hvw hav hbw y z hy z.property)).resolve_left hα
  have hk0 (z : R) : s.four i j j i y z = 0 := by
    -- This test needs a nonzero coefficient on the third forced root edge.
    have hk := s.onePartner eqn hik.symm hjk.symm hij hij.symm hij y z hy z.property
    exact (mul_eq_zero.mp (by simpa [hjk.symm] using hk)).resolve_left hαk
  have hVq (t : Color) (ht : t ≠ k) (z : R) : s.three s.q i j k j i t z = 0 := by
    have h := s.offAxis eqn hij hik hjk hij.symm hij ht y' z
    exact (mul_eq_zero.mp (by simpa [z.property] using h)).resolve_left hyl
  have hVp (t : Color) (ht : t ≠ k) : s.three s.p i j k j i t y = 0 := by
    have h := s.offAxis eqn hij hik hjk hij.symm hij ht y z'
    exact (mul_eq_zero.mp (by simpa [hy] using h)).resolve_left hzr
  apply nineEquationsImpossible zi zj
    (s.edge j k i i) (s.edge j k i j) (s.edge i k j j) (s.edge i k j i) (s.edge i j j i)
    (s.p i j y) (s.p j i y) (s.p k i y) (s.p k j y) (fun z : R => s.A y z)
    (fun z : R => s.q i j z) (fun z : R => s.q j i z) (fun z : R => s.q k i z) (fun z : R => s.q k j z)
    (fun z : R => s.four j k i i y z) (fun z : R => s.four i k j j y z)
  · intro h
    exact mul_ne_zero (mul_ne_zero (hr i) (hyc i)) hii (by simpa [h, zi] using (hi zi).symm)
  · exact (mul_eq_zero.mp (by simpa [zj, hji] using hi zj)).resolve_left hαi
  · exact (mul_eq_zero.mp (by simpa [zi, hij'] using hj zi)).resolve_left hαj
  · intro h
    exact mul_ne_zero (mul_ne_zero (hr j) (hyc j)) hjj (by simpa [h, zj] using (hj zj).symm)
  · intro z; rfl
  · intro z; rfl
  · intro z
    exact hzFour hij hik hjk hij hjk (by simp [hij]) z hαi
  · intro z
    exact hzFour hij.symm hjk hik hij.symm hik (by simp [hij.symm]) z hαj
  · exact hk0
  · exact hVq i hik
  · exact hVq j hjk
  · exact hVp i hik
  · exact hVp j hjk

/-- If the second leftover edge vanishes after contraction, all three right coordinates
are available, giving the twelve-equation obstruction directly. -/
theorem zeroRightImpossible (s : StarData) (eqn : s.equations) (hr : ∀ d, s.root d ≠ 0)
    (hα : ∀ d, s.alpha d ≠ 0) (y : Test) (hy : s.left y = 0) (hyc : ∀ d, y d ≠ 0)
    (zero : ∀ z, s.right z = 0) : False := by
  let basis (t : Color) : Test := Pi.single t 1
  apply twelveEquationsImpossible (fun t => s.A y (basis t))
    (fun c => (s.root c * y c) / s.alpha c) (fun i a => s.p i a y)
    (fun i a t => s.q i a (basis t)) s.edge
    (fun c => div_ne_zero (mul_ne_zero (hr c) (hyc c)) (hα c))
  intro u v a b huv hau hbv t
  have third : ∀ u v : Fin 3, u ≠ v → ∃ k : Fin 3, k ≠ u ∧ k ≠ v := by decide
  obtain ⟨k, hku, hkv⟩ := third u v huv
  have unique : ∀ d k u v : Fin 3, u ≠ v → k ≠ u → k ≠ v → d ≠ u → d ≠ v → d = k := by decide
  have he := s.onePartner eqn hku hkv huv hau hbv y (basis t) hy (zero _)
  have hform : s.edge u v a b • s.A y (basis t) +
      s.q v b (basis t) • s.p u a y + s.q u a (basis t) • s.p v b y =
      s.four u v a b y (basis t) := by simp only [four, smul_eq_mul]; ring
  rw [hform]
  by_cases h : a = b ∧ a = t
  · obtain ⟨rfl, rfl⟩ := h
    obtain rfl := unique a k u v huv hku hkv hau hbv
    rw [if_pos ⟨rfl,rfl⟩]
    apply (eq_div_iff (hα a)).mpr
    simpa [basis, mul_comm (s.alpha a)] using he
  · rw [if_neg h]
    apply (mul_eq_zero.mp _).resolve_left (hα k)
    rw [he]
    split_ifs with hp
    · obtain ⟨rfl, rfl⟩ := hp
      have hkt : k ≠ t := fun hkt => h ⟨rfl, hkt⟩
      simp [basis, hkt]
    · rfl

end StarData
end OpenProofs.Lib.MonochromaticQuantumGraph6x3
