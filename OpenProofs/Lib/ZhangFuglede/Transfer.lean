import FormalConjectures.Wikipedia.Fuglede
import OpenProofs.Lib.ZhangFuglede.Boundary
import OpenProofs.Lib.ZhangFuglede.Spectrum
import OpenProofs.Lib.ZhangFuglede.Cubes

/-!
# Dimension Transfer for Tao Zhang's Spectral Non-Tile
-/

namespace OpenProofs.Lib.ZhangFuglede

open Set MeasureTheory
noncomputable section

theorem zf_frequency_separation {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I]
    (A : I → Fin d → ℤ) (L : J → Fin d → ℝ)
    (ho : Pairwise fun u v => inner ℂ (zf_rows A (L u)) (zf_rows A (L v)) = 0)
    (u v : J) (m : Fin d → ℤ) (equal : L u = L v + zf_real m) : u = v := by
  by_contra h
  have er : zf_rows A (L u) = zf_rows A (L v) := by
    ext i
    simp only [equal, zf_rows, PiLp.toLp_apply, zf_exp_add, zf_int_exp, mul_one]
  have ho' : inner ℂ (zf_rows A (L u)) (zf_rows A (L v)) = 0 := ho h
  rw [er, inner_self_eq_zero] at ho'
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Complex.exp_ne_zero _ (congrArg (fun z : EuclideanSpace ℂ I => z i) ho')

/-- The lifted frequency set has 144,060 elements, even after identifying frequencies
    that differ by a vector with integer coordinates. -/
theorem zf_frequencies_F49 (a b : Fin 60 → ZFGroup)
    (base : ∀ v u : Fin 60, v ≠ u → ∑ i, ZMod.stdAddChar (N := 60)
      (zf_phaseZ (b v) (a i) - zf_phaseZ (b u) (a i)) = 0) :
    Nat.card (Set.range (zf_freq b)) = 144060 ∧
      ∀ (u v : ZFIndex) (m : Fin 2 → ℤ), zf_freq b u = zf_freq b v + zf_real m → u = v := by
  have sep := zf_frequency_separation (zf_lift a) (zf_freq b) (finite_spectrum_F49 a b base).1
  refine ⟨?_,sep⟩
  have inj : Function.Injective (zf_freq b) := by
    intro u v h
    apply sep u v 0
    have ez : zf_real (0 : Fin 2 → ℤ) = 0 := by ext i; simp [zf_real]
    rwa [ez, add_zero]
  rw [← Nat.card_congr (Equiv.ofInjective (zf_freq b) inj), Nat.card_eq_fintype_card]
  simp [ZFIndex]

def zf_pad (k : ℕ) : (Fin 2 → ℤ) →+ (Fin (2+k) → ℤ) where
  toFun a := Fin.append a 0
  map_zero' := funext (Fin.addCases (fun _ => by simp) fun _ => by simp)
  map_add' a b := funext (Fin.addCases (fun _ => by simp) fun _ => by simp)

theorem zf_pad_inj (k : ℕ) : Function.Injective (zf_pad k) := by
  intro a b h
  funext i
  simpa [zf_pad] using congrFun h (Fin.castAdd k i)

theorem zf_pad_row {I : Type*} [Fintype I] (k : ℕ) (A : I → Fin 2 → ℤ) (f : Fin 2 → ℝ) :
    zf_rows (fun i => zf_pad k (A i)) (Fin.append f (0 : Fin k → ℝ)) = zf_rows A f := by
  ext i
  simp only [zf_rows, PiLp.toLp_apply, zf_exp, zf_dot, zf_real, Fin.sum_univ_add, zf_pad,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.append_left, Fin.append_right, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]

theorem zf_failure_padded (h : zf_certificate) (k : ℕ) : ¬ Fuglede.FugledeConjectureFor (2+k) := by
  rcases h with ⟨a,b,ha,nt,hs⟩
  let p := zf_lift a
  let e := zf_pad k
  let A := fun i => e (p i)
  let L := fun j => Fin.append (zf_freq b j) (0 : Fin k → ℝ)
  have hinj : Function.Injective A := (zf_pad_inj k).comp (zf_lift_inj ha)
  have same (j : ZFIndex) : zf_rows A (L j) = zf_rows p (zf_freq b j) := zf_pad_row k p _
  obtain ⟨ho,hsp⟩ := finite_spectrum_F49 a b hs
  have sp : isSpectral (cubes (Set.range A)) := isSpectral_cubes_of_finite_spectrum hinj L
    (by simpa only [same] using ho) (by simpa only [same] using hsp)
  have nontile := no_cube_tiling_of_no_lattice_tiling e (zf_pad_inj k) (Set.range p)
    (no_lattice_tiling_F49 ha nt)
  have image : e '' Set.range p = Set.range A := (Set.range_comp e p).symm
  rw [image] at nontile
  obtain ⟨hbounded,hm,hvol⟩ := zf_index_geometry hinj
  intro hall
  apply nontile
  apply (hall _ hbounded hm ?_).mp sp
  rw [hvol]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ZFIndex)

theorem zf_failure_all (h : zf_certificate) (n : ℕ) (hn : 2 ≤ n) : ¬ Fuglede.FugledeConjectureFor n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact zf_failure_padded h k

end
end OpenProofs.Lib.ZhangFuglede
