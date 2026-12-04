import OpenProofs.Lib.Erdos123Paths
import OpenProofs.Lib.Erdos123Windows

/-! The short initial interval is sufficient for the full upstream assertion. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter Submonoid
open scoped Pointwise

def StripPath.value {p q N D : ℕ} {Z W : ℝ} (P : StripPath p q N Z W D) (i : ℕ) :=
  p^(P.a i)*q^(P.b i)

theorem strip_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a b : ℕ) :
    (p^a*q^b).factorization q = b := by
  simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow,hq.factorization_pow,hne]

theorem StripPath.inj {p q N D : ℕ} {Z W : ℝ} (P : StripPath p q N Z W D)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Set.InjOn P.value (Set.Iic N) := by
  have hmono : StrictMonoOn P.b (Set.Iic N) :=
    strictMonoOn_Iic_of_lt_succ (fun i hi => (P.b_step i hi).1)
  intro i hi j hj hij
  apply hmono.injOn hi hj
  have hu := congrArg (fun x : ℕ => x.factorization q) hij
  simpa only [StripPath.value,strip_factor hp hq hne] using hu

theorem abundant_eventually {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop, abundant ε X := by
  obtain ⟨C,D,_,_,paths⟩ := path_exists (p:=2) (q:=3) (by decide) (by decide)
    (by decide) (W:=1+ε) (by linarith)
  have hlim : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop ((C:ℝ)*(29+1)),eventually_ge_atTop 1] with X hX hpos
  obtain ⟨P⟩ := paths 29 X (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hX)
  refine ⟨(range 30).image P.value, ?_, ?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    exact P.inj (by decide) (by decide) (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) he
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' : i ≤ 29 := Nat.le_of_lt_succ (mem_range.mp hi)
    refine ⟨⟨P.a i,P.b i,0,by simp [StripPath.value]⟩,by exact_mod_cast P.lower i hi',
      P.upper i hi',?_⟩
    have hc : Nat.Coprime 5 (P.value i) :=
      ((by decide : Nat.Coprime 5 2).pow_right _).mul_right ((by decide : Nat.Coprime 5 3).pow_right _)
    intro hd
    have := Nat.eq_one_of_dvd_coprimes hc (dvd_refl 5) hd
    omega

def baseIntervals : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 → ∀ Ymin : ℕ,
    ∃ Y ≥ Ymin, ∃ U : ℕ, ∀ n, U ≤ n → n ≤ U+7*Y → rep ε Y n

theorem of_baseIntervals (key : baseIntervals) :
    type_of% @_root_.Erdos123.erdos_123.variants.powers_2_3_5_snug := by
  intro ε hε
  let e := min ε (1/10)
  have he : 0 < e := lt_min hε (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (abundant_eventually he)
  obtain ⟨Y,hY,U,hbase⟩ := key e he (min_le_right _ _) (max T 1)
  have hpos : 0 < Y := by omega
  have hin := conclude he (min_le_right _ _) hpos hbase (fun j => hT _ (by
    apply (show T ≤ Y by omega).trans
    exact Nat.le_mul_of_pos_left _ (by positivity)))
  filter_upwards [hin] with n hn
  obtain ⟨A,hA,⟨hN,hs⟩,hSum⟩ := hn
  refine ⟨A,hA,⟨hN,fun a ha => (hs a ha).trans_le ?_⟩,hSum⟩
  exact mul_le_mul_of_nonneg_right (by linarith [show e ≤ ε from min_le_left _ _]) (Nat.cast_nonneg _)

end OpenProofs.Lib.Erdos123Snug
