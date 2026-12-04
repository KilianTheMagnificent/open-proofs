import OpenProofs.Lib.KoetheSegre

/-! Simultaneous zeros of multilinear equations on nested prefixes of projective planes. -/

noncomputable section

namespace OpenProofs.Lib.KoetheMultilinear

open MvPolynomial KoetheSegre
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F : Type} [Field F]
abbrev Letters (n : ℕ) := Fin n → Fin 3

def tensor {n : ℕ} (p : ℕ → Fin 3 → F) (w : Letters n) : F := ∏ i, p i.val (w i)

private def splitLetters (n : ℕ) : Letters (n+1) ≃ Letters n × Fin 3 :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 3)).symm.trans (Equiv.prodComm ..)

def freeCount (mark : ℕ → Option (Fin 3 → F)) (n : ℕ) := Nat.count (fun i => (mark i).isNone) n

private theorem surviving_coordinate {ι : Type} (P : Ideal (SegrePoly ι F)) [P.IsPrime]
    (hr : Algebra.trdeg F (SegrePoly ι F ⧸ P) ≠ 0) : ∃ i, X i ∉ P := by
  classical
  by_contra! h
  let A := SegrePoly ι F ⧸ P
  let m := Ideal.Quotient.mkₐ F P
  let s := Algebra.ofId F A
  have he : s.comp (aeval (0 : ι → F)) = m := by
    ext i : 1
    simp only [AlgHom.comp_apply,aeval_X,Pi.zero_apply,map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (h i)).symm
  have hs : Function.Surjective s := by
    intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨_, DFunLike.congr_fun he f⟩
  apply hr
  have h := trdeg_le_of_surjective s hs
  rw [trdeg_eq_zero (R := F) (A := F)] at h
  exact le_antisymm h zero_le

private theorem cut_many [Infinite F] {ι : Type} [Fintype ι] (gs : List (SegrePoly ι F))
    (hg : ∀ g ∈ gs, g.IsHomogeneous 1) (P : Ideal (SegrePoly ι F)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule ι F)) :
    ∃ Q : Ideal (SegrePoly ι F), Q.IsPrime ∧ Q.IsHomogeneous (homogeneousSubmodule ι F) ∧
      P ≤ Q ∧ (∀ g ∈ gs, g ∈ Q) ∧
      Algebra.trdeg F (SegrePoly ι F ⧸ P) ≤ Algebra.trdeg F (SegrePoly ι F ⧸ Q) + gs.length := by
  induction gs generalizing P with
  | nil => exact ⟨P,inferInstance,hP,le_rfl,by simp,by simp⟩
  | cons g gs ih =>
    obtain ⟨J,hJ,hH,hPJ,hgJ,ht⟩ := cut_quotient P hP (hg g List.mem_cons_self)
    obtain ⟨Q,hQ,hH',hJQ,hgs,ht'⟩ := ih (fun f hf => hg f (List.mem_cons_of_mem _ hf)) J hH
    refine ⟨Q,hQ,hH',hPJ.trans hJQ,?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact hJQ hgJ
      · exact hgs _ h
    · exact ht.trans (by simpa [add_assoc] using add_le_add_left ht' 1)

private theorem extend_one [Infinite F] (n : ℕ) (P : Ideal (SegrePoly (Letters n) F)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule _ F)) (hr : Algebra.trdeg F (SegrePoly _ F ⧸ P) ≠ 0)
    (m : Option (Fin 3 → F)) (hm : ∀ b, m = some b → b ≠ 0) :
    ∃ Q : Ideal (SegrePoly (Letters (n+1)) F), Q.IsPrime ∧ Q.IsHomogeneous (homogeneousSubmodule _ F) ∧
      Algebra.trdeg F (SegrePoly _ F ⧸ P) + (if m.isNone then 2 else 0) ≤ Algebra.trdeg F (SegrePoly _ F ⧸ Q) ∧
      ∀ t ∈ zeroLocus F Q, t ≠ 0 → ∃ u ∈ zeroLocus F P, ∃ b : Fin 3 → F, u ≠ 0 ∧ b ≠ 0 ∧
        (∀ v, m = some v → b = v) ∧ ∀ w, t w = u (Fin.init w) * b (w (Fin.last n)) := by
  let e := splitLetters n
  cases m with
  | none =>
    obtain ⟨i,hi⟩ := surviving_coordinate P hr
    refine ⟨_,product_prime P e,product_homogeneous P e,product_dimension P e hi,?_⟩
    intro t ht hn
    obtain ⟨u,b,hu,hu0,hb0,he⟩ := split_product_point P e hP ht hn
    exact ⟨u,hu,b,hu0,hb0,by simp,he⟩
  | some b =>
    have hne := hm b rfl
    let Q := P.comap (fixedSub e b)
    refine ⟨Q,Ideal.comap_isPrime _ _,fixed_homogeneous P e b hP,by simpa using fixed_dimension P e hne,?_⟩
    intro t ht hn
    obtain ⟨u,hu,hu0,he⟩ := split_fixed_point P e hne ht hn
    exact ⟨u,hu,b,hu0,hne,by simp,he⟩

private def Solves (mark : ℕ → Option (Fin 3 → F))
    (gs : (k : ℕ) → List (SegrePoly (Letters (k+1)) F)) (n : ℕ) (p : ℕ → Fin 3 → F) : Prop :=
  (∀ i, p i ≠ 0) ∧ (∀ i < n, ∀ b, mark i = some b → p i = b) ∧
    ∀ i < n, ∀ g ∈ gs i, aeval (tensor (n := i+1) p) g = 0

private def Recovery (mark : ℕ → Option (Fin 3 → F))
    (gs : (k : ℕ) → List (SegrePoly (Letters (k+1)) F)) (n : ℕ) (P : Ideal (SegrePoly (Letters n) F)) : Prop :=
  ∀ t ∈ zeroLocus F P, t ≠ 0 → ∃ p : ℕ → Fin 3 → F, Solves mark gs n p ∧
    ∃ a : F, a ≠ 0 ∧ ∀ w, t w = tensor p w * a

private theorem tensor_extend {n : ℕ} (p : ℕ → Fin 3 → F) (b : Fin 3 → F) (w : Letters (n+1)) :
    tensor (Function.update p n b) w = tensor p (Fin.init w) * b (w (Fin.last n)) := by
  rw [tensor,Fin.prod_univ_castSucc]
  simp only [Fin.val_last,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [Fin.init,Function.update_of_ne (Nat.ne_of_lt i.isLt)]

private theorem recover_step {mark : ℕ → Option (Fin 3 → F)}
    {gs : (k : ℕ) → List (SegrePoly (Letters (k+1)) F)} {n : ℕ}
    (hom : ∀ g ∈ gs n, g.IsHomogeneous 1) {P : Ideal (SegrePoly (Letters n) F)}
    (recov : Recovery mark gs n P) {Q : Ideal (SegrePoly (Letters (n+1)) F)}
    (splitter : ∀ t ∈ zeroLocus F Q, t ≠ 0 → ∃ u ∈ zeroLocus F P, ∃ b : Fin 3 → F,
      u ≠ 0 ∧ b ≠ 0 ∧ (∀ v, mark n = some v → b = v) ∧
        ∀ w, t w = u (Fin.init w) * b (w (Fin.last n)))
    {J : Ideal (SegrePoly (Letters (n+1)) F)} (incl : Q ≤ J) (eqs : ∀ g ∈ gs n, g ∈ J) :
    Recovery mark gs (n+1) J := by
  classical
  intro t ht hn
  obtain ⟨u,hu,b,hu0,hb0,hb,hs⟩ := splitter t (zeroLocus_anti_mono incl ht) hn
  obtain ⟨p,⟨hp,hm,hg⟩,a,ha,hrep⟩ := recov u hu hu0
  let p' := Function.update p n b
  have rep (w : Letters (n+1)) : t w = tensor p' w * a := by
    rw [hs,hrep,tensor_extend]
    ring
  refine ⟨p',⟨fun i => ?_,fun i hi v h => ?_,fun i hi g h => ?_⟩,a,ha,rep⟩
  · by_cases he : i = n <;> simp [p',he,hb0,hp]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · simpa [p',Function.update_of_ne (Nat.ne_of_lt hlt)] using hm i hlt v h
    · simpa [p'] using hb v h
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have agree : tensor (n := i+1) p' = tensor p := by
        funext w
        apply Finset.prod_congr rfl
        intro j _
        have hj := j.isLt
        simp [p',Function.update_of_ne (show (j : ℕ) ≠ n by omega)]
      rw [agree]
      exact hg i hlt g h
    · have he := ht g (eqs g h)
      rw [funext rep, KoetheSegre.eval_scaled (hom g h),pow_one] at he
      exact (mul_eq_zero.mp he).resolve_right ha

/-- Prescribed blocks contribute no free parameters. Each free block contributes
two. All equations on a prefix can be imposed as long as the cumulative count
never exceeds the available parameters. -/
theorem common_zero [IsAlgClosed F] (N : ℕ) (mark : ℕ → Option (Fin 3 → F))
    (gs : (k : ℕ) → List (SegrePoly (Letters (k+1)) F))
    (hm : ∀ i b, mark i = some b → b ≠ 0)
    (hg : ∀ i, ∀ g ∈ gs i, g.IsHomogeneous 1)
    (budget : ∀ k ≤ N, ∑ i ∈ Finset.range k, (gs i).length ≤ 2 * freeCount mark k) :
    ∃ p : ℕ → Fin 3 → F, (∀ i, p i ≠ 0) ∧ (∀ i < N, ∀ b, mark i = some b → p i = b) ∧
      ∀ i < N, ∀ g ∈ gs i, aeval (tensor (n := i+1) p) g = 0 := by
  classical
  let count := fun k => ∑ i ∈ Finset.range k, (gs i).length
  have nonzero {n : ℕ} (hn : n ≤ N) {a : Cardinal}
      (ub : ((2 * freeCount mark n + 1 : ℕ) : Cardinal) ≤ a + count n) : a ≠ 0 := by
    rintro rfl
    rw [zero_add] at ub
    have hi : 2 * freeCount mark n + 1 ≤ count n := by exact_mod_cast ub
    exact (Nat.not_succ_le_self _ (hi.trans (budget n hn)))
  have stage (n : ℕ) (hn : n ≤ N) : ∃ P : Ideal (SegrePoly (Letters n) F), P.IsPrime ∧
      P.IsHomogeneous (homogeneousSubmodule _ F) ∧ Recovery mark gs n P ∧
      ((2 * freeCount mark n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg F (SegrePoly _ F ⧸ P) + count n := by
    induction n with
    | zero =>
      let P : Ideal (SegrePoly (Letters 0) F) := ⊥
      refine ⟨P,inferInstance,?_,?_,?_⟩
      · intro i f hf
        rw [show f = 0 from Ideal.mem_bot.mp hf]
        simp
      · intro t _ ht
        have h : t (fun _ => 0) ≠ 0 := fun hz => ht (funext fun w => (congrArg t
          (Subsingleton.elim w (fun _ => 0))).trans hz)
        exact ⟨fun _ _ => 1,⟨fun _ he => one_ne_zero (congrFun he 0),by simp,by simp⟩,
          t (fun _ => 0),h,fun w => by simp [tensor, Subsingleton.elim w (fun _ => 0)]⟩
      · have h := trdeg_le_of_injective (Ideal.Quotient.mkₐ F P)
          ((Ideal.Quotient.mk_bijective_iff_eq_bot P).mpr rfl).1
        simpa [count,freeCount,MvPolynomial.trdeg_of_isDomain] using h
    | succ n ih =>
      obtain ⟨P,hP,hH,recov,hd⟩ := ih (by omega)
      obtain ⟨Q,hQ,hH',hadd,splitter⟩ :=
        extend_one n P hH (nonzero (by omega) hd) (mark n) (hm n)
      obtain ⟨J,hJ,hH'',hincl,eqs,hcost⟩ := cut_many (gs n) (hg n) Q hH'
      refine ⟨J,hJ,hH'',recover_step (hg n) recov splitter hincl eqs,?_⟩
      let δ : Cardinal := if (mark n).isNone then 2 else 0
      have adj : ((2 * freeCount mark (n+1) + 1 : ℕ) : Cardinal) =
          ↑(2 * freeCount mark n + 1) + δ := by
        unfold freeCount
        rw [Nat.count_succ]
        dsimp [δ]
        split <;> simp_all only [if_true,Nat.cast_add,Nat.cast_mul,
          Nat.cast_one,Nat.cast_ofNat] <;> ring
      have hc : (count (n+1) : Cardinal) = (count n : Cardinal) + ((gs n).length : Cardinal) := by
        simp [count,Finset.sum_range_succ]
      rw [adj,hc]
      calc
        _ ≤ (Algebra.trdeg F (SegrePoly _ F ⧸ P) + count n) + δ := add_le_add_left hd δ
        _ = (Algebra.trdeg F (SegrePoly _ F ⧸ P) + δ) + count n := by ac_rfl
        _ ≤ Algebra.trdeg F (SegrePoly _ F ⧸ Q) + count n := add_le_add_left hadd _
        _ ≤ (Algebra.trdeg F (SegrePoly _ F ⧸ J) + (gs n).length) + count n := add_le_add_left hcost _
        _ = _ := by ac_rfl
  obtain ⟨P,hP,_,recover,hd⟩ := stage N le_rfl
  obtain ⟨i,hi⟩ := surviving_coordinate P (nonzero le_rfl hd)
  obtain ⟨t,ht,ht₀⟩ := KoetheCommonZero.point_avoiding P hi
  obtain ⟨p,hp,_⟩ := recover t ht (fun hz => ht₀ (by simp [hz]))
  exact ⟨p,hp⟩

end OpenProofs.Lib.KoetheMultilinear
