import FormalConjectures.GreensOpenProblems.«51»

/-!
# `Green51.green_51.upper`

Upstream: `Green51.green_51.upper` (category research solved), `FormalConjectures/GreensOpenProblems/51.lean` line 68.
Proof idea: Take `α = exp (-32) / 4 ∈ (0, 1]` and, for `n ≥ 256` with `s = ⌊√n⌋`, `m = ⌊n / 2⌋`,
`r = m - s`, let `A = {x ∈ 𝔽₂ⁿ : wt(x) ≤ r}`. By subadditivity of Hamming weight, every vector in
`A + A` has weight at most `2 * r ≤ n - 2 * s < n - √n`. On the other hand, by induction on
`d = finrank W`, any affine subspace `v + W ⊆ 𝔽₂ⁿ` contains a vector of Hamming weight at least
`d` (pick a nonzero `u ∈ W`, choose a coordinate `i₀` where `u i₀ = 1`, shift `v` by `0` or `u` to
set coordinate `i₀` to `1`, and restrict to `{x ∈ W : x i₀ = 0}` which drops `finrank` by at most
`1` by rank-nullity). Hence `maxCosetDim (A + A) ≤ 2 * r < n - √n`. To lower-bound `A.dens ≥ α`,
the second-moment identity `∑_x (n - 2 wt(x))² = n * 2ⁿ` yields `2ⁿ ≤ 4 * √n * C(n, m)`, and the
binomial ratio over `2 * s` steps gives `C(n, m - 2 * s) ≥ (1 - 8 * s / n)^(2 * s) * C(n, m) ≥
exp (-32) * C(n, m)`. Summing the `s + 1 > √n` layers `j ∈ [m - 2 * s, m - s]` gives
`|A| ≥ (exp (-32) / 4) * 2ⁿ`.
-/

open Filter Real
open scoped Pointwise
open Green51

namespace OpenProofs.Green51

private def g51_wt {n : ℕ} (x : 𝔽₂ n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card

private lemma g51_wt_add_le {n : ℕ} (x y : 𝔽₂ n) :
    g51_wt (x + y) ≤ g51_wt x + g51_wt y := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_contra h
  push Not at h
  exact hi.2 (by change x i + y i = 0; rw [h.1 (Finset.mem_univ _), h.2 (Finset.mem_univ _), add_zero])

private lemma g51_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma g51_exists_wt_ge {n : ℕ} :
    ∀ (d : ℕ) (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n) (J : Finset (Fin n)),
      (∀ u ∈ W, ∀ i ∈ J, u i = 0) →
      (∀ i ∈ J, v i = 1) →
      d ≤ Module.finrank (ZMod 2) W →
      ∃ w : 𝔽₂ n, w - v ∈ W ∧ d + J.card ≤ g51_wt w
  | 0, W, v, J, _, hv, _ =>
    ⟨v, by simp, by
      rw [zero_add]
      exact Finset.card_le_card fun i hi => by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hv i hi]; decide⟩⟩
  | d + 1, W, v, J, hW, hv, hd => by
    have hW_ne : W ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hd
      omega
    obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hex_i : ∃ i : Fin n, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    obtain ⟨i₀, hi0⟩ := hex_i
    have hui0 : u i₀ = 1 := (g51_zmod2_cases (u i₀)).resolve_left hi0
    have hi0_not : i₀ ∉ J := fun hm => hi0 (hW u huW i₀ hm)
    let W' : Submodule (ZMod 2) (𝔽₂ n) :=
      { carrier := {x | x ∈ W ∧ x i₀ = 0}
        add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, by
          rw [Pi.add_apply, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨W.zero_mem, rfl⟩
        smul_mem' := fun c _ hx => ⟨W.smul_mem c hx.1, by
          rw [Pi.smul_apply, smul_eq_mul, hx.2, mul_zero]⟩ }
    let v' : 𝔽₂ n := if v i₀ = 1 then v else v + u
    have hv'_sub : v' - v ∈ W := by
      by_cases h : v i₀ = 1
      · simp [v', h]
      · simp [v', h, huW]
    have hW' : ∀ x ∈ W', ∀ i ∈ insert i₀ J, x i = 0 := by
      intro x hx i hi
      rcases Finset.mem_insert.mp hi with hi_eq | hi
      · rw [hi_eq]; exact hx.2
      · exact hW x hx.1 i hi
    have hv' : ∀ i ∈ insert i₀ J, v' i = 1 := by
      intro i hi
      rcases Finset.mem_insert.mp hi with hi_eq | hi
      · rw [hi_eq]
        by_cases h : v i₀ = 1
        · simp only [v', if_pos h, h]
        · have hv0 : v i₀ = 0 := (g51_zmod2_cases (v i₀)).resolve_right h
          simp only [v', if_neg h, Pi.add_apply, hv0, hui0, zero_add]
      · by_cases h : v i₀ = 1
        · simp only [v', if_pos h, hv i hi]
        · simp only [v', if_neg h, Pi.add_apply, hv i hi, hW u huW i hi, add_zero]
    have hd' : d ≤ Module.finrank (ZMod 2) W' := by
      let f : W →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => x.1 i₀
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hrn := (LinearMap.ker f).finrank_quotient_add_finrank
      rw [LinearEquiv.finrank_eq f.quotKerEquivRange] at hrn
      have hrg : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 :=
        (Submodule.finrank_le _).trans (Module.finrank_self (ZMod 2)).le
      let e : W' ≃ₗ[ZMod 2] LinearMap.ker f :=
        { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [LinearEquiv.finrank_eq e]
      omega
    obtain ⟨w, hw, hwt⟩ := g51_exists_wt_ge d W' v' (insert i₀ J) hW' hv' hd'
    refine ⟨w, ?_, ?_⟩
    · rw [show w - v = (w - v') + (v' - v) by abel]
      exact W.add_mem hw.1 hv'_sub
    · rw [Finset.card_insert_of_notMem hi0_not] at hwt
      omega

private lemma g51_maxCosetDim_le {n r : ℕ} {B : Set (𝔽₂ n)}
    (hB : ∀ x ∈ B, g51_wt x ≤ r) :
    maxCosetDim (ZMod 2) (𝔽₂ n) B ≤ r := by
  change sSup { Module.finrank (ZMod 2) S.direction |
      (S : AffineSubspace (ZMod 2) (𝔽₂ n)) (_h : (S : Set (𝔽₂ n)) ⊆ B) } ≤ r
  apply csSup_le
  · refine ⟨0, ⊥, ?_, ?_⟩
    · rw [(AffineSubspace.coe_eq_bot_iff ⊥).mpr rfl]; exact Set.empty_subset B
    · rw [AffineSubspace.direction_bot, finrank_bot]
  · rintro _ ⟨S, hS, rfl⟩
    rcases eq_bot_or_bot_lt S with rfl | hne
    · rw [AffineSubspace.direction_bot, finrank_bot]; exact Nat.zero_le _
    · have hcoe : (S : Set (𝔽₂ n)).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h => hne.ne' ((AffineSubspace.coe_eq_bot_iff S).mp h)
      obtain ⟨v, hv⟩ := hcoe
      obtain ⟨w, hw, hwt⟩ := g51_exists_wt_ge (Module.finrank (ZMod 2) S.direction)
        S.direction v ∅ (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
        (fun _ h => (Finset.notMem_empty _ h).elim) le_rfl
      have hwS : w ∈ S := by
        have hmem := AffineSubspace.vadd_mem_of_mem_direction hw hv
        change (w - v) + v ∈ S at hmem
        rwa [sub_add_cancel] at hmem
      rw [Finset.card_empty, add_zero] at hwt
      exact hwt.trans (hB w (hS hwS))

private lemma g51_guaranteed_le {n r : ℕ} {α : ℝ} (A : Finset (𝔽₂ n))
    (hA : A.dens ≥ α) (hB : ∀ x ∈ ((A + A : Finset (𝔽₂ n)) : Set (𝔽₂ n)), g51_wt x ≤ r) :
    guaranteedMaxCosetDim n α ≤ r :=
  le_trans
    (Nat.sInf_le (s := { maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A' + A') |
      (A' : Finset (𝔽₂ n)) (_h : A'.dens ≥ α) }) ⟨A, hA, rfl⟩)
    (g51_maxCosetDim_le hB)

private lemma g51_card_wt_eq (n j : ℕ) :
    (Finset.univ.filter (fun x : 𝔽₂ n => g51_wt x = j)).card = n.choose j := by
  have hbij : (Finset.univ.filter (fun x : 𝔽₂ n => g51_wt x = j)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard j).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i : Fin n => x i ≠ 0)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      funext i
      have hmem : x i ≠ 0 ↔ y i ≠ 0 := by
        have := Finset.ext_iff.mp hxy i
        simpa using this
      rcases g51_zmod2_cases (x i) with hx0 | hx1 <;>
        rcases g51_zmod2_cases (y i) with hy0 | hy1 <;> simp_all
    · intro T hT
      have hsupp : Finset.univ.filter (fun i : Fin n => (if i ∈ T then (1 : ZMod 2) else 0) ≠ 0) =
          T := by
        ext i; by_cases hi : i ∈ T <;> simp [hi]
      refine ⟨fun i => if i ∈ T then 1 else 0, ?_, hsupp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by change (Finset.univ.filter _).card = j; rw [hsupp]; exact (Finset.mem_powersetCard.mp hT).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma g51_second_moment (n : ℕ) :
    ∑ x : 𝔽₂ n, ((n : ℝ) - 2 * (g51_wt x : ℝ)) ^ 2 = (n : ℝ) * (2 : ℝ) ^ n := by
  let sgn : ZMod 2 → ℝ := fun b => if b = 0 then 1 else -1
  have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have h11 : (1 : ZMod 2) + 1 = 0 := by rw [one_add_one_eq_two]; exact ZMod.natCast_self 2
  have hsgn_sq : ∀ b : ZMod 2, sgn b * sgn b = 1 := fun b => by
    rcases g51_zmod2_cases b with rfl | rfl
    · dsimp only [sgn]; rw [if_pos rfl]; norm_num
    · dsimp only [sgn]; rw [if_neg h10]; norm_num
  have hsgn_flip : ∀ b : ZMod 2, sgn (b + 1) = -sgn b := fun b => by
    rcases g51_zmod2_cases b with rfl | rfl
    · dsimp only [sgn]; rw [zero_add, if_neg h10, if_pos rfl]
    · dsimp only [sgn]; rw [h11, if_pos rfl, if_neg h10, neg_neg]
  have hadd11 : ∀ b : ZMod 2, b + 1 + 1 = b := fun b => by
    rcases g51_zmod2_cases b with rfl | rfl
    · rw [zero_add, h11]
    · rw [h11, zero_add]
  have hsum_x : ∀ x : 𝔽₂ n, (n : ℝ) - 2 * (g51_wt x : ℝ) = ∑ i : Fin n, sgn (x i) := by
    intro x
    let S : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ 0)
    have h1 : ∑ i ∈ S, sgn (x i) = -(S.card : ℝ) := by
      have : ∀ i ∈ S, sgn (x i) = -1 := fun i hi => by
        simp [sgn, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ i ∈ Sᶜ, sgn (x i) = (Sᶜ.card : ℝ) := by
      have : ∀ i ∈ Sᶜ, sgn (x i) = 1 := fun i hi => by
        rw [Finset.mem_compl, Finset.mem_filter, not_and, not_not] at hi
        simp [sgn, hi (Finset.mem_univ _)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have htot : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [← Finset.sum_add_sum_compl S (fun i => sgn (x i)), h1, h2]
    change (n : ℝ) - 2 * (S.card : ℝ) = -(S.card : ℝ) + (Sᶜ.card : ℝ)
    linarith
  have hcardF : (Fintype.card (𝔽₂ n) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hinner : ∀ i j : Fin n,
      ∑ x : 𝔽₂ n, sgn (x i) * sgn (x j) = if i = j then (2 : ℝ) ^ n else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      simp only [hsgn_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact hcardF
    · rw [if_neg hij]
      let flip : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun x => Function.update x i (x i + 1)
          invFun := fun x => Function.update x i (x i + 1)
          left_inv := fun x => by
            funext k; by_cases hk : k = i
            · subst hk; simp only [Function.update_self, hadd11]
            · simp [Function.update_of_ne hk]
          right_inv := fun x => by
            funext k; by_cases hk : k = i
            · subst hk; simp only [Function.update_self, hadd11]
            · simp [Function.update_of_ne hk] }
      have hfl := Fintype.sum_equiv flip
        (fun x => sgn (x i) * sgn (x j))
        (fun x => -(sgn (x i) * sgn (x j)))
        (fun x => by
          change sgn (x i) * sgn (x j) =
            -(sgn (Function.update x i (x i + 1) i) * sgn (Function.update x i (x i + 1) j))
          rw [Function.update_self, Function.update_of_ne (Ne.symm hij), hsgn_flip]
          ring)
      rw [Finset.sum_neg_distrib] at hfl
      linarith
  calc ∑ x : 𝔽₂ n, ((n : ℝ) - 2 * (g51_wt x : ℝ)) ^ 2
      = ∑ x : 𝔽₂ n, ∑ i : Fin n, ∑ j : Fin n, sgn (x i) * sgn (x j) :=
        Finset.sum_congr rfl fun x _ => by rw [hsum_x x, sq, Finset.sum_mul_sum]
    _ = ∑ i : Fin n, ∑ x : 𝔽₂ n, ∑ j : Fin n, sgn (x i) * sgn (x j) := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : 𝔽₂ n, sgn (x i) * sgn (x j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) ^ n else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hinner i j
    _ = (n : ℝ) * (2 : ℝ) ^ n := by
        simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]

private lemma g51_choose_mono_left {n : ℕ} :
    ∀ {a b : ℕ}, a ≤ b → b ≤ n / 2 → n.choose a ≤ n.choose b := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 : n.choose a ≤ n.choose k := ih (by omega) (by omega)
      have h2 : n.choose k ≤ n.choose (k + 1) := by
        have hstep := Nat.choose_succ_right_eq n k
        have hkn : k + 1 ≤ n - k := by omega
        exact Nat.le_of_mul_le_mul_right
          (by rw [hstep]; exact Nat.mul_le_mul_left _ hkn) (Nat.succ_pos k)
      exact h1.trans h2

private lemma g51_choose_step_down {n s : ℕ} (hn : 256 ≤ n) (hs : s = Nat.sqrt n) :
    ∀ t : ℕ, t ≤ 2 * s →
      (1 - 8 * (s : ℝ) / (n : ℝ)) ^ t * (n.choose (n / 2) : ℝ) ≤
        (n.choose (n / 2 - t) : ℝ) := by
  have hs16 : 16 ≤ s := by rw [hs]; exact Nat.le_sqrt.mpr (by omega)
  have hs_sq : s * s ≤ n := by rw [hs]; exact Nat.sqrt_le n
  have h16s : 16 * s ≤ n := le_trans (Nat.mul_le_mul_right s hs16) hs_sq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu_nonneg : 0 ≤ 1 - 8 * (s : ℝ) / (n : ℝ) := by
    have : 8 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 * s ≤ n by omega)
    rw [sub_nonneg, div_le_one hn_pos]
    exact this
  intro t
  induction t with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    let j := n / 2 - (k + 1)
    have hj1 : j + 1 = n / 2 - k := by omega
    have hrec := Nat.choose_succ_right_eq n j
    rw [hj1] at hrec
    have hrec_r : (n.choose (n / 2 - k) : ℝ) * ((n / 2 - k : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast hrec
    have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by
      have : 1 ≤ n - j := by omega
      exact_mod_cast this
    have hdiff : n * ((n - j) - (n / 2 - k)) ≤ 8 * s * (n - j) := by
      have h1 : (n - j) - (n / 2 - k) ≤ 4 * s := by omega
      have h2 : n ≤ 2 * (n - j) := by omega
      calc n * ((n - j) - (n / 2 - k))
          ≤ n * (4 * s) := Nat.mul_le_mul_left n h1
        _ = 4 * s * n := by ring
        _ ≤ 4 * s * (2 * (n - j)) := Nat.mul_le_mul_left _ h2
        _ = 8 * s * (n - j) := by ring
    have hratio : (1 - 8 * (s : ℝ) / (n : ℝ)) * ((n - j : ℕ) : ℝ) ≤ ((n / 2 - k : ℕ) : ℝ) := by
      have hle_j : n / 2 - k ≤ n - j := by omega
      have hdr : (n : ℝ) * (((n - j : ℕ) : ℝ) - ((n / 2 - k : ℕ) : ℝ)) ≤
          8 * (s : ℝ) * ((n - j : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle_j]; exact_mod_cast hdiff
      have hdiv : ((n - j : ℕ) : ℝ) - ((n / 2 - k : ℕ) : ℝ) ≤
          8 * (s : ℝ) / (n : ℝ) * ((n - j : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; linarith
      linarith
    have hstep : (1 - 8 * (s : ℝ) / (n : ℝ)) * (n.choose (n / 2 - k) : ℝ) ≤
        (n.choose j : ℝ) := by
      have hmul : (1 - 8 * (s : ℝ) / (n : ℝ)) * (n.choose (n / 2 - k) : ℝ) * ((n - j : ℕ) : ℝ) ≤
          (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
        rw [← hrec_r]
        calc (1 - 8 * (s : ℝ) / (n : ℝ)) * (n.choose (n / 2 - k) : ℝ) * ((n - j : ℕ) : ℝ)
            = (n.choose (n / 2 - k) : ℝ) * ((1 - 8 * (s : ℝ) / (n : ℝ)) * ((n - j : ℕ) : ℝ)) := by
              ring
          _ ≤ (n.choose (n / 2 - k) : ℝ) * ((n / 2 - k : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_right hmul hnj_pos
    calc (1 - 8 * (s : ℝ) / (n : ℝ)) ^ (k + 1) * (n.choose (n / 2) : ℝ)
        = (1 - 8 * (s : ℝ) / (n : ℝ)) *
            ((1 - 8 * (s : ℝ) / (n : ℝ)) ^ k * (n.choose (n / 2) : ℝ)) := by rw [pow_succ']; ring
      _ ≤ (1 - 8 * (s : ℝ) / (n : ℝ)) * (n.choose (n / 2 - k) : ℝ) :=
          mul_le_mul_of_nonneg_left hih hu_nonneg
      _ ≤ (n.choose j : ℝ) := hstep

private lemma g51_exp_neg_two_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1u : 0 < 1 - u := by linarith
  have hle : (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
    calc (1 - u)⁻¹ = u / (1 - u) + 1 := by field_simp; ring
      _ ≤ Real.exp (u / (1 - u)) := Real.add_one_le_exp _
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by rw [div_le_iff₀ h1u]; nlinarith)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle h1u.le) (Real.exp_pos (-2 * u)).le
  rw [mul_inv_cancel₀ h1u.ne', one_mul, mul_assoc, ← Real.exp_add,
    show 2 * u + -2 * u = 0 by ring, Real.exp_zero, mul_one] at hmul
  exact hmul

theorem green_51.upper :
    ∃ α > 0, α ≤ 1 ∧ ∀ᶠ (n : ℕ) in atTop, (guaranteedMaxCosetDim n α : ℝ) < (n : ℝ) - sqrt n := by
  refine ⟨Real.exp (-32) / 4, by positivity, ?_, Filter.eventually_atTop.mpr ⟨256, fun n hn => ?_⟩⟩
  · have : Real.exp (-32) ≤ 1 :=
      Real.exp_zero ▸ Real.exp_le_exp.mpr (by norm_num : (-32 : ℝ) ≤ 0)
    linarith
  · let s : ℕ := Nat.sqrt n
    let m : ℕ := n / 2
    let r : ℕ := m - s
    have hs16 : 16 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_sq : s * s ≤ n := Nat.sqrt_le n
    have hs_lt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have h16s : 16 * s ≤ n := le_trans (Nat.mul_le_mul_right s hs16) hs_sq
    have hs_le_sqrt : (s : ℝ) ≤ sqrt n :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast hs_sq)
    have hsqrt_lt : sqrt n < (s : ℝ) + 1 := by
      by_contra h
      push Not at h
      have hsq := mul_self_le_mul_self (by positivity) h
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hsq
      have hlt_r : (n : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast hs_lt
      linarith
    have hcentral : (2 : ℝ) ^ n ≤ 4 * sqrt n * (n.choose m : ℝ) := by
      classical
      let Mid : Finset (𝔽₂ n) :=
        Finset.univ.filter (fun x => |((n : ℝ) - 2 * (g51_wt x : ℝ))| < 2 * sqrt n)
      have htail : 4 * (n : ℝ) * (Midᶜ.card : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
        calc 4 * (n : ℝ) * (Midᶜ.card : ℝ)
            = ∑ _x ∈ Midᶜ, 4 * (n : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ Midᶜ, ((n : ℝ) - 2 * (g51_wt x : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun x hx => by
                rw [Finset.mem_compl, Finset.mem_filter, not_and, not_lt] at hx
                have hge := hx (Finset.mem_univ _)
                have hsq := mul_self_le_mul_self (by positivity) hge
                rw [show (2 * sqrt n) * (2 * sqrt n) = 4 * (sqrt n * sqrt n) by ring,
                  Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq, sq_abs] at hsq
                exact hsq
          _ ≤ ∑ x : 𝔽₂ n, ((n : ℝ) - 2 * (g51_wt x : ℝ)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ = (n : ℝ) * (2 : ℝ) ^ n := g51_second_moment n
      have hMidc : (Midᶜ.card : ℝ) ≤ (2 : ℝ) ^ n / 4 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        nlinarith
      have htot : (Mid.card : ℝ) + (Midᶜ.card : ℝ) = (2 : ℝ) ^ n := by
        have := Finset.card_add_card_compl Mid
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
        exact_mod_cast this
      have hMid_ge : 3 / 4 * (2 : ℝ) ^ n ≤ (Mid.card : ℝ) := by linarith
      have hMid_sub : Mid ⊆ (Finset.Icc (m - s) (m + s + 1)).biUnion
          (fun j => Finset.univ.filter (fun x : 𝔽₂ n => g51_wt x = j)) := by
        intro x hx
        have habs := (Finset.mem_filter.mp hx).2
        have hlt2 : |((n : ℝ) - 2 * (g51_wt x : ℝ))| < 2 * ((s : ℝ) + 1) := by linarith
        rw [abs_lt] at hlt2
        have hb1 : n < 2 * g51_wt x + 2 * s + 2 := by
          have : (n : ℝ) < ((2 * g51_wt x + 2 * s + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hb2 : 2 * g51_wt x < n + 2 * s + 2 := by
          have : ((2 * g51_wt x : ℕ) : ℝ) < ((n + 2 * s + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        refine Finset.mem_biUnion.mpr ⟨g51_wt x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hMid_le : Mid.card ≤ (2 * s + 2) * n.choose m := by
        calc Mid.card
            ≤ ∑ j ∈ Finset.Icc (m - s) (m + s + 1),
                (Finset.univ.filter (fun x : 𝔽₂ n => g51_wt x = j)).card :=
              (Finset.card_le_card hMid_sub).trans Finset.card_biUnion_le
          _ = ∑ j ∈ Finset.Icc (m - s) (m + s + 1), n.choose j :=
              Finset.sum_congr rfl fun j _ => g51_card_wt_eq n j
          _ ≤ ∑ _j ∈ Finset.Icc (m - s) (m + s + 1), n.choose m :=
              Finset.sum_le_sum fun j _ => Nat.choose_le_middle j n
          _ = (2 * s + 2) * n.choose m := by
              rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
              congr 1; omega
      have hMid_le_r : (Mid.card : ℝ) ≤ 3 * sqrt n * (n.choose m : ℝ) := by
        have h1 : (Mid.card : ℝ) ≤ ((2 * s + 2 : ℕ) : ℝ) * (n.choose m : ℝ) := by
          exact_mod_cast hMid_le
        have h2 : ((2 * s + 2 : ℕ) : ℝ) ≤ 3 * (s : ℝ) := by
          have : 2 * s + 2 ≤ 3 * s := by omega
          exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose m)]
      linarith
    let A : Finset (𝔽₂ n) := Finset.univ.filter (fun x => g51_wt x ≤ r)
    have hA_card : (s + 1) * n.choose (m - 2 * s) ≤ A.card := by
      let U := (Finset.Icc (m - 2 * s) (m - s)).biUnion
        (fun j => Finset.univ.filter (fun x : 𝔽₂ n => g51_wt x = j))
      have hU_sub : U ⊆ A := by
        intro x hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hxj).2 ▸ (Finset.mem_Icc.mp hj).2⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (m - 2 * s) (m - s) : Set ℕ)
          (fun j => Finset.univ.filter (fun x : 𝔽₂ n => g51_wt x = j)) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc (s + 1) * n.choose (m - 2 * s)
          = ∑ _j ∈ Finset.Icc (m - 2 * s) (m - s), n.choose (m - 2 * s) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; congr 1; omega
        _ ≤ ∑ j ∈ Finset.Icc (m - 2 * s) (m - s), n.choose j :=
            Finset.sum_le_sum fun j hj =>
              g51_choose_mono_left (Finset.mem_Icc.mp hj).1
                (le_trans (Finset.mem_Icc.mp hj).2 (by omega))
        _ = ∑ j ∈ Finset.Icc (m - 2 * s) (m - s),
              (Finset.univ.filter (fun x : 𝔽₂ n => g51_wt x = j)).card :=
            Finset.sum_congr rfl fun j _ => (g51_card_wt_eq n j).symm
        _ = U.card := (Finset.card_biUnion hdisj).symm
        _ ≤ A.card := Finset.card_le_card hU_sub
    have hstep := g51_choose_step_down hn rfl (2 * s) le_rfl
    have hexp_le : Real.exp (-32) ≤ (1 - 8 * (s : ℝ) / (n : ℝ)) ^ (2 * s) := by
      let u : ℝ := 8 * (s : ℝ) / (n : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 / 2 := by
        dsimp only [u]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 16 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16s
        linarith
      have hbase := g51_exp_neg_two_le hu0 hu1
      have hpow_le : (Real.exp (-2 * u)) ^ (2 * s) ≤ (1 - u) ^ (2 * s) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hbase _
      rw [← Real.exp_nat_mul] at hpow_le
      refine le_trans (Real.exp_le_exp.mpr ?_) hpow_le
      dsimp only [u]
      have hsq_r : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_sq
      rw [show ((2 * s : ℕ) : ℝ) * (-2 * (8 * (s : ℝ) / (n : ℝ))) =
          -(32 * ((s : ℝ) * (s : ℝ)) / (n : ℝ)) by push_cast; ring]
      have : 32 * ((s : ℝ) * (s : ℝ)) / (n : ℝ) ≤ 32 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hA_ge : Real.exp (-32) * (2 : ℝ) ^ n ≤ 4 * (A.card : ℝ) := by
      have hA_r : ((s : ℝ) + 1) * (n.choose (m - 2 * s) : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast hA_card
      have hc_ge : Real.exp (-32) * (n.choose m : ℝ) ≤ (n.choose (m - 2 * s) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)) hstep
      have h1 : sqrt n * (Real.exp (-32) * (n.choose m : ℝ)) ≤ (A.card : ℝ) := by
        calc sqrt n * (Real.exp (-32) * (n.choose m : ℝ))
            ≤ ((s : ℝ) + 1) * (Real.exp (-32) * (n.choose m : ℝ)) :=
              mul_le_mul_of_nonneg_right hsqrt_lt.le (by positivity)
          _ ≤ ((s : ℝ) + 1) * (n.choose (m - 2 * s) : ℝ) :=
              mul_le_mul_of_nonneg_left hc_ge (by positivity)
          _ ≤ (A.card : ℝ) := hA_r
      nlinarith [Real.exp_pos (-32)]
    have hA_dens : (A.dens : ℝ) ≥ Real.exp (-32) / 4 := by
      have hdens_eq : (A.dens : ℝ) = (A.card : ℝ) / (2 : ℝ) ^ n := by
        rw [Finset.dens_eq_card_div_card]
        push_cast
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [ge_iff_le, hdens_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hAA_wt : ∀ z ∈ ((A + A : Finset (𝔽₂ n)) : Set (𝔽₂ n)), g51_wt z ≤ 2 * r := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_add] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      have hxw := (Finset.mem_filter.mp hx).2
      have hyw := (Finset.mem_filter.mp hy).2
      exact (g51_wt_add_le x y).trans (by omega)
    have h2r_lt : ((2 * r : ℕ) : ℝ) < (n : ℝ) - sqrt n := by
      have h2r_le : (2 * r : ℝ) ≤ (n : ℝ) - 2 * (s : ℝ) := by
        have : 2 * r + 2 * s ≤ n := by omega
        have : ((2 * r + 2 * s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      have hs_r : (16 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs16
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact lt_of_le_of_lt (Nat.cast_le.mpr (g51_guaranteed_le A hA_dens hAA_wt)) h2r_lt

end OpenProofs.Green51
