import FormalConjectures.GreensOpenProblems.«40»

/-!
# `Green40.green_40.upper_bound`

Upstream: `Green40.green_40.upper_bound` (category research solved), `FormalConjectures/GreensOpenProblems/40.lean` line 74.
Proof idea: For `r = 0`, the whole space `⊤` covers `𝔽₂ n` with radius `0` and density `1`, giving
`f 0 ≤ 1`. For `r ≥ 1`, take `m = 2^k - 1` and `n = r * m`, and let `V` be the `r`-fold direct sum
of the binary Hamming code of length `m` (the kernel of a blockwise parity-check map whose columns
enumerate the nonzero vectors of `𝔽₂ k`). Then `V` covers `𝔽₂ n` with radius `r` and has index
`(2^k)^r`, while `|hammingBall n r| ≤ ∑_{j ≤ r} n.choose j`. Splitting off the top binomial term
`n.choose r ≤ (r * 2^k)^r / r!` and bounding the lower terms by `r^(r+1) * (2^k)^(r-1)` yields
`minDensity (r * (2^k - 1)) r ≤ r^r / r! + r^(r+1) / 2^k`, so `f r ≤ r^r / r! + ε` for every
`ε > 0`, and hence `f r ≤ r^r / r!`.
-/

open Filter Topology Fintype
open scoped ENNReal Pointwise
open Green40

namespace OpenProofs.Green40

private lemma green40_zmod2_add_self (y : ZMod 2) : y + y = 0 := by
  fin_cases y <;> rfl

private lemma green40_zmod2_eq_of_ne_zero_iff (a b : ZMod 2) (h : a ≠ 0 ↔ b ≠ 0) : a = b := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      by_contra hb
      exact (h.mpr hb) ha
    rw [ha, hb]
  · have hb : b ≠ 0 := h.mp ha
    have ha1 : a = 1 := by
      fin_cases a
      · exact absurd rfl ha
      · rfl
    have hb1 : b = 1 := by
      fin_cases b
      · exact absurd rfl hb
      · rfl
    rw [ha1, hb1]

private lemma green40_card_f2 (n : ℕ) : Nat.card (𝔽₂ n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma green40_card_hammingBall_zero (n : ℕ) : Nat.card (hammingBall n 0) = 1 := by
  have hset : hammingBall n 0 = {(0 : 𝔽₂ n)} := by
    ext x
    change hammingNorm x ≤ 0 ↔ x = 0
    rw [Nat.le_zero, hammingNorm_eq_zero]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma green40_minDensity_zero_le (n : ℕ) : minDensity n 0 ≤ 1 := by
  have hcov : IsCoveringSubspace n 0 (⊤ : Submodule (ZMod 2) (𝔽₂ n)) := by
    change ((⊤ : Submodule (ZMod 2) (𝔽₂ n)) : Set (𝔽₂ n)) + hammingBall n 0 = Set.univ
    ext x
    simp only [Set.mem_univ, iff_true]
    refine ⟨x, Submodule.mem_top, 0, ?_, add_zero x⟩
    change hammingNorm (0 : 𝔽₂ n) ≤ 0
    rw [hammingNorm_zero]
  have htop : Nat.card (⊤ : Submodule (ZMod 2) (𝔽₂ n)) = 2 ^ n := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, green40_card_f2]
  have hne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := pow_ne_zero n (by norm_num)
  have hnetop : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  calc
    minDensity n 0
      ≤ (Nat.card (⊤ : Submodule (ZMod 2) (𝔽₂ n)) : ℝ≥0∞) *
          (Nat.card (hammingBall n 0) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
        change (⨅ (V : Submodule (ZMod 2) (𝔽₂ n)) (_ : IsCoveringSubspace n 0 V),
          (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n 0) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)) ≤ _
        exact iInf₂_le (⊤ : Submodule (ZMod 2) (𝔽₂ n)) hcov
    _ = (2 ^ n : ℝ≥0∞) * 1 / (2 ^ n : ℝ≥0∞) := by
        rw [htop, green40_card_hammingBall_zero]
        push_cast
        rfl
    _ = 1 := by
        rw [mul_one, ENNReal.div_self hne0 hnetop]

private noncomputable def green40_hammingCol (k : ℕ) :
    Fin (2 ^ k - 1) ≃ {v : 𝔽₂ k // v ≠ 0} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (fun v : 𝔽₂ k => v = 0),
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_unique])

private noncomputable def green40_hammingMap (k : ℕ) :
    𝔽₂ (2 ^ k - 1) →ₗ[ZMod 2] 𝔽₂ k where
  toFun x := ∑ j : Fin (2 ^ k - 1), x j • (green40_hammingCol k j).1
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

private lemma green40_hammingMap_single (k : ℕ) (j : Fin (2 ^ k - 1)) :
    green40_hammingMap k (Pi.single j (1 : ZMod 2)) = (green40_hammingCol k j).1 := by
  change ∑ i : Fin (2 ^ k - 1),
    ((Pi.single j (1 : ZMod 2) : 𝔽₂ (2 ^ k - 1)) i) • (green40_hammingCol k i).1 = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma green40_hammingMap_surjective (k : ℕ) :
    Function.Surjective (green40_hammingMap k) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy]⟩
  · refine ⟨Pi.single ((green40_hammingCol k).symm ⟨y, hy⟩) (1 : ZMod 2), ?_⟩
    rw [green40_hammingMap_single]
    exact congrArg Subtype.val ((green40_hammingCol k).apply_symm_apply ⟨y, hy⟩)

private lemma green40_hammingNorm_single_le_one (m : ℕ) (j : Fin m) :
    hammingNorm (Pi.single j (1 : ZMod 2) : 𝔽₂ m) ≤ 1 := by
  have hsub :
      (Finset.univ.filter fun i : Fin m => (Pi.single j (1 : ZMod 2) : 𝔽₂ m) i ≠ 0) ⊆ {j} := by
    intro i hi
    rw [Finset.mem_singleton]
    rw [Finset.mem_filter] at hi
    by_contra hij
    exact hi.2 (Pi.single_eq_of_ne hij _)
  change (Finset.univ.filter fun i : Fin m => (Pi.single j (1 : ZMod 2) : 𝔽₂ m) i ≠ 0).card ≤ 1
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma green40_hamming_cover (k : ℕ) (x : 𝔽₂ (2 ^ k - 1)) :
    ∃ v e : 𝔽₂ (2 ^ k - 1),
      green40_hammingMap k v = 0 ∧ v + e = x ∧ hammingNorm e ≤ 1 := by
  by_cases hx : green40_hammingMap k x = 0
  · exact ⟨x, 0, hx, add_zero x, by rw [hammingNorm_zero]; exact Nat.zero_le 1⟩
  · set j : Fin (2 ^ k - 1) := (green40_hammingCol k).symm ⟨green40_hammingMap k x, hx⟩
    set e : 𝔽₂ (2 ^ k - 1) := Pi.single j (1 : ZMod 2)
    refine ⟨x + e, e, ?_, ?_, green40_hammingNorm_single_le_one (2 ^ k - 1) j⟩
    · rw [map_add, green40_hammingMap_single]
      have hj : (green40_hammingCol k j).1 = green40_hammingMap k x :=
        congrArg Subtype.val ((green40_hammingCol k).apply_symm_apply ⟨green40_hammingMap k x, hx⟩)
      rw [hj]
      funext t
      exact green40_zmod2_add_self (green40_hammingMap k x t)
    · funext i
      change (x i + e i) + e i = x i
      rw [add_assoc, green40_zmod2_add_self (e i), add_zero]

private noncomputable def green40_blockMap (r k : ℕ) :
    𝔽₂ (r * (2 ^ k - 1)) →ₗ[ZMod 2] (Fin r → 𝔽₂ k) where
  toFun x a := green40_hammingMap k (fun j => x (finProdFinEquiv (a, j)))
  map_add' x y := by
    funext a
    exact (green40_hammingMap k).map_add _ _
  map_smul' c x := by
    funext a
    exact (green40_hammingMap k).map_smul c _

private lemma green40_blockMap_surjective (r k : ℕ) :
    Function.Surjective (green40_blockMap r k) := by
  intro y
  choose u hu using green40_hammingMap_surjective k
  refine ⟨fun idx => u (y (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2, ?_⟩
  funext a
  change green40_hammingMap k
    (fun j => u (y (finProdFinEquiv.symm (finProdFinEquiv (a, j))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (a, j))).2) = y a
  have hfun : (fun j : Fin (2 ^ k - 1) =>
      u (y (finProdFinEquiv.symm (finProdFinEquiv (a, j))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (a, j))).2) = u (y a) := by
    funext j
    rw [finProdFinEquiv.symm_apply_apply]
  rw [hfun, hu (y a)]

private lemma green40_ker_blockMap_card (r k : ℕ) :
    Nat.card (LinearMap.ker (green40_blockMap r k)) * (2 ^ k) ^ r = 2 ^ (r * (2 ^ k - 1)) := by
  have hq := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (green40_blockMap r k))
  have heq := LinearMap.quotKerEquivOfSurjective (green40_blockMap r k)
    (green40_blockMap_surjective r k)
  have hcard_cod : Nat.card (Fin r → 𝔽₂ k) = (2 ^ k) ^ r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [green40_card_f2, Nat.card_congr heq.toEquiv, hcard_cod] at hq
  exact hq.symm

private lemma green40_ker_blockMap_covering (r k : ℕ) :
    IsCoveringSubspace (r * (2 ^ k - 1)) r (LinearMap.ker (green40_blockMap r k)) := by
  change ((LinearMap.ker (green40_blockMap r k) : Submodule (ZMod 2) (𝔽₂ (r * (2 ^ k - 1)))) :
    Set (𝔽₂ (r * (2 ^ k - 1)))) + hammingBall (r * (2 ^ k - 1)) r = Set.univ
  ext x
  simp only [Set.mem_univ, iff_true]
  have hcov : ∀ a : Fin r, ∃ v e : 𝔽₂ (2 ^ k - 1),
      green40_hammingMap k v = 0 ∧
      v + e = (fun j => x (finProdFinEquiv (a, j))) ∧
      hammingNorm e ≤ 1 :=
    fun a => green40_hamming_cover k (fun j => x (finProdFinEquiv (a, j)))
  choose v_blk e_blk hv_blk hve_blk he_blk using hcov
  let v : 𝔽₂ (r * (2 ^ k - 1)) :=
    fun idx => v_blk (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  let e : 𝔽₂ (r * (2 ^ k - 1)) :=
    fun idx => e_blk (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  refine ⟨v, ?_, e, ?_, ?_⟩
  · change green40_blockMap r k v = 0
    funext a
    change green40_hammingMap k (fun j => v (finProdFinEquiv (a, j))) = 0
    have hfun : (fun j : Fin (2 ^ k - 1) => v (finProdFinEquiv (a, j))) = v_blk a := by
      funext j
      simp only [v, finProdFinEquiv.symm_apply_apply]
    rw [hfun, hv_blk a]
  · change hammingNorm e ≤ r
    have hnorm : hammingNorm e = ∑ a : Fin r, hammingNorm (e_blk a) := by
      change (Finset.univ.filter fun idx : Fin (r * (2 ^ k - 1)) => e idx ≠ 0).card =
        ∑ a : Fin r, (Finset.univ.filter fun j : Fin (2 ^ k - 1) => e_blk a j ≠ 0).card
      rw [Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [e, finProdFinEquiv.symm_apply_apply]
    rw [hnorm]
    calc
      ∑ a : Fin r, hammingNorm (e_blk a) ≤ ∑ _a : Fin r, 1 :=
        Finset.sum_le_sum fun a _ => he_blk a
      _ = r := by simp
  · funext idx
    change v idx + e idx = x idx
    have hidx : finProdFinEquiv (finProdFinEquiv.symm idx) = idx :=
      finProdFinEquiv.apply_symm_apply idx
    have hpt := congrFun (hve_blk (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
    simpa only [v, e, Pi.add_apply, hidx] using hpt

private lemma green40_card_hammingBall_le (n r : ℕ) :
    Nat.card (hammingBall n r) ≤ ∑ j ∈ Finset.range (r + 1), n.choose j := by
  have hcard : Nat.card (hammingBall n r) =
      (Finset.univ.filter fun x : 𝔽₂ n => hammingNorm x ≤ r).card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    rfl
  rw [hcard]
  let supp : 𝔽₂ n → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i ≠ 0
  let target : Finset (Finset (Fin n)) :=
    (Finset.range (r + 1)).biUnion fun j => (Finset.univ : Finset (Fin n)).powersetCard j
  have hinj : Set.InjOn supp (Finset.univ.filter fun x : 𝔽₂ n => hammingNorm x ≤ r) := by
    intro x _ y _ hxy
    funext i
    apply green40_zmod2_eq_of_ne_zero_iff
    have hi := Finset.ext_iff.mp hxy i
    simpa [supp] using hi
  have hmaps : ∀ x ∈ (Finset.univ.filter fun x : 𝔽₂ n => hammingNorm x ≤ r), supp x ∈ target := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    refine ⟨hammingNorm x, Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2), ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, rfl⟩
  calc
    (Finset.univ.filter fun x : 𝔽₂ n => hammingNorm x ≤ r).card
      ≤ target.card := Finset.card_le_card_of_injOn supp hmaps hinj
    _ ≤ ∑ j ∈ Finset.range (r + 1), ((Finset.univ : Finset (Fin n)).powersetCard j).card :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), n.choose j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_powersetCard, Finset.card_fin]

private lemma green40_ennreal_div_le_div {a b c d : ℝ≥0∞}
    (hb0 : b ≠ 0) (hbtop : b ≠ ⊤) (hd0 : d ≠ 0) (hdtop : d ≠ ⊤)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [ENNReal.div_le_iff hb0 hbtop]
  have h1 : c / d * b = c * b / d := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
  rw [h1, ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdtop)]
  exact h

private lemma green40_minDensity_block_le (r k : ℕ) :
    minDensity (r * (2 ^ k - 1)) r ≤
      ((∑ j ∈ Finset.range (r + 1), (r * (2 ^ k - 1)).choose j : ℕ) : ℝ≥0∞) /
        ((2 ^ k : ℝ≥0∞) ^ r) := by
  set V := LinearMap.ker (green40_blockMap r k)
  have hcov := green40_ker_blockMap_covering r k
  have hcardV := green40_ker_blockMap_card r k
  have hV_pos : 0 < Nat.card V := by
    by_contra h0
    have h0' : Nat.card V = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hcardV
    exact absurd hcardV.symm (pow_ne_zero _ (by decide))
  have hV_ne0 : (Nat.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hV_pos)
  have hV_netop : (Nat.card V : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hden : (2 ^ (r * (2 ^ k - 1)) : ℝ≥0∞) =
      (Nat.card V : ℝ≥0∞) * ((2 ^ k : ℝ≥0∞) ^ r) := by
    have hcast : ((Nat.card V * (2 ^ k) ^ r : ℕ) : ℝ≥0∞) =
        ((2 ^ (r * (2 ^ k - 1)) : ℕ) : ℝ≥0∞) := congrArg Nat.cast hcardV
    push_cast at hcast
    exact hcast.symm
  calc
    minDensity (r * (2 ^ k - 1)) r
      ≤ (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall (r * (2 ^ k - 1)) r) : ℝ≥0∞) /
          (2 ^ (r * (2 ^ k - 1)) : ℝ≥0∞) := by
        change (⨅ (W : Submodule (ZMod 2) (𝔽₂ (r * (2 ^ k - 1))))
          (_ : IsCoveringSubspace (r * (2 ^ k - 1)) r W),
          (Nat.card W : ℝ≥0∞) * (Nat.card (hammingBall (r * (2 ^ k - 1)) r) : ℝ≥0∞) /
            (2 ^ (r * (2 ^ k - 1)) : ℝ≥0∞)) ≤ _
        exact iInf₂_le V hcov
    _ = (Nat.card (hammingBall (r * (2 ^ k - 1)) r) : ℝ≥0∞) / ((2 ^ k : ℝ≥0∞) ^ r) := by
        rw [hden, ENNReal.mul_div_mul_left _ _ hV_ne0 hV_netop]
    _ ≤ ((∑ j ∈ Finset.range (r + 1), (r * (2 ^ k - 1)).choose j : ℕ) : ℝ≥0∞) /
          ((2 ^ k : ℝ≥0∞) ^ r) := by
        gcongr
        exact_mod_cast green40_card_hammingBall_le (r * (2 ^ k - 1)) r

private lemma green40_choose_sum_div_le (r k : ℕ) (hr : 1 ≤ r) :
    ((∑ j ∈ Finset.range (r + 1), (r * (2 ^ k - 1)).choose j : ℕ) : ℝ≥0∞) /
        ((2 ^ k : ℝ≥0∞) ^ r) ≤
      (r ^ r : ℝ≥0∞) / (r.factorial : ℝ≥0∞) +
        ((r ^ (r + 1) : ℕ) : ℝ≥0∞) / (2 ^ k : ℝ≥0∞) := by
  set n := r * (2 ^ k - 1)
  have hn : n ≤ r * 2 ^ k := Nat.mul_le_mul_left r (Nat.sub_le _ _)
  have h2k0 : (2 ^ k : ℝ≥0∞) ≠ 0 := pow_ne_zero k (by norm_num)
  have h2ktop : (2 ^ k : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hpow0 : ((2 ^ k : ℝ≥0∞) ^ r) ≠ 0 := pow_ne_zero r h2k0
  have hpowtop : ((2 ^ k : ℝ≥0∞) ^ r) ≠ ⊤ := ENNReal.pow_ne_top h2ktop
  have hfac0 : (r.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfactop : (r.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htop_nat : n.choose r * r.factorial ≤ r ^ r * (2 ^ k) ^ r := by
    calc
      n.choose r * r.factorial = r.factorial * n.choose r := Nat.mul_comm _ _
      _ = n.descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose n r).symm
      _ ≤ n ^ r := Nat.descFactorial_le_pow n r
      _ ≤ (r * 2 ^ k) ^ r := Nat.pow_le_pow_left hn r
      _ = r ^ r * (2 ^ k) ^ r := Nat.mul_pow r (2 ^ k) r
  have htop : (n.choose r : ℝ≥0∞) / ((2 ^ k : ℝ≥0∞) ^ r) ≤
      (r ^ r : ℝ≥0∞) / (r.factorial : ℝ≥0∞) := by
    refine green40_ennreal_div_le_div hpow0 hpowtop hfac0 hfactop ?_
    have hcast : ((n.choose r * r.factorial : ℕ) : ℝ≥0∞) ≤
        ((r ^ r * (2 ^ k) ^ r : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr htop_nat
    push_cast at hcast
    exact hcast
  have hlow_term : ∀ j ∈ Finset.range r, n.choose j ≤ r ^ r * (2 ^ k) ^ (r - 1) := by
    intro j hj
    have hjlt : j < r := Finset.mem_range.mp hj
    have hpow_r : r ^ j ≤ r ^ r := Nat.pow_le_pow_right hr (Nat.le_of_lt hjlt)
    have hpow_2k : (2 ^ k) ^ j ≤ (2 ^ k) ^ (r - 1) :=
      Nat.pow_le_pow_right (Nat.one_le_pow k 2 (by decide)) (Nat.le_sub_one_of_lt hjlt)
    calc
      n.choose j ≤ j.factorial * n.choose j := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
      _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
      _ ≤ n ^ j := Nat.descFactorial_le_pow n j
      _ ≤ (r * 2 ^ k) ^ j := Nat.pow_le_pow_left hn j
      _ = r ^ j * (2 ^ k) ^ j := Nat.mul_pow r (2 ^ k) j
      _ ≤ r ^ r * (2 ^ k) ^ (r - 1) := Nat.mul_le_mul hpow_r hpow_2k
  have hlow_nat : (∑ j ∈ Finset.range r, n.choose j) * 2 ^ k ≤ r ^ (r + 1) * (2 ^ k) ^ r := by
    have hsum : ∑ j ∈ Finset.range r, n.choose j ≤ r * (r ^ r * (2 ^ k) ^ (r - 1)) := by
      calc
        ∑ j ∈ Finset.range r, n.choose j ≤ ∑ _j ∈ Finset.range r, r ^ r * (2 ^ k) ^ (r - 1) :=
          Finset.sum_le_sum hlow_term
        _ = r * (r ^ r * (2 ^ k) ^ (r - 1)) := by simp
    have hpow_split : (2 ^ k) ^ (r - 1) * 2 ^ k = (2 ^ k) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    calc
      (∑ j ∈ Finset.range r, n.choose j) * 2 ^ k
        ≤ r * (r ^ r * (2 ^ k) ^ (r - 1)) * 2 ^ k := Nat.mul_le_mul_right _ hsum
      _ = (r * r ^ r) * ((2 ^ k) ^ (r - 1) * 2 ^ k) := by ring
      _ = r ^ (r + 1) * (2 ^ k) ^ r := by rw [hpow_split, pow_succ']
  have hlow : ((∑ j ∈ Finset.range r, n.choose j : ℕ) : ℝ≥0∞) / ((2 ^ k : ℝ≥0∞) ^ r) ≤
      ((r ^ (r + 1) : ℕ) : ℝ≥0∞) / (2 ^ k : ℝ≥0∞) := by
    refine green40_ennreal_div_le_div hpow0 hpowtop h2k0 h2ktop ?_
    have hcast : (((∑ j ∈ Finset.range r, n.choose j) * 2 ^ k : ℕ) : ℝ≥0∞) ≤
        ((r ^ (r + 1) * (2 ^ k) ^ r : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hlow_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  rw [Finset.sum_range_succ, Nat.cast_add, ENNReal.add_div, add_comm]
  exact add_le_add htop hlow

theorem green_40.upper_bound (r : ℕ) : f r ≤ (r ^ r : ℝ≥0∞) / (r.factorial : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hrhs : ((0 : ℕ) ^ (0 : ℕ) : ℝ≥0∞) / ((0 : ℕ).factorial : ℝ≥0∞) = 1 := by simp
    rw [hrhs]
    change liminf (fun n ↦ minDensity n 0) atTop ≤ 1
    exact Filter.liminf_le_of_frequently_le'
      (Filter.Eventually.of_forall green40_minDensity_zero_le).frequently
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    change liminf (fun n ↦ minDensity n r) atTop ≤
      (r ^ r : ℝ≥0∞) / (r.factorial : ℝ≥0∞) + (ε : ℝ≥0∞)
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun N => ?_)
    obtain ⟨M, hM⟩ := Archimedean.arch ((r ^ (r + 1) : ℕ) : NNReal) hε
    set k := max N M
    refine ⟨r * (2 ^ k - 1), ?_, ?_⟩
    · have hk : k ≤ 2 ^ k - 1 := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
      calc
        N ≤ k := le_max_left N M
        _ ≤ 2 ^ k - 1 := hk
        _ = 1 * (2 ^ k - 1) := (Nat.one_mul _).symm
        _ ≤ r * (2 ^ k - 1) := Nat.mul_le_mul_right _ hr
    · have htail : ((r ^ (r + 1) : ℕ) : ℝ≥0∞) / (2 ^ k : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
        have hM_nnreal : ((r ^ (r + 1) : ℕ) : NNReal) ≤ (M : NNReal) * ε := by
          simpa only [nsmul_eq_mul] using hM
        have hM_enn : ((r ^ (r + 1) : ℕ) : ℝ≥0∞) ≤ (M : ℝ≥0∞) * (ε : ℝ≥0∞) := by
          exact_mod_cast hM_nnreal
        have hMk : (M : ℝ≥0∞) ≤ (2 ^ k : ℝ≥0∞) := by
          have hMk_nat : M ≤ 2 ^ k :=
            (le_max_right N M).trans (Nat.le_of_lt Nat.lt_two_pow_self)
          exact_mod_cast hMk_nat
        have h2k0 : (2 ^ k : ℝ≥0∞) ≠ 0 := pow_ne_zero k (by norm_num)
        have h2ktop : (2 ^ k : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
        rw [ENNReal.div_le_iff h2k0 h2ktop]
        calc
          ((r ^ (r + 1) : ℕ) : ℝ≥0∞) ≤ (M : ℝ≥0∞) * (ε : ℝ≥0∞) := hM_enn
          _ ≤ (2 ^ k : ℝ≥0∞) * (ε : ℝ≥0∞) := by gcongr
          _ = (ε : ℝ≥0∞) * (2 ^ k : ℝ≥0∞) := mul_comm _ _
      exact (green40_minDensity_block_le r k).trans
        ((green40_choose_sum_div_le r k hr).trans (add_le_add le_rfl htail))

end OpenProofs.Green40
