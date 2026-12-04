import OpenProofs.Lib.Erdos1101Primes
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Asymptotics.Defs

/-! Prime selections in dyadic blocks, their density, growth, and generating product. -/

namespace OpenProofs.Lib.Erdos1101

open Finset

def blockStart (d : ℕ) : ℕ := ∑ j ∈ range d, (20 + j)

theorem start_succ (d : ℕ) : blockStart (d+1) = blockStart d + (20+d) :=
  sum_range_succ _ _

theorem start_double (d : ℕ) : 2 * blockStart d = d * (d + 39) := by
  induction d with
  | zero => simp [blockStart]
  | succ d ih => rw [start_succ]; nlinarith

theorem start_increasing : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun d => by rw [start_succ]; omega

private theorem indexExists (i : ℕ) : ∃ d, i < blockStart (d+1) :=
  ⟨i, (Nat.lt_succ_self i).trans_le (start_increasing.id_le _)⟩

def blockIndex (i : ℕ) := Nat.find (indexExists i)

theorem index_upper (i : ℕ) : i < blockStart (blockIndex i + 1) :=
  Nat.find_spec (indexExists i)

theorem index_lower (i : ℕ) : blockStart (blockIndex i) ≤ i := by
  cases h : blockIndex i with
  | zero => simp [blockStart]
  | succ d =>
    exact le_of_not_gt (Nat.find_min (indexExists i) (show d < blockIndex i by omega))

theorem index_mono : Monotone blockIndex := fun _ _ hij =>
  Nat.find_min' _ (hij.trans_lt (index_upper _))

theorem index_at {d i : ℕ} (hlo : blockStart d ≤ i) (hhi : i < blockStart (d+1)) :
    blockIndex i = d := by
  apply le_antisymm (Nat.find_min' (indexExists i) hhi)
  by_contra! h
  exact (index_upper i).not_ge ((start_increasing.monotone h).trans hlo)

def weight (i : ℕ) := 20 + blockIndex i

def blockOffset (i : ℕ) : Fin (weight i) :=
  ⟨i - blockStart (blockIndex i), by
    have := index_upper i
    rw [start_succ] at this
    unfold weight
    omega⟩

theorem index_square_bounds (i : ℕ) :
    i < (weight i)^2 ∧ (blockIndex i)^2 ≤ 2*i := by
  have h1 := index_upper i
  rw [start_succ] at h1
  have h2 := index_lower i
  have h3 := start_double (blockIndex i)
  unfold weight
  constructor <;> nlinarith

def mass (k : ℕ) := ∑ i ∈ range k, weight i

theorem mass_succ (k : ℕ) : mass (k+1) = mass k + weight k := sum_range_succ _ _

theorem weight_mono : Monotone weight := fun _ _ h => Nat.add_le_add_left (index_mono h) _

theorem mass_le_last (k : ℕ) : mass k ≤ k * weight k := by
  calc
    _ ≤ ∑ _i ∈ range k, weight k := sum_le_sum fun i hi => weight_mono (mem_range.mp hi).le
    _ = _ := by simp

theorem mass_convex {j k : ℕ} (h : j ≤ k) : k * mass j ≤ j * mass k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hj ih =>
    rw [mass_succ]
    have hlast := (mass_le_last j).trans (Nat.mul_le_mul_left j (weight_mono hj))
    nlinarith

theorem mass_start (d : ℕ) : mass (blockStart d) = ∑ j ∈ range d, (20+j)^2 := by
  induction d with
  | zero => simp [blockStart, mass]
  | succ d ih =>
    rw [start_succ, mass, sum_range_add]
    change mass (blockStart d) + _ = _
    rw [ih, sum_range_succ]
    congr 1
    calc
      _ = ∑ _i ∈ range (20+d), (20+d) := by
        apply sum_congr rfl
        intro i hi
        unfold weight
        rw [index_at (d := d) (by omega) (by rw [start_succ]; have := mem_range.mp hi; omega)]
      _ = _ := by simp [pow_two]

theorem mass_exact (k : ℕ) :
    mass k = (∑ j ∈ range (blockIndex k), (20+j)^2) +
      (k - blockStart (blockIndex k)) * weight k := by
  let d := blockIndex k
  have hlo := index_lower k
  have hhi := index_upper k
  have hsplit : blockStart d + (k - blockStart d) = k := by dsimp [d]; omega
  calc
    _ = mass (blockStart d + (k - blockStart d)) := congrArg mass hsplit.symm
    _ = mass (blockStart d) + ∑ j ∈ range (k-blockStart d), weight (blockStart d+j) :=
      sum_range_add _ _ _
    _ = _ := by
      rw [mass_start]
      congr 1
      calc
        _ = ∑ _j ∈ range (k-blockStart d), weight k := by
          apply sum_congr rfl
          intro j hj
          have h := mem_range.mp hj
          change 20 + blockIndex _ = 20 + d
          rw [index_at (d := d) (by omega) (by change k < blockStart (d+1) at hhi; omega)]
        _ = _ := by simp [d]

def Slot (d : ℕ) := {s : Finset ℕ // s ∈ (primeBlock (20+d)).powersetCard (20+d)}

instance (d : ℕ) : Finite (Slot d) := Finite.of_fintype ↥((primeBlock (20+d)).powersetCard (20+d))

theorem slot_nonempty (d : ℕ) : Nonempty (Slot d) := by
  have h := (primeBlock_card (20+d) (by omega)).2
  exact (powersetCard_nonempty.mpr (by omega : 20+d ≤ (primeBlock (20+d)).card)).to_subtype

def chosen (s : (d : ℕ) → Slot d) (i : ℕ) : ℕ :=
  (s (blockIndex i)).1.orderEmbOfFin (mem_powersetCard.mp (s (blockIndex i)).2).2 (blockOffset i)

theorem chosen_block (s : (d : ℕ) → Slot d) (i : ℕ) :
    chosen s i ∈ primeBlock (weight i) :=
  (mem_powersetCard.mp (s (blockIndex i)).2).1 (orderEmbOfFin_mem _ _ _)

theorem chosen_info (s : (d : ℕ) → Slot d) (i : ℕ) :
    (2 ^ weight i ≤ chosen s i ∧ chosen s i < 2 ^ (weight i + 1)) ∧ (chosen s i).Prime :=
  (mem_filter.mp (chosen_block s i)).imp_left mem_Ico.mp

private theorem chosen_at (s : (d : ℕ) → Slot d) {i d : ℕ} (h : blockIndex i = d) :
    chosen s i = (s d).1.orderEmbOfFin (mem_powersetCard.mp (s d).2).2
      ⟨i-blockStart d, by subst d; exact (blockOffset i).isLt⟩ := by
  subst d
  rfl

theorem chosen_strict (s : (d : ℕ) → Slot d) : StrictMono (chosen s) := by
  intro i j hij
  rcases (index_mono hij.le).eq_or_lt with h | h
  · rw [chosen_at s h, chosen_at s (i := j) rfl]
    apply OrderEmbedding.strictMono
    change i - blockStart (blockIndex j) < j - blockStart (blockIndex j)
    have hl := index_lower i
    rw [h] at hl
    omega
  · exact (chosen_info s i).1.2.trans_le ((Nat.pow_le_pow_right (by decide)
      (show weight i + 1 ≤ weight j by unfold weight; omega)).trans (chosen_info s j).1.1)

theorem chosen_coprime (s : (d : ℕ) → Slot d) (i j : ℕ) (h : i ≠ j) :
    Nat.Coprime (chosen s i) (chosen s j) :=
  (Nat.coprime_primes (chosen_info s i).2 (chosen_info s j).2).mpr ((chosen_strict s).injective.ne h)

theorem chosen_products (s : (d : ℕ) → Slot d) (k : ℕ) :
    2 ^ mass k ≤ ∏ i ∈ range k, chosen s i ∧
      ∏ i ∈ range k, chosen s i ≤ 2 ^ (mass k + k) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass_succ, prod_range_succ, show mass k + weight k + (k+1) =
      (mass k+k)+(weight k+1) by omega, pow_add, pow_add]
    exact ⟨Nat.mul_le_mul ih.1 (chosen_info s k).1.1,
      Nat.mul_le_mul ih.2 (chosen_info s k).1.2.le⟩

end OpenProofs.Lib.Erdos1101

namespace OpenProofs.Lib.Erdos1101

open Finset Filter Asymptotics

noncomputable def tailBound (d : ℕ) : ℝ := 2 * (21+d) / 2^(20+d)

private theorem tail_step (d : ℕ) :
    tailBound d = ((20+d : ℕ) : ℝ) / 2^(20+d) + tailBound (d+1) := by
  simp only [tailBound, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    show 20 + (d+1) = (20+d)+1 by omega, pow_succ (2 : ℝ) (20+d)]
  field_simp
  ring

theorem reciprocal_prefix (s : (d : ℕ) → Slot d) (d : ℕ) :
    (∑ i ∈ range (blockStart d), 1 / (chosen s i : ℝ)) + tailBound d ≤ tailBound 0 := by
  induction d with
  | zero => simp [blockStart]
  | succ d ih =>
    rw [start_succ, sum_range_add]
    have h : (∑ i ∈ range (20+d), 1 / (chosen s (blockStart d + i) : ℝ)) ≤
        ((20+d : ℕ) : ℝ) / 2^(20+d) := by
      calc
        _ ≤ ∑ _i ∈ range (20+d), (1:ℝ) / 2^(20+d) := by
          apply sum_le_sum
          intro i hi
          apply one_div_le_one_div_of_le (by positivity)
          have hmem := (chosen_info s (blockStart d+i)).1.1
          have hdi := index_at (d := d) (i := blockStart d+i) (by omega)
            (by rw [start_succ]; have := mem_range.mp hi; omega)
          simpa [weight, hdi] using (show ((2 ^ weight (blockStart d+i) : ℕ) : ℝ) ≤ _ by
            exact_mod_cast hmem)
        _ = _ := by simp [div_eq_mul_inv]
    linarith [tail_step d]

theorem reciprocal_bounds (s : (d : ℕ) → Slot d) :
    Summable (fun i => 1 / (chosen s i : ℝ)) ∧
      (∑' i, 1 / (chosen s i : ℝ)) ≤ 42/1048576 := by
  have hpos (i : ℕ) : 0 ≤ 1 / (chosen s i : ℝ) := by positivity
  have h (n : ℕ) : (∑ i ∈ range n, 1 / (chosen s i : ℝ)) ≤ 42/1048576 := by
    have h1 := reciprocal_prefix s n
    have h2 := sum_le_sum_of_subset_of_nonneg (f := fun i => 1 / (chosen s i : ℝ))
      (range_mono (start_increasing.id_le n)) (fun i _ _ => hpos i)
    have h3 : 0 ≤ tailBound n := by unfold tailBound; positivity
    exact h2.trans ((le_add_of_nonneg_right h3).trans (h1.trans (by norm_num [tailBound])))
  exact ⟨summable_of_sum_range_le hpos h, Real.tsum_le_of_sum_range_le hpos h⟩

noncomputable def density (s : (d : ℕ) → Slot d) : ℝ :=
  ∏' i, (1 - 1 / (chosen s i : ℝ))

theorem density_bounds (s : (d : ℕ) → Slot d) :
    HasProd (fun i => 1 - 1 / (chosen s i : ℝ)) (density s) ∧
      1/2 ≤ density s ∧ ∀ F : Finset ℕ,
        density s ≤ ∏ i ∈ F, (1 - 1 / (chosen s i : ℝ)) := by
  let a (i : ℕ) := 1 / (chosen s i : ℝ)
  let P (F : Finset ℕ) := ∏ i ∈ F, (1-a i)
  have h0 (i : ℕ) : 0 ≤ a i := by dsimp [a]; positivity
  have h1 (i : ℕ) : a i ≤ 1 := by
    have hc : 1 ≤ (chosen s i : ℝ) := by exact_mod_cast (chosen_info s i).2.one_lt.le
    exact (div_le_one (by linarith : 0 < (chosen s i : ℝ))).mpr hc
  have hP : Antitone P := fun _ _ h => prod_le_prod_of_subset_of_le_one h
    (fun i _ => sub_nonneg.mpr (h1 i)) (fun i _ _ => sub_le_self _ (h0 i))
  have hlin (F : Finset ℕ) : 1 - ∑ i ∈ F, a i ≤ P F := by
    induction F using Finset.induction_on with
    | empty => simp [P]
    | @insert i F hi ih =>
      rw [sum_insert hi]
      change _ ≤ ∏ j ∈ insert i F, (1-a j)
      rw [prod_insert hi]
      change _ ≤ (1-a i)*P F
      have hsum : 0 ≤ ∑ j ∈ F, a j := sum_nonneg (fun j _ => h0 j)
      nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 i)),
        mul_nonneg (h0 i) hsum]
  have hhalf (F : Finset ℕ) : 1/2 ≤ P F := by
    have h := (reciprocal_bounds s).1.sum_le_tsum F (fun i _ => h0 i)
    change ∑ i ∈ F, a i ≤ ∑' i, a i at h
    have ht := (reciprocal_bounds s).2
    change (∑' i, a i) ≤ _ at ht
    linarith [hlin F]
  have hb : BddBelow (Set.range P) := ⟨1/2, fun _ ⟨F, hF⟩ => hF ▸ hhalf F⟩
  have hp : HasProd (fun i => 1-a i) (⨅ F, P F) := tendsto_atTop_ciInf hP hb
  change HasProd (fun i => 1-a i) (∏' i, (1-a i)) ∧ 1/2 ≤ ∏' i, (1-a i) ∧
    ∀ F, (∏' i, (1-a i)) ≤ P F
  rw [hp.tprod_eq]
  exact ⟨hp, le_ciInf hhalf, ciInf_le hb⟩

theorem chosen_subexponential (s : (d : ℕ) → Slot d) :
    (fun i => Real.log (chosen s i : ℝ)) =o[atTop] (fun i : ℕ => (i : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_ge (max (42/c) (8/c^2))
  filter_upwards [eventually_ge_atTop M] with i hi
  have hMi : (M : ℝ) ≤ i := by exact_mod_cast hi
  have hlarge := hM.trans hMi
  have ha := (div_le_iff₀ hc).mp ((le_max_left _ _).trans hlarge)
  have hb := (div_le_iff₀ (sq_pos_of_pos hc)).mp ((le_max_right _ _).trans hlarge)
  have hs : (blockIndex i : ℝ)^2 ≤ 2*(i : ℝ) := by exact_mod_cast (index_square_bounds i).2
  have hd : (blockIndex i : ℝ) ≤ c*i/2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) i)]
  have hlog : Real.log (chosen s i : ℝ) ≤ (weight i + 1 : ℕ) * Real.log 2 := by
    have hu := (chosen_info s i).2.pos
    have hh := (chosen_info s i).1.2.le
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (weight i + 1)) :=
        Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast hh)
      _ = _ := Real.log_pow _ _
  have hp : 1 ≤ (chosen s i : ℝ) := by exact_mod_cast (chosen_info s i).2.one_lt.le
  rw [Real.norm_of_nonneg (Real.log_nonneg hp), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (weight i + 1))
  simp only [weight, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_one] at hlog this
  linarith

end OpenProofs.Lib.Erdos1101

namespace OpenProofs.Lib.Erdos1101

open Finset

private theorem left_error (d : ℕ) :
    (∑ j ∈ range d, (20+(j:ℝ)) / 2^(d-j)) ≤ 20+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have heq : (∑ j ∈ range d, (20+(j:ℝ)) / 2^(d+1-j)) =
        (∑ j ∈ range d, (20+(j:ℝ)) / 2^(d-j))/2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show d+1-j = (d-j)+1 by omega, pow_succ, div_div]
    rw [heq, show d+1-d = 1 by omega]
    simp only [pow_one, Nat.cast_succ]
    linarith

private theorem right_error (C k : ℕ) :
    (∑ j ∈ range k, ((C:ℝ)+j)/2^j) + 2*((C:ℝ)+k+1)/2^k = 2*(C+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ, ← ih, Nat.cast_succ]
    ring

theorem main_exponent (M : ℕ) :
    (∑ j ∈ range (blockIndex M), (20+j)*(blockIndex M-j)) + mass M = M*weight M := by
  let d := blockIndex M
  rw [mass_exact, ← Nat.add_assoc, ← sum_add_distrib]
  have hs : (∑ j ∈ range d, ((20+j)*(d-j) + (20+j)^2)) = blockStart d*(20+d) := by
    rw [blockStart, sum_mul]
    apply sum_congr rfl
    intro j hj
    have he := Nat.sub_add_cancel (mem_range.mp hj).le
    nlinarith [congrArg (fun t : ℕ => (20+j)*t) he]
  change (∑ j ∈ range d, _) + (M-blockStart d)*(20+d) = M*(20+d)
  rw [hs, ← Nat.add_mul, Nat.add_sub_of_le (index_lower M)]

private theorem factor_error {C j : ℕ} (x : ℝ) (hx : 0 ≤ x) :
    (1 + x)^(C+j) ≤ Real.exp (((C+j : ℕ) : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _

/-- Evaluation of the dyadic generating function at the first unused block. -/
theorem dyadic_polynomial (M N : ℕ) (hN : blockIndex M ≤ N) :
    (∏ j ∈ range N, (1+(2:ℝ)^(weight M)/2^(20+j))^(20+j)) *
      2^(mass M) ≤ 2^(M*weight M) * Real.exp (3*(weight M : ℝ)+2) := by
  let d := blockIndex M
  let C := 20+d
  let K := N-d
  have hN' : N = d+K := by dsimp [K,d]; omega
  let L := ∑ j ∈ range d, (20+j)*(d-j)
  let a := ∑ j ∈ range d, (20+(j:ℝ))/2^(d-j)
  let v := ∑ j ∈ range K, ((C:ℝ)+j)/2^j
  have hsplit := main_exponent M
  change L + mass M = M*weight M at hsplit
  have ha : a ≤ (C:ℝ) := by simpa [C,a] using left_error d
  have hv : v ≤ 2*((C:ℝ)+1) := by
    have h := right_error C K
    dsimp [v]
    linarith [show 0 ≤ 2*((C:ℝ)+K+1)/2^K by positivity]
  have h1 : (∏ j ∈ range d, (1+(2:ℝ)^C/2^(20+j))^(20+j)) ≤ 2^L * Real.exp a := by
    change _ ≤ 2^(∑ j ∈ range d, _) * Real.exp (∑ j ∈ range d, _)
    rw [← prod_pow_eq_pow_sum, Real.exp_sum, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro j hj
    have hle := (mem_range.mp hj).le
    have he : C = (d-j)+(20+j) := by dsimp [C]; omega
    have hrat : (2:ℝ)^C/2^(20+j) = 2^(d-j) := by rw [he, pow_add]; field_simp
    rw [hrat, Nat.mul_comm (20+j) (d-j), pow_mul]
    have hfac : (1+(2:ℝ)^(d-j)) = 2^(d-j)*(1+(1:ℝ)/2^(d-j)) := by field_simp; ring
    rw [hfac, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := factor_error (C := 20) (j := j) (1 / 2^(d-j)) (by positivity)
    simpa [div_eq_mul_inv] using hh
  have h2 : (∏ j ∈ range K, (1+(2:ℝ)^C/2^(20+(d+j)))^(20+(d+j))) ≤ Real.exp v := by
    change _ ≤ Real.exp (∑ j ∈ range K, _)
    rw [Real.exp_sum]
    apply prod_le_prod (fun _ _ => by positivity)
    intro j _
    have he : 20+(d+j) = C+j := by dsimp [C]; omega
    rw [he, pow_add (2:ℝ) C j]
    have hrat : (2:ℝ)^C/(2^C*2^j) = 1/2^j := by field_simp
    rw [hrat]
    have hh := factor_error (C := C) (j := j) (1/2^j) (by positivity)
    simpa [div_eq_mul_inv] using hh
  change (∏ j ∈ range N, (1+(2:ℝ)^C/2^(20+j))^(20+j)) * _ ≤ _
  nth_rw 1 [hN']
  rw [prod_range_add]
  have hab := mul_le_mul h1 h2 (by positivity) (by positivity)
  calc
    _ ≤ (2^L * Real.exp a * Real.exp v) * 2^mass M :=
      mul_le_mul_of_nonneg_right hab (by positivity)
    _ = 2^(M*weight M) * Real.exp (a+v) := by rw [← hsplit, pow_add, Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      change a+v ≤ 3*(C:ℝ)+2
      linarith

end OpenProofs.Lib.Erdos1101
