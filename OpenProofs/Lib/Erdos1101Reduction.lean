import Mathlib.Order.KonigLemma
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import FormalConjectures.ErdosProblems.«1101»
import OpenProofs.Lib.Erdos1101Blocks
import Mathlib.Analysis.SpecificLimits.Basic

/-! A compatible infinite choice from finite levels yields the required gaps. -/

namespace OpenProofs.Lib.Erdos1101

def restrictPrefix {C : ℕ → Type*} {i j : ℕ} (h : i ≤ j)
    (s : (k : Fin j) → C k) (k : Fin i) : C k :=
  s (k.castLE h)

/-- Consistent, nonempty finite levels determine one infinite choice of blocks. -/
theorem goodInfiniteChoice {C : ℕ → Type*} [∀ k, Finite (C k)]
    (good : (n : ℕ) → ((k : Fin n) → C k) → Prop)
    (existsGood : ∀ n, ∃ s, good n s)
    (restrictGood : ∀ {i j} (h : i ≤ j) s, good j s → good i (restrictPrefix h s)) :
    ∃ s : (k : ℕ) → C k, ∀ n, good n (fun k => s k) := by
  let Level (n : ℕ) := {s : (k : Fin n) → C k // good n s}
  let (n : ℕ) : Finite (Level n) := inferInstanceAs (Finite (Subtype _))
  let (n : ℕ) : Nonempty (Level n) := (existsGood n).elim fun s hs => ⟨⟨s, hs⟩⟩
  let proj {i j : ℕ} (h : i ≤ j) (s : Level j) : Level i :=
    ⟨restrictPrefix h s.1, restrictGood h s.1 s.2⟩
  obtain ⟨s, hs⟩ := exists_seq_forall_proj_of_forall_finite (α := Level) (@proj)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ => Set.toFinite _)
  refine ⟨fun k => (s (k+1)).1 ⟨k, Nat.lt_succ_self k⟩, fun n => ?_⟩
  have h : (fun k : Fin n => (s (k+1)).1 ⟨k, Nat.lt_succ_self k⟩) = (s n).1 := by
    funext k
    have hle : k.val + 1 ≤ n := k.isLt
    exact (congrArg (fun t : Level (k.val+1) => t.1 ⟨k, Nat.lt_succ_self k⟩) (hs hle)).symm
  exact h ▸ (s n).2

end OpenProofs.Lib.Erdos1101

/- Finite levels and the passage to the gap bound at each integer scale. -/

namespace OpenProofs.Lib.Erdos1101

open Finset Filter

def threshold (R : ℕ) := Nat.findGreatest (fun k => mass k + k ≤ R) R

theorem threshold_fits (R : ℕ) : mass (threshold R) + threshold R ≤ R :=
  Nat.findGreatest_spec (P := fun k => mass k+k ≤ R) (m := 0) (Nat.zero_le R) (by simp [mass])

theorem threshold_max {k R : ℕ} (h : mass k + k ≤ R) : k ≤ threshold R :=
  Nat.le_findGreatest (by omega) h

theorem threshold_next (R : ℕ) : R ≤ mass (threshold R) + threshold R + weight (threshold R) := by
  have h : ¬ mass (threshold R+1) + (threshold R+1) ≤ R := fun hh => by
    have := threshold_max hh
    omega
  rw [mass_succ] at h
  omega

theorem threshold_grows : Tendsto threshold atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (mass k+k)] with R hR
  exact threshold_max hR

theorem threshold_le_t (s : (d : ℕ) → Slot d) {R x : ℕ} (h : 2^R ≤ x) :
    threshold R ≤ _root_.Erdos1101.t (chosen s) x := by
  apply le_csSup
  · refine ⟨x, fun k hk => ?_⟩
    have hmass : k ≤ mass k := by
      calc
        k = ∑ _i ∈ range k, 1 := by simp
        _ ≤ _ := sum_le_sum fun i _ => by unfold weight; omega
    exact (Nat.lt_two_pow_self (n := k)).le.trans ((Nat.pow_le_pow_right (by decide) hmass).trans
      ((chosen_products s k).1.trans hk))
  · exact (chosen_products s _).2.trans ((Nat.pow_le_pow_right (by decide) (threshold_fits R)).trans h)

abbrev Prefix (n : ℕ) := (i : Fin n) → Slot i

noncomputable def extend {n : ℕ} (v : Prefix n) (d : ℕ) : Slot d :=
  if h : d < n then v ⟨d,h⟩ else Classical.choice (slot_nonempty d)

def goodScale (q R : ℕ) (v : Prefix (R+2)) : Prop :=
  ∀ m < 2^(R+1), ∃ a : ℕ, m < a ∧ a < 2^(R+2) ∧
    (∀ d : Fin (R+2), ∀ p ∈ (v d).1, ¬ p ∣ a) ∧
    (a-m : ℝ) * (∏ i ∈ range (blockStart (R+2)), (1-1/(chosen (extend v) i : ℝ))) <
      (1+1/((q:ℝ)+1)) * threshold R

def viableLevels : Prop :=
  ∃ cutoff : ℕ → ℕ, ∀ n, ∃ v : Prefix n, ∀ q R, cutoff q ≤ R →
    ∀ h : R+2 ≤ n, goodScale q R (restrictPrefix h v)

theorem scales_exist (h : viableLevels) :
    ∃ s : (d : ℕ) → Slot d, ∀ q, ∀ᶠ R in atTop,
      goodScale q R (fun k => s k) := by
  obtain ⟨cut, hn⟩ := h
  let good (n : ℕ) (v : Prefix n) := ∀ q R, cut q ≤ R →
    ∀ h : R+2 ≤ n, goodScale q R (restrictPrefix h v)
  obtain ⟨s, hs⟩ := goodInfiniteChoice (C := Slot) good hn (by
    intro i j hij v hv q R hR hi
    exact hv q R hR (hi.trans hij))
  refine ⟨s, fun q => ?_⟩
  filter_upwards [eventually_ge_atTop (cut q)] with R hR
  exact hs (R+2) q R hR le_rfl

private theorem chosen_extends {N : ℕ} (s : (d : ℕ) → Slot d) {i : ℕ} (hi : i < blockStart N) :
    chosen (extend (n := N) (fun k => s k)) i = chosen s i := by
  have h : blockIndex i < N := by
    by_contra! hx
    exact hi.not_ge ((start_increasing.monotone hx).trans (index_lower i))
  simp only [chosen, extend, dif_pos h]

theorem gap_of_scales (s : (d : ℕ) → Slot d)
    (hs : ∀ q, ∀ᶠ R in atTop, goodScale q R (fun k => s k)) :
    _root_.Erdos1101.IsGood (chosen s) := by
  refine ⟨chosen_strict s, chosen_coprime s, (reciprocal_bounds s).1, ?_⟩
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC⟩ := eventually_atTop.mp (hs q)
  filter_upwards [eventually_ge_atTop (2^C)] with x hx
  let R := Nat.log 2 x
  have hc : C ≤ R := Nat.le_log_of_pow_le (by decide) hx
  have hxp : 0 < x := (pow_pos (by decide) C).trans_le hx
  have hpow : 2^R ≤ x := Nat.pow_log_le_self _ hxp.ne'
  intro k hk
  let m := _root_.Erdos1101.A (chosen s) k
  have hm : m < 2^(R+1) := hk.trans (Nat.lt_pow_succ_log_self (by decide) x)
  obtain ⟨a, hma, ha, hv, hbound⟩ := hC R hc m hm
  have hfree : a ∈ _root_.Erdos1101.ASet (chosen s) := by
    intro i hdiv
    have hlow := (chosen_info s i).1.1
    have hle := Nat.le_of_dvd (by omega : 0 < a) hdiv
    have hi : blockIndex i < R+2 := by
      by_contra! hn
      have hw : R+2 ≤ weight i := by unfold weight; omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
      omega
    exact hv ⟨blockIndex i, hi⟩ (chosen s i) (orderEmbOfFin_mem _ _ _) hdiv
  have hnext : _root_.Erdos1101.A (chosen s) (k+1) ≤ a := by
    by_contra! h
    exact hma.not_ge (Nat.le_nth_of_lt_nth_succ h hfree)
  let P := density s
  let F := range (blockStart (R+2))
  let pr := ∏ i ∈ F, (1-1/(chosen s i : ℝ))
  have hprefix : (∏ i ∈ range (blockStart (R+2)), (1-1/(chosen
      (extend (n := R+2) (fun j => s j)) i : ℝ))) = pr :=
    prod_congr rfl fun i hi => by rw [chosen_extends s (mem_range.mp hi)]
  rw [hprefix] at hbound
  have hp0 : 0 < P := lt_of_lt_of_le (by norm_num) (density_bounds s).2.1
  have hp := (density_bounds s).2.2 F
  change P ≤ pr at hp
  have ht : (threshold R : ℝ) ≤ (_root_.Erdos1101.t (chosen s) x : ℝ) := by
    exact_mod_cast threshold_le_t s hpow
  have hscale : (1+1/((q:ℝ)+1)) * threshold R ≤ (1+ε) * (_root_.Erdos1101.t (chosen s) x : ℝ) := by
    gcongr
  change (_root_.Erdos1101.A (chosen s) (k+1) : ℝ) - m < (1+ε) * _ * P⁻¹
  rw [← div_eq_mul_inv, lt_div_iff₀ hp0]
  calc
    _ ≤ ((a:ℝ)-m)*P := by gcongr
    _ ≤ ((a:ℝ)-m)*pr := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (by exact_mod_cast hma.le))
    _ < _ := hbound.trans_le hscale

theorem two_pow_mem (s : (d : ℕ) → Slot d) (k : ℕ) :
    2^k ∈ _root_.Erdos1101.ASet (chosen s) := by
  intro i h
  have hp := chosen_info s i
  have hle := Nat.le_of_dvd (by decide : 0 < 2) (hp.2.dvd_of_dvd_pow h)
  have hw : 2 ≤ weight i := by unfold weight; omega
  have hl := (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans hp.1.1
  omega

theorem infinite_chosen_aset (s : (d : ℕ) → Slot d) : (_root_.Erdos1101.ASet (chosen s)).Infinite := by
  have h : Function.Injective (fun k : ℕ => (2:ℕ)^k) :=
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  apply (Set.infinite_range_of_injective h).mono
  rintro _ ⟨k,rfl⟩
  exact two_pow_mem s k

theorem target_of_viable (h : viableLevels) :
    type_of% @_root_.Erdos1101.erdos_1101.parts.ii := by
  obtain ⟨s, hs⟩ := scales_exist h
  exact ⟨chosen s, gap_of_scales s hs, chosen_subexponential s⟩

end OpenProofs.Lib.Erdos1101

/- A summable bound on failed intervals at one scale gives a compatible choice at every scale. -/

namespace OpenProofs.Lib.Erdos1101

open Finset Filter

noncomputable instance (n : ℕ) : Fintype (Prefix n) := Fintype.ofFinite _

instance (n : ℕ) : Nonempty (Prefix n) := ⟨fun i => Classical.choice (slot_nonempty i)⟩

noncomputable def failed (n q R : ℕ) : Finset (Prefix n) := by
  classical
  exact if h : R+2 ≤ n then univ.filter (fun v => ¬ goodScale q R (restrictPrefix h v)) else ∅

def localDecay : Prop :=
  ∀ q, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ R in atTop, ∀ n,
    ((failed n q R).card : ℝ) ≤ Fintype.card (Prefix n) * ρ^R

theorem viable_of_decay (H : localDecay) : viableLevels := by
  classical
  choose ρ h0 h1 hR using H
  let budget (q : ℕ) := (1/4 : ℝ) * (1/2 : ℝ)^q
  have budgets : HasSum budget (1/2) := by
    have hb := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (1/4)
    norm_num only [show (1/4 : ℝ)*(1-1/2)⁻¹ = 1/2 by norm_num] at hb
    exact hb
  have hcut (q : ℕ) : ∃ k, q ≤ k ∧ (ρ q)^k / (1-ρ q) ≤ budget q ∧
      ∀ R ≥ k, ∀ n, ((failed n q R).card : ℝ) ≤ Fintype.card (Prefix n) * (ρ q)^R := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (h0 q) (h1 q)).div_const (1-ρ q)
    have hz : 0/(1-ρ q) < budget q := by simp [budget]
    obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.eventually_lt_const hz)
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hR q)
    refine ⟨max q (max k j), le_max_left .., (hk _ (by omega)).le, fun R h => hj R (by omega)⟩
  choose cut hq htail hh using hcut
  refine ⟨cut, fun n => ?_⟩
  let U (q : ℕ) := (range n).biUnion fun j => failed n q (cut q+j)
  let E := (range n).biUnion U
  let C : ℝ := Fintype.card (Prefix n)
  have hc : 0 < C := by dsimp [C]; exact_mod_cast Fintype.card_pos
  have hU (q : ℕ) : ((U q).card : ℝ) ≤ C*budget q := by
    calc
      _ ≤ ∑ j ∈ range n, ((failed n q (cut q+j)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range n) (t := fun j => failed n q (cut q+j)))
      _ ≤ ∑ j ∈ range n, C*(ρ q)^(cut q+j) := sum_le_sum fun j _ => hh q _ (by omega) _
      _ = (C*(ρ q)^(cut q)) * ∑ j ∈ range n, (ρ q)^j := by
        rw [mul_sum]; apply sum_congr rfl
        intro j _; rw [pow_add]; ring
      _ ≤ (C*(ρ q)^(cut q)) * (1-ρ q)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc.le (pow_nonneg (h0 q) _))
        have hs := hasSum_geometric_of_lt_one (h0 q) (h1 q)
        exact hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun j _ => pow_nonneg (h0 q) j)
      _ ≤ _ := by rw [mul_assoc, ← div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (htail q) hc.le
  have hE : ((E.card : ℕ) : ℝ) ≤ C*(1/2) := by
    calc
      _ ≤ ∑ q ∈ range n, ((U q).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := range n) (t := U))
      _ ≤ ∑ q ∈ range n, C*budget q := sum_le_sum fun q _ => hU q
      _ = C * ∑ q ∈ range n, budget q := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (budgets.tsum_eq ▸ budgets.summable.sum_le_tsum _
        (fun q _ => by dsimp [budget]; positivity)) hc.le
  have hnot : E ≠ univ := by
    intro h
    rw [h, card_univ] at hE
    change C ≤ C*(1/2) at hE
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v ∉ E := by
    by_contra! hall
    exact hnot (eq_univ_of_forall hall)
  refine ⟨v, fun q R hR hn => ?_⟩
  by_contra hbad
  apply hv
  apply mem_biUnion.mpr
  refine ⟨q, mem_range.mpr (by have := hq q; omega), mem_biUnion.mpr ?_⟩
  refine ⟨R-cut q, mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le hR]
  simpa [failed, hn] using hbad

end OpenProofs.Lib.Erdos1101
