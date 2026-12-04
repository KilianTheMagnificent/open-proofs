import FormalConjectures.ErdosProblems.«690»
import OpenProofs.Results.Erdos.P690_erdos_690_variants_hasDensity
import OpenProofs.Results.Erdos.P690_erdos_690

/-!
# `Erdos690.erdos_690.variants.cambie_not_unimodal`

Upstream: `Erdos690.erdos_690.variants.cambie_not_unimodal` (category research solved), `FormalConjectures/ErdosProblems/690.lean` line 86.
Proof idea: By `OpenProofs.Erdos690.erdos690_hasDensity_formula` and uniqueness of limits in `ℝ`,
every prime `p` satisfies `d p = (1 / p) * erdos690_prob (erdos690_primesLt p) (k - 1)`. Using a
non-recursive `List.foldl` dynamic program over the integer numerators
`N(F, r) = erdos690_prob F r * ∏ q ∈ F, q` (accelerated for `p = 1129` via a balanced binary tree
of truncated polynomial convolutions `erdos690_polyMul` over 9 chunks of at most 31 primes),
consecutive prime triples `p₁ < p₂ < p₃` yield a dip `d p₂ < d p₁` and `d p₂ < d p₃` whenever
`N(F₁, r - 1) < (p₂ - p₁ + 1) * N(F₁, r)` and `(p₃ - p₂ + 1) * N(F₂, r) < N(F₂, r - 1)`, refuting
`IsUnimodalOnPrimes d` via `OpenProofs.Erdos690.erdos690_not_unimodal_of_dip`. Certified primality
up to `37² = 1369` and five consecutive-prime triples — `(13, 17, 19)` for `k = 4`, `(23, 29, 31)`
for `k = 5`, `(53, 59, 61)` for `k = 6`, `(139, 149, 151)` for `k = 7, 8`, and `(1129, 1151, 1153)`
for `9 ≤ k ≤ 20` — cover the entire range `4 ≤ k ≤ 20`.
-/

open Filter
open Erdos690

namespace OpenProofs.Erdos690

private def erdos690_smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def erdos690_isPrimeSmall (n : ℕ) : Bool :=
  (n != 0) && (n != 1) && erdos690_smallPrimes.all (fun d => (d == n) || (n % d != 0))

private lemma erdos690_smallPrimes_prime : ∀ d ∈ erdos690_smallPrimes, d.Prime := by
  intro d hd
  simp [erdos690_smallPrimes] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma erdos690_prime_lt_37_mem {p : ℕ} (hp : p.Prime) (hlt : p < 37) :
    p ∈ erdos690_smallPrimes := by
  interval_cases p <;> first | decide | exact absurd hp (by decide)

private lemma erdos690_isPrimeSmall_iff {n : ℕ} (hn : n < 1369) :
    erdos690_isPrimeSmall n = true ↔ n.Prime := by
  simp only [erdos690_isPrimeSmall, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨hn0, hn1⟩, hdiv⟩
    by_contra hnp
    have hmp : n.minFac.Prime := Nat.minFac_prime hn1
    have hmd : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hlt37 : n.minFac < 37 := by nlinarith
    have hmem : n.minFac ∈ erdos690_smallPrimes := erdos690_prime_lt_37_mem hmp hlt37
    rcases hdiv n.minFac hmem with heq | hmod
    · exact hnp (heq ▸ hmp)
    · exact hmod (Nat.mod_eq_zero_of_dvd hmd)
  · intro hp
    have h2 : 2 ≤ n := hp.two_le
    refine ⟨⟨by omega, by omega⟩, fun d hd => ?_⟩
    have hdp : d.Prime := erdos690_smallPrimes_prime d hd
    by_cases hdn : d ∣ n
    · left
      rcases hp.eq_one_or_self_of_dvd d hdn with h1 | hself
      · exact absurd h1 hdp.ne_one
      · exact hself
    · right
      intro hmod
      exact hdn (Nat.dvd_of_mod_eq_zero hmod)

private def erdos690_primesBlock (p b : ℕ) : List ℕ :=
  ((List.range 32).map (fun r => 32 * b + r)).filter
    (fun n => decide (n < p) && erdos690_isPrimeSmall n)

private def erdos690_primesList (p : ℕ) : List ℕ :=
  (List.range (p / 32 + 1)).flatMap (erdos690_primesBlock p)

private lemma erdos690_nodup_flatMap {α β : Type*} {f : α → List β} :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) →
      (l.flatMap f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro hnd hfa hdisj
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    refine (hfa a (List.mem_cons.mpr (Or.inl rfl))).append
      (ih hnd.2 (fun b hb => hfa b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb)
          c (List.mem_cons_of_mem a hc) hbc)) ?_
    intro x hxa hxrest
    rw [List.mem_flatMap] at hxrest
    obtain ⟨b, hbrest, hxb⟩ := hxrest
    have hab : a ≠ b := fun h => hnd.1 (h ▸ hbrest)
    exact hdisj a (List.mem_cons.mpr (Or.inl rfl)) b (List.mem_cons_of_mem a hbrest) hab x hxa hxb

private lemma erdos690_primesBlock_nodup (p b : ℕ) : (erdos690_primesBlock p b).Nodup :=
  List.Nodup.filter _ (List.Nodup.map (fun r₁ r₂ h => by omega)
    (by simp [List.nodup_range]))

private lemma erdos690_primesList_nodup (p : ℕ) : (erdos690_primesList p).Nodup := by
  refine erdos690_nodup_flatMap (List.range (p / 32 + 1)) (by simp [List.nodup_range])
    (fun b _ => erdos690_primesBlock_nodup p b) ?_
  intro b₁ _ b₂ _ hne x hx₁ hx₂
  simp only [erdos690_primesBlock, List.mem_filter, List.mem_map, List.mem_range] at hx₁ hx₂
  obtain ⟨⟨r₁, hr₁, h1⟩, _⟩ := hx₁
  obtain ⟨⟨r₂, hr₂, h2⟩, _⟩ := hx₂
  omega

private lemma erdos690_primesList_mem_iff {p q : ℕ} (hp : p ≤ 1369) :
    q ∈ erdos690_primesList p ↔ q < p ∧ q.Prime := by
  simp only [erdos690_primesList, erdos690_primesBlock, List.mem_flatMap, List.mem_range,
    List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, _, ⟨r, _, rfl⟩, hqlt, hqp⟩
    exact ⟨hqlt, (erdos690_isPrimeSmall_iff (by omega)).mp hqp⟩
  · rintro ⟨hqlt, hqp⟩
    refine ⟨q / 32, by omega, ⟨q % 32, by omega, by omega⟩, hqlt,
      (erdos690_isPrimeSmall_iff (by omega)).mpr hqp⟩

private lemma erdos690_primesList_toFinset {p : ℕ} (hp : p ≤ 1369) :
    (erdos690_primesList p).toFinset = erdos690_primesLt p := by
  ext q
  simp only [List.mem_toFinset, erdos690_primesLt, Finset.mem_filter, Finset.mem_range]
  exact erdos690_primesList_mem_iff hp

private def erdos690_step (v : List ℕ) (q : ℕ) : List ℕ :=
  List.zipWith (fun a b => b + (q - 1) * a) v (0 :: v)

private def erdos690_init : List ℕ :=
  1 :: List.replicate 19 0

private def erdos690_dp (ps : List ℕ) : List ℕ :=
  ps.foldl erdos690_step erdos690_init

private lemma erdos690_init_length : erdos690_init.length = 20 := by decide

private lemma erdos690_init_getD_zero : erdos690_init.getD 0 0 = 1 := by decide

private lemma erdos690_init_getD_succ {r : ℕ} (hr : r + 1 < 20) :
    erdos690_init.getD (r + 1) 0 = 0 := by
  have hr' : r < 19 := by omega
  interval_cases r <;> decide

private lemma erdos690_zipWith_getD {α β γ : Type*} (f : α → β → γ) (d₁ : α) (d₂ : β) (d₃ : γ) :
    ∀ (l₁ : List α) (l₂ : List β) (i : ℕ), i < l₁.length → i < l₂.length →
      (List.zipWith f l₁ l₂).getD i d₃ = f (l₁.getD i d₁) (l₂.getD i d₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ i hi
    simp at hi
  | cons a l₁ ih =>
    intro l₂ i hi₁ hi₂
    cases l₂ with
    | nil => simp at hi₂
    | cons b l₂ =>
      cases i with
      | zero => simp [List.zipWith, List.getD]
      | succ i =>
        simpa [List.zipWith, List.getD] using ih l₂ i (by simpa using hi₁) (by simpa using hi₂)

private lemma erdos690_step_length {v : List ℕ} (q : ℕ) (hv : v.length = 20) :
    (erdos690_step v q).length = 20 := by
  simp only [erdos690_step, List.length_zipWith, List.length_cons, hv]
  decide

private lemma erdos690_step_getD_zero {v : List ℕ} (q : ℕ) (hv : v.length = 20) :
    (erdos690_step v q).getD 0 0 = (q - 1) * v.getD 0 0 := by
  rw [erdos690_step, erdos690_zipWith_getD _ 0 0 0 v (0 :: v) 0 (by omega) (by simp)]
  simp [List.getD]

private lemma erdos690_step_getD_succ {v : List ℕ} (q : ℕ) (hv : v.length = 20)
    {r : ℕ} (hr : r + 1 < 20) :
    (erdos690_step v q).getD (r + 1) 0 = v.getD r 0 + (q - 1) * v.getD (r + 1) 0 := by
  rw [erdos690_step,
    erdos690_zipWith_getD _ 0 0 0 v (0 :: v) (r + 1) (by omega) (by simp; omega)]
  simp [List.getD]

private lemma erdos690_step_spec {F : Finset ℕ} {v : List ℕ} {q : ℕ}
    (hqF : q ∉ F) (hFpos : ∀ x ∈ F, 1 ≤ x) (hq1 : 1 ≤ q)
    (hlen : v.length = 20)
    (hv : ∀ r < 20, ((v.getD r 0 : ℕ) : ℝ) / (∏ x ∈ F, (x : ℝ)) = erdos690_prob F r) :
    (erdos690_step v q).length = 20 ∧
      ∀ r < 20, (((erdos690_step v q).getD r 0 : ℕ) : ℝ) /
        (∏ x ∈ insert q F, (x : ℝ)) = erdos690_prob (insert q F) r := by
  refine ⟨erdos690_step_length q hlen, fun r hr => ?_⟩
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < q)).ne'
  have hprod_ins : ∏ x ∈ insert q F, (x : ℝ) = (q : ℝ) * ∏ x ∈ F, (x : ℝ) :=
    Finset.prod_insert hqF
  have h1 : (1 : ℝ) - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by
    rw [sub_div, div_self hq_ne]
  cases r with
  | zero =>
    rw [erdos690_step_getD_zero q hlen, hprod_ins, erdos690_prob_insert_zero hqF,
      ← hv 0 (by omega)]
    rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, h1, div_mul_div_comm]
  | succ r =>
    rw [erdos690_step_getD_succ q hlen hr, hprod_ins, erdos690_prob_insert_succ hqF r,
      ← hv r (by omega), ← hv (r + 1) hr]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, h1,
      div_mul_div_comm, div_mul_div_comm, one_mul, ← add_div]

private lemma erdos690_foldl_spec (ps : List ℕ) :
    ∀ (F : Finset ℕ) (v : List ℕ),
      ps.Nodup → (∀ x ∈ F, 1 ≤ x) → (∀ x ∈ ps, 1 ≤ x) →
      Disjoint F ps.toFinset → v.length = 20 →
      (∀ r < 20, ((v.getD r 0 : ℕ) : ℝ) / (∏ x ∈ F, (x : ℝ)) = erdos690_prob F r) →
      (ps.foldl erdos690_step v).length = 20 ∧
        ∀ r < 20, (((ps.foldl erdos690_step v).getD r 0 : ℕ) : ℝ) /
          (∏ x ∈ F ∪ ps.toFinset, (x : ℝ)) = erdos690_prob (F ∪ ps.toFinset) r := by
  induction ps with
  | nil =>
    intro F v _ _ _ _ hlen hv
    simpa using ⟨hlen, hv⟩
  | cons q rest ih =>
    intro F v hnd hFpos hpspos hdisj hlen hv
    rw [List.nodup_cons] at hnd
    have hq_not_rest : q ∉ rest := hnd.1
    have hnd_rest : rest.Nodup := hnd.2
    have hq1 : 1 ≤ q := hpspos q (List.mem_cons.mpr (Or.inl rfl))
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x :=
      fun x hx => hpspos x (List.mem_cons_of_mem q hx)
    have hqF : q ∉ F := by
      intro hq
      exact Finset.disjoint_left.mp hdisj hq
        (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl rfl)))
    have hstep := erdos690_step_spec hqF hFpos hq1 hlen hv
    have hFins_pos : ∀ x ∈ insert q F, 1 ≤ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact hq1
      · exact hFpos x hxF
    have hdisj' : Disjoint (insert q F) rest.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx hxrest
      have hxrest' : x ∈ rest := List.mem_toFinset.mp hxrest
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact hq_not_rest hxrest'
      · exact Finset.disjoint_left.mp hdisj hxF
          (List.mem_toFinset.mpr (List.mem_cons_of_mem q hxrest'))
    have hunion : insert q F ∪ rest.toFinset = F ∪ (q :: rest).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [List.foldl_cons, ← hunion]
    exact ih (insert q F) (erdos690_step v q) hnd_rest hFins_pos hrest_pos hdisj' hstep.1 hstep.2

private lemma erdos690_dp_spec {p : ℕ} (hp : p ≤ 1369) :
    (erdos690_dp (erdos690_primesList p)).length = 20 ∧
      ∀ r < 20, (((erdos690_dp (erdos690_primesList p)).getD r 0 : ℕ) : ℝ) /
        (∏ x ∈ erdos690_primesLt p, (x : ℝ)) = erdos690_prob (erdos690_primesLt p) r := by
  have h0 : ∀ r < 20, ((erdos690_init.getD r 0 : ℕ) : ℝ) / (∏ x ∈ (∅ : Finset ℕ), (x : ℝ)) =
      erdos690_prob ∅ r := by
    intro r hr
    cases r with
    | zero =>
      rw [erdos690_init_getD_zero, erdos690_prob_empty_zero]
      norm_num
    | succ r =>
      rw [erdos690_init_getD_succ hr, erdos690_prob_empty_succ r]
      norm_num
  have hps_pos : ∀ x ∈ erdos690_primesList p, 1 ≤ x :=
    fun x hx => ((erdos690_primesList_mem_iff hp).mp hx).2.one_le
  have hmain := erdos690_foldl_spec (erdos690_primesList p) ∅ erdos690_init
    (erdos690_primesList_nodup p) (by simp) hps_pos (by simp) erdos690_init_length h0
  simpa only [erdos690_dp, Finset.empty_union, erdos690_primesList_toFinset hp] using hmain

private def erdos690_sumTo (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i => acc + f i) 0

private lemma erdos690_sumTo_eq (f : ℕ → ℕ) (n : ℕ) :
    erdos690_sumTo f n = ∑ i ∈ Finset.range n, f i := by
  unfold erdos690_sumTo
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

private def erdos690_polyMul (u v : List ℕ) : List ℕ :=
  (List.range 20).map fun r =>
    erdos690_sumTo (fun i => u.getD i 0 * v.getD (r - i) 0) (r + 1)

private lemma erdos690_polyMul_length (u v : List ℕ) : (erdos690_polyMul u v).length = 20 := by
  simp [erdos690_polyMul]

private lemma erdos690_range20_map_getD (f : ℕ → ℕ) {r : ℕ} (hr : r < 20) :
    ((List.range 20).map f).getD r 0 = f r := by
  interval_cases r <;> rfl

private lemma erdos690_polyMul_getD (u v : List ℕ) {r : ℕ} (hr : r < 20) :
    (erdos690_polyMul u v).getD r 0 =
      ∑ i ∈ Finset.range (r + 1), u.getD i 0 * v.getD (r - i) 0 := by
  rw [erdos690_polyMul, erdos690_range20_map_getD _ hr, erdos690_sumTo_eq]

private lemma erdos690_list_eq_of_getD :
    ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
      (∀ i < l₁.length, l₁.getD i 0 = l₂.getD i 0) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hlen _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    intro l₂ hlen hget
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      have hab : a = b := by
        have := hget 0 (by simp)
        simpa [List.getD] using this
      have htl : l₁ = l₂ := ih l₂ (by simpa using hlen) fun i hi => by
        have := hget (i + 1) (by simp; omega)
        simpa [List.getD] using this
      rw [hab, htl]

private lemma erdos690_polyMul_init {u : List ℕ} (hu : u.length = 20) :
    erdos690_polyMul u erdos690_init = u := by
  refine erdos690_list_eq_of_getD _ _ (by rw [erdos690_polyMul_length, hu]) fun r hr => ?_
  rw [erdos690_polyMul_length] at hr
  rw [erdos690_polyMul_getD u erdos690_init hr, Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range r, u.getD i 0 * erdos690_init.getD (r - i) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hilt : i < r := Finset.mem_range.mp hi
    have hsub : r - i = (r - i - 1) + 1 := by omega
    rw [hsub, erdos690_init_getD_succ (by omega), mul_zero]
  rw [hzero, zero_add, Nat.sub_self, erdos690_init_getD_zero, mul_one]

private lemma erdos690_polyMul_step {u v : List ℕ} {q : ℕ} (hv : v.length = 20) :
    erdos690_polyMul u (erdos690_step v q) = erdos690_step (erdos690_polyMul u v) q := by
  refine erdos690_list_eq_of_getD _ _
    (by rw [erdos690_polyMul_length, erdos690_step_length q (erdos690_polyMul_length u v)])
    fun r hr => ?_
  rw [erdos690_polyMul_length] at hr
  cases r with
  | zero =>
    rw [erdos690_polyMul_getD u _ (by omega),
      erdos690_step_getD_zero q (erdos690_polyMul_length u v),
      erdos690_polyMul_getD u v (by omega)]
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, erdos690_step_getD_zero q hv]
    ring
  | succ r =>
    rw [erdos690_polyMul_getD u _ hr,
      erdos690_step_getD_succ q (erdos690_polyMul_length u v) hr,
      erdos690_polyMul_getD u v (by omega), erdos690_polyMul_getD u v hr]
    rw [Finset.sum_range_succ, Nat.sub_self, erdos690_step_getD_zero q hv]
    have hsplit : ∑ i ∈ Finset.range (r + 1), u.getD i 0 * (erdos690_step v q).getD (r + 1 - i) 0 =
        (∑ i ∈ Finset.range (r + 1), u.getD i 0 * v.getD (r - i) 0) +
        (∑ i ∈ Finset.range (r + 1), (q - 1) * (u.getD i 0 * v.getD (r + 1 - i) 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < r + 1 := Finset.mem_range.mp hi
      have hsub : r + 1 - i = (r - i) + 1 := by omega
      rw [hsub, erdos690_step_getD_succ q hv (by omega)]
      ring
    rw [hsplit, add_assoc]
    congr 1
    rw [Finset.sum_range_succ (f := fun i => u.getD i 0 * v.getD (r + 1 - i) 0),
      Nat.sub_self, mul_add]
    congr 1
    · rw [Finset.mul_sum]
    · ring

private lemma erdos690_foldl_length (ps : List ℕ) :
    ∀ (v : List ℕ), v.length = 20 → (ps.foldl erdos690_step v).length = 20 := by
  induction ps with
  | nil => intro v hv; exact hv
  | cons q rest ih =>
    intro v hv
    rw [List.foldl_cons]
    exact ih (erdos690_step v q) (erdos690_step_length q hv)

private lemma erdos690_polyMul_foldl (ps : List ℕ) :
    ∀ (u v : List ℕ), v.length = 20 →
      erdos690_polyMul u (ps.foldl erdos690_step v) =
        ps.foldl erdos690_step (erdos690_polyMul u v) := by
  induction ps with
  | nil => intro _ _ _; rfl
  | cons q rest ih =>
    intro u v hv
    simp only [List.foldl_cons]
    rw [ih u (erdos690_step v q) (erdos690_step_length q hv), erdos690_polyMul_step hv]

private lemma erdos690_polyMul_dp (ps₁ ps₂ : List ℕ) :
    erdos690_polyMul (erdos690_dp ps₁) (erdos690_dp ps₂) = erdos690_dp (ps₁ ++ ps₂) := by
  have hlen1 : (ps₁.foldl erdos690_step erdos690_init).length = 20 :=
    erdos690_foldl_length ps₁ erdos690_init erdos690_init_length
  unfold erdos690_dp
  rw [erdos690_polyMul_foldl ps₂ (ps₁.foldl erdos690_step erdos690_init) erdos690_init
    erdos690_init_length, erdos690_polyMul_init hlen1, List.foldl_append]

private lemma erdos690_adj_scaled {F : Finset ℕ} {v : List ℕ} {p p' r' : ℕ}
    (hp : p.Prime) (hp' : p'.Prime) (hpF : p ∉ F)
    (hFpos : ∀ x ∈ F, 1 ≤ x) (hr' : r' + 1 < 20)
    (hv : ∀ j < 20, ((v.getD j 0 : ℕ) : ℝ) / (∏ x ∈ F, (x : ℝ)) = erdos690_prob F j) :
    ((1 / (p' : ℝ)) * erdos690_prob (insert p F) (r' + 1) -
      (1 / (p : ℝ)) * erdos690_prob F (r' + 1)) *
        ((p : ℝ) * (p' : ℝ) * ∏ x ∈ F, (x : ℝ)) =
      (v.getD r' 0 : ℝ) - (((p' : ℝ) - (p : ℝ) + 1) * (v.getD (r' + 1) 0 : ℝ)) := by
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.pos).ne'
  have hp'_ne : (p' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp'.pos).ne'
  have hP_ne : (∏ x ∈ F, (x : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun x hx => Nat.cast_pos.mpr (by have := hFpos x hx; omega)).ne'
  have ha : erdos690_prob F r' * (∏ x ∈ F, (x : ℝ)) = (v.getD r' 0 : ℝ) := by
    rw [← hv r' (by omega), div_mul_cancel₀ _ hP_ne]
  have hb : erdos690_prob F (r' + 1) * (∏ x ∈ F, (x : ℝ)) = (v.getD (r' + 1) 0 : ℝ) := by
    rw [← hv (r' + 1) hr', div_mul_cancel₀ _ hP_ne]
  rw [erdos690_prob_insert_succ hpF r']
  calc ((1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F r' +
          (1 - 1 / (p : ℝ)) * erdos690_prob F (r' + 1)) -
          (1 / (p : ℝ)) * erdos690_prob F (r' + 1)) *
        ((p : ℝ) * (p' : ℝ) * ∏ x ∈ F, (x : ℝ))
      = ((1 / (p' : ℝ)) * (p' : ℝ)) *
          (((1 / (p : ℝ)) * (p : ℝ)) * (erdos690_prob F r' * ∏ x ∈ F, (x : ℝ)) +
            ((1 - 1 / (p : ℝ)) * (p : ℝ)) * (erdos690_prob F (r' + 1) * ∏ x ∈ F, (x : ℝ))) -
        ((1 / (p : ℝ)) * (p : ℝ)) *
          ((p' : ℝ) * (erdos690_prob F (r' + 1) * ∏ x ∈ F, (x : ℝ))) := by ring
    _ = (v.getD r' 0 : ℝ) - (((p' : ℝ) - (p : ℝ) + 1) * (v.getD (r' + 1) 0 : ℝ)) := by
        rw [ha, hb, one_div_mul_cancel hp'_ne, one_div_mul_cancel hp_ne, sub_mul,
          one_div_mul_cancel hp_ne]
        ring

private def erdos690_isConsecTriple (p₁ p₂ p₃ : ℕ) : Bool :=
  decide (p₁ < p₂) && decide (p₂ < p₃) && decide (p₃ < 1369) &&
    erdos690_isPrimeSmall p₁ && erdos690_isPrimeSmall p₂ && erdos690_isPrimeSmall p₃ &&
    (List.range (p₂ - p₁ - 1)).all (fun i => erdos690_isPrimeSmall (p₁ + 1 + i) == false) &&
    (List.range (p₃ - p₂ - 1)).all (fun i => erdos690_isPrimeSmall (p₂ + 1 + i) == false)

private lemma erdos690_isConsecTriple_spec {p₁ p₂ p₃ : ℕ}
    (h : erdos690_isConsecTriple p₁ p₂ p₃ = true) :
    p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < 1369 ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      erdos690_primesLt p₂ = insert p₁ (erdos690_primesLt p₁) ∧
      erdos690_primesLt p₃ = insert p₂ (erdos690_primesLt p₂) := by
  simp only [erdos690_isConsecTriple, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h12, h23⟩, h3lt⟩, hp1b⟩, hp2b⟩, hp3b⟩, hgap1⟩, hgap2⟩
  have hp1 : p₁.Prime := (erdos690_isPrimeSmall_iff (by omega)).mp hp1b
  have hp2 : p₂.Prime := (erdos690_isPrimeSmall_iff (by omega)).mp hp2b
  have hp3 : p₃.Prime := (erdos690_isPrimeSmall_iff (by omega)).mp hp3b
  have hF2 : erdos690_primesLt p₂ = insert p₁ (erdos690_primesLt p₁) := by
    ext q
    simp only [erdos690_primesLt, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hq2, hqp⟩
      by_cases hq1 : q < p₁
      · exact Or.inr ⟨hq1, hqp⟩
      · by_cases hqe : q = p₁
        · exact Or.inl hqe
        · exfalso
          have hfalse := hgap1 (q - (p₁ + 1)) (by omega)
          have hidx : p₁ + 1 + (q - (p₁ + 1)) = q := by omega
          rw [hidx] at hfalse
          have htrue : erdos690_isPrimeSmall q = true :=
            (erdos690_isPrimeSmall_iff (by omega)).mpr hqp
          rw [htrue] at hfalse
          cases hfalse
    · rintro (rfl | ⟨hq1, hqp⟩)
      · exact ⟨h12, hp1⟩
      · exact ⟨by omega, hqp⟩
  have hF3 : erdos690_primesLt p₃ = insert p₂ (erdos690_primesLt p₂) := by
    ext q
    simp only [erdos690_primesLt, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hq3, hqp⟩
      by_cases hq2 : q < p₂
      · exact Or.inr ⟨hq2, hqp⟩
      · by_cases hqe : q = p₂
        · exact Or.inl hqe
        · exfalso
          have hfalse := hgap2 (q - (p₂ + 1)) (by omega)
          have hidx : p₂ + 1 + (q - (p₂ + 1)) = q := by omega
          rw [hidx] at hfalse
          have htrue : erdos690_isPrimeSmall q = true :=
            (erdos690_isPrimeSmall_iff (by omega)).mpr hqp
          rw [htrue] at hfalse
          cases hfalse
    · rintro (rfl | ⟨hq2, hqp⟩)
      · exact ⟨h23, hp2⟩
      · exact ⟨by omega, hqp⟩
  exact ⟨h12, h23, h3lt, hp1, hp2, hp3, hF2, hF3⟩

private def erdos690_checkVec (v₁ : List ℕ) (p₁ p₂ p₃ : ℕ) (rs : List ℕ) : Bool :=
  let v₂ := erdos690_step v₁ p₁
  rs.all fun r =>
    decide (v₁.getD (r - 1) 0 < (p₂ - p₁ + 1) * v₁.getD r 0) &&
    decide ((p₃ - p₂ + 1) * v₂.getD r 0 < v₂.getD (r - 1) 0)

private def erdos690_checkRange (p₁ p₂ p₃ : ℕ) (rs : List ℕ) : Bool :=
  erdos690_checkVec (erdos690_dp (erdos690_primesList p₁)) p₁ p₂ p₃ rs

private lemma erdos690_not_unimodal_of_checkRange {k : ℕ} {d : ℕ → ℝ}
    (hk2 : 2 ≤ k) (hk20 : k ≤ 20)
    (hd : ∀ p, p.Prime → (kthPrimeFactorSet k p).HasDensity (d p))
    {p₁ p₂ p₃ : ℕ} {rs : List ℕ}
    (htriple : erdos690_isConsecTriple p₁ p₂ p₃ = true)
    (hcheck : erdos690_checkRange p₁ p₂ p₃ rs = true)
    (hmem : k - 1 ∈ rs) :
    ¬ IsUnimodalOnPrimes d := by
  obtain ⟨h12, h23, h3lt, hp1, hp2, hp3, hF2, hF3⟩ := erdos690_isConsecTriple_spec htriple
  have hd_eq : ∀ p, p.Prime →
      d p = (1 / (p : ℝ)) * erdos690_prob (erdos690_primesLt p) (k - 1) := by
    intro p hp
    exact tendsto_nhds_unique (hd p hp) (erdos690_hasDensity_formula k p hp)
  set r' : ℕ := k - 2
  have hr_eq : k - 1 = r' + 1 := by omega
  have hr_sub : (k - 1) - 1 = r' := by omega
  have hr'_lt : r' + 1 < 20 := by omega
  simp only [erdos690_checkRange, erdos690_checkVec, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hcheck
  obtain ⟨hlt1, hlt2⟩ := hcheck (k - 1) hmem
  rw [hr_sub, hr_eq] at hlt1 hlt2
  set v₁ : List ℕ := erdos690_dp (erdos690_primesList p₁)
  set v₂ : List ℕ := erdos690_step v₁ p₁
  have hdp1 : v₁.length = 20 ∧
      ∀ r < 20, ((v₁.getD r 0 : ℕ) : ℝ) / (∏ x ∈ erdos690_primesLt p₁, (x : ℝ)) =
        erdos690_prob (erdos690_primesLt p₁) r :=
    erdos690_dp_spec (by omega : p₁ ≤ 1369)
  have hF1_pos : ∀ x ∈ erdos690_primesLt p₁, 1 ≤ x :=
    fun x hx => (Finset.mem_filter.mp hx).2.one_le
  have hp1_not_F1 : p₁ ∉ erdos690_primesLt p₁ := by simp [erdos690_primesLt]
  have hdp2 : v₂.length = 20 ∧
      ∀ r < 20, ((v₂.getD r 0 : ℕ) : ℝ) / (∏ x ∈ erdos690_primesLt p₂, (x : ℝ)) =
        erdos690_prob (erdos690_primesLt p₂) r := by
    have hstep := erdos690_step_spec hp1_not_F1 hF1_pos hp1.one_le hdp1.1 hdp1.2
    rwa [← hF2] at hstep
  have hF2_pos : ∀ x ∈ erdos690_primesLt p₂, 1 ≤ x :=
    fun x hx => (Finset.mem_filter.mp hx).2.one_le
  have hp2_not_F2 : p₂ ∉ erdos690_primesLt p₂ := by simp [erdos690_primesLt]
  have hd2_lt_d1 : d p₂ < d p₁ := by
    rw [hd_eq p₂ hp2, hd_eq p₁ hp1, hr_eq, hF2]
    have hsc := erdos690_adj_scaled hp1 hp2 hp1_not_F1 hF1_pos hr'_lt hdp1.2
    have hpos : (0 : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) * ∏ x ∈ erdos690_primesLt p₁, (x : ℝ) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hp1.pos) (Nat.cast_pos.mpr hp2.pos))
        (Finset.prod_pos fun x hx => Nat.cast_pos.mpr (by have := hF1_pos x hx; omega))
    have hcast : (v₁.getD r' 0 : ℝ) <
        ((p₂ : ℝ) - (p₁ : ℝ) + 1) * (v₁.getD (r' + 1) 0 : ℝ) := by
      have h1 : ((v₁.getD r' 0 : ℕ) : ℝ) <
          (((p₂ - p₁ + 1) * v₁.getD (r' + 1) 0 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt1
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h12), Nat.cast_one] at h1
      exact h1
    nlinarith
  have hd2_lt_d3 : d p₂ < d p₃ := by
    rw [hd_eq p₂ hp2, hd_eq p₃ hp3, hr_eq, hF3]
    have hsc := erdos690_adj_scaled hp2 hp3 hp2_not_F2 hF2_pos hr'_lt hdp2.2
    have hpos : (0 : ℝ) < (p₂ : ℝ) * (p₃ : ℝ) * ∏ x ∈ erdos690_primesLt p₂, (x : ℝ) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hp2.pos) (Nat.cast_pos.mpr hp3.pos))
        (Finset.prod_pos fun x hx => Nat.cast_pos.mpr (by have := hF2_pos x hx; omega))
    have hcast : ((p₃ : ℝ) - (p₂ : ℝ) + 1) * (v₂.getD (r' + 1) 0 : ℝ) <
        (v₂.getD r' 0 : ℝ) := by
      have h2 : (((p₃ - p₂ + 1) * v₂.getD (r' + 1) 0 : ℕ) : ℝ) <
          ((v₂.getD r' 0 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt2
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h23), Nat.cast_one] at h2
      exact h2
    nlinarith
  exact erdos690_not_unimodal_of_dip hp1 hp2 hp3 (le_of_lt h12) (le_of_lt h23) hd2_lt_d1 hd2_lt_d3

private def erdos690_blk1129 (i : ℕ) : List ℕ :=
  ((List.range 4).map (fun j => 4 * i + j)).flatMap (erdos690_primesBlock 1129)

private def erdos690_dp1129_d (i : ℕ) : List ℕ := erdos690_dp (erdos690_blk1129 i)
private def erdos690_dp1129_m01 : List ℕ :=
  erdos690_polyMul (erdos690_dp1129_d 0) (erdos690_dp1129_d 1)
private def erdos690_dp1129_m23 : List ℕ :=
  erdos690_polyMul (erdos690_dp1129_d 2) (erdos690_dp1129_d 3)
private def erdos690_dp1129_m45 : List ℕ :=
  erdos690_polyMul (erdos690_dp1129_d 4) (erdos690_dp1129_d 5)
private def erdos690_dp1129_m67 : List ℕ :=
  erdos690_polyMul (erdos690_dp1129_d 6) (erdos690_dp1129_d 7)
private def erdos690_dp1129_m03 : List ℕ :=
  erdos690_polyMul erdos690_dp1129_m01 erdos690_dp1129_m23
private def erdos690_dp1129_m47 : List ℕ :=
  erdos690_polyMul erdos690_dp1129_m45 erdos690_dp1129_m67
private def erdos690_dp1129_m07 : List ℕ :=
  erdos690_polyMul erdos690_dp1129_m03 erdos690_dp1129_m47
private def erdos690_dp1129 : List ℕ :=
  erdos690_polyMul erdos690_dp1129_m07 (erdos690_dp1129_d 8)

private lemma erdos690_primesList_1129_eq :
    erdos690_primesList 1129 =
      (((erdos690_blk1129 0 ++ erdos690_blk1129 1) ++
        (erdos690_blk1129 2 ++ erdos690_blk1129 3)) ++
       ((erdos690_blk1129 4 ++ erdos690_blk1129 5) ++
        (erdos690_blk1129 6 ++ erdos690_blk1129 7))) ++
      erdos690_blk1129 8 := by
  have hrange : List.range (1129 / 32 + 1) =
      ((((List.range 4).map (fun j => 4 * 0 + j) ++
         (List.range 4).map (fun j => 4 * 1 + j)) ++
        ((List.range 4).map (fun j => 4 * 2 + j) ++
         (List.range 4).map (fun j => 4 * 3 + j))) ++
       (((List.range 4).map (fun j => 4 * 4 + j) ++
         (List.range 4).map (fun j => 4 * 5 + j)) ++
        ((List.range 4).map (fun j => 4 * 6 + j) ++
         (List.range 4).map (fun j => 4 * 7 + j)))) ++
      (List.range 4).map (fun j => 4 * 8 + j) := by decide
  simp only [erdos690_primesList, erdos690_blk1129, hrange, List.flatMap_append]

private lemma erdos690_dp1129_eq :
    erdos690_dp1129 = erdos690_dp (erdos690_primesList 1129) := by
  rw [erdos690_primesList_1129_eq]
  simp only [erdos690_dp1129, erdos690_dp1129_m07, erdos690_dp1129_m03, erdos690_dp1129_m47,
    erdos690_dp1129_m01, erdos690_dp1129_m23, erdos690_dp1129_m45, erdos690_dp1129_m67,
    erdos690_dp1129_d, erdos690_polyMul_dp]

private lemma erdos690_triple_13 : erdos690_isConsecTriple 13 17 19 = true := by decide
private lemma erdos690_check_13 : erdos690_checkRange 13 17 19 [3] = true := by decide

private lemma erdos690_triple_23 : erdos690_isConsecTriple 23 29 31 = true := by decide
private lemma erdos690_check_23 : erdos690_checkRange 23 29 31 [4] = true := by decide

private lemma erdos690_triple_53 : erdos690_isConsecTriple 53 59 61 = true := by decide
private lemma erdos690_check_53 : erdos690_checkRange 53 59 61 [5] = true := by decide

private lemma erdos690_triple_139 : erdos690_isConsecTriple 139 149 151 = true := by decide
private lemma erdos690_check_139 : erdos690_checkRange 139 149 151 [6, 7] = true := by decide

private lemma erdos690_triple_1129 : erdos690_isConsecTriple 1129 1151 1153 = true := by decide
private lemma erdos690_check_1129_fast :
    erdos690_checkVec erdos690_dp1129 1129 1151 1153
      [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] = true := by
  decide

private lemma erdos690_check_1129 :
    erdos690_checkRange 1129 1151 1153
      [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] = true := by
  rw [erdos690_checkRange, ← erdos690_dp1129_eq]
  exact erdos690_check_1129_fast

theorem erdos_690.variants.cambie_not_unimodal (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 20)
    (d : ℕ → ℝ) (hd : ∀ p, p.Prime → (kthPrimeFactorSet k p).HasDensity (d p)) :
    ¬ IsUnimodalOnPrimes d := by
  by_cases h4 : k = 4
  · subst h4
    exact erdos690_not_unimodal_of_checkRange (by omega) (by omega) hd
      (p₁ := 13) (p₂ := 17) (p₃ := 19) (rs := [3])
      erdos690_triple_13 erdos690_check_13 (by decide)
  · by_cases h5 : k = 5
    · subst h5
      exact erdos690_not_unimodal_of_checkRange (by omega) (by omega) hd
        (p₁ := 23) (p₂ := 29) (p₃ := 31) (rs := [4])
        erdos690_triple_23 erdos690_check_23 (by decide)
    · by_cases h6 : k = 6
      · subst h6
        exact erdos690_not_unimodal_of_checkRange (by omega) (by omega) hd
          (p₁ := 53) (p₂ := 59) (p₃ := 61) (rs := [5])
          erdos690_triple_53 erdos690_check_53 (by decide)
      · by_cases h78 : k ≤ 8
        · have hk7 : 7 ≤ k := by omega
          exact erdos690_not_unimodal_of_checkRange (by omega) (by omega) hd
            (p₁ := 139) (p₂ := 149) (p₃ := 151) (rs := [6, 7])
            erdos690_triple_139 erdos690_check_139
            (by interval_cases k <;> decide)
        · have hk9 : 9 ≤ k := by omega
          exact erdos690_not_unimodal_of_checkRange (by omega) (by omega) hd
            (p₁ := 1129) (p₂ := 1151) (p₃ := 1153)
            (rs := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])
            erdos690_triple_1129 erdos690_check_1129
            (by interval_cases k <;> decide)

end OpenProofs.Erdos690
