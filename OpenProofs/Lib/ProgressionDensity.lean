import FormalConjectures.ErdosProblems.«1186»
/-!
# Progression density from finite colorings

An original finite counting argument. Fixed colors on a set leave two choices
at every other vertex. Double counting selects a coloring with at most the
average number of monochromatic members. A telescoping-square estimate bounds
the number of arithmetic progressions and yields the probabilistic density bound.
-/
/- Finite counting for monochromatic members of a uniform set family. -/
namespace OpenProofs.Lib.ProgressionColorings
open Finset

noncomputable def apFixedColors {ι : Type*} [Fintype ι] (s : Finset ι) (b : Bool) : Finset (ι → Bool) := by
  classical
  exact univ.filter (fun c => ∀ i ∈ s, c i=b)

noncomputable def apMonoColors {ι : Type*} [Fintype ι] (s : Finset ι) : Finset (ι → Bool) :=
  apFixedColors s false ∪ apFixedColors s true

theorem ap_fixed_card {ι : Type*} [Fintype ι] (s : Finset ι) (b : Bool) :
    (apFixedColors s b).card = 2^(Fintype.card ι-s.card) := by
  classical
  have heq : apFixedColors s b = Fintype.piFinset (fun i => if i∈s then {b} else univ) := by
    ext c
    simp only [apFixedColors, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i∈s <;> simp [hi, h i]
    · intro h i hi
      simpa [hi] using h i
  rw [heq, Fintype.card_piFinset]
  have hc : ∀ i : ι, (if i∈s then ({b}:Finset Bool) else univ).card = if i∈s then 1 else 2 := by
    intro i; split_ifs <;> simp
  simp_rw [hc]
  rw [Finset.prod_ite]
  simp only [prod_const_one, one_mul, prod_const]
  congr 1
  have ht : univ.filter (fun i : ι => i∉s) = sᶜ := by ext i; simp
  rw [ht, card_compl]

theorem ap_mono_card_le {ι : Type*} [Fintype ι] (s : Finset ι) :
    (apMonoColors s).card ≤ 2*2^(Fintype.card ι-s.card) := by
  classical
  calc
    _ ≤ (apFixedColors s false).card+(apFixedColors s true).card := card_union_le _ _
    _ = _ := by rw [ap_fixed_card,ap_fixed_card]; omega

theorem ap_mem_mono {ι : Type*} [Fintype ι] (s : Finset ι) (c : ι → Bool) :
    c∈apMonoColors s ↔ ∃ b : Bool, ∀ i∈s, c i=b := by
  classical
  simp only [apMonoColors, mem_union,apFixedColors,mem_filter,mem_univ,true_and]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨b,h⟩
    cases b <;> tauto


theorem ap_exists_coloring {ι α : Type*} [Fintype ι] (F : Finset α)
    (s : α → Finset ι) (k : ℕ) (hsize : ∀ a∈F, (s a).card=k) :
    ∃ c : ι → Bool, (F.filter (fun a => c∈apMonoColors (s a))).card * 2^k ≤ 2*F.card := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨a,ha⟩ := hF
    have hk : k ≤ Fintype.card ι := by rw [← hsize a ha]; exact card_le_univ _
    let score : (ι → Bool) → ℕ := fun c => (F.filter (fun a => c∈apMonoColors (s a))).card
    obtain ⟨c,hc,hmin⟩ := exists_min_image (univ : Finset (ι → Bool)) score univ_nonempty
    have hsum : ∑ c : ι → Bool, score c = ∑ a∈F, (apMonoColors (s a)).card := by
      simpa [score,bipartiteAbove,bipartiteBelow] using
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s:=univ) (t:=F) (fun c a => c∈apMonoColors (s a)))
    have hupper : ∑ c : ι → Bool, score c ≤ F.card*(2*2^(Fintype.card ι-k)) := by
      rw [hsum]
      calc
        _ ≤ ∑ _a∈F, 2*2^(Fintype.card ι-k) := by
          apply sum_le_sum
          intro a ha
          simpa [hsize a ha] using ap_mono_card_le (s a)
        _ = _ := by simp
    have hlower : Fintype.card (ι → Bool)*score c ≤ ∑ c : ι → Bool, score c := by
      simpa using sum_le_sum (s:=univ) (fun x hx => hmin x hx)
    have hcard : Fintype.card (ι → Bool) = 2^(Fintype.card ι-k)*2^k := by
      simp only [Fintype.card_fun, Fintype.card_bool]
      rw [← pow_add,Nat.sub_add_cancel hk]
    have hmul : 2^(Fintype.card ι-k)*(score c*2^k) ≤ 2^(Fintype.card ι-k)*(2*F.card) := by
      have hh := hlower.trans hupper
      rw [hcard] at hh
      nlinarith only [hh]
    refine ⟨c,?_⟩
    exact Nat.le_of_mul_le_mul_left hmul (by positivity : 0 < 2^(Fintype.card ι-k))
  · have hz : F=∅ := not_nonempty_iff_eq_empty.mp hF
    subst F
    exact ⟨fun _ => false,by simp⟩

end OpenProofs.Lib.ProgressionColorings

namespace OpenProofs.Lib.ProgressionDensity
open Erdos1186 Filter

theorem ap_count_le_square (k n : ℕ) (c : ℕ → Bool) : monoCount k n c ≤ n^2 := by
  unfold monoCount
  calc
    _ ≤ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n^2 := by simp [pow_two]

theorem ap_minimum_le_square (k n : ℕ) : minMonoCount k n ≤ n^2 := by
  exact (minMonoCount_le k n (fun _ => true)).trans (ap_count_le_square k n _)

theorem ap_normalized_nonnegative (k n : ℕ) : 0 ≤ (minMonoCount k n : ℝ)/(n:ℝ)^2 := by
  positivity

theorem ap_normalized_le_one (k n : ℕ) : (minMonoCount k n : ℝ)/(n:ℝ)^2 ≤ 1 := by
  by_cases hn : n=0
  · subst n; simp
  · have hp : 0 < (n:ℝ)^2 := by positivity
    apply (div_le_iff₀ hp).mpr
    simpa using (show (minMonoCount k n : ℝ) ≤ (n:ℝ)^2 from by exact_mod_cast ap_minimum_le_square k n)

theorem ap_normalized_bounded_below (k : ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => (minMonoCount k n : ℝ)/(n:ℝ)^2) := by
  exact ⟨0,eventually_map.mpr (Eventually.of_forall (ap_normalized_nonnegative k))⟩

theorem ap_density_nonnegative (k : ℕ) : 0 ≤ δ k := by
  apply le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop (ap_normalized_le_one k))
  exact Eventually.of_forall (ap_normalized_nonnegative k)

theorem ap_density_le_one (k : ℕ) : δ k ≤ 1 := by
  exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall (ap_normalized_le_one k)))
    (ap_normalized_bounded_below k)

theorem ap_density_bound_of_finite_colorings (k : ℕ) (C : ℝ)
    (hc : ∀ n : ℕ, ∃ c : ℕ → Bool, (monoCount k n c : ℝ) ≤ C*(n:ℝ)^2) : δ k ≤ C := by
  apply liminf_le_of_frequently_le (hu_le:=ap_normalized_bounded_below k)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨c,hc⟩ := hc n
  have hp : 0 < (n:ℝ)^2 := by positivity
  apply (div_le_iff₀ hp).mpr
  have hm : (minMonoCount k n : ℝ) ≤ monoCount k n c := by exact_mod_cast minMonoCount_le k n c
  exact hm.trans hc


theorem ap_progression_tail_potential (n s d : ℕ) :
    2*(s:ℝ)*(n-s*(d+1):ℕ) ≤ (n-s*d:ℕ)^2-(n-s*(d+1):ℕ)^2 := by
  by_cases h : s*(d+1) ≤ n
  · have hid : s*(d+1)=s*d+s := by ring
    have he : n-s*d = (n-s*(d+1))+s := by omega
    have her : ((n-s*d:ℕ):ℝ) = ((n-s*(d+1):ℕ):ℝ)+s := by exact_mod_cast he
    nlinarith [sq_nonneg (s:ℝ)]
  · have hz : n-s*(d+1)=0 := by omega
    simp only [hz, Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    positivity

theorem ap_progression_triangle_bound (n s : ℕ) :
    2*(s:ℝ)*(∑ d ∈ Finset.range n, ((n-s*(d+1):ℕ):ℝ)) ≤ (n:ℝ)^2 := by
  calc
    _ = ∑ d ∈ Finset.range n, 2*(s:ℝ)*(n-s*(d+1):ℕ) := Finset.mul_sum _ _ _
    _ ≤ ∑ d ∈ Finset.range n, (((n-s*d:ℕ):ℝ)^2-((n-s*(d+1):ℕ):ℝ)^2) :=
      Finset.sum_le_sum (fun d _ => ap_progression_tail_potential n s d)
    _ = (n:ℝ)^2-((n-s*n:ℕ):ℝ)^2 := by rw [Finset.sum_range_sub']; simp
    _ ≤ (n:ℝ)^2 := sub_le_self _ (sq_nonneg _)


noncomputable def apPairs (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1+(k-1)*p.2≤n)

theorem ap_pairs_card (k n : ℕ) :
    (apPairs k n).card = ∑ d∈Finset.Icc 1 n, (n-(k-1)*d) := by
  classical
  unfold apPairs
  rw [Finset.card_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.card_filter]
  have heq : (Finset.Icc 1 n).filter (fun a => a+(k-1)*d≤n) = Finset.Icc 1 (n-(k-1)*d) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_Icc]
    omega
  rw [heq]
  simp

theorem ap_pairs_triangle (k n : ℕ) :
    (apPairs k n).card = ∑ d∈Finset.range n, (n-(k-1)*(d+1)) := by
  rw [ap_pairs_card]
  have heq : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext a; simp
  rw [heq,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem ap_pairs_bound (k n : ℕ) :
    2*((k-1:ℕ):ℝ)*((apPairs k n).card:ℝ) ≤ (n:ℝ)^2 := by
  rw [ap_pairs_triangle]
  push_cast
  exact ap_progression_triangle_bound n (k-1)


noncomputable def apIndex (k n : ℕ) (p : ℕ×ℕ) (hp : p∈apPairs k n) : Fin k ↪ Fin (n+1) := by
  have hm := Finset.mem_filter.mp hp
  have hd := (Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).2).1
  refine ⟨fun i => ⟨p.1+i.val*p.2,?_⟩,?_⟩
  · have hi : i.val ≤ k-1 := by omega
    have hb := Nat.mul_le_mul_right p.2 hi
    omega
  · intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    dsimp at he
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p.2) (by omega : i.val*p.2=j.val*p.2)

noncomputable def apPoints (k n : ℕ) (p : ℕ×ℕ) : Finset (Fin (n+1)) := by
  classical
  exact if hp : p∈apPairs k n then Finset.univ.map (apIndex k n p hp) else ∅

theorem ap_points_card {k n : ℕ} {p : ℕ×ℕ} (hp : p∈apPairs k n) :
    (apPoints k n p).card=k := by
  classical
  simp [apPoints,hp]

theorem ap_index_mem {k n : ℕ} {p : ℕ×ℕ} (hp : p∈apPairs k n) (i : Fin k) :
    apIndex k n p hp i ∈ apPoints k n p := by
  classical
  simp only [apPoints,dif_pos hp]
  exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

noncomputable def apExtend (n : ℕ) (c : Fin (n+1) → Bool) (a : ℕ) : Bool :=
  if h : a < n+1 then c ⟨a,h⟩ else false

theorem ap_extend_index {k n : ℕ} {p : ℕ×ℕ} (hp : p∈apPairs k n)
    (c : Fin (n+1) → Bool) (i : Fin k) :
    apExtend n c (p.1+i.val*p.2) = c (apIndex k n p hp i) := by
  have hi : p.1+i.val*p.2 < n+1 := (apIndex k n p hp i).isLt
  simp only [apExtend,dif_pos hi]
  rfl


open OpenProofs.Lib.ProgressionColorings

theorem ap_monochromatic_iff {k n : ℕ} (hk : 0<k) {p : ℕ×ℕ} (hp : p∈apPairs k n)
    (c : Fin (n+1) → Bool) :
    c∈apMonoColors (apPoints k n p) ↔ ∀ i<k, apExtend n c (p.1+i*p.2)=apExtend n c p.1 := by
  classical
  rw [ap_mem_mono]
  constructor
  · rintro ⟨b,h⟩ i hi
    calc
      apExtend n c (p.1+i*p.2) = c (apIndex k n p hp ⟨i,hi⟩) := ap_extend_index hp c ⟨i,hi⟩
      _ = b := h _ (ap_index_mem hp _)
      _ = c (apIndex k n p hp ⟨0,hk⟩) := (h _ (ap_index_mem hp _)).symm
      _ = apExtend n c p.1 := by simpa using (ap_extend_index hp c ⟨0,hk⟩).symm
  · intro h
    refine ⟨apExtend n c p.1,?_⟩
    intro v hv
    simp only [apPoints,dif_pos hp] at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact (ap_extend_index hp c i).symm.trans (h i.val i.isLt)

theorem ap_score_eq {k n : ℕ} (hk : 0<k) (c : Fin (n+1) → Bool) :
    ((apPairs k n).filter (fun p => c∈apMonoColors (apPoints k n p))).card =
      monoCount k n (apExtend n c) := by
  classical
  unfold monoCount
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter,apPairs]
  constructor
  · rintro ⟨⟨hb,he⟩,hc⟩
    exact ⟨hb,he,(ap_monochromatic_iff hk (Finset.mem_filter.mpr ⟨hb,he⟩) c).mp hc⟩
  · rintro ⟨hb,he,hc⟩
    exact ⟨⟨hb,he⟩,(ap_monochromatic_iff hk (Finset.mem_filter.mpr ⟨hb,he⟩) c).mpr hc⟩

theorem ap_finite_probabilistic (k n : ℕ) (hk : 2≤k) :
    ∃ c : ℕ → Bool, (monoCount k n c:ℝ) ≤ 1/(((k:ℝ)-1)*2^k)*(n:ℝ)^2 := by
  classical
  obtain ⟨c,hc⟩ := ap_exists_coloring (apPairs k n) (apPoints k n) k (fun _ hp => ap_points_card hp)
  rw [ap_score_eq (by omega) c] at hc
  refine ⟨apExtend n c,?_⟩
  have hcr : (monoCount k n (apExtend n c):ℝ)*2^k ≤ 2*((apPairs k n).card:ℝ) := by
    exact_mod_cast hc
  have hs : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k)]; norm_num
  have hp : 0 < (k:ℝ)-1 := by
    have hkr : (1:ℝ)<k := by exact_mod_cast (by omega : 1<k)
    linarith
  have hden : 0 < ((k:ℝ)-1)*2^k := by positivity
  have hb := ap_pairs_bound k n
  rw [hs] at hb
  have hw := mul_le_mul_of_nonneg_left hcr hp.le
  have hfinal : (monoCount k n (apExtend n c):ℝ)*(((k:ℝ)-1)*2^k) ≤ (n:ℝ)^2 := by
    nlinarith only [hw,hb]
  have hd := (le_div_iff₀ hden).mpr hfinal
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using hd

theorem ap_probabilistic_density (k : ℕ) (hk : 2≤k) :
    δ k ≤ 1/(((k:ℝ)-1)*2^k) := by
  exact ap_density_bound_of_finite_colorings k _ (fun n => ap_finite_probabilistic k n hk)

end OpenProofs.Lib.ProgressionDensity
