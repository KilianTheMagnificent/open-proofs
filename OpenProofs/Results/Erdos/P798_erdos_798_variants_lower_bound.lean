import FormalConjectures.ErdosProblems.«798»

/-!
# `Erdos798.erdos_798.variants.lower_bound`

Upstream: `Erdos798.erdos_798.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/798.lean` line 75.
Proof idea: Erdős–Purdy elementary slope splitting. For `n ≥ 2`, `gridPoints n` is itself a line
cover, so we obtain a minimum line cover `S` of size `k = t n ≥ 2`, lifted to `P ⊆ [1, n]²`.
Any line through `p ∈ [1, n]²` with primitive integer direction `(a, b)` and `d = max |a| |b| ≥ 1`
meets `[1, n]²` in at most `n / d + 1` points (its coordinates along the dominant axis are distinct
and congruent modulo `d`), so `d * |L| ≤ n + d ≤ 2 * n`. Setting `M = ⌊√k⌋`, split covered grid
points into those on lines with `d ≤ M` (at most `12 * d` primitive directions of norm `d` per
point `p ∈ P`, covering at most `24 * k * M * n` points total) and those on lines with `d > M`
(at most `k²` ordered pairs in `P × P`, giving `(M + 1) * |G₂| ≤ 2 * k² * n`). Combining gives
`(M + 1) * n ≤ 50 * k²`, hence `n² ≤ 2500 * k³ ≤ (14 * k)³`, i.e., `n^(2/3) ≤ 14 * t n`.
-/

open Filter Asymptotics
open Erdos798

namespace OpenProofs.Erdos798

private lemma e798_collinear_cross {p q x : ℕ × ℕ}
    (h : Collinear ℝ ({((p.1 : ℝ), (p.2 : ℝ)), ((q.1 : ℝ), (q.2 : ℝ)),
      ((x.1 : ℝ), (x.2 : ℝ))} : Set (ℝ × ℝ))) :
    ((q.1 : ℤ) - p.1) * ((x.2 : ℤ) - p.2) = ((q.2 : ℤ) - p.2) * ((x.1 : ℤ) - p.1) := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨rq, hrq⟩ := hv _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨rx, hrx⟩ := hv _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hq1 : (q.1 : ℝ) = rq * v.1 + p.1 := congrArg Prod.fst hrq
  have hq2 : (q.2 : ℝ) = rq * v.2 + p.2 := congrArg Prod.snd hrq
  have hx1 : (x.1 : ℝ) = rx * v.1 + p.1 := congrArg Prod.fst hrx
  have hx2 : (x.2 : ℝ) = rx * v.2 + p.2 := congrArg Prod.snd hrx
  have hreal : ((q.1 : ℝ) - p.1) * ((x.2 : ℝ) - p.2) =
      ((q.2 : ℝ) - p.2) * ((x.1 : ℝ) - p.1) := by
    rw [hq1, hq2, hx1, hx2]; ring
  exact_mod_cast hreal

private lemma e798_prim (dx dy : ℤ) (h : dx ≠ 0 ∨ dy ≠ 0) :
    ∃ a b : ℤ, Int.gcd a b = 1 ∧ 1 ≤ max a.natAbs b.natAbs ∧
      max a.natAbs b.natAbs ≤ max dx.natAbs dy.natAbs ∧
      ∀ u v : ℤ, dx * v = dy * u → a * v = b * u := by
  let g : ℕ := Int.gcd dx dy
  have hg_pos : 0 < g := by
    rcases h with hdx | hdy
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hdx)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hdy)
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left dx dy
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right dx dy
  have hga : dx.natAbs = g * a.natAbs := by rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
  have hgb : dy.natAbs = g * b.natAbs := by rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
  have hgcd_mul : g = g * Nat.gcd a.natAbs b.natAbs := by
    calc g = Nat.gcd dx.natAbs dy.natAbs := rfl
      _ = Nat.gcd (g * a.natAbs) (g * b.natAbs) := by rw [hga, hgb]
      _ = g * Nat.gcd a.natAbs b.natAbs := Nat.gcd_mul_left g _ _
  have hcop : Int.gcd a b = 1 :=
    Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_one]; exact hgcd_mul.symm)
  have hpos : 1 ≤ max a.natAbs b.natAbs := by
    by_contra h0
    have ha0 : a.natAbs = 0 := by omega
    have hb0 : b.natAbs = 0 := by omega
    have : Int.gcd a b = 0 := by change Nat.gcd a.natAbs b.natAbs = 0; simp [ha0, hb0]
    omega
  have hle : max a.natAbs b.natAbs ≤ max dx.natAbs dy.natAbs := by
    have h1 : a.natAbs ≤ dx.natAbs := hga ▸ Nat.le_mul_of_pos_left _ hg_pos
    have h2 : b.natAbs ≤ dy.natAbs := hgb ▸ Nat.le_mul_of_pos_left _ hg_pos
    omega
  refine ⟨a, b, hcop, hpos, hle, fun u v huv => ?_⟩
  have h1 : (g : ℤ) * (a * v) = (g : ℤ) * (b * u) := by
    calc (g : ℤ) * (a * v) = dx * v := by rw [ha]; ring
      _ = dy * u := huv
      _ = (g : ℤ) * (b * u) := by rw [hb]; ring
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') h1

private lemma e798_mod_eq_of_natAbs_dvd {d x y : ℕ}
    (hd : d ∣ ((x : ℤ) - (y : ℤ)).natAbs) : x % d = y % d := by
  rcases le_total y x with hyx | hxy
  · have hd' : d ∣ x - y := by
      rwa [show ((x : ℤ) - (y : ℤ)).natAbs = x - y by omega] at hd
    obtain ⟨k, hk⟩ := hd'
    rw [show x = y + d * k by omega, Nat.add_mul_mod_self_left]
  · have hd' : d ∣ y - x := by
      rwa [show ((x : ℤ) - (y : ℤ)).natAbs = y - x by omega] at hd
    obtain ⟨k, hk⟩ := hd'
    rw [show y = x + d * k by omega, Nat.add_mul_mod_self_left]

private lemma e798_line_card_axis {n : ℕ} {p : ℕ × ℕ} {a b : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (ha : 1 ≤ a.natAbs) :
    a.natAbs * ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun x => a * ((x.2 : ℤ) - p.2) = b * ((x.1 : ℤ) - p.1))).card ≤ n + a.natAbs := by
  let S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun x => a * ((x.2 : ℤ) - p.2) = b * ((x.1 : ℤ) - p.1))
  have hmod : ∀ x ∈ S, x.1 % a.natAbs = p.1 % a.natAbs := by
    intro x hx
    have heq := (Finset.mem_filter.mp hx).2
    have hdvd_mul : a.natAbs ∣ b.natAbs * ((x.1 : ℤ) - p.1).natAbs := by
      refine ⟨((x.2 : ℤ) - p.2).natAbs, ?_⟩
      have hna := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_mul] at hna
      exact hna.symm
    exact e798_mod_eq_of_natAbs_dvd (hcop.dvd_of_dvd_mul_left hdvd_mul)
  have ha0 : a ≠ 0 := Int.natAbs_pos.mp ha
  have hcard : S.card ≤ (Finset.Icc 0 (n / a.natAbs)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1 / a.natAbs) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hxG := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      exact ⟨Nat.zero_le _, Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_product.mp hxG).1).2⟩
    · intro x hx y hy hdiv
      have hx' := Finset.mem_coe.mp hx
      have hy' := Finset.mem_coe.mp hy
      have hx1 : x.1 = y.1 := by
        have hmx := Nat.div_add_mod x.1 a.natAbs
        have hmy := Nat.div_add_mod y.1 a.natAbs
        have hm := (hmod x hx').trans (hmod y hy').symm
        dsimp only at hdiv
        rw [← hmx, ← hmy, hdiv, hm]
      have heqx := (Finset.mem_filter.mp hx').2
      have heqy := (Finset.mem_filter.mp hy').2
      have hmul : a * ((x.2 : ℤ) - p.2) = a * ((y.2 : ℤ) - p.2) := by
        rw [heqx, heqy, hx1]
      have hx2z := mul_left_cancel₀ ha0 hmul
      exact Prod.ext hx1 (by omega)
  rw [Nat.card_Icc] at hcard
  have hmul := Nat.mul_le_mul_left a.natAbs hcard
  have hdiv_le := Nat.mul_div_le n a.natAbs
  rw [Nat.sub_zero, mul_add, mul_one] at hmul
  change a.natAbs * S.card ≤ n + a.natAbs
  omega

private lemma e798_line_card_le (n : ℕ) (p : ℕ × ℕ) (a b : ℤ)
    (hcop : Int.gcd a b = 1) (hd_pos : 1 ≤ max a.natAbs b.natAbs) :
    max a.natAbs b.natAbs * ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun x => a * ((x.2 : ℤ) - p.2) = b * ((x.1 : ℤ) - p.1))).card ≤
      n + max a.natAbs b.natAbs := by
  have hcop' : Nat.Coprime a.natAbs b.natAbs := hcop
  rcases le_total b.natAbs a.natAbs with hba | hab
  · rw [max_eq_left hba]
    exact e798_line_card_axis hcop' (by omega)
  · rw [max_eq_right hab]
    let S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun x => a * ((x.2 : ℤ) - p.2) = b * ((x.1 : ℤ) - p.1))
    let S' := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun x => b * ((x.2 : ℤ) - p.swap.2) = a * ((x.1 : ℤ) - p.swap.1))
    have hle : S.card ≤ S'.card := by
      refine Finset.card_le_card_of_injOn Prod.swap ?_ (fun _ _ _ _ h => Prod.swap_injective h)
      intro x hx
      rw [Finset.mem_coe] at hx ⊢
      obtain ⟨hxG, heq⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxG
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx2, hx1⟩, heq.symm⟩
    exact le_trans (Nat.mul_le_mul_left b.natAbs hle) (e798_line_card_axis hcop'.symm (by omega))

private lemma e798_dir_card (d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d).filter
      (fun ab => max ab.1.natAbs ab.2.natAbs = d)).card ≤ 12 * d := by
  let I : Finset ℤ := Finset.Icc (-(d : ℤ)) d
  let E : Finset ℤ := {-(d : ℤ), (d : ℤ)}
  have hsub : (I ×ˢ I).filter (fun ab => max ab.1.natAbs ab.2.natAbs = d) ⊆
      (E ×ˢ I) ∪ (I ×ˢ E) := by
    intro ab hab
    obtain ⟨hmem, hmax⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    rcases le_total ab.2.natAbs ab.1.natAbs with h | h
    · rw [max_eq_left h] at hmax
      refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, hb⟩)
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [max_eq_right h] at hmax
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨ha, ?_⟩)
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      omega
  have hI : I.card = 2 * d + 1 := by
    dsimp only [I]; rw [Int.card_Icc]; omega
  have hE : E.card ≤ 2 := Finset.card_le_two
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product, hI] at hc
  nlinarith

private lemma e798_grid_bound {n : ℕ} (hn : 2 ≤ n) (P : Finset (ℕ × ℕ))
    (hP_sub : P ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n)
    (hcov : ∀ x ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
      ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
        ((q.1 : ℤ) - p.1) * ((x.2 : ℤ) - p.2) = ((q.2 : ℤ) - p.2) * ((x.1 : ℤ) - p.1)) :
    n ^ 2 ≤ 2500 * P.card ^ 3 := by
  let G : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have hG_card : G.card = n ^ 2 := by
    dsimp only [G]; rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
  let k : ℕ := P.card
  have hk2 : 2 ≤ k := by
    have h11 : (1, 1) ∈ G := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨p, hp, q, hq, hpq, _⟩ := hcov (1, 1) h11
    have := Finset.card_le_card (show ({p, q} : Finset (ℕ × ℕ)) ⊆ P by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hp
      · rwa [Finset.mem_singleton.mp hz])
    rw [Finset.card_pair hpq] at this
    exact this
  let M : ℕ := Nat.sqrt k
  have hM1 : 1 ≤ M := by
    have : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    exact this
  have hM_le : M * M ≤ k := Nat.sqrt_le k
  have hM_gt : k < (M + 1) * (M + 1) := Nat.lt_succ_sqrt k
  let D : ℕ → Finset (ℤ × ℤ) := fun d =>
    (Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d).filter
      (fun ab => max ab.1.natAbs ab.2.natAbs = d ∧ Int.gcd ab.1 ab.2 = 1)
  let L : ℕ × ℕ → ℤ × ℤ → Finset (ℕ × ℕ) := fun p ab =>
    G.filter (fun x => ab.1 * ((x.2 : ℤ) - p.2) = ab.2 * ((x.1 : ℤ) - p.1))
  let G₁ : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (min M n)).biUnion fun d =>
      P.biUnion fun p => (D d).biUnion fun ab => L p ab
  let Lpair : (ℕ × ℕ) × (ℕ × ℕ) → Finset (ℕ × ℕ) := fun pq =>
    G.filter (fun x =>
      ((pq.2.1 : ℤ) - pq.1.1) * ((x.2 : ℤ) - pq.1.2) =
        ((pq.2.2 : ℤ) - pq.1.2) * ((x.1 : ℤ) - pq.1.1))
  let BigPairs : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧ (M + 1) * (Lpair pq).card ≤ 2 * n)
  let G₂ : Finset (ℕ × ℕ) := BigPairs.biUnion Lpair
  have hG_sub : G ⊆ G₁ ∪ G₂ := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq, hcross⟩ := hcov x hx
    have hne_z : (q.1 : ℤ) - p.1 ≠ 0 ∨ (q.2 : ℤ) - p.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hpq (Prod.ext (by omega) (by omega))
    obtain ⟨a, b, hcop, hd_pos, hd_le, hred⟩ := e798_prim _ _ hne_z
    let d := max a.natAbs b.natAbs
    have hpG := Finset.mem_product.mp (hP_sub hp)
    have hqG := Finset.mem_product.mp (hP_sub hq)
    have hp1 := Finset.mem_Icc.mp hpG.1; have hp2 := Finset.mem_Icc.mp hpG.2
    have hq1 := Finset.mem_Icc.mp hqG.1; have hq2 := Finset.mem_Icc.mp hqG.2
    have hd_n : d ≤ n := by dsimp only [d]; omega
    by_cases hdM : d ≤ M
    · refine Finset.mem_union_left _ ?_
      refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, le_min hdM hd_n⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩, rfl, hcop⟩
      · exact Finset.mem_filter.mpr ⟨hx, hred _ _ hcross⟩
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.mpr ⟨(p, q), ?_, Finset.mem_filter.mpr ⟨hx, hcross⟩⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hp, hq⟩, hpq, ?_⟩
      have hsub_L : Lpair (p, q) ⊆ L p (a, b) := fun y hy =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hred _ _ (Finset.mem_filter.mp hy).2⟩
      have hline := e798_line_card_le n p a b hcop hd_pos
      calc (M + 1) * (Lpair (p, q)).card
          ≤ d * (Lpair (p, q)).card := Nat.mul_le_mul_right _ (by omega)
        _ ≤ d * (L p (a, b)).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub_L)
        _ ≤ n + d := hline
        _ ≤ 2 * n := by omega
  have hG1_card : G₁.card ≤ 24 * k * M * n := by
    have hstep : ∀ d ∈ Finset.Icc 1 (min M n), ∀ p ∈ P,
        ((D d).biUnion (fun ab => L p ab)).card ≤ 24 * n := by
      intro d hd p _
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdn : d ≤ n := le_trans (Finset.mem_Icc.mp hd).2 (min_le_right _ _)
      have hD_le : (D d).card ≤ 12 * d :=
        (Finset.card_le_card (fun ab hab => by
          obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hab
          exact Finset.mem_filter.mpr ⟨h1, h2⟩)).trans (e798_dir_card d hd1)
      have hmul : d * ((D d).biUnion (fun ab => L p ab)).card ≤ d * (24 * n) := by
        calc d * ((D d).biUnion (fun ab => L p ab)).card
            ≤ d * ∑ ab ∈ D d, (L p ab).card := Nat.mul_le_mul_left d Finset.card_biUnion_le
          _ = ∑ ab ∈ D d, d * (L p ab).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _ab ∈ D d, (2 * n) := Finset.sum_le_sum fun ab hab => by
              obtain ⟨_, hmax, hcop⟩ := Finset.mem_filter.mp hab
              have hline := e798_line_card_le n p ab.1 ab.2 hcop (by omega)
              rw [hmax] at hline
              change d * (L p ab).card ≤ n + d at hline
              omega
          _ = (D d).card * (2 * n) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (12 * d) * (2 * n) := Nat.mul_le_mul_right _ hD_le
          _ = d * (24 * n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc G₁.card
        ≤ ∑ d ∈ Finset.Icc 1 (min M n),
            (P.biUnion fun p => (D d).biUnion fun ab => L p ab).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 1 (min M n),
            ∑ p ∈ P, ((D d).biUnion fun ab => L p ab).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Icc 1 (min M n), ∑ _p ∈ P, (24 * n) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun p hp => hstep d hd p hp
      _ = (Finset.Icc 1 (min M n)).card * (k * (24 * n)) := by
          simp [Finset.sum_const, smul_eq_mul, k]
      _ ≤ M * (k * (24 * n)) := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]
          omega
      _ = 24 * k * M * n := by ring
  have hG2_card : (M + 1) * G₂.card ≤ 2 * k ^ 2 * n := by
    have hBP : BigPairs.card ≤ k ^ 2 := by
      calc BigPairs.card ≤ (P ×ˢ P).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = k ^ 2 := by rw [Finset.card_product, sq]
    calc (M + 1) * G₂.card
        ≤ (M + 1) * ∑ pq ∈ BigPairs, (Lpair pq).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ pq ∈ BigPairs, (M + 1) * (Lpair pq).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _pq ∈ BigPairs, (2 * n) :=
          Finset.sum_le_sum fun pq hpq => (Finset.mem_filter.mp hpq).2.2
      _ = BigPairs.card * (2 * n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k ^ 2 * (2 * n) := Nat.mul_le_mul_right _ hBP
      _ = 2 * k ^ 2 * n := by ring
  have hsum : n ^ 2 ≤ G₁.card + G₂.card := by
    rw [← hG_card]
    exact (Finset.card_le_card hG_sub).trans (Finset.card_union_le _ _)
  have hMM : (M + 1) * M ≤ 2 * k := by nlinarith
  have hcomb : (M + 1) * n ^ 2 ≤ 50 * k ^ 2 * n := by
    calc (M + 1) * n ^ 2
        ≤ (M + 1) * (G₁.card + G₂.card) := Nat.mul_le_mul_left _ hsum
      _ = (M + 1) * G₁.card + (M + 1) * G₂.card := mul_add _ _ _
      _ ≤ (M + 1) * (24 * k * M * n) + 2 * k ^ 2 * n :=
          add_le_add (Nat.mul_le_mul_left _ hG1_card) hG2_card
      _ = 24 * k * ((M + 1) * M) * n + 2 * k ^ 2 * n := by ring
      _ ≤ 24 * k * (2 * k) * n + 2 * k ^ 2 * n := by
          apply add_le_add _ le_rfl
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ hMM
      _ = 50 * k ^ 2 * n := by ring
  have hlin : (M + 1) * n ≤ 50 * k ^ 2 := by
    have : ((M + 1) * n) * n ≤ (50 * k ^ 2) * n := by
      calc ((M + 1) * n) * n = (M + 1) * n ^ 2 := by ring
        _ ≤ 50 * k ^ 2 * n := hcomb
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hsq : k * n ^ 2 ≤ k * (2500 * k ^ 3) := by
    calc k * n ^ 2
        ≤ ((M + 1) * (M + 1)) * n ^ 2 := Nat.mul_le_mul_right _ hM_gt.le
      _ = ((M + 1) * n) * ((M + 1) * n) := by ring
      _ ≤ (50 * k ^ 2) * (50 * k ^ 2) := Nat.mul_le_mul hlin hlin
      _ = k * (2500 * k ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left hsq (by omega)

theorem erdos_798.variants.lower_bound :
    (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) =O[atTop] (fun n : ℕ => (t n : ℝ)) := by
  classical
  rw [Asymptotics.isBigO_iff]
  refine ⟨14, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hne : {k | ∃ S : Set (ℝ × ℝ), IsLineCover n S ∧ S.ncard = k}.Nonempty := by
    refine ⟨(gridPoints n).ncard, gridPoints n, ⟨Set.Subset.rfl, fun x hx => ?_⟩, rfl⟩
    by_cases hx1 : x = ((1 : ℝ), (1 : ℝ))
    · refine ⟨x, hx, ((2 : ℝ), (1 : ℝ)), ⟨2, 1, by omega, hn, le_rfl, by omega, by simp⟩, ?_, ?_⟩
      · rw [hx1]; intro h; have := congrArg Prod.fst h; norm_num at this
      · rw [show ({x, ((2 : ℝ), (1 : ℝ)), x} : Set (ℝ × ℝ)) = {x, ((2 : ℝ), (1 : ℝ))} by
          ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
        exact collinear_pair ℝ _ _
    · refine ⟨x, hx, ((1 : ℝ), (1 : ℝ)), ⟨1, 1, le_rfl, by omega, le_rfl, by omega, by simp⟩,
        hx1, ?_⟩
      rw [show ({x, ((1 : ℝ), (1 : ℝ)), x} : Set (ℝ × ℝ)) = {x, ((1 : ℝ), (1 : ℝ))} by
        ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
      exact collinear_pair ℝ _ _
  obtain ⟨S, ⟨hS_sub, hS_cov⟩, hS_card⟩ := Nat.sInf_mem hne
  let emb : ℕ × ℕ → ℝ × ℝ := fun ij => ((ij.1 : ℝ), (ij.2 : ℝ))
  have hemb_inj : Function.Injective emb := fun a b h => by
    have h1 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
    have h2 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ij => emb ij ∈ S)
  have hPS : (P.image emb : Set (ℝ × ℝ)) = S := by
    ext y
    simp only [Finset.mem_coe, Finset.mem_image, P, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · rintro ⟨ij, ⟨_, hij⟩, rfl⟩; exact hij
    · intro hy
      obtain ⟨i, j, hi1, hin, hj1, hjn, rfl⟩ := hS_sub hy
      exact ⟨(i, j), ⟨⟨⟨hi1, hin⟩, ⟨hj1, hjn⟩⟩, hy⟩, rfl⟩
  have hP_card : P.card = t n := by
    dsimp only [t]
    rw [← hS_card, ← hPS, Set.ncard_coe_finset, Finset.card_image_of_injective _ hemb_inj]
  have hP_cov : ∀ x ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
      ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
        ((q.1 : ℤ) - p.1) * ((x.2 : ℤ) - p.2) = ((q.2 : ℤ) - p.2) * ((x.1 : ℤ) - p.1) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have hxG : emb x ∈ gridPoints n :=
      ⟨x.1, x.2, (Finset.mem_Icc.mp hx1).1, (Finset.mem_Icc.mp hx1).2,
        (Finset.mem_Icc.mp hx2).1, (Finset.mem_Icc.mp hx2).2, rfl⟩
    obtain ⟨p', hp', q', hq', hpq', hcol⟩ := hS_cov (emb x) hxG
    rw [← hPS, Finset.mem_coe, Finset.mem_image] at hp' hq'
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨q, hq, rfl⟩ := hq'
    exact ⟨p, hp, q, hq, fun h => hpq' (congrArg emb h), e798_collinear_cross hcol⟩
  have hnat : n ^ 2 ≤ 2500 * (t n) ^ 3 := by
    rw [← hP_card]
    exact e798_grid_bound hn P (Finset.filter_subset _ _) hP_cov
  have hpow3 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (14 * (t n : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
      show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num, Real.rpow_two]
    have hr : (n : ℝ) ^ 2 ≤ 2500 * (t n : ℝ) ^ 3 := by exact_mod_cast hnat
    have ht0 : (0 : ℝ) ≤ (t n : ℝ) ^ 3 := by positivity
    linarith [show (14 * (t n : ℝ)) ^ 3 = 2744 * (t n : ℝ) ^ 3 by ring]
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow3

end OpenProofs.Erdos798
