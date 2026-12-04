import FormalConjectures.ErdosProblems.«1084»
import OpenProofs.Lib.PennyGraphs
/-! Unit-distance edge counting by deletion of a vertex of degree at most three. -/
open Finset
open scoped EuclideanGeometry
namespace OpenProofs.Lib.PennyEdges

theorem sym_pair_distance {X : Type*} [MetricSpace X] (a b : X) :
    dist (s(a,b) : Sym2 X).out.1 (s(a,b) : Sym2 X).out.2 = dist a b := by
  have he : s((s(a,b) : Sym2 X).out.1, (s(a,b) : Sym2 X).out.2) = s(a,b) :=
    Quot.out_eq _
  rcases Sym2.eq_iff.mp he with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2,dist_comm]

theorem unitDistNum_insert_le {X : Type*} [MetricSpace X] [DecidableEq X] (a : X) (s : Finset X) :
    unitDistNum (insert a s) ≤ unitDistNum s +
      ((insert a s).filter (fun b => dist a b = 1)).card := by
  classical
  let F := fun t : Finset X => t.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
  let N := (insert a s).filter (fun b => dist a b = 1)
  have hsub : F (insert a s) ⊆ F s ∪ N.image (fun b => s(a,b)) := by
    intro p hp
    obtain ⟨hpm,hpd⟩ := mem_filter.mp hp
    rw [sym2_insert] at hpm
    rcases mem_union.mp hpm with hm | hm
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨b,mem_filter.mpr ⟨hb,?_⟩,rfl⟩
      simpa only [sym_pair_distance] using hpd
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hpd⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le) _))

theorem low_degree (s : Finset ℝ²) (hs : s.Nonempty)
    (hsep : (s : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y)) :
    ∃ a ∈ s, (s.filter (fun b => dist a b = 1)).card ≤ 3 := by
  classical
  let G := SimpleGraph.UnitDistancePlaneGraph (s : Set ℝ²)
  have hd := OpenProofs.Lib.PennyGraphs.penny_degenerate s hsep
  have hu : (univ : Finset ↥(s : Set ℝ²)).Nonempty := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨⟨a,ha⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := hd univ hu
  refine ⟨a.val,a.property,?_⟩
  have he : (s.filter (fun b => dist a.val b = 1)).subtype (fun b => b ∈ s) =
      G.neighborsWithin univ a := by
    ext b
    simp only [SimpleGraph.neighborsWithin,G,SimpleGraph.UnitDistancePlaneGraph,
      mem_filter,mem_subtype,mem_univ,true_and]
    simp [Subtype.dist_eq]
  have hc : ((s.filter (fun b => dist a.val b = 1)).subtype (fun b => b ∈ s)).card =
      (s.filter (fun b => dist a.val b = 1)).card := by
    rw [card_subtype]
    congr 1
    ext b
    simp only [mem_filter]
    tauto
  rw [← hc,he]
  exact ha

theorem unitDistNum_add_three_le (s : Finset ℝ²)
    (hsep : (s : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y))
    (hs : s.Nonempty) : unitDistNum s + 3 ≤ 3 * s.card := by
  classical
  have hall : ∀ s : Finset ℝ²,
      (s : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) →
      unitDistNum s + 3 ≤ 3 * s.card + if s = ∅ then 3 else 0 := by
    intro s
    refine Finset.strongInductionOn s ?_
    intro s ih hsep
    by_cases he : s = ∅
    · subst s
      simp [unitDistNum]
    obtain ⟨a,ha,hdeg⟩ := low_degree s (nonempty_iff_ne_empty.mpr he) hsep
    have hers : s.erase a ⊂ s := erase_ssubset ha
    have hsepr : ((s.erase a : Finset ℝ²) : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) :=
      hsep.mono (by exact_mod_cast erase_subset a s)
    have hi := ih (s.erase a) hers hsepr
    have hiu := unitDistNum_insert_le a (s.erase a)
    rw [insert_erase ha] at hiu
    have hc : s.card = (s.erase a).card + 1 := by rw [card_erase_of_mem ha]; have := card_pos.mpr ⟨a,ha⟩; omega
    by_cases hr : s.erase a = ∅
    · have hsingle : s = {a} := by simpa [hr] using (insert_erase ha).symm
      subst s
      simp [unitDistNum,Sym2.diag]
    · rw [if_neg he]
      rw [if_neg hr] at hi
      omega
  have hh := hall s hsep
  rw [if_neg (nonempty_iff_ne_empty.mp hs)] at hh
  omega


theorem unitDistNum_strict_bound (s : Finset ℝ²)
    (hsep : (s : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y))
    (hs : s.Nonempty) : unitDistNum s < 3 * s.card := by
  have h := unitDistNum_add_three_le s hsep hs
  omega

 theorem separated_real {s : Finset ℝ²} (h : Metric.IsSeparated' 1 (s : Set ℝ²)) :
    (s : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) := by
  intro x hx y hy hxy
  apply (ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist x y)).mp
  simpa only [ENNReal.ofReal_one, edist_dist] using h hx hy hxy

 theorem easy_upper (n : ℕ) (hn : n ≠ 0) : Erdos1084.f 2 n < 3*n := by
  have hb : Erdos1084.f 2 n ≤ 3*n-1 := by
    unfold Erdos1084.f
    refine ciSup_le' fun s => ciSup_le' fun hcard => ciSup_le' fun hsep => ?_
    have hs : s.Nonempty := card_pos.mp (by omega)
    have hh := unitDistNum_strict_bound s (separated_real hsep) hs
    rw [hcard] at hh
    omega
  omega
end OpenProofs.Lib.PennyEdges
