import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card

/-! # Forced edges in finite graphs -/

/- Perfect matchings in a graph of minimum degree at least half the vertex count -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Pairings

structure Pairing (V : Type) where
  mate : V → V
  back : ∀ x, mate (mate x) = x
  distinct : ∀ x, mate x ≠ x

variable {V : Type}

theorem mateInj (m : Pairing V) : Function.Injective m.mate := Function.Involutive.injective m.back

theorem mateEq (m : Pairing V) {x y : V} : m.mate x = y ↔ x = m.mate y :=
  ⟨fun h => (m.back x).symm.trans (congrArg m.mate h), fun h => (congrArg m.mate h).trans (m.back y)⟩

instance pairingFinite [Finite V] : Finite (Pairing V) :=
  Finite.of_injective Pairing.mate (fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by cases h; rfl)

theorem initialPairing {N : ℕ} (hN : Even N) : Nonempty (Pairing (Fin N)) := by
  refine ⟨⟨Fin.rev, Fin.rev_rev, ?_⟩⟩
  intro x hx
  obtain ⟨m,hm⟩ := hN
  have h := congrArg Fin.val hx
  have hlt := x.isLt
  simp only [Fin.val_rev] at h
  omega

theorem switchPairs (m : Pairing V) (u w : V) (hwu : w ≠ u) :
    ∃ m' : Pairing V, m'.mate u = w ∧ m'.mate w = u ∧
      m'.mate (m.mate u) = m.mate w ∧ m'.mate (m.mate w) = m.mate u ∧
      ∀ x, x ≠ u → x ≠ w → x ≠ m.mate u → x ≠ m.mate w → m'.mate x = m.mate x := by
  classical
  let e := Equiv.swap (m.mate u) w
  let m' : Pairing V := {
    mate := fun x => e (m.mate (e x))
    back := fun x => by simp [e, m.back]
    distinct := fun x h => m.distinct (e x) (by simpa [e] using congrArg e h) }
  have hu : e u = u := Equiv.swap_apply_of_ne_of_ne (Ne.symm (m.distinct u)) (Ne.symm hwu)
  have ht : e (m.mate w) = m.mate w := Equiv.swap_apply_of_ne_of_ne
    (fun h => hwu (mateInj m h)) (m.distinct w)
  refine ⟨m',?_,?_,?_,?_,?_⟩
  · change e (m.mate (e u)) = w
    rw [hu]; exact Equiv.swap_apply_left ..
  · change e (m.mate (e w)) = u
    rw [show e w = m.mate u from Equiv.swap_apply_right ..,m.back,hu]
  · change e (m.mate (e (m.mate u))) = m.mate w
    rw [show e (m.mate u) = w from Equiv.swap_apply_left ..,ht]
  · change e (m.mate (e (m.mate w))) = m.mate u
    rw [ht,m.back]; exact Equiv.swap_apply_right ..
  · intro x hxu hxw hxv hxt
    have ex : e x = x := Equiv.swap_apply_of_ne_of_ne hxv hxw
    change e (m.mate (e x)) = m.mate x
    rw [ex]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hxu (mateInj m h)) (mt (mateEq m).mp hxt)

theorem densePairing [Fintype V] (hm : Nonempty (Pairing V)) (g : V → V → Prop)
    [DecidableRel g] (sym : ∀ {u v}, g u v → g v u) (ir : ∀ u, ¬ g u u)
    (degree : ∀ u, Fintype.card V ≤ 2 * (Finset.univ.filter (g u)).card) :
    ∃ m : Pairing V, ∀ u, g u (m.mate u) := by
  classical
  let _ := hm
  let good (m : Pairing V) := Finset.univ.filter fun u => g u (m.mate u)
  obtain ⟨m,hmax⟩ := Finite.exists_max (fun m : Pairing V => (good m).card)
  refine ⟨m,?_⟩
  intro u
  by_contra hbad
  let v := m.mate u
  let A := Finset.univ.filter (g u)
  let B := (Finset.univ.filter (g v)).image m.mate
  have hb (w : V) : w ∈ B ↔ g v (m.mate w) := by
    simp only [B,Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t,ht,rfl⟩; simpa only [m.back] using ht
    · intro h; exact ⟨_,h,m.back w⟩
  obtain ⟨w,hwa,hwb⟩ : ∃ w, w ∈ A ∧ w ∈ B := by
    by_contra! h
    have hd : Disjoint A B := Finset.disjoint_left.mpr h
    have hsub : A ∪ B ⊆ Finset.univ.erase u := by
      intro w hw
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      intro e
      subst w
      rcases Finset.mem_union.mp hw with h | h
      · exact ir _ (Finset.mem_filter.mp h).2
      · exact ir _ ((hb u).mp h)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ] at hc
    have hbcard : B.card = (Finset.univ.filter (g v)).card := Finset.card_image_of_injective _ (mateInj m)
    rw [hbcard] at hc
    have h1 := degree u
    have h2 := degree v
    change Fintype.card V ≤ 2 * A.card at h1
    have hpos := Fintype.card_pos_iff.mpr (Nonempty.intro u)
    omega
  have guw : g u w := (Finset.mem_filter.mp hwa).2
  have gvt : g (m.mate u) (m.mate w) := (hb w).mp hwb
  have hwu : w ≠ u := fun h => ir u (h ▸ guw)
  have hwv : w ≠ m.mate u := fun h => hbad (h ▸ guw)
  obtain ⟨m',hu,hw,hv,ht,hrest⟩ := switchPairs m u w hwu
  have hs : good m ⊆ good m' := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases h : x = u
    · simpa only [h,hu] using guw
    by_cases h' : x = w
    · simpa only [h',hw] using sym guw
    by_cases h'' : x = m.mate u
    · simpa only [h'',hv] using gvt
    by_cases h''' : x = m.mate w
    · simpa only [h''',ht] using sym gvt
    rw [hrest x h h' h'' h''']
    exact (Finset.mem_filter.mp hx).2
  have hnew : u ∈ good m' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hu] using guw⟩
  have hold : u ∉ good m := fun h => hbad (Finset.mem_filter.mp h).2
  exact (Nat.not_lt_of_ge (hmax m')) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hs,fun e => hold (e ▸ hnew)⟩))

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Pairings

/- Counting edges with unique incident colors -/

namespace OpenProofs.Lib.MonochromaticQuantumGraph10x7Degrees

variable {V : Type} {D : ℕ}

def uniqueLabel (c : V → V → Fin D) (u v : V) : Prop :=
  ∀ w, w ≠ u → c u w = c u v → w = v

def forcedEdge (c : V → V → Fin D) (u v : V) : Prop :=
  u ≠ v ∧ (uniqueLabel c u v ∨ uniqueLabel c v u)

theorem forcedSym (c : V → V → Fin D) {u v : V} (h : forcedEdge c u v) :
    forcedEdge c v u := ⟨Ne.symm h.1, h.2.symm⟩

theorem manyForced [Fintype V] (c : V → V → Fin D)
    (occurs : ∀ u i, ∃ v, v ≠ u ∧ c u v = i)
    (hD : 3 * Fintype.card V ≤ 4 * D + 2) (u : V) :
    letI := Classical.decPred (forcedEdge c u)
    Fintype.card V ≤ 2 * (Finset.univ.filter (forcedEdge c u)).card := by
  classical
  choose g hg hc using occurs u
  have inj : Function.Injective g := fun i j h => (hc i).symm.trans ((congrArg (c u) h).trans (hc j))
  let selected := Finset.univ.image g
  let rest := Finset.univ.erase u \ selected
  let keep := Finset.univ \ rest.image (c u)
  have hsel : selected ⊆ Finset.univ.erase u := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    simp [hg i]
  have hsize : selected.card = D := by simp [selected,Finset.card_image_of_injective _ inj]
  have hrest : rest.card = Fintype.card V - 1 - D := by
    rw [show rest = _ from rfl, Finset.card_sdiff_of_subset hsel, hsize, Finset.card_erase_of_mem
      (Finset.mem_univ u), Finset.card_univ]
  have hkeep : keep.card = D - (rest.image (c u)).card := by
    simp only [keep, Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hsub : keep.image g ⊆ Finset.univ.filter (forcedEdge c u) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm (hg i), Or.inl ?_⟩
    intro w hwu he
    have heq : c u w = i := he.trans (hc i)
    by_cases hw : w ∈ selected
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
      exact congrArg g ((hc j).symm.trans heq)
    · have hm : w ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwu,Finset.mem_univ _⟩,hw⟩
      exact ((Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨w, hm, heq⟩)).elim
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj] at h1
  have h2 := Finset.card_image_le (s := rest) (f := c u)
  have h3 := Finset.card_le_card hsel
  rw [hsize, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h3
  have hn := Fintype.card_pos_iff.mpr (Nonempty.intro u)
  omega

end OpenProofs.Lib.MonochromaticQuantumGraph10x7Degrees
