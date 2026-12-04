import FormalConjectures.ErdosProblems.«761»

/-!
# `Erdos761.erdos_761.variants.parts_ii_imp_i`

Upstream: `Erdos761.erdos_761.variants.parts_ii_imp_i` (category research solved), `FormalConjectures/ErdosProblems/761.lean` line 96.
Proof idea: First, `Dicolorable` pulls back along any injective graph homomorphism `H →g G` (into a
finite graph `G`) by extending any orientation of `H` to all other edges of `G` using a linear order
from `Fintype.equivFin V`; this immediately gives `dichromaticNumber H.coe ≤ dichromaticNumber G`
for every subgraph `H`. Second, by induction on `k`, the iterated directed-`3`-cycle blow-up
tournament `T_k` (`T_0 = K_1`, `T_{k+1} = C⃗_3[T_k]`) on `3 ^ k` vertices admits no acyclic
`k`-colouring: in any `(k + 1)`-colouring of `T_{k+1}`, if some block avoids colour `0` it induces
an acyclic `k`-colouring of `T_k`, and otherwise picking a colour-`0` vertex from each of the three
blocks creates a monochromatic directed `3`-cycle. Now given `k`, obtain `m₀` from the hypothesis
and set `m = m₀ * 3 ^ k`. If `m₀ ≤ G.cochromaticNumber`, conclude by hypothesis and subgraph
monotonicity. Otherwise `G` admits a `q`-cocolouring with `q < m₀`: if some clique colour class has
at least `3 ^ k` vertices, embedding `T_k` shows `k ≤ dichromaticNumber G`; else giving each
independent class `1` colour and each clique class distinct colours in `Fin (3 ^ k)` produces a
proper `(q * 3 ^ k)`-colouring of `G`, contradicting `m₀ * 3 ^ k ≤ G.chromaticNumber`.
-/

open Erdos761

namespace OpenProofs.Erdos761

private lemma erdos761_transGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hmap : ∀ a b, r a b → s (f a) (f b)) {x y : α}
    (h : Relation.TransGen r x y) : Relation.TransGen s (f x) (f y) := by
  induction h with
  | single hxy => exact Relation.TransGen.single (hmap _ _ hxy)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hmap _ _ hbc)

private lemma erdos761_dicolorable_mono {V : Type*} {G : SimpleGraph V} {r k : ℕ}
    (hrk : r ≤ k) (h : Dicolorable G r) : Dicolorable G k := by
  intro D hD
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨fun v => Fin.castLE hrk (c v), fun i v hv => ?_⟩
  by_cases hi : i.val < r
  · refine hc ⟨i.val, hi⟩ v ?_
    refine erdos761_transGen_map id (fun a b ⟨ha, hb, hab⟩ => ?_) hv
    exact ⟨Fin.ext (congrArg (fun z : Fin k => z.val) ha),
      Fin.ext (congrArg (fun z : Fin k => z.val) hb), hab⟩
  · cases hv with
    | single hstep =>
      have hv_eq : (c v).val = i.val := congrArg (fun z : Fin k => z.val) hstep.1
      have := (c v).isLt
      omega
    | tail _ hstep =>
      have hv_eq : (c v).val = i.val := congrArg (fun z : Fin k => z.val) hstep.2.1
      have := (c v).isLt
      omega

private lemma erdos761_dicolorable_of_inj_hom {W V : Type*} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    (f : W → V) (hf_inj : Function.Injective f) (hf_adj : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    {r : ℕ} (hG : Dicolorable G r) : Dicolorable H r := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  intro DH hDH
  let P : V → V → Prop := fun x y => ∃ u v : W, f u = x ∧ f v = y ∧ H.Adj u v
  have hP_symm : ∀ x y, P x y → P y x := by
    rintro x y ⟨u, v, rfl, rfl, huv⟩
    exact ⟨v, u, rfl, rfl, huv.symm⟩
  let DG : Digraph V :=
    { Adj := fun x y =>
        G.Adj x y ∧ if P x y then ∃ u v : W, f u = x ∧ f v = y ∧ DH.Adj u v else e x < e y }
  have hDG_ori : DG.IsOrientation G := by
    refine ⟨fun _ _ h => h.1, fun x y hxy => ?_⟩
    have hyx : G.Adj y x := hxy.symm
    change (G.Adj x y ∧ _) ↔ ¬ (G.Adj y x ∧ _)
    by_cases hP : P x y
    · have hPy : P y x := hP_symm x y hP
      rw [if_pos hP, if_pos hPy]
      obtain ⟨u, v, rfl, rfl, huv⟩ := hP
      have hiff1 : (∃ u' v' : W, f u' = f u ∧ f v' = f v ∧ DH.Adj u' v') ↔ DH.Adj u v :=
        ⟨fun ⟨_, _, hu, hv, h⟩ => by rw [← hf_inj hu, ← hf_inj hv]; exact h,
         fun h => ⟨u, v, rfl, rfl, h⟩⟩
      have hiff2 : (∃ u' v' : W, f u' = f v ∧ f v' = f u ∧ DH.Adj u' v') ↔ DH.Adj v u :=
        ⟨fun ⟨_, _, hu, hv, h⟩ => by rw [← hf_inj hu, ← hf_inj hv]; exact h,
         fun h => ⟨v, u, rfl, rfl, h⟩⟩
      simp only [hxy, hyx, true_and, hiff1, hiff2]
      exact hDH.2 u v huv
    · have hPy : ¬ P y x := fun h => hP (hP_symm y x h)
      rw [if_neg hP, if_neg hPy]
      simp only [hxy, hyx, true_and]
      have hne : e x ≠ e y := e.injective.ne (G.ne_of_adj hxy)
      exact ⟨fun hlt => not_lt.mpr hlt.le, fun hnot => lt_of_le_of_ne (le_of_not_gt hnot) hne⟩
  have hDG_map : ∀ u v : W, DH.Adj u v → DG.Adj (f u) (f v) := by
    intro u v huv
    have hH : H.Adj u v := hDH.1 u v huv
    have hP : P (f u) (f v) := ⟨u, v, rfl, rfl, hH⟩
    exact ⟨hf_adj u v hH, by rw [if_pos hP]; exact ⟨u, v, rfl, rfl, huv⟩⟩
  obtain ⟨c, hc⟩ := hG DG hDG_ori
  refine ⟨fun w => c (f w), fun i w hw => hc i (f w) ?_⟩
  exact erdos761_transGen_map f (fun a b ⟨ha, hb, hab⟩ => ⟨ha, hb, hDG_map a b hab⟩) hw

private lemma erdos761_dichromaticNumber_subgraph_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (H : G.Subgraph) :
    dichromaticNumber H.coe ≤ dichromaticNumber G := by
  refine le_iInf₂ fun r hr => ?_
  exact dichromaticNumber_le
    (erdos761_dicolorable_of_inj_hom Subtype.val Subtype.val_injective
      (fun _ _ h => H.adj_sub h) hr)

private def erdos761_c3 (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private instance (a b : Fin 3) : Decidable (erdos761_c3 a b) := by
  unfold erdos761_c3; infer_instance

private lemma erdos761_c3_irrefl : ∀ a : Fin 3, ¬ erdos761_c3 a a := by decide

private lemma erdos761_c3_tour :
    ∀ a b : Fin 3, a ≠ b → (erdos761_c3 a b ↔ ¬ erdos761_c3 b a) := by decide

private lemma erdos761_exists_hard_tournament :
    ∀ k : ℕ, ∃ (W : Type) (_ : Fintype W) (D : Digraph W),
      Fintype.card W = 3 ^ k ∧
      D.IsOrientation (⊤ : SimpleGraph W) ∧
      ∀ c : W → Fin k, ∃ i : Fin k, ¬ IsAcyclicOn D {w | c w = i} := by
  intro k
  induction k with
  | zero =>
    refine ⟨Fin 1, inferInstance, ⟨fun _ _ => False⟩, by simp, ?_, fun c => Fin.elim0 (c 0)⟩
    refine ⟨fun _ _ h => False.elim h, fun u v huv => ?_⟩
    exact absurd (Fin.ext (by have := u.isLt; have := v.isLt; omega)) huv
  | succ k ih =>
    obtain ⟨W, _, D, hWcard, hD_ori, hD_hard⟩ := ih
    let D' : Digraph (Fin 3 × W) :=
      { Adj := fun p q => erdos761_c3 p.1 q.1 ∨ (p.1 = q.1 ∧ D.Adj p.2 q.2) }
    refine ⟨Fin 3 × W, inferInstance, D', ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, hWcard, pow_succ, mul_comm]
    · refine ⟨fun p q hpq => ?_, fun p q hpq => ?_⟩
      · rcases hpq with hc3 | ⟨_, hD⟩
        · exact fun heq => erdos761_c3_irrefl q.1 (by rwa [heq] at hc3)
        · exact fun heq => hD_ori.1 p.2 q.2 hD (congrArg Prod.snd heq)
      · change (erdos761_c3 p.1 q.1 ∨ p.1 = q.1 ∧ D.Adj p.2 q.2) ↔
            ¬ (erdos761_c3 q.1 p.1 ∨ q.1 = p.1 ∧ D.Adj q.2 p.2)
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun heq => hpq (Prod.ext h1 heq)
          simp only [h1, erdos761_c3_irrefl q.1, true_and, false_or]
          exact hD_ori.2 p.2 q.2 h2
        · have h1' : q.1 ≠ p.1 := Ne.symm h1
          simp only [h1, h1', false_and, or_false]
          exact erdos761_c3_tour p.1 q.1 h1
    · intro c
      by_cases h0 : ∀ a : Fin 3, ∃ x : W, c (a, x) = 0
      · obtain ⟨x₀, hx₀⟩ := h0 0
        obtain ⟨x₁, hx₁⟩ := h0 1
        obtain ⟨x₂, hx₂⟩ := h0 2
        refine ⟨0, fun hacyc => hacyc (0, x₀) ?_⟩
        have s1 : (0, x₀) ∈ {p | c p = 0} ∧ (1, x₁) ∈ {p | c p = 0} ∧
            D'.Adj (0, x₀) (1, x₁) := ⟨hx₀, hx₁, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
        have s2 : (1, x₁) ∈ {p | c p = 0} ∧ (2, x₂) ∈ {p | c p = 0} ∧
            D'.Adj (1, x₁) (2, x₂) := ⟨hx₁, hx₂, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        have s3 : (2, x₂) ∈ {p | c p = 0} ∧ (0, x₀) ∈ {p | c p = 0} ∧
            D'.Adj (2, x₂) (0, x₀) := ⟨hx₂, hx₀, Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        exact Relation.TransGen.tail
          (Relation.TransGen.tail (Relation.TransGen.single s1) s2) s3
      · push Not at h0
        obtain ⟨a, hno⟩ := h0
        let c_sub : W → Fin k := fun x =>
          ⟨(c (a, x)).val - 1, by
            have h1 := (c (a, x)).isLt
            have h2 : (c (a, x)).val ≠ 0 := fun hv => hno x (Fin.ext hv)
            omega⟩
        have hsucc : ∀ (i : Fin k) (x : W), c_sub x = i → c (a, x) = i.succ := by
          intro i x hx
          have hv : (c (a, x)).val - 1 = i.val := congrArg (fun z : Fin k => z.val) hx
          have h2 : (c (a, x)).val ≠ 0 := fun hv0 => hno x (Fin.ext hv0)
          exact Fin.ext (show (c (a, x)).val = i.val + 1 by omega)
        obtain ⟨i, hi⟩ := hD_hard c_sub
        refine ⟨i.succ, fun hacyc => hi fun w hw => hacyc (a, w) ?_⟩
        exact erdos761_transGen_map (fun x : W => (a, x))
          (fun u v ⟨hu, hv, huv⟩ => ⟨hsucc i u hu, hsucc i v hv, Or.inr ⟨rfl, huv⟩⟩) hw

universe u

theorem erdos_761.variants.parts_ii_imp_i :
    (∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.cochromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ dichromaticNumber H.coe) →
    ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ dichromaticNumber G := by
  intro hii k
  obtain ⟨m₀, hm₀⟩ := hii k
  let R := 3 ^ k
  have hR_pos : 0 < R := pow_pos (by omega) k
  refine ⟨m₀ * R, fun V _ G hm => ?_⟩
  by_cases hco : (m₀ : ℕ∞) ≤ G.cochromaticNumber
  · obtain ⟨H, hH⟩ := hm₀ V G hco
    exact hH.trans (erdos761_dichromaticNumber_subgraph_le H)
  · have hex_co : ∃ q : ℕ, G.Cocolorable q ∧ q < m₀ := by
      by_contra hall
      push Not at hall
      apply hco
      unfold SimpleGraph.cochromaticNumber
      exact le_iInf₂ fun q hq => Nat.cast_le.mpr (hall q hq)
    obtain ⟨q, ⟨c, hc⟩, hq_lt⟩ := hex_co
    classical
    let : Fintype V := Fintype.ofFinite V
    let S : Fin q → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
    by_cases hbig : ∃ i : Fin q, G.induce {v | c v = i} = ⊤ ∧ R ≤ (S i).card
    · obtain ⟨i, htop, hScard⟩ := hbig
      obtain ⟨W, _, D, hWcard, hD_ori, hD_hard⟩ := erdos761_exists_hard_tournament k
      let eW : W ≃ Fin R := Fintype.equivFinOfCardEq hWcard
      let eS : Fin (S i).card ≃ ↥(S i) :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (S i))).symm
      let f : W → V := fun w => (eS (Fin.castLE hScard (eW w))).val
      have hf_inj : Function.Injective f := by
        intro w₁ w₂ h
        have h1 : eS (Fin.castLE hScard (eW w₁)) = eS (Fin.castLE hScard (eW w₂)) := Subtype.ext h
        have h2 : Fin.castLE hScard (eW w₁) = Fin.castLE hScard (eW w₂) := eS.injective h1
        have h3 : eW w₁ = eW w₂ := Fin.ext (congrArg (fun z : Fin (S i).card => z.val) h2)
        exact eW.injective h3
      have hf_adj : ∀ u v : W, (⊤ : SimpleGraph W).Adj u v → G.Adj (f u) (f v) := by
        intro u v huv
        have hu : c (f u) = i :=
          (Finset.mem_filter.mp (eS (Fin.castLE hScard (eW u))).property).2
        have hv : c (f v) = i :=
          (Finset.mem_filter.mp (eS (Fin.castLE hScard (eW v))).property).2
        have hne : (⟨f u, hu⟩ : {x | c x = i}) ≠ ⟨f v, hv⟩ :=
          fun heq => huv (hf_inj (congrArg (fun z : {x | c x = i} => z.val) heq))
        have hadj : (G.induce {x | c x = i}).Adj ⟨f u, hu⟩ ⟨f v, hv⟩ := by
          rw [htop]; exact hne
        exact hadj
      unfold dichromaticNumber
      refine le_iInf₂ fun r hr => Nat.cast_le.mpr ?_
      by_contra hlt
      have hrk : r ≤ k := by omega
      have htop_dic : Dicolorable (⊤ : SimpleGraph W) k :=
        erdos761_dicolorable_of_inj_hom f hf_inj hf_adj (erdos761_dicolorable_mono hrk hr)
      obtain ⟨col, hcol⟩ := htop_dic D hD_ori
      obtain ⟨j, hj⟩ := hD_hard col
      exact hj (hcol j)
    · exfalso
      have hsub_ex : ∀ i : Fin q, ∃ g : V → Fin R,
          ∀ v w : V, c v = i → c w = i → G.Adj v w → g v ≠ g w := by
        intro i
        rcases hc i with hbot | htop
        · refine ⟨fun _ => ⟨0, hR_pos⟩, fun v w hv hw hvw => ?_⟩
          have hadj : (G.induce {x | c x = i}).Adj ⟨v, hv⟩ ⟨w, hw⟩ := hvw
          rw [hbot] at hadj
          exact False.elim hadj
        · have hlt : (S i).card < R := by
            by_contra hge
            exact hbig ⟨i, htop, by omega⟩
          let ei : ↥(S i) ≃ Fin (S i).card :=
            Fintype.equivFinOfCardEq (Fintype.card_coe (S i))
          refine ⟨fun v => if hv : v ∈ S i then Fin.castLE (by omega) (ei ⟨v, hv⟩) else ⟨0, hR_pos⟩,
            fun v w hv hw hvw heq => ?_⟩
          have hvS : v ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          have hwS : w ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
          dsimp only at heq
          rw [dif_pos hvS, dif_pos hwS] at heq
          have heq' : ei ⟨v, hvS⟩ = ei ⟨w, hwS⟩ :=
            Fin.ext (congrArg (fun z : Fin R => z.val) heq)
          have hvw_eq : v = w := congrArg Subtype.val (ei.injective heq')
          exact G.ne_of_adj hvw hvw_eq
      choose g hg using hsub_ex
      let col : V → Fin (q * R) := fun v =>
        ⟨(c v).val * R + (g (c v) v).val, by
          have hcv := (c v).isLt
          have hgv := (g (c v) v).isLt
          nlinarith⟩
      have hcolorable : G.Colorable (q * R) :=
        ⟨SimpleGraph.Coloring.mk col fun {v w} hvw heq => by
          have hval : (c v).val * R + (g (c v) v).val = (c w).val * R + (g (c w) w).val :=
            congrArg (fun z : Fin (q * R) => z.val) heq
          have hgv := (g (c v) v).isLt
          have hgw := (g (c w) w).isLt
          have hcvw_val : (c v).val = (c w).val := by
            rcases lt_trichotomy (c v).val (c w).val with hlt | he | hgt
            · nlinarith
            · exact he
            · nlinarith
          have hcvw : c v = c w := Fin.ext hcvw_val
          have hg_eq : g (c v) v = g (c v) w := by
            have : (g (c v) v).val = (g (c w) w).val := by rw [hcvw_val] at hval; omega
            rw [← hcvw] at this
            exact Fin.ext this
          exact hg (c v) v w rfl hcvw.symm hvw hg_eq⟩
      have hle_enat : ((m₀ * R : ℕ) : ℕ∞) ≤ ((q * R : ℕ) : ℕ∞) :=
        hm.trans (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolorable)
      have hle_nat : m₀ * R ≤ q * R := Nat.cast_le.mp hle_enat
      have hlt_nat : q * R < m₀ * R := Nat.mul_lt_mul_of_pos_right hq_lt hR_pos
      omega

end OpenProofs.Erdos761
