import FormalConjectures.ErdosProblems.«20»

/-!
# `Erdos20.erdos_20.variants.erdos_rado_bound`

Upstream: `Erdos20.erdos_20.variants.erdos_rado_bound` (category research solved), `FormalConjectures/ErdosProblems/20.lean` line 66.
Proof idea: By `Nat.sInf_le`, it suffices to show that any $n$-uniform family $F$ of sets with $|F| \ge (k - 1)^n n! + 1$ ($n \ge 1$, $k \ge 2$) contains a $k$-sunflower. Since $|F| \ge 1$ and $n \ge 1$, both $F$ and all its members are finite, reducing the problem to a `Finset (Finset α)` statement proved by induction on $n = m + 1$. For $n = 1$, any $k$ distinct singletons are pairwise disjoint and form a sunflower with empty kernel. For $n = m + 2$, take a maximum pairwise disjoint subfamily $D \subseteq F$; if $|D| \ge k$ then any $k$ members of $D$ form a sunflower, and otherwise $|D| \le k - 1$ so $U = \bigcup D$ has size at most $(k - 1)(m + 2)$ and meets every $A \in F$ by maximality. Pigeonhole yields an element $x \in U$ lying in at least $(k - 1)^{m+1} (m+1)! + 1$ sets of $F$; deleting $x$, applying the induction hypothesis, and reinserting $x$ produces a $k$-sunflower in $F$.
-/

open Erdos20

namespace OpenProofs.Erdos20

private lemma erdos_rado_finset {α : Type} [DecidableEq α] :
    ∀ (m k : ℕ), 2 ≤ k →
    ∀ (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = m + 1) →
      (k - 1) ^ (m + 1) * (m + 1).factorial + 1 ≤ F.card →
      ∃ S ⊆ F, S.card = k ∧ ∃ C : Finset α,
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C := by
  intro m
  induction m with
  | zero =>
    intro k hk F hunif hcard
    have hkF : k ≤ F.card := by
      simp only [Nat.zero_add, pow_one, Nat.factorial_one, mul_one] at hcard
      omega
    obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq hkF
    refine ⟨S, hSF, hScard, ∅, ?_⟩
    intro A hA B hB hAB
    refine Finset.ext fun x => ⟨fun hx => ?_, fun hx => by simp at hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
    rcases Finset.card_eq_one.mp (hunif A (hSF hA)) with ⟨a, rfl⟩
    rcases Finset.card_eq_one.mp (hunif B (hSF hB)) with ⟨b, rfl⟩
    have ha : x = a := Finset.mem_singleton.mp hxA
    have hb : x = b := Finset.mem_singleton.mp hxB
    exact False.elim (hAB (by rw [← ha, hb]))
  | succ m ih =>
    intro k hk F hunif hcard
    classical
    let P : Finset (Finset (Finset α)) :=
      F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → A ∩ B = ∅)
    have hPne : P.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      intro A hA
      simp at hA
    obtain ⟨D, hDP, hDmax⟩ := Finset.exists_max_image P Finset.card hPne
    have hDF : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hDP).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → A ∩ B = ∅ := (Finset.mem_filter.mp hDP).2
    by_cases hDk : k ≤ D.card
    · obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hDk
      exact ⟨S, hSD.trans hDF, hScard, ∅,
        fun A hA B hB hAB => hDdisj A (hSD hA) B (hSD hB) hAB⟩
    · have hDlt : D.card ≤ k - 1 := by omega
      let U : Finset α := D.biUnion id
      have hUcard : U.card ≤ (k - 1) * (m + 1 + 1) := by
        calc U.card
            ≤ ∑ A ∈ D, (id A).card := Finset.card_biUnion_le
          _ = ∑ _A ∈ D, (m + 1 + 1) :=
              Finset.sum_congr rfl fun A hA => hunif A (hDF hA)
          _ = D.card * (m + 1 + 1) := by simp
          _ ≤ (k - 1) * (m + 1 + 1) := Nat.mul_le_mul_right (m + 1 + 1) hDlt
      have hhit : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
        intro A hAF
        by_contra hno
        push Not at hno
        have hAnD : A ∉ D := by
          intro hAD
          have hApos : 0 < A.card := by
            have := hunif A hAF
            omega
          obtain ⟨x, hxA⟩ := Finset.card_pos.mp hApos
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hAD, hxA⟩
          exact hno x hxU hxA
        have hinsP : insert A D ∈ P := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hDF), ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXD
          · rcases Finset.mem_insert.mp hY with rfl | hYD
            · exact False.elim (hXY rfl)
            · refine Finset.ext fun x => ⟨fun hx => ?_, fun hx => by simp at hx⟩
              rcases Finset.mem_inter.mp hx with ⟨hxA, hxY⟩
              exact False.elim (hno x (Finset.mem_biUnion.mpr ⟨Y, hYD, hxY⟩) hxA)
          · rcases Finset.mem_insert.mp hY with rfl | hYD
            · refine Finset.ext fun x => ⟨fun hx => ?_, fun hx => by simp at hx⟩
              rcases Finset.mem_inter.mp hx with ⟨hxX, hxA⟩
              exact False.elim (hno x (Finset.mem_biUnion.mpr ⟨X, hXD, hxX⟩) hxA)
            · exact hDdisj X hXD Y hYD hXY
        have hle : (insert A D).card ≤ D.card := hDmax (insert A D) hinsP
        have hlt : D.card < (insert A D).card := Finset.card_lt_card (Finset.ssubset_insert hAnD)
        omega
      have hexists_x : ∃ x ∈ U,
          (k - 1) ^ (m + 1) * (m + 1).factorial + 1 ≤
            (F.filter (fun A => x ∈ A)).card := by
        by_contra hnone
        push Not at hnone
        have hsmall : ∀ x ∈ U,
            (F.filter (fun A => x ∈ A)).card ≤ (k - 1) ^ (m + 1) * (m + 1).factorial := by
          intro x hxU
          have := hnone x hxU
          omega
        have hFsub : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hAF
          obtain ⟨x, hxU, hxA⟩ := hhit A hAF
          exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hAF, hxA⟩⟩
        have hprod : ((k - 1) * (m + 1 + 1)) * ((k - 1) ^ (m + 1) * (m + 1).factorial) =
            (k - 1) ^ (m + 1 + 1) * (m + 1 + 1).factorial := by
          rw [pow_succ (k - 1) (m + 1), Nat.factorial_succ (m + 1)]
          ring
        have hFbound : F.card ≤ (k - 1) ^ (m + 1 + 1) * (m + 1 + 1).factorial := by
          calc F.card
              ≤ (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card :=
                Finset.card_le_card hFsub
            _ ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ U, ((k - 1) ^ (m + 1) * (m + 1).factorial) :=
                Finset.sum_le_sum hsmall
            _ = U.card * ((k - 1) ^ (m + 1) * (m + 1).factorial) := by simp
            _ ≤ ((k - 1) * (m + 1 + 1)) * ((k - 1) ^ (m + 1) * (m + 1).factorial) :=
                Nat.mul_le_mul_right _ hUcard
            _ = (k - 1) ^ (m + 1 + 1) * (m + 1 + 1).factorial := hprod
        omega
      obtain ⟨x, _hxU, hFx_card⟩ := hexists_x
      let Fx : Finset (Finset α) := F.filter (fun A => x ∈ A)
      let G : Finset (Finset α) := Fx.image (fun A => A.erase x)
      have hGcard : G.card = Fx.card := by
        refine Finset.card_image_of_injOn ?_
        intro A hA B hB hAB
        dsimp only at hAB
        have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
        have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
        rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hAB]
      have hGunif : ∀ B ∈ G, B.card = m + 1 := by
        intro B hBG
        obtain ⟨A, hAFx, rfl⟩ := Finset.mem_image.mp hBG
        have hAF : A ∈ F := (Finset.mem_filter.mp hAFx).1
        have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
        rw [Finset.card_erase_of_mem hxA, hunif A hAF]
        omega
      obtain ⟨T, hTG, hTcard, C, hCsun⟩ :=
        ih k hk G hGunif (by rw [hGcard]; exact hFx_card)
      have hxnot : ∀ B ∈ T, x ∉ B := by
        intro B hBT
        obtain ⟨A, _hAFx, rfl⟩ := Finset.mem_image.mp (hTG hBT)
        simp
      let S : Finset (Finset α) := T.image (fun B => insert x B)
      have hSF : S ⊆ F := by
        intro A hAS
        obtain ⟨B, hBT, rfl⟩ := Finset.mem_image.mp hAS
        obtain ⟨A', hA'Fx, rfl⟩ := Finset.mem_image.mp (hTG hBT)
        have hA'F : A' ∈ F := (Finset.mem_filter.mp hA'Fx).1
        have hxA' : x ∈ A' := (Finset.mem_filter.mp hA'Fx).2
        rw [Finset.insert_erase hxA']
        exact hA'F
      have hScard : S.card = k := by
        have hST : S.card = T.card := by
          refine Finset.card_image_of_injOn ?_
          intro B₁ hB₁ B₂ hB₂ hB₁₂
          dsimp only at hB₁₂
          have h1 : (insert x B₁).erase x = B₁ := Finset.erase_insert (hxnot B₁ hB₁)
          have h2 : (insert x B₂).erase x = B₂ := Finset.erase_insert (hxnot B₂ hB₂)
          rw [← h1, ← h2, hB₁₂]
        rw [hST, hTcard]
      refine ⟨S, hSF, hScard, insert x C, ?_⟩
      intro A₁ hA₁ A₂ hA₂ hA₁₂
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hA₁
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hA₂
      have hB₁₂ : B₁ ≠ B₂ := fun h => hA₁₂ (by rw [h])
      have hBinter : B₁ ∩ B₂ = C := hCsun B₁ hB₁ B₂ hB₂ hB₁₂
      rw [← hBinter]
      ext y
      simp [or_and_left]

theorem erdos_20.variants.erdos_rado_bound :
    ∀ n k, n > 0 → 2 ≤ k → f n k ≤ (k - 1) ^ n * n.factorial + 1 := by
  intro n k hn hk
  change sInf {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S} ≤
    (k - 1) ^ n * n.factorial + 1
  apply Nat.sInf_le
  intro α F ⟨hunif, hFcard⟩
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hFfin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hAfin : ∀ A ∈ F, A.Finite := fun A hA =>
    Set.finite_of_ncard_ne_zero (by rw [hunif A hA]; omega)
  let toFin : Set α → Finset α := fun A => if h : A.Finite then h.toFinset else ∅
  have htoFin_coe : ∀ A ∈ F, (toFin A : Set α) = A := by
    intro A hA
    simp only [toFin, dif_pos (hAfin A hA), Set.Finite.coe_toFinset]
  let F' : Finset (Finset α) := hFfin.toFinset.image toFin
  have hF'card_eq : F'.card = F.ncard := by
    have hinj : Set.InjOn toFin (hFfin.toFinset : Set (Set α)) := by
      intro A hA B hB hAB
      have hAF : A ∈ F := hFfin.mem_toFinset.mp hA
      have hBF : B ∈ F := hFfin.mem_toFinset.mp hB
      rw [← htoFin_coe A hAF, ← htoFin_coe B hBF, hAB]
    rw [Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, hFfin.coe_toFinset]
  have hF'unif : ∀ B ∈ F', B.card = m + 1 := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    have hAF : A ∈ F := hFfin.mem_toFinset.mp hA
    rw [← Set.ncard_coe_finset, htoFin_coe A hAF, hunif A hAF]
  obtain ⟨S', hS'F', hS'card, C', hC'sun⟩ :=
    erdos_rado_finset m k hk F' hF'unif (by rw [hF'card_eq]; exact hFcard)
  let S_fin : Finset (Set α) := S'.image (fun A : Finset α => (A : Set α))
  refine ⟨(S_fin : Set (Set α)), ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨B, hBS', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hS'F' hBS')
    have hAF : A ∈ F := hFfin.mem_toFinset.mp hA
    rw [htoFin_coe A hAF]
    exact hAF
  · rw [Set.ncard_coe_finset, Finset.card_image_of_injective S' Finset.coe_injective, hS'card]
  · change ∃ K, (S_fin : Set (Set α)).Pairwise (fun A B => A ∩ B = K)
    refine ⟨(C' : Set α), ?_⟩
    intro X hX Y hY hXY
    obtain ⟨A, hAS', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨B, hBS', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    have hAB : A ≠ B := fun h => hXY (by rw [h])
    rw [← Finset.coe_inter, hC'sun A hAS' B hBS' hAB]

end OpenProofs.Erdos20
