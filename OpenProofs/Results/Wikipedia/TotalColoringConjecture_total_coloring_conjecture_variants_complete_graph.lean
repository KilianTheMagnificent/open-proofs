import FormalConjectures.Wikipedia.TotalColoringConjecture

/-!
# `TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph`

Upstream: `TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph` (category research solved), `FormalConjectures/Wikipedia/TotalColoringConjecture.lean` line 78.
Proof idea: For `n = 0`, the empty graph on `Fin 0` is totally 0-colorable. For `n ≥ 1`, let `m` be the
smallest odd integer with `n ≤ m` (so `m = n` when `n` is odd and `m = n + 1` when `n` is even).
Every vertex of `K_n` has degree `n - 1`, so `m ≤ n + 1 ≤ maxDegree + 2`. Coloring vertex `i` by
`2 * i mod m` and edge `{i, j}` by `(i + j) mod m` gives a valid total `m`-coloring because `m` is odd
and all indices lie strictly below `m`: adjacent vertices have distinct doubles mod `m`, any vertex
has color different from every incident edge `{i, j}` (since `2i ≡ i + j (mod m)` implies `i = j`),
and any two incident edges `{i, j}` and `{i, k}` have distinct sums mod `m`.
-/

open SimpleGraph
open TotalColoringConjecture

namespace OpenProofs.TotalColoringConjecture

private lemma completeGraph_fin_degree_le_maxDegree {n : ℕ} (hn : 0 < n) :
    n - 1 ≤ (completeGraph (Fin n)).maxDegree := by
  let v : Fin n := ⟨0, hn⟩
  have hdeg : (completeGraph (Fin n)).degree v = n - 1 := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hfilt : (Finset.univ.filter (fun w : Fin n => (completeGraph (Fin n)).Adj v w)) =
        Finset.univ.erase v := by
      ext w
      simp [SimpleGraph.completeGraph_eq_top, ne_comm]
    have hcard : (Set.toFinset ((completeGraph (Fin n)).neighborSet v)).card =
        (Finset.univ.erase v).card := by
      congr 1
      ext w
      simp [SimpleGraph.completeGraph_eq_top]
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  calc n - 1 = (completeGraph (Fin n)).degree v := hdeg.symm
    _ ≤ (completeGraph (Fin n)).maxDegree := (completeGraph (Fin n)).degree_le_maxDegree v

private lemma mod_eq_of_lt_two_mul {a b m : ℕ} (ha : a < 2 * m) (hb : b < 2 * m)
    (h : a % m = b % m) : a = b ∨ a + m = b ∨ b + m = a := by
  have ha' : a % m = a ∨ a % m + m = a := by
    by_cases h1 : a < m
    · left; exact Nat.mod_eq_of_lt h1
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb' : b % m = b ∨ b % m + m = b := by
    by_cases h2 : b < m
    · left; exact Nat.mod_eq_of_lt h2
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  omega

theorem total_coloring_conjecture.variants.complete_graph (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcol : (completeGraph (Fin 0)).TotalColorable 0 := by
      refine ⟨fun x => ?_, ?_⟩
      · rcases x with v | ⟨e, he⟩
        · exact v.elim0
        · exfalso
          induction e using Sym2.ind with
          | _ u v => exact u.elim0
      · refine ⟨fun u => u.elim0, fun ⟨e, _⟩ => ?_, fun v => v.elim0⟩
        induction e using Sym2.ind with
        | _ u _ => exact u.elim0
    exact (Nat.sInf_le hcol).trans (Nat.zero_le _)
  · let m : ℕ := if n % 2 = 1 then n else n + 1
    have hm_pos : 0 < m := by dsimp only [m]; split_ifs <;> omega
    have hm_odd : m % 2 = 1 := by dsimp only [m]; split_ifs <;> omega
    have hn_le_m : n ≤ m := by dsimp only [m]; split_ifs <;> omega
    have hm_le : m ≤ n + 1 := by dsimp only [m]; split_ifs <;> omega
    have hmax := completeGraph_fin_degree_le_maxDegree hn
    let edgeCol : Sym2 (Fin n) → Fin m :=
      Sym2.lift ⟨fun u v => ⟨(u.val + v.val) % m, Nat.mod_lt _ hm_pos⟩,
        fun u v => by apply Fin.ext; simp [add_comm]⟩
    let c : Fin n ⊕ (completeGraph (Fin n)).edgeSet → Fin m :=
      Sum.elim (fun v => ⟨(2 * v.val) % m, Nat.mod_lt _ hm_pos⟩) (fun e => edgeCol e.val)
    have htot : (completeGraph (Fin n)).IsTotalColoring c := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v huv heq
        have hne : u ≠ v := SimpleGraph.ne_of_adj _ huv
        have hval : (2 * u.val) % m = (2 * v.val) % m := congrArg Fin.val heq
        have hu : u.val < m := lt_of_lt_of_le u.isLt hn_le_m
        have hv : v.val < m := lt_of_lt_of_le v.isLt hn_le_m
        have hcases := mod_eq_of_lt_two_mul (by omega) (by omega) hval
        have : u.val = v.val := by omega
        exact hne (Fin.ext this)
      · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ heq
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
        have huw : u ≠ w := by
          intro h; subst h; exact hef rfl
        have hval : (v.val + u.val) % m = (v.val + w.val) % m := congrArg Fin.val heq
        have hv : v.val < m := lt_of_lt_of_le v.isLt hn_le_m
        have hu : u.val < m := lt_of_lt_of_le u.isLt hn_le_m
        have hw : w.val < m := lt_of_lt_of_le w.isLt hn_le_m
        have hcases := mod_eq_of_lt_two_mul (by omega) (by omega) hval
        have : u.val = w.val := by omega
        exact huw (Fin.ext this)
      · rintro v ⟨e, he⟩ hve heq
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
        have hvu : v ≠ u := by
          rw [SimpleGraph.mem_edgeSet] at he
          exact SimpleGraph.ne_of_adj _ he
        have hval : (2 * v.val) % m = (v.val + u.val) % m := congrArg Fin.val heq
        have hv : v.val < m := lt_of_lt_of_le v.isLt hn_le_m
        have hu : u.val < m := lt_of_lt_of_le u.isLt hn_le_m
        have hcases := mod_eq_of_lt_two_mul (by omega) (by omega) hval
        have : v.val = u.val := by omega
        exact hvu (Fin.ext this)
    have hcol : (completeGraph (Fin n)).TotalColorable m := ⟨c, htot⟩
    exact (Nat.sInf_le hcol).trans (by omega)

end OpenProofs.TotalColoringConjecture
