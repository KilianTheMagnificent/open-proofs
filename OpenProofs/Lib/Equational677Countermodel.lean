import Mathlib
import FormalConjectures.Other.EquationalTheories_677_255

/-!
Adapted from teorth/equational_theories, Apache-2.0, revision
8b87204d5b201e1cf6c69b8dcabb0558109bee00, Generated/Greedy/Eq677.lean.
The generated resolution steps are re-expressed using Mathlib proof tactics.
Source: https://github.com/teorth/equational_theories/blob/8b87204d5b201e1cf6c69b8dcabb0558109bee00/equational_theories/Generated/Greedy/Eq677.lean
License copy: docs/licenses/equational-theories-Apache-2.0.txt.
Port changes and attribution: docs/equational-677-port.md.
-/

open EquationalTheories_677_255

namespace OpenProofs.Lib.Eq677

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_0_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (bc : c ≠ b) (p3 : ∀ X0, ¬ old a b X0) (p4XY : ∀ X1 X2, ¬ old X1 X2 c) (p4XZ : ∀ X1 X2, ¬ old X1 c X2) (old_0 : (∀ X0 X1 X2 X3, ¬ old X0 X1 X2 ∨ ¬ old X0 X1 X3 ∨ X2 = X3)) (rule_def_0_0 : ∀ (X Y Z : G), a = X ∨ ¬sP0 X Y Z) (rule_def_0_1 : ∀ (X Y Z : G), b = Y ∨ ¬sP0 X Y Z) (rule_def_0_2 : ∀ (X Y Z : G), c = Z ∨ ¬sP0 X Y Z) (rule_def_1_0 : ∀ (X Y Z : G), c = Y ∨ ¬sP1 X Y Z) (rule_def_1_1 : ∀ (X Y Z : G), a = Z ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) : (∀ X0 X1 X2 X3, ¬ new X0 X1 X2 ∨ ¬ new X0 X1 X3 ∨ X2 = X3) := by
  by_contra! nh
  obtain ⟨sk0, sk1, sk2, sk3, preserve_0, preserve_1, preserve_2⟩ := nh
  have eq97 : (sP1 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) := by
    clear * - new_imp preserve_0
    grind only
  have eq98 : (sP1 sk0 sk1 sk3) ∨ (old sk0 sk1 sk3) ∨ (sP0 sk0 sk1 sk3) := by
    clear * - new_imp preserve_1
    grind only
  have eq110 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ a = sk2 := by
    clear * - eq97 rule_def_1_1
    grind only
  have eq111 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ c = sk1 := by
    clear * - eq97 rule_def_1_0
    grind only
  have eq117 : (sP0 sk0 sk1 sk3) ∨ (old sk0 sk1 sk3) ∨ a = sk3 := by
    clear * - eq98 rule_def_1_1
    grind only
  have eq118 : (sP0 sk0 sk1 sk3) ∨ (old sk0 sk1 sk3) ∨ c = sk1 := by
    clear * - eq98 rule_def_1_0
    grind only
  have eq120 : (old sk0 sk1 sk2) ∨ a = sk2 ∨ b = sk1 := by
    clear * - eq110 rule_def_0_1
    grind only
  have eq140 : (old sk0 sk1 sk2) ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq111 rule_def_0_2
    grind only
  have eq141 : (old sk0 sk1 sk2) ∨ c = sk1 ∨ b = sk1 := by
    clear * - eq111 rule_def_0_1
    grind only
  have eq142 : (old sk0 sk1 sk2) ∨ c = sk1 ∨ a = sk0 := by
    clear * - eq111 rule_def_0_0
    grind only
  have eq151 (X0 : G) : ¬(old sk0 sk1 X0) ∨ b = sk1 ∨ sk2 = X0 ∨ c = sk1 := by
    clear * - eq141 old_0
    grind only
  have eq153 : (old sk0 sk1 sk3) ∨ a = sk3 ∨ c = sk3 := by
    clear * - eq117 rule_def_0_2
    grind only
  have eq154 : (old sk0 sk1 sk3) ∨ a = sk3 ∨ b = sk1 := by
    clear * - eq117 rule_def_0_1
    grind only
  have eq158 (X0 : G) : ¬(old sk0 sk1 X0) ∨ a = sk0 ∨ sk2 = X0 ∨ c = sk1 := by
    clear * - eq142 old_0
    grind only
  have eq160 : (old sk0 sk1 sk3) ∨ c = sk1 ∨ c = sk3 := by
    clear * - eq118 rule_def_0_2
    grind only
  have eq161 : (old sk0 sk1 sk3) ∨ c = sk1 ∨ b = sk1 := by
    clear * - eq118 rule_def_0_1
    grind only
  have eq162 : (old sk0 sk1 sk3) ∨ c = sk1 ∨ a = sk0 := by
    clear * - eq118 rule_def_0_0
    grind only
  have eq364 : b = sk1 ∨ sk2 = sk3 ∨ c = sk1 ∨ c = sk1 ∨ b = sk1 := by
    clear * - eq151 eq161
    grind only
  have eq371 : b = sk1 ∨ sk2 = sk3 ∨ c = sk1 := by
    clear * - eq364
    grind only
  have eq378 : b = sk1 ∨ c = sk1 := by
    clear * - eq371 preserve_2
    grind only
  have eq393 : (old sk0 b sk2) ∨ c = b ∨ c = sk2 ∨ c = sk1 := by
    clear * - eq378 eq140
    grind only
  have eq398 : (old sk0 b sk3) ∨ c = b ∨ c = sk3 ∨ c = sk1 := by
    clear * - eq378 eq160
    grind only
  have eq403 : (old sk0 b sk2) ∨ c = sk2 ∨ c = sk1 := by
    clear * - eq393 bc
    grind only
  have eq406 : (old sk0 b sk3) ∨ c = sk3 ∨ c = sk1 := by
    clear * - eq398 bc
    grind only
  have eq414 : a = sk0 ∨ sk2 = sk3 ∨ c = sk1 ∨ c = sk1 ∨ a = sk0 := by
    clear * - eq158 eq162
    grind only
  have eq424 : a = sk0 ∨ sk2 = sk3 ∨ c = sk1 := by
    clear * - eq414
    grind only
  have eq429 : c = sk1 ∨ a = sk0 := by
    clear * - eq424 preserve_2
    grind only
  have eq436 : (sP0 sk0 c sk2) ∨ (old sk0 c sk2) ∨ a = sk2 ∨ a = sk0 := by
    clear * - eq429 eq110
    grind only
  have eq438 : (sP0 sk0 c sk3) ∨ (old sk0 c sk3) ∨ a = sk3 ∨ a = sk0 := by
    clear * - eq429 eq117
    grind only
  have eq457 : (sP0 sk0 c sk2) ∨ a = sk2 ∨ a = sk0 := by
    clear * - eq436 p4XZ
    grind only
  have eq458 : a = sk2 ∨ a = sk0 := by
    clear * - eq457 rule_def_0_0
    grind only
  have eq459 : (sP0 sk0 c sk3) ∨ a = sk3 ∨ a = sk0 := by
    clear * - eq438 p4XZ
    grind only
  have eq460 : a = sk3 ∨ a = sk0 := by
    clear * - eq459 rule_def_0_0
    grind only
  have eq508 : a ≠ sk2 ∨ a = sk0 := by
    clear * - eq460 preserve_2
    grind only
  have eq516 : a = sk0 := by
    clear * - eq508 eq458
    grind only
  have eq530 : (old a sk1 sk2) ∨ a = sk2 ∨ b = sk1 := by
    clear * - eq120 eq516
    grind only
  have eq547 : (old a sk1 sk3) ∨ a = sk3 ∨ c = sk3 := by
    clear * - eq153 eq516
    grind only
  have eq548 : (old a sk1 sk3) ∨ a = sk3 ∨ b = sk1 := by
    clear * - eq154 eq516
    grind only
  have eq602 : (old a b sk2) ∨ c = sk2 ∨ c = sk1 := by
    clear * - eq403 eq516
    grind only
  have eq604 : (old a b sk3) ∨ c = sk3 ∨ c = sk1 := by
    clear * - eq406 eq516
    grind only
  have eq675 : c = sk2 ∨ c = sk1 := by
    clear * - eq602 p3
    grind only
  have eq676 : c = sk3 ∨ c = sk1 := by
    clear * - eq604 p3
    grind only
  have eq698 : c ≠ sk2 ∨ c = sk1 := by
    clear * - eq676 preserve_2
    grind only
  have eq701 : c = sk1 := by
    clear * - eq698 eq675
    grind only
  have eq707 : c = b ∨ (old a sk1 sk2) ∨ a = sk2 := by
    clear * - eq530 eq701
    grind only
  have eq712 : (old a c sk3) ∨ a = sk3 ∨ c = sk3 := by
    clear * - eq547 eq701
    grind only
  have eq713 : c = b ∨ (old a sk1 sk3) ∨ a = sk3 := by
    clear * - eq548 eq701
    grind only
  have eq747 : (old a sk1 sk2) ∨ a = sk2 := by
    clear * - eq707 bc
    grind only
  have eq748 : (old a c sk2) ∨ a = sk2 := by
    clear * - eq747 eq701
    grind only
  have eq749 : a = sk2 := by
    clear * - eq748 p4XZ
    grind only
  have eq750 : a ≠ sk3 := by
    clear * - preserve_2 eq749
    grind only
  have eq752 : a = sk3 ∨ c = sk3 := by
    clear * - eq712 p4XZ
    grind only
  have eq753 : c = sk3 := by
    clear * - eq752 eq750
    grind only
  have eq755 : (old a sk1 sk3) ∨ a = sk3 := by
    clear * - eq713 bc
    grind only
  have eq756 : (old a sk1 sk3) := by
    clear * - eq755 eq750
    grind only
  have eq757 : (old a sk1 c) := by
    clear * - eq756 eq753
    grind only
  clear * - p4XY eq757
  grind only

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_1_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (ac : a ≠ c) (bc : c ≠ b) (p3 : ∀ X0, ¬ old a b X0) (p4XY : ∀ X1 X2, ¬ old X1 X2 c) (p4XZ : ∀ X1 X2, ¬ old X1 c X2) (p4YZ : ∀ X1 X2, ¬ old c X1 X2) (old_0 : (∀ X0 X1 X2 X3, ¬ old X0 X1 X2 ∨ ¬ old X0 X1 X3 ∨ X2 = X3)) (prev_0 : (∀ X0 X1 X2 X3, ¬ new X0 X1 X2 ∨ ¬ new X0 X1 X3 ∨ X2 = X3)) (old_1 : (∀ X0 X1 X2 X3 X4, ¬ old X0 X1 X2 ∨ ¬ old X1 X3 X4 ∨ ¬ old X2 X0 X3 ∨ old X0 X4 X1)) (old_4 : (∀ X0 X1 X2 X3, ¬ old X0 X1 X2 ∨ ¬ old X1 X3 X0 ∨ ¬ old X2 X1 X3 ∨ old X2 X3 X1)) (imp_new_1 : ∀ X Y Z, a ≠ X ∨ b ≠ Y ∨ c ≠ Z ∨ new X Y Z) (rule_def_0_0 : ∀ (X Y Z : G), a = X ∨ ¬sP0 X Y Z) (rule_def_0_1 : ∀ (X Y Z : G), b = Y ∨ ¬sP0 X Y Z) (rule_def_0_2 : ∀ (X Y Z : G), c = Z ∨ ¬sP0 X Y Z) (imp_new_2 : ∀ X Y Z X2, c ≠ Y ∨ a ≠ Z ∨ ¬ old X a X2 ∨ ¬ old X2 X b ∨ new X Y Z) (rule_def_1_0 : ∀ (X Y Z : G), c = Y ∨ ¬sP1 X Y Z) (rule_def_1_1 : ∀ (X Y Z : G), a = Z ∨ ¬sP1 X Y Z) (rule_def_1_2 : ∀ (X Y Z : G), old X a (sF0 X Y Z) ∨ ¬sP1 X Y Z) (rule_def_1_3 : ∀ (X Y Z : G), old (sF0 X Y Z) X b ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) (imp_new_0 : ∀ (X Y Z), ¬ old X Y Z ∨ new X Y Z) : (∀ X0 X1 X2 X3 X4, ¬ new X0 X1 X2 ∨ ¬ new X1 X3 X4 ∨ ¬ new X2 X0 X3 ∨ new X0 X4 X1) := by
  by_contra! nh
  obtain ⟨sk0, sk1, sk2, sk3, sk4, preserve_0, preserve_1, preserve_2, preserve_3⟩ := nh
  have eq77 (X0 X1 : G) : (new X0 X1 c) ∨ b ≠ X1 ∨ a ≠ X0 := by
    clear * - imp_new_1
    grind only
  have eq78 (X0 : G) : (new X0 b c) ∨ a ≠ X0 := by
    clear * - eq77
    grind only
  have eq79 : (new a b c) := by
    clear * - eq78
    grind only
  have eq80 (X0 X1 X3 : G) : (new X0 X1 a) ∨ ¬(old X3 X0 b) ∨ ¬(old X0 a X3) ∨ c ≠ X1 := by
    clear * - imp_new_2
    grind only
  have eq81 (X0 X3 : G) : ¬(old X3 X0 b) ∨ (new X0 c a) ∨ ¬(old X0 a X3) := by
    clear * - eq80
    grind only
  have eq82 (X0 X1 X2 X3 : G) : ¬(sP1 X0 X1 X2) ∨ (sF0 X0 X1 X2) = X3 ∨ ¬(old X0 a X3) := by
    clear * - rule_def_1_2 old_0
    grind only
  have eq84 (X0 X1 : G) : ¬(sP1 c X0 X1) := by
    clear * - rule_def_1_2 p4YZ
    grind only
  have eq88 (X0 : G) : ¬(new a b X0) ∨ c = X0 := by
    clear * - prev_0 eq79
    grind only
  have eq91 (X0 : G) : ¬(new sk2 sk0 X0) ∨ sk3 = X0 := by
    clear * - prev_0 preserve_2
    grind only
  have eq95 (X0 X1 X2 : G) : (new X0 c a) ∨ ¬(old X0 a (sF0 X0 X1 X2)) ∨ ¬(sP1 X0 X1 X2) := by
    clear * - eq81 rule_def_1_3
    grind only
  have eq96 (X0 X1 X2 : G) : ¬(sP1 X0 X1 X2) ∨ (new X0 c a) := by
    clear * - eq95 rule_def_1_2
    grind only
  have eq107 : (sP1 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) := by
    clear * - new_imp preserve_0
    grind only
  have eq108 : (sP1 sk1 sk3 sk4) ∨ (old sk1 sk3 sk4) ∨ (sP0 sk1 sk3 sk4) := by
    clear * - new_imp preserve_1
    grind only
  have eq109 : (sP1 sk2 sk0 sk3) ∨ (old sk2 sk0 sk3) ∨ (sP0 sk2 sk0 sk3) := by
    clear * - new_imp preserve_2
    grind only
  have eq121 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ a = sk2 := by
    clear * - eq107 rule_def_1_1
    grind only
  have eq122 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ c = sk1 := by
    clear * - eq107 rule_def_1_0
    grind only
  have eq126 : (sP0 sk1 sk3 sk4) ∨ (old sk1 sk3 sk4) ∨ (new sk1 c a) := by
    clear * - eq108 eq96
    grind only
  have eq127 : (sP0 sk1 sk3 sk4) ∨ (old sk1 sk3 sk4) ∨ a = sk4 := by
    clear * - eq108 rule_def_1_1
    grind only
  have eq128 : (sP0 sk1 sk3 sk4) ∨ (old sk1 sk3 sk4) ∨ c = sk3 := by
    clear * - eq108 rule_def_1_0
    grind only
  have eq129 : (old sk0 sk1 sk2) ∨ a = sk2 ∨ c = sk2 := by
    clear * - eq121 rule_def_0_2
    grind only
  have eq131 : (old sk0 sk1 sk2) ∨ a = sk2 ∨ a = sk0 := by
    clear * - eq121 rule_def_0_0
    grind only
  have eq133 : (sP0 sk2 sk0 sk3) ∨ (old sk2 sk0 sk3) ∨ a = sk3 := by
    clear * - eq109 rule_def_1_1
    grind only
  have eq134 : (sP0 sk2 sk0 sk3) ∨ (old sk2 sk0 sk3) ∨ c = sk0 := by
    clear * - eq109 rule_def_1_0
    grind only
  have eq141 (X0 : G) : ¬(old sk1 a X0) ∨ (sF0 sk1 sk3 sk4) = X0 ∨ (old sk1 sk3 sk4) ∨ (sP0 sk1 sk3 sk4) := by
    clear * - eq82 eq108
    grind only
  have eq154 : (old sk0 sk1 sk2) ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq122 rule_def_0_2
    grind only
  have eq159 (X0 : G) : ¬(old sk1 sk2 X0) ∨ c = sk2 ∨ (old sk0 sk2 sk1) ∨ c = sk1 ∨ ¬(old X0 sk1 sk0) := by
    clear * - eq154 old_4
    grind only
  have eq176 : (old sk1 sk3 sk4) ∨ a = sk4 ∨ b = sk3 := by
    clear * - eq127 rule_def_0_1
    grind only
  have eq184 : (old sk1 sk3 sk4) ∨ c = sk3 ∨ c = sk4 := by
    clear * - eq128 rule_def_0_2
    grind only
  have eq185 : (old sk1 sk3 sk4) ∨ c = sk3 ∨ b = sk3 := by
    clear * - eq128 rule_def_0_1
    grind only
  have eq186 : (old sk1 sk3 sk4) ∨ c = sk3 ∨ a = sk1 := by
    clear * - eq128 rule_def_0_0
    grind only
  have eq192 : (old sk2 sk0 sk3) ∨ a = sk3 ∨ b = sk0 := by
    clear * - eq133 rule_def_0_1
    grind only
  have eq193 : (old sk2 sk0 sk3) ∨ a = sk3 ∨ a = sk2 := by
    clear * - eq133 rule_def_0_0
    grind only
  have eq198 : (old sk2 sk0 sk3) ∨ c = sk0 ∨ c = sk3 := by
    clear * - eq134 rule_def_0_2
    grind only
  have eq199 : (old sk2 sk0 sk3) ∨ c = sk0 ∨ b = sk0 := by
    clear * - eq134 rule_def_0_1
    grind only
  have eq200 : (old sk2 sk0 sk3) ∨ c = sk0 ∨ a = sk2 := by
    clear * - eq134 rule_def_0_0
    grind only
  have eq214 : (new sk1 c a) ∨ (old sk1 sk3 sk4) ∨ a = sk1 := by
    clear * - eq126 rule_def_0_0
    grind only
  have eq238 (X0 X1 : G) : ¬(old sk0 X1 sk2) ∨ a = sk2 ∨ (old sk0 X0 X1) ∨ ¬(old X1 sk3 X0) ∨ a = sk3 := by
    clear * - eq193 old_1
    grind only
  have eq242 (X0 X1 : G) : ¬(old sk0 X1 sk2) ∨ c = sk3 ∨ (old sk0 X0 X1) ∨ ¬(old X1 sk3 X0) ∨ c = sk0 := by
    clear * - eq198 old_1
    grind only
  have eq250 (X0 X1 : G) : ¬(sP1 sk1 X0 X1) ∨ (old sk1 sk3 sk4) ∨ (sP0 sk1 sk3 sk4) ∨ (sF0 sk1 sk3 sk4) = (sF0 sk1 X0 X1) := by
    clear * - eq141 rule_def_1_2
    grind only
  have eq252 (X0 X1 : G) : ¬(old sk0 X1 sk2) ∨ a = sk2 ∨ (old sk0 X0 X1) ∨ ¬(old X1 sk3 X0) ∨ c = sk0 := by
    clear * - eq200 old_1
    grind only
  have eq272 : (old sk1 sk3 sk4) ∨ a = sk1 ∨ (sP0 sk1 c a) ∨ (old sk1 c a) ∨ (sP1 sk1 c a) := by
    clear * - eq214 new_imp
    grind only
  have eq274 : (old sk1 sk3 sk4) ∨ a = sk1 ∨ (sP0 sk1 c a) ∨ (sP1 sk1 c a) := by
    clear * - eq272 p4XZ
    grind only
  have eq275 : (sP1 sk1 c a) ∨ a = sk1 ∨ (old sk1 sk3 sk4) := by
    clear * - eq274 rule_def_0_0
    grind only
  have eq320 : (old sk1 sk3 sk4) ∨ (sP0 sk1 sk3 sk4) ∨ (sF0 sk1 sk3 sk4) = (sF0 sk1 c a) ∨ a = sk1 ∨ (old sk1 sk3 sk4) := by
    clear * - eq250 eq275
    grind only
  have eq321 : (old sk1 sk3 sk4) ∨ (sP0 sk1 sk3 sk4) ∨ (sF0 sk1 sk3 sk4) = (sF0 sk1 c a) ∨ a = sk1 := by
    clear * - eq320
    grind only
  have eq323 : (old sk1 sk3 sk4) ∨ (sF0 sk1 sk3 sk4) = (sF0 sk1 c a) ∨ a = sk1 := by
    clear * - eq321 rule_def_0_0
    grind only
  have eq657 (X0 : G) : a = sk2 ∨ (old sk0 X0 sk1) ∨ ¬(old sk1 sk3 X0) ∨ a = sk3 ∨ a = sk2 ∨ c = sk2 := by
    clear * - eq238 eq129
    grind only
  have eq666 (X0 : G) : ¬(old sk1 sk3 X0) ∨ (old sk0 X0 sk1) ∨ a = sk2 ∨ a = sk3 ∨ c = sk2 := by
    clear * - eq657
    grind only
  have eq684 (X0 : G) : ¬(old sk1 sk3 X0) ∨ (old sk0 X0 sk1) ∨ c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq242 eq154
    grind only
  have eq693 : (old sk0 sk4 sk1) ∨ a = sk2 ∨ a = sk3 ∨ c = sk2 ∨ c = sk3 ∨ a = sk1 := by
    clear * - eq666 eq186
    grind only
  have eq702 (X0 : G) : a = sk2 ∨ (old sk0 X0 sk1) ∨ ¬(old sk1 sk3 X0) ∨ c = sk0 ∨ a = sk2 ∨ c = sk2 := by
    clear * - eq252 eq129
    grind only
  have eq711 (X0 : G) : ¬(old sk1 sk3 X0) ∨ (old sk0 X0 sk1) ∨ a = sk2 ∨ c = sk0 ∨ c = sk2 := by
    clear * - eq702
    grind only
  have eq729 : (old sk0 sk4 sk1) ∨ a = sk2 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ c = sk4 := by
    clear * - eq711 eq184
    grind only
  have eq730 : (old sk0 sk4 sk1) ∨ a = sk2 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ b = sk3 := by
    clear * - eq711 eq185
    grind only
  have eq731 : (old sk0 sk4 sk1) ∨ a = sk2 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk1 := by
    clear * - eq711 eq186
    grind only
  have eq1161 : (old sk0 sk4 sk1) ∨ c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk3 ∨ c = sk4 := by
    clear * - eq684 eq184
    grind only
  have eq1162 : (old sk0 sk4 sk1) ∨ c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk3 ∨ b = sk3 := by
    clear * - eq684 eq185
    grind only
  have eq1163 : (old sk0 sk4 sk1) ∨ c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk3 ∨ a = sk1 := by
    clear * - eq684 eq186
    grind only
  have eq1167 : (old sk0 sk4 sk1) ∨ c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ a = sk1 := by
    clear * - eq1163
    grind only
  have eq1168 : (old sk0 sk4 sk1) ∨ c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ b = sk3 := by
    clear * - eq1162
    grind only
  have eq1169 : (old sk0 sk4 sk1) ∨ c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk4 := by
    clear * - eq1161
    grind only
  have eq2605 : a = sk2 ∨ a = sk3 ∨ c = sk2 ∨ c = sk3 ∨ a = sk1 ∨ (new sk0 sk4 sk1) := by
    clear * - eq693 imp_new_0
    grind only
  have eq2624 : c = sk3 ∨ a = sk3 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq2605 preserve_3
    grind only
  have eq3039 : (sP0 sk2 sk0 c) ∨ (old sk2 sk0 c) ∨ a = c ∨ a = sk3 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq2624 eq133
    grind only
  have eq3134 : (sP0 sk2 sk0 c) ∨ a = c ∨ a = sk3 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq3039 p4XY
    grind only
  have eq3135 : (sP0 sk2 sk0 c) ∨ a = sk3 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq3134 ac
    grind only
  have eq3136 : a = sk3 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq3135 rule_def_0_0
    grind only
  have eq4257 : a = sk2 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ c = sk4 ∨ (new sk0 sk4 sk1) := by
    clear * - eq729 imp_new_0
    grind only
  have eq4274 : c = sk4 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 := by
    clear * - eq4257 preserve_3
    grind only
  have eq4281 : a = sk2 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ b = sk3 ∨ (new sk0 sk4 sk1) := by
    clear * - eq730 imp_new_0
    grind only
  have eq4314 : b = sk3 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 := by
    clear * - eq4281 preserve_3
    grind only
  have eq4340 : a = sk2 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk1 ∨ (new sk0 sk4 sk1) := by
    clear * - eq731 imp_new_0
    grind only
  have eq4373 : c = sk3 ∨ c = sk0 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq4340 preserve_3
    grind only
  have eq5608 : c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ a = sk1 ∨ (new sk0 sk4 sk1) := by
    clear * - eq1167 imp_new_0
    grind only
  have eq5647 : c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ a = sk1 := by
    clear * - eq5608 preserve_3
    grind only
  have eq5773 : c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ b = sk3 ∨ (new sk0 sk4 sk1) := by
    clear * - eq1168 imp_new_0
    grind only
  have eq5814 : b = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk3 := by
    clear * - eq5773 preserve_3
    grind only
  have eq5941 : c = sk3 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk4 ∨ (new sk0 sk4 sk1) := by
    clear * - eq1169 imp_new_0
    grind only
  have eq5962 : c = sk4 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk3 := by
    clear * - eq5941 preserve_3
    grind only
  have eq5976 : ¬(new sk0 c sk1) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 := by
    clear * - eq4274 preserve_3
    grind only
  have eq6172 : (sP1 sk2 sk0 b) ∨ (old sk2 sk0 b) ∨ (sP0 sk2 sk0 b) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 := by
    clear * - eq4314 eq109
    grind only
  have eq6314 : (sP1 sk2 sk0 b) ∨ (old sk2 sk0 b) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 := by
    clear * - eq6172 rule_def_0_0
    grind only
  have eq6315 : (old sk2 sk0 b) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 := by
    clear * - eq6314 rule_def_1_0
    grind only
  have eq6375 : a = c ∨ c = sk0 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq3136 eq4373
    grind only
  have eq6484 : a = c ∨ c = sk0 ∨ c = sk2 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq6375
    grind only
  have eq6490 : c = sk2 ∨ c = sk0 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq6484 ac
    grind only
  have eq6540 : (old c sk0 sk3) ∨ c = sk0 ∨ b = sk0 ∨ c = sk0 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq6490 eq199
    grind only
  have eq6541 : (old c sk0 sk3) ∨ c = sk0 ∨ a = c ∨ c = sk0 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq6490 eq200
    grind only
  have eq6601 : (old c sk0 sk3) ∨ c = sk0 ∨ a = c ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq6541
    grind only
  have eq6602 : (old c sk0 sk3) ∨ c = sk0 ∨ b = sk0 ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq6540
    grind only
  have eq6616 : a = sk2 ∨ b = sk0 ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6602 p4YZ
    grind only
  have eq6617 : c = sk0 ∨ a = c ∨ a = sk2 ∨ a = sk1 := by
    clear * - eq6601 p4YZ
    grind only
  have eq6618 : a = sk2 ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6617 ac
    grind only
  have eq6671 (X0 : G) : ¬(new a sk0 X0) ∨ sk3 = X0 ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6618 eq91
    grind only
  have eq6683 (X0 : G) : ¬(old sk1 a X0) ∨ a = c ∨ (old sk0 a sk1) ∨ c = sk1 ∨ ¬(old X0 sk1 sk0) ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6618 eq159
    grind only
  have eq6688 : (old a sk0 sk3) ∨ c = sk0 ∨ c = sk3 ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6618 eq198
    grind only
  have eq6722 : (old a sk0 sk3) ∨ c = sk0 ∨ c = sk3 ∨ a = sk1 := by
    clear * - eq6688
    grind only
  have eq6727 (X0 : G) : ¬(old sk1 a X0) ∨ (old sk0 a sk1) ∨ c = sk1 ∨ ¬(old X0 sk1 sk0) ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6683 ac
    grind only
  have eq9059 : (new sk2 sk0 c) ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ a = sk1 := by
    clear * - eq5647 preserve_2
    grind only
  have eq9077 : (old sk2 sk0 c) ∨ a = c ∨ b = sk0 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ a = sk1 := by
    clear * - eq5647 eq192
    grind only
  have eq9183 : a = c ∨ b = sk0 ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ a = sk1 := by
    clear * - eq9077 p4XY
    grind only
  have eq9184 : c = sk2 ∨ c = sk0 ∨ c = sk1 ∨ b = sk0 ∨ a = sk1 := by
    clear * - eq9183 ac
    grind only
  have eq9223 : (new sk1 b sk4) ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk3 := by
    clear * - eq5814 preserve_1
    grind only
  have eq9404 : ¬(new sk0 c sk1) ∨ c = sk0 ∨ c = sk1 ∨ c = sk2 ∨ c = sk3 := by
    clear * - eq5962 preserve_3
    grind only
  have eq12288 : a = c ∨ c = sk0 ∨ c = sk1 ∨ b = sk0 ∨ a = sk1 ∨ b = sk0 ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6616 eq9184
    grind only
  have eq12404 : a = c ∨ c = sk0 ∨ c = sk1 ∨ b = sk0 ∨ a = sk1 := by
    clear * - eq12288
    grind only
  have eq12405 : c = sk1 ∨ c = sk0 ∨ b = sk0 ∨ a = sk1 := by
    clear * - eq12404 ac
    grind only
  have eq12508 : (sP1 c c a) ∨ a = c ∨ (old c sk3 sk4) ∨ c = sk0 ∨ b = sk0 ∨ a = sk1 := by
    clear * - eq12405 eq275
    grind only
  have eq12673 : a = c ∨ (old c sk3 sk4) ∨ c = sk0 ∨ b = sk0 ∨ a = sk1 := by
    clear * - eq12508 eq84
    grind only
  have eq12674 : (old c sk3 sk4) ∨ c = sk0 ∨ b = sk0 ∨ a = sk1 := by
    clear * - eq12673 ac
    grind only
  have eq12675 : a = sk1 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq12674 p4YZ
    grind only
  have eq12717 : (old sk0 a sk2) ∨ a = c ∨ c = sk2 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq12675 eq154
    grind only
  have eq12923 : (old sk0 a sk2) ∨ c = sk2 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq12717 ac
    grind only
  have eq34950 : ¬(old sk0 a sk2) ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 ∨ (new sk0 c a) ∨ c = sk0 := by
    clear * - eq6315 eq81
    grind only
  have eq41698 : (new a sk0 c) ∨ c = sk0 ∨ c = sk1 ∨ a = c ∨ a = sk1 ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq6618 eq9059
    grind only
  have eq41699 : (new a sk0 c) ∨ c = sk0 ∨ c = sk1 ∨ a = c ∨ a = sk1 := by
    clear * - eq41698
    grind only
  have eq41705 : (new a sk0 c) ∨ c = sk0 ∨ c = sk1 ∨ a = sk1 := by
    clear * - eq41699 ac
    grind only
  have eq41919 : c = sk0 ∨ c = sk1 ∨ a = sk1 ∨ c = sk3 ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq41705 eq6671
    grind only
  have eq41922 : c = sk3 ∨ c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq41919
    grind only
  have eq42166 : (sP0 sk1 c sk4) ∨ (old sk1 c sk4) ∨ a = sk4 ∨ c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq41922 eq127
    grind only
  have eq42353 : (sP0 sk1 c sk4) ∨ a = sk4 ∨ c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq42166 p4XZ
    grind only
  have eq42354 : a = sk4 ∨ c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq42353 rule_def_0_0
    grind only
  have eq42545 : ¬(new sk0 a sk1) ∨ c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq42354 preserve_3
    grind only
  have eq44392 : (new a b sk4) ∨ c = sk0 ∨ a = c ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq12675 eq9223
    grind only
  have eq44493 : (new a b sk4) ∨ c = sk0 ∨ a = c ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 := by
    clear * - eq44392
    grind only
  have eq44495 : (new a b sk4) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 := by
    clear * - eq44493 ac
    grind only
  have eq44691 : ¬(new sk0 c a) ∨ c = sk0 ∨ a = c ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq12675 eq9404
    grind only
  have eq44692 : ¬(new sk0 c a) ∨ c = sk0 ∨ a = c ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 := by
    clear * - eq44691
    grind only
  have eq44694 : ¬(new sk0 c a) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 := by
    clear * - eq44692 ac
    grind only
  have eq61328 : c = sk4 ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq44495 eq88
    grind only
  have eq61508 : (old sk1 sk3 c) ∨ a = c ∨ b = sk3 ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq61328 eq176
    grind only
  have eq62084 : a = c ∨ b = sk3 ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq61508 p4XY
    grind only
  have eq62085 : b = sk3 ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq62084 ac
    grind only
  have eq62148 : (sP1 sk2 sk0 b) ∨ (old sk2 sk0 b) ∨ (sP0 sk2 sk0 b) ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq62085 eq109
    grind only
  have eq62461 : (sP1 sk2 sk0 b) ∨ (old sk2 sk0 b) ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq62148 rule_def_0_1
    grind only
  have eq62462 : (old sk2 sk0 b) ∨ c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq62461 rule_def_1_0
    grind only
  have eq72610 : c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 ∨ (new sk0 c a) ∨ ¬(old sk0 a sk2) := by
    clear * - eq62462 eq81
    grind only
  have eq72634 : c = sk2 ∨ c = sk3 ∨ b = sk0 ∨ c = sk0 ∨ ¬(old sk0 a sk2) := by
    clear * - eq72610 eq44694
    grind only
  have eq72635 : c = sk3 ∨ c = sk2 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq72634 eq12923
    grind only
  have eq72755 : (sP1 sk2 sk0 c) ∨ (old sk2 sk0 c) ∨ (sP0 sk2 sk0 c) ∨ c = sk2 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq72635 eq109
    grind only
  have eq73051 : (sP1 sk2 sk0 c) ∨ (sP0 sk2 sk0 c) ∨ c = sk2 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq72755 p4XY
    grind only
  have eq73052 : (sP1 sk2 sk0 c) ∨ c = sk2 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq73051 rule_def_0_1
    grind only
  have eq73053 : c = sk2 ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq73052 rule_def_1_0
    grind only
  have eq73151 : (sP1 c sk0 sk3) ∨ (old c sk0 sk3) ∨ (sP0 c sk0 sk3) ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq73053 eq109
    grind only
  have eq73346 : (old c sk0 sk3) ∨ (sP0 c sk0 sk3) ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq73151 eq84
    grind only
  have eq73347 : (sP0 c sk0 sk3) ∨ b = sk0 ∨ c = sk0 := by
    clear * - eq73346 p4YZ
    grind only
  have eq73348 : b = sk0 ∨ c = sk0 := by
    clear * - eq73347 rule_def_0_1
    grind only
  have eq73448 : (old sk2 b sk3) ∨ c = b ∨ c = sk3 ∨ c = sk0 := by
    clear * - eq73348 eq198
    grind only
  have eq73752 : (old a b sk3) ∨ c = b ∨ c = sk3 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq73348 eq6722
    grind only
  have eq73828 : ¬(new b a sk1) ∨ c = sk1 ∨ a = sk1 ∨ c = b ∨ c = sk0 := by
    clear * - eq73348 eq42545
    grind only
  have eq73834 : (old sk2 b sk3) ∨ c = sk3 ∨ c = sk0 := by
    clear * - eq73448 bc
    grind only
  have eq73895 : c = b ∨ c = sk3 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq73752 p3
    grind only
  have eq73896 : c = sk3 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq73895 bc
    grind only
  have eq73934 : ¬(new b a sk1) ∨ c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq73828 bc
    grind only
  have eq74473 : (sP1 sk1 c sk4) ∨ (old sk1 c sk4) ∨ (sP0 sk1 c sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq73896 eq108
    grind only
  have eq74500 : (old sk1 c sk4) ∨ (sF0 sk1 c a) = (sF0 sk1 c sk4) ∨ a = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq73896 eq323
    grind only
  have eq74733 : (old sk1 c sk4) ∨ (sF0 sk1 c a) = (sF0 sk1 c sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq74500
    grind only
  have eq74761 : (sP1 sk1 c sk4) ∨ (sP0 sk1 c sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq74473 p4XZ
    grind only
  have eq74762 : (sP1 sk1 c sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq74761 rule_def_0_0
    grind only
  have eq74769 : (sF0 sk1 c a) = (sF0 sk1 c sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq74733 p4XZ
    grind only
  have eq84233 : (old sk1 a (sF0 sk1 c a)) ∨ ¬(sP1 sk1 c sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq74769 rule_def_1_2
    grind only
  have eq84234 : (old (sF0 sk1 c a) sk1 b) ∨ ¬(sP1 sk1 c sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq74769 rule_def_1_3
    grind only
  have eq84267 : (old sk1 a (sF0 sk1 c a)) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq84233 eq74762
    grind only
  have eq84268 : (old (sF0 sk1 c a) sk1 b) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq84234 eq74762
    grind only
  have eq209024 : (old sk0 a sk1) ∨ c = sk1 ∨ ¬(old (sF0 sk1 c a) sk1 sk0) ∨ c = sk0 ∨ a = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq6727 eq84267
    grind only
  have eq209040 : ¬(old (sF0 sk1 c a) sk1 sk0) ∨ c = sk1 ∨ (old sk0 a sk1) ∨ c = sk0 ∨ a = sk1 := by
    clear * - eq209024
    grind only
  have eq209072 : ¬(old (sF0 sk1 c a) sk1 b) ∨ c = sk1 ∨ (old b a sk1) ∨ c = b ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq73348 eq209040
    grind only
  have eq209074 : ¬(old (sF0 sk1 c a) sk1 b) ∨ c = sk1 ∨ (old b a sk1) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq209072 bc
    grind only
  have eq209075 : (old b a sk1) ∨ c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq209074 eq84268
    grind only
  have eq209202 : c = sk1 ∨ a = sk1 ∨ c = sk0 ∨ (new b a sk1) := by
    clear * - eq209075 imp_new_0
    grind only
  have eq209206 : c = sk1 ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq209202 eq73934
    grind only
  have eq209261 : (sP1 c c a) ∨ a = c ∨ (old c sk3 sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq209206 eq275
    grind only
  have eq210755 : a = c ∨ (old c sk3 sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq209261 eq84
    grind only
  have eq210756 : (old c sk3 sk4) ∨ a = sk1 ∨ c = sk0 := by
    clear * - eq210755 ac
    grind only
  have eq210757 : a = sk1 ∨ c = sk0 := by
    clear * - eq210756 p4YZ
    grind only
  have eq210764 : (new sk0 a sk2) ∨ c = sk0 := by
    clear * - eq210757 preserve_0
    grind only
  have eq210766 : ¬(new sk0 sk4 a) ∨ c = sk0 := by
    clear * - eq210757 preserve_3
    grind only
  have eq210790 : (old sk0 a sk2) ∨ a = c ∨ c = sk2 ∨ c = sk0 := by
    clear * - eq210757 eq154
    grind only
  have eq211128 : ¬(new sk0 c a) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 ∨ c = sk0 := by
    clear * - eq210757 eq5976
    grind only
  have eq212351 : ¬(new sk0 c a) ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 := by
    clear * - eq211128
    grind only
  have eq212498 : (old sk0 a sk2) ∨ c = sk2 ∨ c = sk0 := by
    clear * - eq210790 ac
    grind only
  have eq214352 : c = sk2 ∨ c = sk0 ∨ c = sk2 ∨ c = sk3 ∨ a = sk2 ∨ (new sk0 c a) ∨ c = sk0 := by
    clear * - eq212498 eq34950
    grind only
  have eq214437 : c = sk2 ∨ c = sk0 ∨ c = sk3 ∨ a = sk2 ∨ (new sk0 c a) := by
    clear * - eq214352
    grind only
  have eq214442 : c = sk3 ∨ c = sk0 ∨ c = sk2 ∨ a = sk2 := by
    clear * - eq214437 eq212351
    grind only
  have eq216187 : (sP1 sk2 sk0 c) ∨ (old sk2 sk0 c) ∨ (sP0 sk2 sk0 c) ∨ c = sk0 ∨ c = sk2 ∨ a = sk2 := by
    clear * - eq214442 eq109
    grind only
  have eq216918 : (sP1 sk2 sk0 c) ∨ (sP0 sk2 sk0 c) ∨ c = sk0 ∨ c = sk2 ∨ a = sk2 := by
    clear * - eq216187 p4XY
    grind only
  have eq216919 : (sP1 sk2 sk0 c) ∨ c = sk0 ∨ c = sk2 ∨ a = sk2 := by
    clear * - eq216918 rule_def_0_0
    grind only
  have eq216920 : c = sk2 ∨ c = sk0 ∨ a = sk2 := by
    clear * - eq216919 rule_def_1_0
    grind only
  have eq217009 : (old c sk0 sk3) ∨ c = sk0 ∨ a = c ∨ c = sk0 ∨ a = sk2 := by
    clear * - eq216920 eq200
    grind only
  have eq217565 : (old c sk0 sk3) ∨ c = sk0 ∨ a = c ∨ a = sk2 := by
    clear * - eq217009
    grind only
  have eq217583 : c = sk0 ∨ a = c ∨ a = sk2 := by
    clear * - eq217565 p4YZ
    grind only
  have eq217584 : a = sk2 ∨ c = sk0 := by
    clear * - eq217583 ac
    grind only
  have eq217927 : (old a b sk3) ∨ c = sk3 ∨ c = sk0 ∨ c = sk0 := by
    clear * - eq217584 eq73834
    grind only
  have eq218011 : (new sk0 a a) ∨ c = sk0 ∨ c = sk0 := by
    clear * - eq217584 eq210764
    grind only
  have eq218028 : (new sk0 a a) ∨ c = sk0 := by
    clear * - eq218011
    grind only
  have eq218088 : (old a b sk3) ∨ c = sk3 ∨ c = sk0 := by
    clear * - eq217927
    grind only
  have eq218232 : c = sk3 ∨ c = sk0 := by
    clear * - eq218088 p3
    grind only
  have eq218364 : (old sk1 c sk4) ∨ a = sk4 ∨ c = b ∨ c = sk0 := by
    clear * - eq218232 eq176
    grind only
  have eq219000 : a = sk4 ∨ c = b ∨ c = sk0 := by
    clear * - eq218364 p4XZ
    grind only
  have eq219001 : a = sk4 ∨ c = sk0 := by
    clear * - eq219000 bc
    grind only
  have eq219681 : ¬(new sk0 a a) ∨ c = sk0 ∨ c = sk0 := by
    clear * - eq219001 eq210766
    grind only
  have eq219686 : ¬(new sk0 a a) ∨ c = sk0 := by
    clear * - eq219681
    grind only
  have eq219989 : c = sk0 := by
    clear * - eq219686 eq218028
    grind only
  have eq220002 : (old c sk1 sk2) ∨ a = sk2 ∨ a = sk0 := by
    clear * - eq131 eq219989
    grind only
  have eq220017 : (old c sk1 sk2) ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq154 eq219989
    grind only
  have eq222879 : a = sk2 ∨ a = sk0 := by
    clear * - eq220002 p4YZ
    grind only
  have eq222880 : a = c ∨ a = sk2 := by
    clear * - eq222879 eq219989
    grind only
  have eq222881 : a = sk2 := by
    clear * - eq222880 ac
    grind only
  have eq223011 : c = sk1 ∨ c = sk2 := by
    clear * - eq220017 p4YZ
    grind only
  have eq223012 : a = c ∨ c = sk1 := by
    clear * - eq223011 eq222881
    grind only
  have eq223013 : c = sk1 := by
    clear * - eq223012 ac
    grind only
  have eq223055 : (old c sk3 sk4) ∨ (sP1 sk1 c a) ∨ a = sk1 := by
    clear * - eq275 eq223013
    grind only
  have eq223149 : (sP1 sk1 c a) ∨ a = sk1 := by
    clear * - eq223055 p4YZ
    grind only
  have eq223150 : (sP1 c c a) ∨ a = sk1 := by
    clear * - eq223149 eq223013
    grind only
  have eq223151 : a = sk1 := by
    clear * - eq223150 eq84
    grind only
  have eq223152 : a = c := by
    clear * - eq223013 eq223151
    grind only
  clear * - ac eq223152
  grind only

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_2_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (ac : a ≠ c) (bc : c ≠ b) (p3 : ∀ X0, ¬ old a b X0) (p4YZ : ∀ X1 X2, ¬ old c X1 X2) (old_2 : (∀ X0 X1, ¬ old X0 X1 X0 ∨ ¬ old X1 X0 X0 ∨ old X0 X0 X1)) (rule_def_0_0 : ∀ (X Y Z : G), a = X ∨ ¬sP0 X Y Z) (rule_def_0_1 : ∀ (X Y Z : G), b = Y ∨ ¬sP0 X Y Z) (rule_def_0_2 : ∀ (X Y Z : G), c = Z ∨ ¬sP0 X Y Z) (rule_def_1_0 : ∀ (X Y Z : G), c = Y ∨ ¬sP1 X Y Z) (rule_def_1_1 : ∀ (X Y Z : G), a = Z ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) (imp_new_0 : ∀ (X Y Z), ¬ old X Y Z ∨ new X Y Z) : (∀ X0 X1, ¬ new X0 X1 X0 ∨ ¬ new X1 X0 X0 ∨ new X0 X0 X1) := by
  by_contra! nh
  obtain ⟨sk0, sk1, preserve_0, preserve_1, preserve_2⟩ := nh
  have eq104 : (sP1 sk0 sk1 sk0) ∨ (old sk0 sk1 sk0) ∨ (sP0 sk0 sk1 sk0) := by
    clear * - new_imp preserve_0
    grind only
  have eq105 : (sP1 sk1 sk0 sk0) ∨ (old sk1 sk0 sk0) ∨ (sP0 sk1 sk0 sk0) := by
    clear * - new_imp preserve_1
    grind only
  have eq127 : (old sk0 sk1 sk0) ∨ (sP0 sk0 sk1 sk0) ∨ a = sk0 := by
    clear * - eq104 rule_def_1_1
    grind only
  have eq128 : (sP0 sk0 sk1 sk0) ∨ (old sk0 sk1 sk0) ∨ c = sk1 := by
    clear * - eq104 rule_def_1_0
    grind only
  have eq129 : (old sk0 sk1 sk0) ∨ a = sk0 := by
    clear * - eq127 rule_def_0_0
    grind only
  have eq135 : (sP0 sk1 sk0 sk0) ∨ (old sk1 sk0 sk0) ∨ a = sk0 := by
    clear * - eq105 rule_def_1_1
    grind only
  have eq136 : (old sk1 sk0 sk0) ∨ (sP0 sk1 sk0 sk0) ∨ c = sk0 := by
    clear * - eq105 rule_def_1_0
    grind only
  have eq137 : (old sk1 sk0 sk0) ∨ c = sk0 := by
    clear * - eq136 rule_def_0_2
    grind only
  have eq139 : c = sk0 ∨ (old sk0 sk0 sk1) ∨ ¬(old sk0 sk1 sk0) := by
    clear * - eq137 old_2
    grind only
  have eq152 : (old sk0 sk1 sk0) ∨ c = sk1 ∨ c = sk0 := by
    clear * - eq128 rule_def_0_2
    grind only
  have eq171 : (old sk1 sk0 sk0) ∨ a = sk0 ∨ b = sk0 := by
    clear * - eq135 rule_def_0_1
    grind only
  have eq172 : (old sk1 sk0 sk0) ∨ a = sk0 ∨ a = sk1 := by
    clear * - eq135 rule_def_0_0
    grind only
  have eq177 : a = sk0 ∨ b = sk0 ∨ (old sk0 sk0 sk1) ∨ ¬(old sk0 sk1 sk0) := by
    clear * - eq171 old_2
    grind only
  have eq182 : (old sk0 sk0 sk1) ∨ b = sk0 ∨ a = sk0 := by
    clear * - eq177 eq129
    grind only
  have eq187 : a = sk0 ∨ a = sk1 ∨ (old sk0 sk0 sk1) ∨ ¬(old sk0 sk1 sk0) := by
    clear * - eq172 old_2
    grind only
  have eq192 : (old sk0 sk0 sk1) ∨ a = sk1 ∨ a = sk0 := by
    clear * - eq187 eq129
    grind only
  have eq196 : b = sk0 ∨ a = sk0 ∨ (new sk0 sk0 sk1) := by
    clear * - eq182 imp_new_0
    grind only
  have eq197 : b = sk0 ∨ a = sk0 := by
    clear * - eq196 preserve_2
    grind only
  have eq213 : (old sk1 b b) ∨ c = b ∨ a = sk0 := by
    clear * - eq197 eq137
    grind only
  have eq220 : (old sk1 b b) ∨ a = sk0 := by
    clear * - eq213 bc
    grind only
  have eq255 : a = sk1 ∨ a = sk0 ∨ (new sk0 sk0 sk1) := by
    clear * - eq192 imp_new_0
    grind only
  have eq257 : a = sk1 ∨ a = sk0 := by
    clear * - eq255 preserve_2
    grind only
  have eq284 : (old a b b) ∨ a = sk0 ∨ a = sk0 := by
    clear * - eq257 eq220
    grind only
  have eq285 : (old a b b) ∨ a = sk0 := by
    clear * - eq284
    grind only
  have eq297 : a = sk0 := by
    clear * - eq285 p3
    grind only
  have eq300 : ¬(new a a sk1) := by
    clear * - preserve_2 eq297
    grind only
  have eq313 : (old sk1 a a) ∨ c = sk0 := by
    clear * - eq137 eq297
    grind only
  have eq315 : (old a a sk1) ∨ c = sk0 ∨ ¬(old sk0 sk1 sk0) := by
    clear * - eq139 eq297
    grind only
  have eq321 : (old a sk1 a) ∨ c = sk1 ∨ c = sk0 := by
    clear * - eq152 eq297
    grind only
  have eq358 : a = c ∨ (old sk1 a a) := by
    clear * - eq313 eq297
    grind only
  have eq359 : (old sk1 a a) := by
    clear * - eq358 ac
    grind only
  have eq364 : a = c ∨ (old a a sk1) ∨ ¬(old sk0 sk1 sk0) := by
    clear * - eq315 eq297
    grind only
  have eq365 : (old a a sk1) ∨ ¬(old sk0 sk1 sk0) := by
    clear * - eq364 ac
    grind only
  have eq366 : ¬(old a sk1 a) ∨ (old a a sk1) := by
    clear * - eq365 eq297
    grind only
  have eq380 : a = c ∨ (old a sk1 a) ∨ c = sk1 := by
    clear * - eq321 eq297
    grind only
  have eq381 : (old a sk1 a) ∨ c = sk1 := by
    clear * - eq380 ac
    grind only
  have eq443 : (old a a sk1) ∨ c = sk1 := by
    clear * - eq366 eq381
    grind only
  have eq447 : c = sk1 ∨ (new a a sk1) := by
    clear * - eq443 imp_new_0
    grind only
  have eq448 : c = sk1 := by
    clear * - eq447 eq300
    grind only
  have eq460 : (old c a a) := by
    clear * - eq359 eq448
    grind only
  clear * - p4YZ eq460
  grind only

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_3_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (ac : a ≠ c) (bc : c ≠ b) (p4XY : ∀ X1 X2, ¬ old X1 X2 c) (p4XZ : ∀ X1 X2, ¬ old X1 c X2) (p4YZ : ∀ X1 X2, ¬ old c X1 X2) (old_3 : (∀ X0 X1 X2, ¬ old X0 X0 X1 ∨ ¬ old X0 X1 X2 ∨ ¬ old X2 X0 X0 ∨ X2 = X0)) (rule_def_0_0 : ∀ (X Y Z : G), a = X ∨ ¬sP0 X Y Z) (rule_def_0_1 : ∀ (X Y Z : G), b = Y ∨ ¬sP0 X Y Z) (rule_def_0_2 : ∀ (X Y Z : G), c = Z ∨ ¬sP0 X Y Z) (rule_def_1_0 : ∀ (X Y Z : G), c = Y ∨ ¬sP1 X Y Z) (rule_def_1_1 : ∀ (X Y Z : G), a = Z ∨ ¬sP1 X Y Z) (rule_def_1_2 : ∀ (X Y Z : G), old X a (sF0 X Y Z) ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) : (∀ X0 X1 X2, ¬ new X0 X0 X1 ∨ ¬ new X0 X1 X2 ∨ ¬ new X2 X0 X0 ∨ X2 = X0) := by
  by_contra! nh
  obtain ⟨sk0, sk1, sk2, preserve_0, preserve_1, preserve_2, preserve_3⟩ := nh
  have eq90 (X0 X1 : G) : ¬(sP1 c X0 X1) := by
    clear * - rule_def_1_2 p4YZ
    grind only
  have eq114 : (sP1 sk0 sk0 sk1) ∨ (old sk0 sk0 sk1) ∨ (sP0 sk0 sk0 sk1) := by
    clear * - new_imp preserve_0
    grind only
  have eq115 : (sP1 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) := by
    clear * - new_imp preserve_1
    grind only
  have eq116 : (sP1 sk2 sk0 sk0) ∨ (old sk2 sk0 sk0) ∨ (sP0 sk2 sk0 sk0) := by
    clear * - new_imp preserve_2
    grind only
  have eq138 : (sP0 sk0 sk0 sk1) ∨ (old sk0 sk0 sk1) ∨ a = sk1 := by
    clear * - eq114 rule_def_1_1
    grind only
  have eq139 : (sP0 sk0 sk0 sk1) ∨ (old sk0 sk0 sk1) ∨ c = sk0 := by
    clear * - eq114 rule_def_1_0
    grind only
  have eq142 : (old sk0 sk0 sk1) ∨ a = sk1 ∨ a = sk0 := by
    clear * - eq138 rule_def_0_0
    grind only
  have eq144 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ a = sk2 := by
    clear * - eq115 rule_def_1_1
    grind only
  have eq145 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ c = sk1 := by
    clear * - eq115 rule_def_1_0
    grind only
  have eq151 : (sP0 sk2 sk0 sk0) ∨ (old sk2 sk0 sk0) ∨ a = sk0 := by
    clear * - eq116 rule_def_1_1
    grind only
  have eq152 : (old sk2 sk0 sk0) ∨ (sP0 sk2 sk0 sk0) ∨ c = sk0 := by
    clear * - eq116 rule_def_1_0
    grind only
  have eq153 : (old sk2 sk0 sk0) ∨ c = sk0 := by
    clear * - eq152 rule_def_0_2
    grind only
  have eq154 (X0 : G) : c = sk0 ∨ sk0 = sk2 ∨ ¬(old sk0 X0 sk2) ∨ ¬(old sk0 sk0 X0) := by
    clear * - eq153 old_3
    grind only
  have eq160 (X0 : G) : ¬(old sk0 sk0 X0) ∨ ¬(old sk0 X0 sk2) ∨ c = sk0 := by
    clear * - eq154 preserve_3
    grind only
  have eq176 : (old sk0 sk0 sk1) ∨ c = sk0 ∨ c = sk1 := by
    clear * - eq139 rule_def_0_2
    grind only
  have eq198 : (old sk0 sk1 sk2) ∨ a = sk2 ∨ c = sk2 := by
    clear * - eq144 rule_def_0_2
    grind only
  have eq217 : (old sk0 sk1 sk2) ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq145 rule_def_0_2
    grind only
  have eq225 : (old sk2 sk0 sk0) ∨ a = sk0 ∨ b = sk0 := by
    clear * - eq151 rule_def_0_1
    grind only
  have eq269 : ¬(old sk0 sk1 sk2) ∨ c = sk0 ∨ c = sk0 ∨ c = sk1 := by
    clear * - eq160 eq176
    grind only
  have eq273 : ¬(old sk0 sk1 sk2) ∨ c = sk0 ∨ c = sk1 := by
    clear * - eq269
    grind only
  have eq278 : c = sk0 ∨ c = sk1 ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq273 eq217
    grind only
  have eq282 : c = sk2 ∨ c = sk1 ∨ c = sk0 := by
    clear * - eq278
    grind only
  have eq292 : (sP1 c sk0 sk0) ∨ (old c sk0 sk0) ∨ (sP0 c sk0 sk0) ∨ c = sk1 ∨ c = sk0 := by
    clear * - eq282 eq116
    grind only
  have eq319 : (old c sk0 sk0) ∨ (sP0 c sk0 sk0) ∨ c = sk1 ∨ c = sk0 := by
    clear * - eq292 eq90
    grind only
  have eq320 : (sP0 c sk0 sk0) ∨ c = sk1 ∨ c = sk0 := by
    clear * - eq319 p4YZ
    grind only
  have eq321 : c = sk1 ∨ c = sk0 := by
    clear * - eq320 rule_def_0_2
    grind only
  have eq333 : (old sk0 sk0 c) ∨ a = c ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq321 eq142
    grind only
  have eq350 : a = c ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq333 p4XY
    grind only
  have eq351 : c = sk0 ∨ a = sk0 := by
    clear * - eq350 ac
    grind only
  have eq439 : (old sk2 c c) ∨ a = c ∨ c = b ∨ a = sk0 := by
    clear * - eq351 eq225
    grind only
  have eq462 : a = c ∨ c = b ∨ a = sk0 := by
    clear * - eq439 p4XZ
    grind only
  have eq463 : c = b ∨ a = sk0 := by
    clear * - eq462 ac
    grind only
  have eq464 : a = sk0 := by
    clear * - eq463 bc
    grind only
  have eq468 : a ≠ sk2 := by
    clear * - preserve_3 eq464
    grind only
  have eq493 : (old sk2 a a) ∨ c = sk0 := by
    clear * - eq153 eq464
    grind only
  have eq517 : (old a sk1 sk2) ∨ a = sk2 ∨ c = sk2 := by
    clear * - eq198 eq464
    grind only
  have eq565 : a = c ∨ c = sk1 := by
    clear * - eq321 eq464
    grind only
  have eq636 : a = c ∨ (old sk2 a a) := by
    clear * - eq493 eq464
    grind only
  have eq637 : (old sk2 a a) := by
    clear * - eq636 ac
    grind only
  have eq692 : (old a sk1 sk2) ∨ c = sk2 := by
    clear * - eq517 eq468
    grind only
  have eq734 : c = sk1 := by
    clear * - eq565 ac
    grind only
  have eq762 : (old a c sk2) ∨ c = sk2 := by
    clear * - eq692 eq734
    grind only
  have eq825 : c = sk2 := by
    clear * - eq762 p4XZ
    grind only
  have eq832 : (old c a a) := by
    clear * - eq637 eq825
    grind only
  clear * - p4YZ eq832
  grind only

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_4_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (ac : a ≠ c) (bc : c ≠ b) (p3 : ∀ X0, ¬ old a b X0) (p4XY : ∀ X1 X2, ¬ old X1 X2 c) (p4XZ : ∀ X1 X2, ¬ old X1 c X2) (p4YZ : ∀ X1 X2, ¬ old c X1 X2) (old_4 : (∀ X0 X1 X2 X3, ¬ old X0 X1 X2 ∨ ¬ old X1 X3 X0 ∨ ¬ old X2 X1 X3 ∨ old X2 X3 X1)) (rule_def_0_0 : ∀ (X Y Z : G), a = X ∨ ¬sP0 X Y Z) (rule_def_0_1 : ∀ (X Y Z : G), b = Y ∨ ¬sP0 X Y Z) (rule_def_0_2 : ∀ (X Y Z : G), c = Z ∨ ¬sP0 X Y Z) (imp_new_2 : ∀ X Y Z X2, c ≠ Y ∨ a ≠ Z ∨ ¬ old X a X2 ∨ ¬ old X2 X b ∨ new X Y Z) (rule_def_1_0 : ∀ (X Y Z : G), c = Y ∨ ¬sP1 X Y Z) (rule_def_1_1 : ∀ (X Y Z : G), a = Z ∨ ¬sP1 X Y Z) (rule_def_1_2 : ∀ (X Y Z : G), old X a (sF0 X Y Z) ∨ ¬sP1 X Y Z) (rule_def_1_3 : ∀ (X Y Z : G), old (sF0 X Y Z) X b ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) (imp_new_0 : ∀ (X Y Z), ¬ old X Y Z ∨ new X Y Z) : (∀ X0 X1 X2 X3, ¬ new X0 X1 X2 ∨ ¬ new X1 X3 X0 ∨ ¬ new X2 X1 X3 ∨ new X2 X3 X1) := by
  by_contra! nh
  obtain ⟨sk0, sk1, sk2, sk3, preserve_0, preserve_1, preserve_2, preserve_3⟩ := nh
  have eq89 (X0 X1 X3 : G) : (new X0 X1 a) ∨ ¬(old X3 X0 b) ∨ ¬(old X0 a X3) ∨ c ≠ X1 := by
    clear * - imp_new_2
    grind only
  have eq90 (X0 X3 : G) : ¬(old X3 X0 b) ∨ (new X0 c a) ∨ ¬(old X0 a X3) := by
    clear * - eq89
    grind only
  have eq93 (X0 X1 : G) : ¬(sP1 c X0 X1) := by
    clear * - rule_def_1_2 p4YZ
    grind only
  have eq105 (X0 X1 X2 : G) : (new X0 c a) ∨ ¬(old X0 a (sF0 X0 X1 X2)) ∨ ¬(sP1 X0 X1 X2) := by
    clear * - eq90 rule_def_1_3
    grind only
  have eq106 (X0 X1 X2 : G) : ¬(sP1 X0 X1 X2) ∨ (new X0 c a) := by
    clear * - eq105 rule_def_1_2
    grind only
  have eq120 : (sP1 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) := by
    clear * - new_imp preserve_0
    grind only
  have eq121 : (sP1 sk1 sk3 sk0) ∨ (old sk1 sk3 sk0) ∨ (sP0 sk1 sk3 sk0) := by
    clear * - new_imp preserve_1
    grind only
  have eq122 : (sP1 sk2 sk1 sk3) ∨ (old sk2 sk1 sk3) ∨ (sP0 sk2 sk1 sk3) := by
    clear * - new_imp preserve_2
    grind only
  have eq139 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (new sk0 c a) := by
    clear * - eq120 eq106
    grind only
  have eq141 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ c = sk1 := by
    clear * - eq120 rule_def_1_0
    grind only
  have eq146 : (sP0 sk1 sk3 sk0) ∨ (old sk1 sk3 sk0) ∨ (new sk1 c a) := by
    clear * - eq121 eq106
    grind only
  have eq147 : (sP0 sk1 sk3 sk0) ∨ (old sk1 sk3 sk0) ∨ a = sk0 := by
    clear * - eq121 rule_def_1_1
    grind only
  have eq148 : (sP0 sk1 sk3 sk0) ∨ (old sk1 sk3 sk0) ∨ c = sk3 := by
    clear * - eq121 rule_def_1_0
    grind only
  have eq154 : (sP0 sk2 sk1 sk3) ∨ (old sk2 sk1 sk3) ∨ a = sk3 := by
    clear * - eq122 rule_def_1_1
    grind only
  have eq155 : (sP0 sk2 sk1 sk3) ∨ (old sk2 sk1 sk3) ∨ c = sk1 := by
    clear * - eq122 rule_def_1_0
    grind only
  have eq169 : (old sk0 sk1 sk2) ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq141 rule_def_0_2
    grind only
  have eq171 : (old sk0 sk1 sk2) ∨ c = sk1 ∨ a = sk0 := by
    clear * - eq141 rule_def_0_0
    grind only
  have eq191 : (old sk1 sk3 sk0) ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq147 rule_def_0_2
    grind only
  have eq210 : (old sk1 sk3 sk0) ∨ c = sk3 ∨ c = sk0 := by
    clear * - eq148 rule_def_0_2
    grind only
  have eq218 : (old sk2 sk1 sk3) ∨ a = sk3 ∨ b = sk1 := by
    clear * - eq154 rule_def_0_1
    grind only
  have eq224 : (old sk2 sk1 sk3) ∨ c = sk1 ∨ c = sk3 := by
    clear * - eq155 rule_def_0_2
    grind only
  have eq226 : (old sk2 sk1 sk3) ∨ c = sk1 ∨ a = sk2 := by
    clear * - eq155 rule_def_0_0
    grind only
  have eq233 : (new sk0 c a) ∨ (old sk0 sk1 sk2) ∨ a = sk0 := by
    clear * - eq139 rule_def_0_0
    grind only
  have eq240 : (new sk1 c a) ∨ (old sk1 sk3 sk0) ∨ a = sk1 := by
    clear * - eq146 rule_def_0_0
    grind only
  have eq256 (X0 : G) : ¬(old sk1 sk3 X0) ∨ c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 ∨ ¬(old X0 sk1 sk2) := by
    clear * - eq224 old_4
    grind only
  have eq283 : (old sk0 sk1 sk2) ∨ a = sk0 ∨ (sP0 sk0 c a) ∨ (old sk0 c a) ∨ (sP1 sk0 c a) := by
    clear * - eq233 new_imp
    grind only
  have eq285 : (old sk0 sk1 sk2) ∨ a = sk0 ∨ (sP0 sk0 c a) ∨ (sP1 sk0 c a) := by
    clear * - eq283 p4XZ
    grind only
  have eq286 : (sP1 sk0 c a) ∨ a = sk0 ∨ (old sk0 sk1 sk2) := by
    clear * - eq285 rule_def_0_0
    grind only
  have eq298 : (old sk1 sk3 sk0) ∨ a = sk1 ∨ (sP0 sk1 c a) ∨ (old sk1 c a) ∨ (sP1 sk1 c a) := by
    clear * - eq240 new_imp
    grind only
  have eq300 : (old sk1 sk3 sk0) ∨ a = sk1 ∨ (sP0 sk1 c a) ∨ (sP1 sk1 c a) := by
    clear * - eq298 p4XZ
    grind only
  have eq301 : (sP1 sk1 c a) ∨ a = sk1 ∨ (old sk1 sk3 sk0) := by
    clear * - eq300 rule_def_0_0
    grind only
  have eq874 : c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 ∨ ¬(old sk0 sk1 sk2) ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq256 eq191
    grind only
  have eq877 : c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 ∨ ¬(old sk0 sk1 sk2) ∨ c = sk3 ∨ c = sk0 := by
    clear * - eq256 eq210
    grind only
  have eq884 : c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 ∨ ¬(old sk0 sk1 sk2) ∨ c = sk0 := by
    clear * - eq877
    grind only
  have eq885 : (old sk2 sk3 sk1) ∨ c = sk3 ∨ c = sk1 ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq874 eq171
    grind only
  have eq1137 : c = sk3 ∨ c = sk1 ∨ a = sk0 ∨ c = sk0 ∨ (new sk2 sk3 sk1) := by
    clear * - eq885 imp_new_0
    grind only
  have eq1144 : c = sk3 ∨ c = sk1 ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1137 preserve_3
    grind only
  have eq1154 : (sP1 sk1 c sk0) ∨ (old sk1 c sk0) ∨ (sP0 sk1 c sk0) ∨ c = sk1 ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1144 eq121
    grind only
  have eq1232 : (sP1 sk1 c sk0) ∨ (sP0 sk1 c sk0) ∨ c = sk1 ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1154 p4XZ
    grind only
  have eq1233 : (sP0 sk1 c sk0) ∨ c = sk1 ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1232 rule_def_1_1
    grind only
  have eq1234 : c = sk1 ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1233 rule_def_0_2
    grind only
  have eq1253 : (sP1 c sk3 sk0) ∨ (old c sk3 sk0) ∨ (sP0 c sk3 sk0) ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1234 eq121
    grind only
  have eq1381 : (old c sk3 sk0) ∨ (sP0 c sk3 sk0) ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1253 eq93
    grind only
  have eq1382 : (sP0 c sk3 sk0) ∨ a = sk0 ∨ c = sk0 := by
    clear * - eq1381 p4YZ
    grind only
  have eq1383 : c = sk0 ∨ a = sk0 := by
    clear * - eq1382 rule_def_0_2
    grind only
  have eq1448 : (sP1 c c a) ∨ a = c ∨ (old c sk1 sk2) ∨ a = sk0 := by
    clear * - eq1383 eq286
    grind only
  have eq1492 : a = c ∨ (old c sk1 sk2) ∨ a = sk0 := by
    clear * - eq1448 eq93
    grind only
  have eq1493 : (old c sk1 sk2) ∨ a = sk0 := by
    clear * - eq1492 ac
    grind only
  have eq1494 : a = sk0 := by
    clear * - eq1493 p4YZ
    grind only
  have eq1520 : (old a sk1 sk2) ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq169 eq1494
    grind only
  have eq1574 : (sP1 sk1 c a) ∨ (old sk1 sk3 a) ∨ a = sk1 := by
    clear * - eq301 eq1494
    grind only
  have eq1627 : a = c ∨ c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 ∨ ¬(old sk0 sk1 sk2) := by
    clear * - eq884 eq1494
    grind only
  have eq1745 : c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 ∨ ¬(old sk0 sk1 sk2) := by
    clear * - eq1627 ac
    grind only
  have eq1746 : ¬(old a sk1 sk2) ∨ c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 := by
    clear * - eq1745 eq1494
    grind only
  have eq1893 : c = sk3 ∨ (old sk2 sk3 sk1) ∨ c = sk1 ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq1746 eq1520
    grind only
  have eq1896 : (old sk2 sk3 sk1) ∨ c = sk3 ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq1893
    grind only
  have eq1901 : c = sk3 ∨ c = sk1 ∨ c = sk2 ∨ (new sk2 sk3 sk1) := by
    clear * - eq1896 imp_new_0
    grind only
  have eq1902 : c = sk3 ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq1901 preserve_3
    grind only
  have eq1918 : (old sk2 sk1 c) ∨ a = c ∨ b = sk1 ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq1902 eq218
    grind only
  have eq1939 : a = c ∨ b = sk1 ∨ c = sk1 ∨ c = sk2 := by
    clear * - eq1918 p4XY
    grind only
  have eq1940 : c = sk2 ∨ c = sk1 ∨ b = sk1 := by
    clear * - eq1939 ac
    grind only
  have eq1955 : (sP1 c sk1 sk3) ∨ (old c sk1 sk3) ∨ (sP0 c sk1 sk3) ∨ c = sk1 ∨ b = sk1 := by
    clear * - eq1940 eq122
    grind only
  have eq2028 : (old c sk1 sk3) ∨ (sP0 c sk1 sk3) ∨ c = sk1 ∨ b = sk1 := by
    clear * - eq1955 eq93
    grind only
  have eq2029 : (sP0 c sk1 sk3) ∨ c = sk1 ∨ b = sk1 := by
    clear * - eq2028 p4YZ
    grind only
  have eq2030 : b = sk1 ∨ c = sk1 := by
    clear * - eq2029 rule_def_0_1
    grind only
  have eq2064 : (old a b sk2) ∨ c = b ∨ c = sk2 ∨ c = sk1 := by
    clear * - eq2030 eq1520
    grind only
  have eq2097 : c = b ∨ c = sk2 ∨ c = sk1 := by
    clear * - eq2064 p3
    grind only
  have eq2098 : c = sk2 ∨ c = sk1 := by
    clear * - eq2097 bc
    grind only
  have eq2120 : (old c sk1 sk3) ∨ c = sk1 ∨ a = c ∨ c = sk1 := by
    clear * - eq2098 eq226
    grind only
  have eq2169 : (old c sk1 sk3) ∨ c = sk1 ∨ a = c := by
    clear * - eq2120
    grind only
  have eq2179 : c = sk1 ∨ a = c := by
    clear * - eq2169 p4YZ
    grind only
  have eq2180 : c = sk1 := by
    clear * - eq2179 ac
    grind only
  have eq2192 : (old sk2 c sk3) ∨ a = sk3 ∨ b = sk1 := by
    clear * - eq218 eq2180
    grind only
  have eq2257 : a = c ∨ (sP1 sk1 c a) ∨ (old sk1 sk3 a) := by
    clear * - eq1574 eq2180
    grind only
  have eq2335 : a = sk3 ∨ b = sk1 := by
    clear * - eq2192 p4XZ
    grind only
  have eq2336 : c = b ∨ a = sk3 := by
    clear * - eq2335 eq2180
    grind only
  have eq2337 : a = sk3 := by
    clear * - eq2336 bc
    grind only
  have eq2439 : (sP1 sk1 c a) ∨ (old sk1 sk3 a) := by
    clear * - eq2257 ac
    grind only
  have eq2440 : (sP1 c c a) ∨ (old sk1 sk3 a) := by
    clear * - eq2439 eq2180
    grind only
  have eq2441 : (old sk1 sk3 a) := by
    clear * - eq2440 eq93
    grind only
  have eq2442 : (old sk1 a a) := by
    clear * - eq2441 eq2337
    grind only
  have eq2443 : (old c a a) := by
    clear * - eq2442 eq2180
    grind only
  clear * - p4YZ eq2443
  grind only

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_finite_0_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (memold : G → Prop) (rule_def_0_0 : ∀ (X Y Z : G), a = X ∨ ¬sP0 X Y Z) (rule_def_1_2 : ∀ (X Y Z : G), old X a (sF0 X Y Z) ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) (old_mem1 : ∀ (X Y Z), ¬old X Y Z ∨ memold X) : ∀ (X Y Z : G), ¬new X Y Z ∨ X = a ∨ X = b ∨ memold X ∨ X = c := by
  by_contra! nh
  obtain ⟨sk0, sk1, sk2, preserve_0, preserve_1, preserve_2, preserve_3, preserve_4⟩ := nh
  have eq94 (X0 X1 X2 : G) : ¬(sP1 X0 X1 X2) ∨ memold X0 := by
    clear * - rule_def_1_2 old_mem1
    grind only
  have eq110 : (sP1 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) := by
    clear * - new_imp preserve_0
    grind only
  have eq130 : (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) ∨ memold sk0 := by
    clear * - eq110 eq94
    grind only
  have eq134 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) := by
    clear * - eq130 preserve_3
    grind only
  have eq142 : (old sk0 sk1 sk2) ∨ a = sk0 := by
    clear * - eq134 rule_def_0_0
    grind only
  have eq143 : (old sk0 sk1 sk2) := by
    clear * - eq142 preserve_1
    grind only
  have eq151 : memold sk0 := by
    clear * - eq143 old_mem1
    grind only
  clear * - preserve_3 eq151
  grind only

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_finite_1_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (memold : G → Prop) (rule_def_0_1 : ∀ (X Y Z : G), b = Y ∨ ¬sP0 X Y Z) (rule_def_1_0 : ∀ (X Y Z : G), c = Y ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) (old_mem2 : ∀ (X Y Z), ¬old X Y Z ∨ memold Y) : ∀ (X Y Z : G), ¬new X Y Z ∨ Y = a ∨ Y = b ∨ memold Y ∨ Y = c := by
  by_contra! nh
  obtain ⟨sk0, sk1, sk2, preserve_0, preserve_1, preserve_2, preserve_3, preserve_4⟩ := nh
  have eq110 : (sP1 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) := by
    clear * - new_imp preserve_0
    grind only
  have eq133 : (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) ∨ c = sk1 := by
    clear * - eq110 rule_def_1_0
    grind only
  have eq135 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) := by
    clear * - eq133 preserve_4
    grind only
  have eq151 : (old sk0 sk1 sk2) ∨ b = sk1 := by
    clear * - eq135 rule_def_0_1
    grind only
  have eq153 : (old sk0 sk1 sk2) := by
    clear * - eq151 preserve_2
    grind only
  have eq161 : memold sk1 := by
    clear * - eq153 old_mem2
    grind only
  clear * - preserve_3 eq161
  grind only

set_option linter.all false in
set_option maxHeartbeats 4000000 in
theorem rule_finite_2_preserved (G : Type*) (a b c : G) (old : G → G → G → Prop) (new : G → G → G → Prop) (sP0 : G → G → G → Prop) (sF0 : G → G → G → G) (sP1 : G → G → G → Prop) (memold : G → Prop) (rule_def_0_2 : ∀ (X Y Z : G), c = Z ∨ ¬sP0 X Y Z) (rule_def_1_1 : ∀ (X Y Z : G), a = Z ∨ ¬sP1 X Y Z) (new_imp : ∀ (X Y Z), ¬ new X Y Z ∨ old X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z) (old_mem3 : ∀ (X Y Z), ¬old X Y Z ∨ memold Z) : ∀ (X Y Z : G), ¬new X Y Z ∨ Z = a ∨ Z = b ∨ memold Z ∨ Z = c := by
  by_contra! nh
  obtain ⟨sk0, sk1, sk2, preserve_0, preserve_1, preserve_2, preserve_3, preserve_4⟩ := nh
  have eq110 : (sP1 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) := by
    clear * - new_imp preserve_0
    grind only
  have eq132 : (old sk0 sk1 sk2) ∨ (sP0 sk0 sk1 sk2) ∨ a = sk2 := by
    clear * - eq110 rule_def_1_1
    grind only
  have eq135 : (sP0 sk0 sk1 sk2) ∨ (old sk0 sk1 sk2) := by
    clear * - eq132 preserve_1
    grind only
  have eq148 : (old sk0 sk1 sk2) ∨ c = sk2 := by
    clear * - eq135 rule_def_0_2
    grind only
  have eq151 : (old sk0 sk1 sk2) := by
    clear * - eq148 preserve_4
    grind only
  have eq160 : memold sk2 := by
    clear * - eq151 old_mem3
    grind only
  clear * - preserve_3 eq160
  grind only

structure PartialSolution (G : Type*) where
  R : G → G → G → Prop
  rule_0 : (∀ X0 X1 X2 X3, ¬ R X0 X1 X2 ∨ ¬ R X0 X1 X3 ∨ X2 = X3)
  rule_1 : (∀ X0 X1 X2 X3 X4, ¬ R X0 X1 X2 ∨ ¬ R X1 X3 X4 ∨ ¬ R X2 X0 X3 ∨ R X0 X4 X1)
  rule_2 : (∀ X0 X1, ¬ R X0 X1 X0 ∨ ¬ R X1 X0 X0 ∨ R X0 X0 X1)
  rule_3 : (∀ X0 X1 X2, ¬ R X0 X0 X1 ∨ ¬ R X0 X1 X2 ∨ ¬ R X2 X0 X0 ∨ X2 = X0)
  rule_4 : (∀ X0 X1 X2 X3, ¬ R X0 X1 X2 ∨ ¬ R X1 X3 X0 ∨ ¬ R X2 X1 X3 ∨ R X2 X3 X1)
  finsupp : Finset G
  mem_1 : ∀ X Y Z, ¬R X Y Z ∨ X ∈ finsupp
  mem_2 : ∀ X Y Z, ¬R X Y Z ∨ Y ∈ finsupp
  mem_3 : ∀ X Y Z, ¬R X Y Z ∨ Z ∈ finsupp

variable {G : Type*} (ps : PartialSolution G)

set_option linter.all false in
theorem PartialSolution.adjoin (a b c : G) (ac : a ≠ c) (bc : c ≠ b) (p3 : ∀ X0, ¬ ps.R a b X0)
    (p4XY : ∀ X1 X2, ¬ ps.R X1 X2 c) (p4XZ : ∀ X1 X2, ¬ ps.R X1 c X2) (p4YZ : ∀ X1 X2, ¬ ps.R c X1 X2)
    : ∃ next : PartialSolution G, next.R a b c ∧ ∀ x y z, ps.R x y z → next.R x y z := by classical
  let sP0 (X Y Z) := a = X ∧ b = Y ∧ c = Z
  have hsP0 (X Y Z) (h : sP0 X Y Z) : a = X ∧ b = Y ∧ c = Z := h
  simp only [imp_and, imp_iff_not_or, forall_and] at hsP0
  obtain ⟨rule_def_0_0, rule_def_0_1, rule_def_0_2⟩ := hsP0
  simp_rw [or_comm] at rule_def_0_0 rule_def_0_1 rule_def_0_2
  let sP1 (X Y Z) := ∃ sF0, c = Y ∧ a = Z ∧ ps.R X a sF0 ∧ ps.R sF0 X b
  choose! sF0 hsP1 using fun (X Y Z) (h : sP1 X Y Z) ↦ h
  simp only [imp_and, imp_iff_not_or, forall_and] at hsP1
  obtain ⟨rule_def_1_0, rule_def_1_1, rule_def_1_2, rule_def_1_3⟩ := hsP1
  simp_rw [or_comm] at rule_def_1_0 rule_def_1_1 rule_def_1_2 rule_def_1_3

  let new (X Y Z) := ps.R X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z
  have new_new : new a b c := by simp only [true_or, or_true, new, sP0, and_true]
  have imp_new_0 (X Y Z) : _ → new X Y Z := Or.inl
  have imp_new_1 (X Y Z) : _ → new X Y Z := Or.inr ∘ Or.inl
  have imp_new_2 (X Y Z) : _ → new X Y Z := Or.inr ∘ Or.inr
  have new_imp (X Y Z) : new X Y Z → ps.R X Y Z ∨ sP0 X Y Z ∨ sP1 X Y Z := id

  simp only [imp_iff_not_or] at imp_new_0
  simp only [not_and, imp_iff_not_or, sP0, or_assoc] at imp_new_1
  simp only [not_and, not_exists, imp_iff_not_or, sP1, ← forall_or_right, or_assoc] at imp_new_2
  simp only [imp_iff_not_or] at new_imp
  clear_value sP0 sP1 new

  have prev_0 := rule_0_preserved G a b c ps.R new sP0 sF0 sP1 bc p3 p4XY p4XZ ps.rule_0 rule_def_0_0 rule_def_0_1 rule_def_0_2 rule_def_1_0 rule_def_1_1 new_imp
  have prev_1 := rule_1_preserved G a b c ps.R new sP0 sF0 sP1 ac bc p3 p4XY p4XZ p4YZ ps.rule_0 prev_0 ps.rule_1 ps.rule_4 imp_new_1 rule_def_0_0 rule_def_0_1 rule_def_0_2 imp_new_2 rule_def_1_0 rule_def_1_1 rule_def_1_2 rule_def_1_3 new_imp imp_new_0
  have prev_2 := rule_2_preserved G a b c ps.R new sP0 sF0 sP1 ac bc p3 p4YZ ps.rule_2 rule_def_0_0 rule_def_0_1 rule_def_0_2 rule_def_1_0 rule_def_1_1 new_imp imp_new_0
  have prev_3 := rule_3_preserved G a b c ps.R new sP0 sF0 sP1 ac bc p4XY p4XZ p4YZ ps.rule_3 rule_def_0_0 rule_def_0_1 rule_def_0_2 rule_def_1_0 rule_def_1_1 rule_def_1_2 new_imp
  have prev_4 := rule_4_preserved G a b c ps.R new sP0 sF0 sP1 ac bc p3 p4XY p4XZ p4YZ ps.rule_4 rule_def_0_0 rule_def_0_1 rule_def_0_2 imp_new_2 rule_def_1_0 rule_def_1_1 rule_def_1_2 rule_def_1_3 new_imp imp_new_0

  exact ⟨{
    R := new
    rule_0 := prev_0
    rule_1 := prev_1
    rule_2 := prev_2
    rule_3 := prev_3
    rule_4 := prev_4
    finsupp := ps.finsupp ∪ {a, b, c}
    mem_1 := by simpa only [Finset.union_insert, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] using rule_finite_0_preserved G a b c ps.R new sP0 sF0 sP1 (· ∈ ps.finsupp) rule_def_0_0 rule_def_1_2 new_imp ps.mem_1
    mem_2 := by simpa only [Finset.union_insert, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] using rule_finite_1_preserved G a b c ps.R new sP0 sF0 sP1 (· ∈ ps.finsupp) rule_def_0_1 rule_def_1_0 new_imp ps.mem_2
    mem_3 := by simpa only [Finset.union_insert, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] using rule_finite_2_preserved G a b c ps.R new sP0 sF0 sP1 (· ∈ ps.finsupp) rule_def_0_2 rule_def_1_1 new_imp ps.mem_3
  }, by simp only [new_new, imp_iff_not_or, imp_new_0, implies_true, and_self]⟩

open scoped Classical in
noncomputable def PartialSolution.addArbitrary [Infinite G] (a b : G) : PartialSolution G :=
  if h : ∃ c, ps.R a b c then ps else
    let c := (Infinite.exists_notMem_finset (ps.finsupp ∪ {a, b})).choose
    have hc : c ∉ _ := (Infinite.exists_notMem_finset (ps.finsupp ∪ {a, b})).choose_spec
    (ps.adjoin a b c (by simp_all [eq_comm]) (by simp_all)
        (by simpa using h) (fun _ _ h ↦ by have := (ps.mem_3 _ _ _).neg_resolve_left h; simp_all)
        (fun _ _ h ↦ by have := (ps.mem_2 _ _ _).neg_resolve_left h; simp_all)
        (fun _ _ h ↦ by have := (ps.mem_1 _ _ _).neg_resolve_left h; simp_all)).choose

lemma PartialSolution.addArbitrary_covers [Infinite G] (a b : G) :
    ∃ c, (ps.addArbitrary a b).R a b c := by
  unfold addArbitrary
  split
  · assumption
  · generalize_proofs h1 h2 h3
    exact ⟨h1.choose, (h3 h2).choose_spec.1⟩

lemma PartialSolution.addArbitrary_contains [Infinite G] (a b : G) :
    ∀ x y z, ps.R x y z → (ps.addArbitrary a b).R x y z := by
  unfold addArbitrary
  split
  · simp
  · generalize_proofs v1 v2 v3
    exact (v3 v2).choose_spec.2

variable (ps : PartialSolution ℕ)

include ps in
noncomputable def PartialSolution.complSeq : ℕ → PartialSolution ℕ
| 0 => ps
| n+1 => (complSeq n).addArbitrary n.unpair.1 n.unpair.2

lemma PartialSolution.complSeq_exists (a b : ℕ) : ∃ c, (complSeq ps (Nat.pair a b + 1)).R a b c := by
  simp [complSeq]
  apply addArbitrary_covers

lemma PartialSolution.complSeq_mono_add_one (i : ℕ) (a b c : ℕ) (h : (complSeq ps i).R a b c) :
    (complSeq ps (i + 1)).R a b c := by
  simp [complSeq]
  apply addArbitrary_contains
  exact h

lemma PartialSolution.complSeq_mono (i j : ℕ) (hij : i ≤ j) (a b c : ℕ) (h : (complSeq ps i).R a b c) :
    (complSeq ps j).R a b c := by
  induction hij
  · exact h
  · apply ps.complSeq_mono_add_one
    assumption

lemma PartialSolution.complSeq_exists_of_lt (a b i : ℕ) (h : Nat.pair a b < i) :
    ∃ c, (complSeq ps i).R a b c := by
  obtain ⟨c, hc⟩ := ps.complSeq_exists a b
  use c
  apply complSeq_mono _ _ _ _ _ _ _ hc
  omega

noncomputable def PartialSolution.compl (a b c : ℕ) : Prop :=
  (ps.complSeq (Nat.pair a b + 1)).R a b c

theorem PartialSolution.compl_rule0 (a b c d : ℕ)
    (h : ps.compl a b c) (h2 : ps.compl a b d) : c = d := by
  unfold compl at *
  have := (ps.complSeq (Nat.pair a b + 1)).rule_0 a b c d
  simp_all

theorem PartialSolution.compl_exists (a b : ℕ) : ∃ c, ps.compl a b c :=
  complSeq_exists ..

lemma PartialSolution.complSeq_of_compl_of_lt (a b i : ℕ) (habi : Nat.pair a b < i)
    (c : ℕ) (h : ps.compl a b c) : (ps.complSeq i).R a b c :=
  PartialSolution.complSeq_mono _ _ _ (by omega) _ _ _ h

lemma PartialSolution.complSeq_iff_of_lt (a b i : ℕ) (habi : Nat.pair a b < i)
    (c : ℕ) : ps.compl a b c ↔ (ps.complSeq i).R a b c := by
  constructor
  · intro
    apply PartialSolution.complSeq_of_compl_of_lt <;> assumption
  · intro h
    have ⟨c', hc⟩ := ps.compl_exists a b
    convert hc
    have := ps.complSeq_of_compl_of_lt a b i habi c' hc
    have := (ps.complSeq i).rule_0 a b c c'
    simp_all

theorem PartialSolution.compl_rule1 (X0 X1 X2 X3 X4 : ℕ) :
    ¬ ps.compl X0 X1 X2 ∨ ¬ ps.compl X1 X3 X4 ∨ ¬ ps.compl X2 X0 X3 ∨ ps.compl X0 X4 X1 := by
  let i := 1 + max (Nat.pair X0 X1) (max (Nat.pair X1 X3) (max (Nat.pair X2 X0) (max (Nat.pair X0 X4) 0)))
  repeat rw [PartialSolution.complSeq_iff_of_lt _ _ _ i]
  apply PartialSolution.rule_1
  all_goals omega

noncomputable def PartialSolution.complFun (a b : ℕ) : ℕ := (ps.compl_exists a b).choose

theorem PartialSolution.complFun_eq_iff (a b c : ℕ) : ps.complFun a b = c ↔ ps.compl a b c := by
  constructor
  · rintro rfl
    exact (ps.compl_exists a b).choose_spec
  · intro h
    have : ps.compl a b (ps.complFun a b) := (ps.compl_exists a b).choose_spec
    exact ps.compl_rule0 a b _ _ this h

lemma PartialSolution.of_R (a b c : ℕ) (h : ps.R a b c) : ps.complFun a b = c := by
  rw [PartialSolution.complFun_eq_iff]
  apply PartialSolution.complSeq_mono _ 0 _ (by simp) _ _ _ h

@[implicit_reducible]
noncomputable def PartialSolution.toMagma : Magma ℕ where
  op := ps.complFun

theorem PartialSolution.toMagma_equation677 :
    letI := ps.toMagma
    Equation677 ℕ := by
  simp only [Equation677]
  intro X0 X1
  change X0 = ps.complFun X1 (ps.complFun X0 (ps.complFun (ps.complFun X1 X0) X1))
  simpa [← PartialSolution.complFun_eq_iff, eq_comm] using
    ps.compl_rule1 X1 X0 (ps.complFun X1 X0) (ps.complFun (ps.complFun X1 X0) X1) (ps.complFun X0 (ps.complFun (ps.complFun X1 X0) X1))


set_option maxRecDepth 1000 in
noncomputable def PartialSolution.counter255 : PartialSolution ℕ where
  R x y z := (x, y, z) ∈ ({(1, 1, 2), (2, 1, 2)} : Finset _)
  rule_0 := by simp only [← imp_iff_not_or]; aesop
  rule_1 := by simp only [← imp_iff_not_or]; aesop
  rule_2 := by simp only [← imp_iff_not_or]; aesop
  rule_3 := by simp only [← imp_iff_not_or]; aesop
  rule_4 := by simp only [← imp_iff_not_or]; aesop
  finsupp := {1, 2}
  mem_1 := by simp only [← imp_iff_not_or]; aesop
  mem_2 := by simp only [← imp_iff_not_or]; aesop
  mem_3 := by simp only [← imp_iff_not_or]; aesop

theorem op_counterexample : ∃ (G : Type) (_ : Magma G), Equation677 G ∧ ¬Equation255 G := by
  refine ⟨ℕ, PartialSolution.counter255.toMagma,
    PartialSolution.counter255.toMagma_equation677, ?_⟩
  have h1 := PartialSolution.counter255.of_R 1 1 2 (by unfold PartialSolution.counter255; decide)
  have h2 := PartialSolution.counter255.of_R 2 1 2 (by unfold PartialSolution.counter255; decide)
  intro h
  specialize h 1
  change 1 =
    PartialSolution.counter255.complFun (PartialSolution.counter255.complFun (PartialSolution.counter255.complFun 1 1) 1) 1 at h
  simp only [h1, h2] at h
  exact absurd h (by decide)

end OpenProofs.Lib.Eq677

