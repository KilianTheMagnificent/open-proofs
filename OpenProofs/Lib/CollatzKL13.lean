import OpenProofs.Lib.CollatzKL13Data
import OpenProofs.Lib.CollatzKLBridge

/-! At least `C * x ^ (43 / 50)` of the numbers up to `x` reach `1`: the Krasikov–Lagarias method
with a kernel-checked weight certificate modulo `3 ^ 13`. -/

namespace OpenProofs.Lib.CollatzKL13

open CollatzConjecture
open OpenProofs.Lib.CollatzKLCheck

attribute [local irreducible] w wIdx tbl klRange klChk

theorem certAll (b : ℕ) (hb : b < 81) :
    klRange (klChk 531441 1000000 550951 1417222 65535 w) (19683 * b) 19683 = true := by
  have h : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 ∨ b = 32 ∨ b = 33 ∨ b = 34 ∨ b = 35 ∨ b = 36 ∨ b = 37 ∨ b = 38 ∨ b = 39 ∨ b = 40 ∨ b = 41 ∨ b = 42 ∨ b = 43 ∨ b = 44 ∨ b = 45 ∨ b = 46 ∨ b = 47 ∨ b = 48 ∨ b = 49 ∨ b = 50 ∨ b = 51 ∨ b = 52 ∨ b = 53 ∨ b = 54 ∨ b = 55 ∨ b = 56 ∨ b = 57 ∨ b = 58 ∨ b = 59 ∨ b = 60 ∨ b = 61 ∨ b = 62 ∨ b = 63 ∨ b = 64 ∨ b = 65 ∨ b = 66 ∨ b = 67 ∨ b = 68 ∨ b = 69 ∨ b = 70 ∨ b = 71 ∨ b = 72 ∨ b = 73 ∨ b = 74 ∨ b = 75 ∨ b = 76 ∨ b = 77 ∨ b = 78 ∨ b = 79 ∨ b = 80 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_3
  · exact cert_4
  · exact cert_5
  · exact cert_6
  · exact cert_7
  · exact cert_8
  · exact cert_9
  · exact cert_10
  · exact cert_11
  · exact cert_12
  · exact cert_13
  · exact cert_14
  · exact cert_15
  · exact cert_16
  · exact cert_17
  · exact cert_18
  · exact cert_19
  · exact cert_20
  · exact cert_21
  · exact cert_22
  · exact cert_23
  · exact cert_24
  · exact cert_25
  · exact cert_26
  · exact cert_27
  · exact cert_28
  · exact cert_29
  · exact cert_30
  · exact cert_31
  · exact cert_32
  · exact cert_33
  · exact cert_34
  · exact cert_35
  · exact cert_36
  · exact cert_37
  · exact cert_38
  · exact cert_39
  · exact cert_40
  · exact cert_41
  · exact cert_42
  · exact cert_43
  · exact cert_44
  · exact cert_45
  · exact cert_46
  · exact cert_47
  · exact cert_48
  · exact cert_49
  · exact cert_50
  · exact cert_51
  · exact cert_52
  · exact cert_53
  · exact cert_54
  · exact cert_55
  · exact cert_56
  · exact cert_57
  · exact cert_58
  · exact cert_59
  · exact cert_60
  · exact cert_61
  · exact cert_62
  · exact cert_63
  · exact cert_64
  · exact cert_65
  · exact cert_66
  · exact cert_67
  · exact cert_68
  · exact cert_69
  · exact cert_70
  · exact cert_71
  · exact cert_72
  · exact cert_73
  · exact cert_74
  · exact cert_75
  · exact cert_76
  · exact cert_77
  · exact cert_78
  · exact cert_79
  · exact cert_80

theorem hA2 : 550951 ^ 50 * 2 ^ 43 ≤ 1000000 ^ 50 := by decide +kernel

theorem hA32 : 1417222 ^ 50 * 2 ^ 43 ≤ 3 ^ 43 * 1000000 ^ 50 := by decide +kernel

theorem hstrict : 1000000 * w 1 < 550951 * w 2 := by decide +kernel

theorem kl13_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((43 : ℝ) / 50) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
  have h := kl_bound_of_blocks 531441 1000000 550951 1417222 65535 43 50 19683 81 w
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA2 hA32 (by norm_num) (by norm_num) certAll hstrict
  simpa using h

end OpenProofs.Lib.CollatzKL13
