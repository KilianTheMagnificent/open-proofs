import Mathlib
import OpenProofs.Lib.BorsukImported.Part04

/-!
Proof sources adapted from openai/math, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a, under Apache 2.0.
Individual source links and notices are retained below.

The original files are grouped in dependency order, with a section around each
file to preserve command scope. Local aliases are expanded, conditional lemma
names are updated, and the signed-vertex equivalence has a distinct name.
The sphere rotation homeomorphism is constructed directly.
-/

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases109
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases109.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32435 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → T {1, 2, 8} → Q {3, 4, 6, 9} → False := by
  classical
  intro a39 a42 a302
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27205 h a302 u0_1 a39 a42

theorem c32443 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 7, 8} → T {0, 2, 6} → T {0, 2, 9} → False := by
  classical
  intro a303 a12 a15
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27315 h a303 u0_1 a12 a15

theorem c32446 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 7, 8} → T {1, 2, 9} → T {1, 2, 6} → False := by
  classical
  intro a303 a43 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27347 h a303 u0_1 a40 a43

theorem c32447 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 7, 9} → T {5, 6, 8} → False := by
  classical
  intro a304 a112
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27423 h a304 u0_1 a112

theorem c32457 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 8, 9} → T {5, 6, 7} → False := by
  classical
  intro a305 a111
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27563 h a305 u0_1 a111

theorem c32460 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 8, 9} → T {0, 1, 7} → T {0, 1, 6} → False := by
  classical
  intro a305 a6 a5
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27587 h a305 u0_1 a5 a6

theorem c32464 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → Q {3, 4, 8, 9} → T {1, 2, 6} → False := by
  classical
  intro a39 a305 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27623 h a305 u0_1 a39 a40

theorem c32467 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 7} → T {4, 8, 9} → False := by
  classical
  intro a306 a110
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27703 h a306 u0_1 a110

theorem c32475 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 7} → T {1, 2, 4} → T {1, 2, 9} → False := by
  classical
  intro a306 a38 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27765 h a306 u0_1 a38 a43

theorem c32477 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → T {4, 7, 9} → False := by
  classical
  intro a307 a109
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27843 h a307 u0_1 a109

theorem c32479 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → T {0, 1, 4} → T {0, 1, 9} → False := by
  classical
  intro a307 a3 a8
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27865 h a307 u0_1 a3 a8

theorem c32482 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → T {0, 2, 9} → T {0, 2, 4} → False := by
  classical
  intro a307 a15 a10
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27873 h a307 u0_1 a10 a15

theorem c32483 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → T {0, 2, 9} → T {0, 2, 7} → False := by
  classical
  intro a307 a15 a13
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27875 h a307 u0_1 a13 a15

theorem c32485 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → T {1, 2, 4} → T {1, 2, 9} → False := by
  classical
  intro a307 a38 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27905 h a307 u0_1 a38 a43

theorem c32486 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → T {1, 2, 9} → T {1, 2, 7} → False := by
  classical
  intro a307 a43 a41
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27907 h a307 u0_1 a41 a43

theorem c32487 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 9} → T {4, 7, 8} → False := by
  classical
  intro a308 a108
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27983 h a308 u0_1 a108

theorem c32496 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 9} → T {1, 2, 7} → T {1, 2, 8} → False := by
  classical
  intro a308 a41 a42
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28047 h a308 u0_1 a41 a42

theorem c32497 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 7, 8} → T {4, 6, 9} → False := by
  classical
  intro a309 a107
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28123 h a309 u0_1 a107

theorem c32505 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 7, 8} → T {1, 2, 4} → T {1, 2, 9} → False := by
  classical
  intro a309 a38 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28185 h a309 u0_1 a38 a43

theorem c32506 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 7, 8} → T {1, 2, 9} → T {1, 2, 6} → False := by
  classical
  intro a309 a43 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28187 h a309 u0_1 a40 a43

theorem c32507 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 7, 9} → T {4, 6, 8} → False := by
  classical
  intro a310 a106
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28263 h a310 u0_1 a106

theorem c32516 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 7, 9} → T {1, 2, 8} → T {1, 2, 6} → False := by
  classical
  intro a310 a42 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28327 h a310 u0_1 a40 a42

theorem c32517 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → T {4, 6, 7} → False := by
  classical
  intro a311 a105
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28403 h a311 u0_1 a105

theorem c32518 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 1, 4} → T {0, 1, 6} → Q {3, 5, 8, 9} → False := by
  classical
  intro a3 a5 a311
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28423 h a311 u0_1 a3 a5

theorem c32521 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 2, 4} → T {0, 2, 6} → Q {3, 5, 8, 9} → False := by
  classical
  intro a10 a12 a311
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28431 h a311 u0_1 a10 a12

theorem c32523 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 2, 7} → T {0, 2, 6} → Q {3, 5, 8, 9} → False := by
  classical
  intro a13 a12 a311
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28435 h a311 u0_1 a12 a13

theorem c32524 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → T {1, 2, 4} → T {1, 2, 6} → False := by
  classical
  intro a311 a38 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28463 h a311 u0_1 a38 a40

theorem c32525 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → T {1, 2, 4} → Q {3, 5, 8, 9} → False := by
  classical
  intro a41 a38 a311
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28465 h a311 u0_1 a38 a41

theorem c32526 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → Q {3, 5, 8, 9} → T {1, 2, 6} → False := by
  classical
  intro a41 a311 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28467 h a311 u0_1 a40 a41

theorem c32527 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 7, 8} → T {4, 5, 9} → False := by
  classical
  intro a312 a104
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28543 h a312 u0_1 a104

theorem c32534 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 7, 8} → T {1, 2, 5} → T {1, 2, 4} → False := by
  classical
  intro a312 a39 a38
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28603 h a312 u0_1 a38 a39

theorem c32535 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 7, 8} → T {1, 2, 4} → T {1, 2, 9} → False := by
  classical
  intro a312 a38 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28605 h a312 u0_1 a38 a43

theorem c32536 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 7, 8} → T {1, 2, 5} → T {1, 2, 9} → False := by
  classical
  intro a312 a39 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28607 h a312 u0_1 a39 a43

theorem c32537 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 7, 9} → T {4, 5, 8} → False := by
  classical
  intro a313 a103
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28683 h a313 u0_1 a103

theorem c32546 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → T {1, 2, 8} → Q {3, 6, 7, 9} → False := by
  classical
  intro a39 a42 a313
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28747 h a313 u0_1 a39 a42

theorem c32547 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 8, 9} → T {4, 5, 7} → False := by
  classical
  intro a314 a102
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28823 h a314 u0_1 a102

theorem c32549 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 8, 9} → T {0, 1, 7} → T {0, 1, 4} → False := by
  classical
  intro a314 a6 a3
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28845 h a314 u0_1 a3 a6

theorem c32552 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 8, 9} → T {0, 2, 7} → T {0, 2, 4} → False := by
  classical
  intro a314 a13 a10
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28853 h a314 u0_1 a10 a13

theorem c32556 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 8, 9} → T {1, 2, 7} → T {1, 2, 5} → False := by
  classical
  intro a314 a41 a39
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28887 h a314 u0_1 a39 a41

theorem c32557 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 7, 8, 9} → T {4, 5, 6} → False := by
  classical
  intro a315 a101
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c28963 h a315 u0_1 a101

theorem c32566 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → Q {3, 7, 8, 9} → T {1, 2, 6} → False := by
  classical
  intro a39 a315 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c29027 h a315 u0_1 a39 a40

private theorem c32567 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 9} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 2, 6, 7} → T {0, 6, 7} → T {1, 2, 4} →
      ¬ Q {0, 3, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 6, 7, 9} → False := by
  classical
  intro a43 n143 n164 a31 a38 n179 n189 n202
  have u0_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c31869 h h0 hv a38 a43
  have u1_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c31929 h h0 hv a38 a43
  exact c452 h a31 n143 n164 n179 n189 u0_195 u1_201 n202

private theorem c32568 (h : TenSystem T Q) :
    ¬ T {1, 2, 9} → ¬ T {3, 6, 7} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 5, 7, 8} →
      ¬ Q {0, 2, 5, 8} → ¬ T {4, 6, 7} → T {0, 5, 8} → ¬ Q {0, 5, 6, 8} → False := by
  classical
  intro n43 n95 n141 n198 n162 n105 a29 n196
  have u0_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9648 h hv n43 n105
  have u1_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11048 h hv n43 n95
  have u2_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c31443 h u0_177 n141 a29 hv n162 n198 n196
  exact c436 h u2_200 n141 n162 u0_177 u1_187 n196 n198

theorem c32569 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 6, 7} → ¬ T {3, 6, 7} → T {5, 8, 9} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a31 n95 a116 n49 a304
  have u0_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u1_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u0_109
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u3_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31636 h h0 hv a116
  have u4_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv n49 u3_105
  have u5_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u6_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u5_118
  have u7_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31708 h h0 hv a116 u6_103
  have u8_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u7_114
  have u9_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1348 h a304 hv
  have u10_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u7_114
  have u11_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4717 h hv u9_90 u10_107 u0_109
  have u12_43 : T {1, 2, 9} := by
    by_contra hv
    exact c32568 h hv n95 u11_141 u8_198 u4_162 u3_105 u2_29 u1_196
  have u13_38 : T {1, 2, 4} := by
    by_contra hv
    exact c31530 h h0 hv n95 u11_141 u8_198 u4_162 u2_29 a304
  have u14_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c1413 h hv n95
  have u15_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c31531 h h0 hv a116 n49 a304
  have u16_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31723 h h0 hv u3_105 u5_118
  have u17_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2089 h hv u9_90 u16_117
  have u18_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32397 h h0 hv u16_117
  have u19_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31721 h h0 hv u3_105 u5_118
  have u20_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2509 h hv u9_90 u19_111
  have u21_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c32457 h h0 hv u19_111
  have u22_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u2_29 hv
  have u23_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9224 h hv u22_40 u7_114
  have u24_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c31807 h h0 hv a116
  have u25_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u26_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u27_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2239 h hv u26_99 u6_103
  have u28_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c1758 h hv u5_118
  have u29_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22083 h hv a31 u19_111 u16_117
  have u30_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1349 h a304 u23_174 u25_230 u29_265 u18_299 hv u21_305
  have u31_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1305 h u30_302 hv
  have u32_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1449 h u30_302 hv
  have u33_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2365 h hv u31_87 a116
  have u34_122 : Q {0, 1, 2, 4} := by
    by_contra hv
    exact c31532 h h0 hv u33_125 u27_124 u15_127 u17_123 u20_126
  have u35_100 : ¬ T {3, 8, 9} := by
    intro hv
    exact c2001 h u34_122 u32_97 u26_99 hv
  have u36_94 : ¬ T {3, 5, 9} := by
    intro hv
    exact c1949 h u34_122 hv u16_117
  have u37_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1946 h u34_122 hv u5_118
  have u38_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7910 h hv n49 u36_94 u35_100
  have u39_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c5005 h hv u37_93 u6_103 a116
  exact c32567 h h0 u12_43 u39_143 u38_164 a31 u13_38 u14_179 u24_189 u28_202

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases110
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases110.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32570 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {3, 6, 7} → T {5, 8, 9} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n95 a116 n49 a304
  have u0_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c31529 h h0 hv a116 n49 a304
  have u1_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31636 h h0 hv a116
  have u2_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c32569 h h0 hv n95 a116 n49 a304
  have u3_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25738 h hv u2_31 n95 u1_105
  have u4_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20838 h hv u2_31 n95 u1_105
  have u5_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 a116 hv u0_311 u3_291
  exact c31604 h h0 u5_200 u3_291 u4_256 u0_311

theorem c32571 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 8, 9} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a116 n49 a304
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u1_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u0_29 hv
  have u2_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u3_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv n49 u2_112
  have u4_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u5_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u6_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u7_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u6_118
  have u8_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2239 h hv u5_99 u7_103
  have u9_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u10_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u9_109
  have u11_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1348 h a304 hv
  have u12_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u13_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31636 h h0 hv a116
  have u14_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31708 h h0 hv a116 u7_103
  have u15_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31721 h h0 hv u13_105 u6_118
  have u16_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31723 h h0 hv u13_105 u6_118
  have u17_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv n49 u13_105
  have u18_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u14_114
  have u19_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u14_114
  have u20_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9224 h hv u1_40 u14_114
  have u21_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c32457 h h0 hv u15_111
  have u22_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2509 h hv u11_90 u15_111
  have u23_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32397 h h0 hv u16_117
  have u24_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2089 h hv u11_90 u16_117
  have u25_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4717 h hv u11_90 u19_107 u9_109
  have u26_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c31531 h h0 hv a116 n49 a304
  have u27_95 : T {3, 6, 7} := by
    by_contra hv
    exact c32570 h h0 hv a116 n49 a304
  have u28_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1951 h hv u27_95 a116
  have u29_125 : Q {0, 1, 2, 7} := by
    by_contra hv
    exact c31532 h h0 u28_122 hv u8_124 u26_127 u24_123 u22_126
  have u30_41 : T {1, 2, 7} := by
    by_contra hv
    exact c603 h u29_125 hv
  have u31_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c2365 h u29_125 hv a116
  have u32_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9647 h hv u30_41 u19_107
  have u33_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27159 h hv u0_29 u30_41
  have u34_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c31443 h u32_177 u25_141 u0_29 hv u17_162 u18_198 u10_196
  have u35_265 : Q {2, 3, 4, 9} := by
    by_contra hv
    exact c1349 h a304 u20_174 u4_230 hv u23_299 u33_302 u21_305
  have u36_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c436 h u34_200 u25_141 u17_162 u32_177 hv u10_196 u18_198
  have u37_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c12975 h u34_200 hv u12_88 u27_95
  have u38_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c12977 h u34_200 hv u12_88 u27_95
  have u39_51 : T {1, 4, 6} := by
    by_contra hv
    exact c12982 h u34_200 hv u31_87 u13_105
  have u40_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1042 h u35_265 hv
  have u41_57 : T {1, 5, 8} := by
    by_contra hv
    exact c22076 h u35_265 hv u2_112 u14_114
  have u42_82 : T {2, 6, 9} := by
    by_contra hv
    exact c11052 h u36_187 u37_47 hv
  have u43_61 : T {1, 6, 9} := by
    by_contra hv
    exact c11058 h u36_187 hv u38_68
  have u44_84 : ¬ T {2, 7, 9} := by
    intro hv
    exact c11133 h u36_187 u40_70 u42_82 hv
  have u45_46 : T {1, 3, 6} := by
    by_contra hv
    exact c11076 h u36_187 hv u37_47 n49
  have u46_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c1008 h hv u38_68
  have u47_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7837 h hv u41_57 u11_90
  have u48_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8289 h hv u45_46 u39_51 u43_61
  have u49_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7441 h hv u45_46 u39_51 u43_61
  have u50_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c1248 h hv u44_84
  exact c184 h u29_125 u46_152 u3_157 u49_161 u47_164 u48_167 u50_168

theorem c32572 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 4, 9} → ¬ Q {0, 3, 4, 5} → T {4, 8, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 1, 5, 8} → T {5, 7, 8} → ¬ Q {0, 5, 8, 9} → T {0, 5, 8} → T {4, 7, 9} → False := by
  classical
  intro a265 n170 a110 n178 n162 n141 a114 n200 a29 a109
  have u0_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv a109
  have u1_65 : T {2, 3, 4} := by
    by_contra hv
    exact c975 h a265 hv
  have u2_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1042 h a265 hv
  have u3_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1117 h a265 hv
  have u4_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c21965 h a265 hv a114
  have u5_59 : ¬ T {1, 6, 7} := by
    intro hv
    exact c21975 h a265 a29 hv
  have u6_60 : T {1, 6, 8} := by
    by_contra hv
    exact c22034 h a265 u4_5 u5_59 hv
  have u7_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c31905 h h0 hv u1_65 u2_70
  have u8_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c3011 h hv u3_75 a109 a110
  have u9_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9477 h hv u3_75 a109 a110
  have u10_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9517 h hv u6_60 u3_75
  have u11_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5873 h hv u6_60 a109
  have u12_177 : Q {0, 3, 5, 8} := by
    by_contra hv
    exact c31443 h hv n141 a29 n200 n162 u7_198 u0_196
  exact c254 h u12_177 u8_129 u11_150 n170 u9_175 u10_176 n178

theorem c32573 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 3, 4, 9} → T {6, 7, 8} → T {3, 6, 7} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n174 a117 a95 n49 a304
  have u0_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u2_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u3_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u2_116
  have u4_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u5_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u2_116 hv u4_112
  have u6_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u7_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u2_116
  have u8_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4709 h hv u6_88 u7_105 u0_109
  have u9_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7649 h hv u6_88 u7_105 u0_109
  have u10_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u1_29 hv
  have u11_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u7_105 u0_109
  have u12_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9784 h hv u10_40 u11_108
  have u13_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u5_114
  have u14_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31634 h h0 hv a117
  have u15_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31681 h h0 u14_104 hv u13_107
  have u16_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31750 h h0 a117 hv u5_114
  have u17_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8662 h hv u10_40 u16_120
  have u18_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c32572 h h0 hv u17_170 u15_110 u12_178 u9_162 u8_141 u5_114 u3_200 u1_29 u0_109
  have u19_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u16_120
  have u20_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c1788 h hv u16_120
  have u21_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u7_105 u0_109
  have u22_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31649 h h0 hv u21_102 u14_104
  have u23_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7805 h hv a95 u7_105 a117
  have u24_142 : ¬ Q {0, 1, 5, 9} := by
    intro hv
    exact c4865 h hv a95 u7_105 a117
  have u25_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31629 h h0 u21_102 hv
  have u26_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31732 h h0 hv u25_119 a117
  have u27_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31720 h h0 a117 hv u7_105
  have u28_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32397 h h0 hv a117
  have u29_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u30_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u29_118
  have u31_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2657 h hv a95 u30_103
  have u32_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10626 h hv u10_40 u21_102
  have u33_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 u11_108 hv
  have u34_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c32427 h h0 hv u5_114
  have u35_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2583 h hv u6_88 u7_105 u0_109
  have u36_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2153 h hv u6_88 u7_105 u0_109
  have u37_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1734 h hv u2_116
  have u38_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c735 h hv n49
  have u39_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u40_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c723 h hv n49
  have u41_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u42_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2239 h hv u41_99 u30_103
  have u43_305 : Q {3, 4, 8, 9} := by
    by_contra hv
    exact c1349 h a304 n174 u39_230 u18_265 u28_299 u34_302 hv
  have u44_89 : T {3, 4, 8} := by
    by_contra hv
    exact c1335 h u43_305 hv
  have u45_28 : T {0, 5, 7} := by
    by_contra hv
    exact c27578 h u43_305 hv u10_40
  have u46_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2367 h hv u44_89 u33_113
  have u47_122 : Q {0, 1, 2, 4} := by
    by_contra hv
    exact c31532 h h0 hv u46_125 u42_124 u31_127 u36_123 u35_126
  have u48_38 : T {1, 2, 4} := by
    by_contra hv
    exact c558 h u47_122 hv
  have u49_93 : T {3, 5, 8} := by
    by_contra hv
    exact c2020 h u47_122 hv u4_112 u2_116
  have u50_91 : T {3, 5, 6} := by
    by_contra hv
    exact c2002 h u47_122 hv u27_111 u4_112
  have u51_96 : ¬ T {3, 6, 8} := by
    intro hv
    exact c1971 h u47_122 u50_91 a95 hv
  have u52_92 : ¬ T {3, 5, 7} := by
    intro hv
    exact c1981 h u47_122 hv a95 u41_99
  have u53_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10203 h hv u48_38 u5_114
  have u54_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28841 h hv u45_28 u48_38
  have u55_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8233 h hv u49_93 u30_103 u5_114
  have u56_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5293 h hv u49_93 u30_103 u5_114
  have u57_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c31310 h h0 hv u51_96
  have u58_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c5580 h hv u51_96 u26_106 u4_112
  have u59_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8520 h hv u51_96 u26_106 u4_112
  have u60_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12026 h hv u10_40 u52_92
  have u61_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8652 h hv u52_92 u21_102 u27_111
  have u62_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c5712 h hv u52_92 u21_102 u27_111
  have u63_275 : Q {2, 3, 8, 9} := by
    by_contra hv
    exact c1495 h u43_305 u32_184 u38_240 hv u37_311 u54_314 u19_315
  have u64_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c216 h hv u31_127 u57_159 u23_163 u55_166 u59_168 u61_169
  have u65_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c539 h hv u62_148 u61_169 u32_184 u60_194 u3_200 u20_204
  have u66_138 : ¬ Q {0, 1, 4, 9} := by
    intro hv
    exact c113 h hv u31_127 u40_133 u24_142 u56_145 u58_147 u62_148
  have u67_36 : ¬ T {0, 8, 9} := by
    intro hv
    exact c527 h hv u62_148 u61_169 u32_184 u60_194 u3_200 u65_203 u20_204
  have u68_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c107 h hv u31_127 u40_133 u66_138 u24_142 u56_145 u58_147 u62_148
  have u69_276 : Q {2, 4, 5, 6} := by
    by_contra hv
    exact c31262 h h0 u63_275 hv u22_101
  have u70_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c314 h hv u40_133 u64_154 n174 u12_178 u53_181 u32_184
  have u71_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c31485 h u12_178 hv u70_183 u32_184 u40_133 u64_154 n174
  exact c23556 h u69_276 u68_8 u71_21 u67_36

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases111
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases111.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32574 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 7, 8} → T {3, 6, 7} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a117 a95 n49 a304
  have u0_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u1_116
  have u3_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u2_105 u0_109
  have u4_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31629 h h0 u3_102 hv
  have u5_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u2_105 u0_109
  have u6_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 u5_108 hv
  have u7_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u8_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u1_116 hv u7_112
  have u9_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u8_114
  have u10_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c729 h hv n49
  have u11_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c723 h hv n49
  have u12_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32477 h h0 hv u0_109
  have u13_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31634 h h0 hv a117
  have u14_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31720 h h0 a117 hv u2_105
  have u15_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31750 h h0 a117 hv u8_114
  have u16_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31681 h h0 u13_104 hv u9_107
  have u17_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31649 h h0 hv u3_102 u13_104
  have u18_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c1659 h hv u14_111
  have u19_174 : Q {0, 3, 4, 9} := by
    by_contra hv
    exact c32573 h h0 hv a117 a95 n49 a304
  have u20_26 : T {0, 4, 9} := by
    by_contra hv
    exact c382 h u19_174 hv
  have u21_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c9223 h u19_174 hv a117
  have u22_41 : T {1, 2, 7} := by
    by_contra hv
    exact c9226 h u19_174 hv u7_112
  have u23_42 : T {1, 2, 8} := by
    by_contra hv
    exact c9228 h u19_174 hv u14_111
  have u24_55 : T {1, 5, 6} := by
    by_contra hv
    exact c9318 h u19_174 hv u14_111 u7_112
  have u25_76 : T {2, 5, 6} := by
    by_contra hv
    exact c9320 h u19_174 hv u14_111 u7_112
  have u26_83 : ¬ T {2, 7, 8} := by
    intro hv
    exact c9361 h u19_174 hv u8_114 a117
  have u27_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22215 h hv u20_26 u0_109 u16_110
  have u28_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17315 h hv u20_26 u0_109 u16_110
  have u29_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13791 h hv u20_26 u0_109 u16_110
  have u30_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27440 h a304 hv u21_39
  have u31_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9365 h hv u22_41 u16_110
  have u32_27 : ¬ T {0, 5, 6} := by
    intro hv
    exact c27437 h a304 hv u23_42
  have u33_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c32374 h h0 u22_41 hv u23_42
  have u34_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c32496 h h0 hv u22_41 u23_42
  have u35_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c27435 h a304 hv u24_55
  have u36_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3351 h hv u25_76 u0_109
  have u37_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3297 h hv u25_76 u17_101 u6_113
  have u38_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c2936 h hv u26_83 u9_107
  have u39_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3180 h hv u26_83 u5_108 u15_120
  have u40_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16607 h hv u30_32 a117 u4_119
  have u41_91 : ¬ T {3, 5, 6} := by
    intro hv
    exact c1352 h hv u31_175 u28_231 u27_266 u33_296 u18_306 u12_307 u34_308
  have u42_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17346 h hv u35_14 u9_107
  have u43_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c674 h hv u38_129 u29_206 u40_226 u28_231 u42_232 u10_234
  have u44_128 : Q {0, 1, 3, 4} := by
    by_contra hv
    exact c31533 h h0 u38_129 u36_132 hv u11_133 u37_131 u39_130
  have u45_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c31320 h u28_231 u42_232 u10_234 hv u29_206 u43_233 u40_226
  have u46_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19842 h hv u32_27 u41_91 u7_112
  have u47_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c24742 h hv u32_27 u41_91 u7_112
  have u48_80 : T {2, 6, 7} := by
    by_contra hv
    exact c2790 h u44_128 hv u1_116
  have u49_81 : ¬ T {2, 6, 8} := by
    intro hv
    exact c2811 h u44_128 u25_76 u48_80 hv
  have u50_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c11890 h hv u45_45 u49_81
  exact c31576 h h0 u46_249 u47_284 a304 u50_193

private theorem c32575 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 4, 9} → ¬ T {6, 7, 8} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a174 n117 n49 a304
  have u0_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u1_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31727 h h0 hv n117 u0_112
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u3_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u2_29 hv
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u5_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u6_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u5_116
  have u7_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u6_105 u4_109
  have u8_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10626 h hv u3_40 u7_102
  have u9_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u6_105 u4_109
  have u10_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9784 h hv u3_40 u9_108
  have u11_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c723 h hv n49
  have u12_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u13_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u12_118
  have u14_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u15_21 : T {0, 3, 9} := by
    by_contra hv
    exact c307 h a174 hv
  have u16_39 : T {1, 2, 5} := by
    by_contra hv
    exact c9222 h a174 hv n117
  have u17_41 : T {1, 2, 7} := by
    by_contra hv
    exact c9226 h a174 hv u0_112
  have u18_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11465 h hv u16_39 u14_99
  have u19_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10485 h hv u16_39 u1_106
  have u20_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c32424 h h0 hv u16_39 u17_41
  have u21_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10207 h hv u17_41 u13_103
  have u22_246 : Q {1, 4, 6, 8} := by
    by_contra hv
    exact c31307 h h0 hv u1_106 u20_301 u18_190
  have u23_154 : Q {0, 2, 3, 9} := by
    by_contra hv
    exact c308 h a174 u11_133 hv u10_178 u21_181 u19_183 u8_184
  have u24_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c19413 h u22_246 u15_21 hv u14_99
  exact c1038 h u23_154 u24_70

private theorem c32576 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → T {1, 2, 7} → ¬ T {6, 7, 8} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a39 a41 n117 n49 a304
  have u0_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u1_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u0_118
  have u2_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10207 h hv a41 u1_103
  have u3_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c32575 h h0 hv n117 n49 a304
  have u4_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u5_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31727 h h0 hv n117 u4_112
  have u6_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32507 h h0 hv u5_106
  have u7_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31725 h h0 n117 hv u0_118
  have u8_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c32457 h h0 hv u7_111
  have u9_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u10_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u9_29 hv
  have u11_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u12_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u13_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u12_116
  have u14_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u13_105 u11_109
  have u15_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9784 h hv u10_40 u14_108
  have u16_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u12_116 hv u4_112
  have u17_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23071 h hv u9_29 u1_103 u16_114
  have u18_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c32427 h h0 hv u16_114
  have u19_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1734 h hv u12_116
  have u20_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c731 h hv n49
  have u21_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c729 h hv n49
  have u22_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u23_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c31513 h h0 hv a304
  have u24_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u25_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11465 h hv a39 u24_99
  have u26_32 : ¬ T {0, 6, 8} := by
    intro hv
    exact c27441 h a304 hv a39
  have u27_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c32424 h h0 hv a39 a41
  have u28_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c32556 h h0 hv a41 a39
  have u29_246 : Q {1, 4, 6, 8} := by
    by_contra hv
    exact c31307 h h0 hv u5_106 u27_301 u25_190
  have u30_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22090 h hv u26_32 u4_112 n117
  have u31_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c1452 h hv u2_181 u20_237 u17_272 u18_302 u23_313 u28_314
  have u32_51 : T {1, 4, 6} := by
    by_contra hv
    exact c763 h u29_246 hv
  have u33_299 : Q {3, 4, 5, 9} := by
    by_contra hv
    exact c1349 h a304 u3_174 u22_230 u30_265 hv u18_302 u8_305
  have u34_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22621 h hv u32_51 u13_105 u5_106
  exact c1405 h u33_299 u15_178 u21_234 u34_269 u31_308 u6_310 u19_311

theorem c32577 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → ¬ T {6, 7, 8} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a41 n117 n49 a304
  have u0_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c32575 h h0 hv n117 n49 a304
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u2_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u1_29 hv
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u4_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u5_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u4_116
  have u6_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u5_105 u3_109
  have u7_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 u6_108 hv
  have u8_104 : T {4, 5, 9} := by
    by_contra hv
    exact c31633 h h0 hv n117
  have u9_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c31712 h h0 hv u8_104 u7_113
  have u10_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9084 h hv u2_40 u9_115
  have u11_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u12_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31725 h h0 n117 hv u11_118
  have u13_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c32457 h h0 hv u12_111
  have u14_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u5_105 u3_109
  have u15_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10626 h hv u2_40 u14_102
  have u16_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u17_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u4_116 hv u16_112
  have u18_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c32427 h h0 hv u17_114
  have u19_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u17_114
  have u20_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u21_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7649 h hv u20_88 u5_105 u3_109
  have u22_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4709 h hv u20_88 u5_105 u3_109
  have u23_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u4_116
  have u24_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u25_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u3_109
  have u26_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10067 h hv a41 u8_104
  have u27_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c32576 h h0 hv a41 n117 n49 a304
  have u28_42 : T {1, 2, 8} := by
    by_contra hv
    exact c27488 h a304 u27_39 u2_40 hv
  have u29_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27440 h a304 hv u27_39
  have u30_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10344 h hv u27_39 u19_107
  have u31_27 : ¬ T {0, 5, 6} := by
    intro hv
    exact c27437 h a304 hv u28_42
  have u32_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32406 h h0 hv a41 u28_42
  have u33_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c27481 h a304 hv u1_29 u29_32
  have u34_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c27479 h a304 hv u1_29 u29_32
  have u35_55 : T {1, 5, 6} := by
    by_contra hv
    exact c27540 h a304 u31_27 hv u16_112
  have u36_265 : Q {2, 3, 4, 9} := by
    by_contra hv
    exact c1349 h a304 u0_174 u24_230 hv u32_299 u18_302 u13_305
  have u37_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c200 h hv u33_14
  have u38_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c95 h hv u34_7
  have u39_34 : ¬ T {0, 7, 8} := by
    intro hv
    exact c21981 h u36_265 hv u35_55
  have u40_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c295 h hv u38_132 u37_153 u10_173 u26_180 u30_182 u15_184
  have u41_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c506 h hv u39_34
  exact c31443 h u40_177 u22_141 u1_29 u23_200 u21_162 u41_198 u25_196

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases112
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases112.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32578 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {3, 6, 7} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a95 n49 a304
  have u0_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u2_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u1_116 hv u0_112
  have u3_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u2_114
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u5_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u6_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u1_116
  have u7_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7649 h hv u5_88 u6_105 u4_109
  have u8_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4709 h hv u5_88 u6_105 u4_109
  have u9_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u1_116
  have u10_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u11_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u10_29 hv
  have u12_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c15959 h hv u10_29 u5_88
  have u13_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c725 h hv n49
  have u14_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u15_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u14_118
  have u16_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u4_109
  have u17_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2657 h hv a95 u15_103
  have u18_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c14975 h hv u10_29 a95
  have u19_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c32574 h h0 hv a95 n49 a304
  have u20_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31725 h h0 u19_117 hv u14_118
  have u21_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16501 h hv a95 u6_105 u20_111
  have u22_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32577 h h0 hv u19_117 n49 a304
  have u23_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c615 h hv u22_41
  have u24_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9646 h hv u22_41 u3_107
  have u25_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c640 h hv u17_127 u13_210 u18_215 u12_222 u23_224 u21_225
  have u26_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c31390 h u12_222 hv u21_225 u23_224 u18_215 u13_210 u25_219
  have u27_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31443 h u24_177 u8_141 u10_29 u9_200 u7_162 hv u16_196
  have u28_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11068 h hv u11_40 u22_41 u26_43
  exact c434 h u27_198 u8_141 u7_162 u24_177 u28_187 u16_196 u9_200

private theorem c32579 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 8} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n117 n49 a304
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u1_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32578 h h0 hv n49 a304
  have u2_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1950 h hv u1_95 u0_116
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u4_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u0_116
  have u5_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u4_105 u3_109
  have u6_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c7968 h hv n49 u5_102
  have u7_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u4_105 u3_109
  have u8_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 u7_108 hv
  have u9_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c1608 h hv u7_108
  have u10_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u11_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u0_116 hv u10_112
  have u12_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u11_114
  have u13_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u14_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7649 h hv u13_88 u4_105 u3_109
  have u15_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4709 h hv u13_88 u4_105 u3_109
  have u16_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2583 h hv u13_88 u4_105 u3_109
  have u17_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2153 h hv u13_88 u4_105 u3_109
  have u18_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u0_116
  have u19_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u20_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u19_29 hv
  have u21_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u22_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u23_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u22_118
  have u24_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2239 h hv u21_99 u23_103
  have u25_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u3_109
  have u26_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1348 h a304 hv
  have u27_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c1743 h hv n117
  have u28_104 : T {4, 5, 9} := by
    by_contra hv
    exact c31633 h h0 hv n117
  have u29_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31725 h h0 n117 hv u22_118
  have u30_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32577 h h0 hv n117 n49 a304
  have u31_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c31712 h h0 hv u28_104 u8_113
  have u32_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5137 h hv u26_90 u28_104 u3_109
  have u33_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c31857 h h0 hv u29_111
  have u34_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c603 h hv u30_41
  have u35_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9646 h hv u30_41 u12_107
  have u36_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9084 h hv u20_40 u31_115
  have u37_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c31532 h h0 u2_122 u34_125 u24_124 hv u17_123 u16_126
  have u38_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31443 h u35_177 u15_141 u19_29 u18_200 u14_162 hv u25_196
  have u39_43 : T {1, 2, 9} := by
    by_contra hv
    exact c633 h u37_127 hv
  have u40_92 : ¬ T {3, 5, 7} := by
    intro hv
    exact c2747 h u37_127 hv u29_111 u11_114
  have u41_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c2645 h u37_127 hv u11_114
  have u42_91 : T {3, 5, 6} := by
    by_contra hv
    exact c2678 h u37_127 u41_87 hv u1_95
  have u43_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c434 h u38_198 u15_141 u14_162 u35_177 hv u25_196 u18_200
  have u44_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c31899 h h0 u38_198 hv u39_43
  have u45_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13284 h hv u44_38 u40_92
  have u46_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4141 h hv u42_91 u29_111 u8_113
  have u47_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7081 h hv u42_91 u29_111 u8_113
  have u48_190 : Q {0, 4, 6, 8} := by
    by_contra hv
    exact c370 h u43_187 u46_137 u47_158 u36_173 hv u9_192 u33_194
  have u49_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10062 h hv u44_38 u31_115
  exact c475 h u48_190 u32_144 u6_165 u49_180 u25_196 u27_201 u45_203

private theorem c32580 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 2, 7} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n41 n49 a304
  have u0_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u2_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u3_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u2_116
  have u4_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u5_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u2_116 hv u4_112
  have u6_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u7_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u2_116
  have u8_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4709 h hv u6_88 u7_105 u0_109
  have u9_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7649 h hv u6_88 u7_105 u0_109
  have u10_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u1_29 hv
  have u11_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u7_105 u0_109
  have u12_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9784 h hv u10_40 u11_108
  have u13_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u5_114
  have u14_117 : T {6, 7, 8} := by
    by_contra hv
    exact c32579 h h0 hv n49 a304
  have u15_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31634 h h0 hv u14_117
  have u16_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31681 h h0 u15_104 hv u13_107
  have u17_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31750 h h0 u14_117 hv u5_114
  have u18_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8662 h hv u10_40 u17_120
  have u19_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c32572 h h0 hv u18_170 u16_110 u12_178 u9_162 u8_141 u5_114 u3_200 u1_29 u0_109
  have u20_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32397 h h0 hv u14_117
  have u21_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32578 h h0 hv n49 a304
  have u22_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1950 h hv u21_95 u2_116
  have u23_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c32427 h h0 hv u5_114
  have u24_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2583 h hv u6_88 u7_105 u0_109
  have u25_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2153 h hv u6_88 u7_105 u0_109
  have u26_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u27_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u28_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u29_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u28_118
  have u30_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2239 h hv u27_99 u29_103
  have u31_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c603 h hv n41
  have u32_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9226 h hv n41 u4_112
  have u33_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c31532 h h0 u22_122 u31_125 u30_124 hv u25_123 u24_126
  have u34_305 : Q {3, 4, 8, 9} := by
    by_contra hv
    exact c1349 h a304 u32_174 u26_230 u19_265 u20_299 u23_302 hv
  have u35_86 : ¬ T {3, 4, 5} := by
    intro hv
    exact c2643 h u33_127 hv u14_117
  have u36_39 : T {1, 2, 5} := by
    by_contra hv
    exact c27628 h u34_305 hv u10_40 n41
  have u37_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1288 h hv u35_86
  have u38_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c27581 h u34_305 hv u36_39
  exact c31528 h h0 u38_31 u37_298 u21_95 n49 u28_118

private theorem c32581 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 9} → T {1, 2, 7} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 1, 5, 8} → T {4, 6, 7} → ¬ Q {0, 5, 8, 9} → T {0, 5, 8} → ¬ Q {0, 5, 6, 8} → False := by
  classical
  intro a43 a41 n162 n141 a105 n200 a29 n196
  have u0_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c31790 h h0 hv a41 a43
  have u1_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9649 h hv a43 a105
  have u2_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c434 h hv n141 n162 u1_177 u0_187 n196 n200
  exact c31443 h u1_177 n141 a29 n200 n162 u2_198 n196

theorem c32582 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n49 a304
  have u0_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u1_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u2_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u1_118
  have u3_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2239 h hv u0_99 u2_103
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u5_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u4_109
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32447 h h0 a304 hv
  have u7_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u8_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u9_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u8_29 hv
  have u10_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32571 h h0 hv n49 a304
  have u11_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u10_116
  have u12_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv u10_116
  have u13_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u10_116 hv u6_112
  have u14_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2153 h hv u7_88 u12_105 u4_109
  have u15_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2583 h hv u7_88 u12_105 u4_109
  have u16_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4709 h hv u7_88 u12_105 u4_109
  have u17_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u12_105 u4_109
  have u18_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u12_105 u4_109
  have u19_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7649 h hv u7_88 u12_105 u4_109
  have u20_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u13_114
  have u21_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c1608 h hv u17_108
  have u22_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 u17_108 hv
  have u23_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31629 h h0 u18_102 hv
  have u24_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32578 h h0 hv n49 a304
  have u25_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1950 h hv u24_95 u10_116
  have u26_117 : T {6, 7, 8} := by
    by_contra hv
    exact c32579 h h0 hv n49 a304
  have u27_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31634 h h0 hv u26_117
  have u28_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31720 h h0 u26_117 hv u12_105
  have u29_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31732 h h0 hv u23_119 u26_117
  have u30_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31681 h h0 u27_104 hv u20_107
  have u31_115 : T {5, 7, 9} := by
    by_contra hv
    exact c31715 h h0 u27_104 hv u10_116
  have u32_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c6988 h hv n49 u28_111
  have u33_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4164 h hv u24_95 u28_111 u1_118
  have u34_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c1578 h hv u29_106
  have u35_41 : T {1, 2, 7} := by
    by_contra hv
    exact c32580 h h0 hv n49 a304
  have u36_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9087 h hv u35_41 u22_113
  have u37_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c32581 h h0 hv u35_41 u19_162 u16_141 u12_105 u11_200 u8_29 u5_196
  have u38_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c633 h hv u37_43
  have u39_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11048 h hv u37_43 u24_95
  have u40_125 : Q {0, 1, 2, 7} := by
    by_contra hv
    exact c31532 h h0 u25_122 hv u3_124 u38_127 u14_123 u15_126
  have u41_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c376 h hv u33_137 u32_158 u36_173 u39_187 u34_190 u21_192
  have u42_89 : ¬ T {3, 4, 8} := by
    intro hv
    exact c2441 h u40_125 hv u2_103 u30_110
  have u43_25 : ¬ T {0, 4, 8} := by
    intro hv
    exact c31431 h u36_173 u33_137 u39_187 u41_194 u21_192 hv u32_158
  have u44_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c12726 h hv u9_40 u42_89
  have u45_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c28278 h hv u43_25 u9_40
  have u46_290 : ¬ Q {2, 5, 7, 9} := by
    intro hv
    exact c25590 h hv u43_25 u42_89 u29_106
  exact c31335 h h0 u31_115 u45_310 u46_290 u44_199

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases113
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases113.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32583 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 7, 9} → False := by
  classical
  intro a304
  have u0_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u1_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u2_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u1_118
  have u3_49 : T {1, 3, 9} := by
    by_contra hv
    exact c32582 h h0 hv a304
  have u4_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 u3_49 hv
  have u5_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u4_210 hv
  have u6_183 : Q {0, 3, 7, 9} := by
    by_contra hv
    exact c31524 h h0 u4_210 hv a304
  have u7_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11153 h hv u3_49 u5_70 u0_99
  have u8_19 : T {0, 3, 7} := by
    by_contra hv
    exact c285 h u6_183 hv
  have u9_21 : T {0, 3, 9} := by
    by_contra hv
    exact c313 h u6_183 hv
  have u10_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c32193 h h0 hv u8_19 u9_21
  have u11_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c31993 h h0 u8_19 u9_21 hv
  exact c31421 h h0 u11_243 u2_103 u7_187 u10_278

theorem c32584 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → ¬ Q {0, 5, 8, 9} → False := by
  classical
  intro n31 n95 n105 n200
  have u0_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u1_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25738 h hv n31 n95 n105
  have u2_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20838 h hv n31 n95 n105
  have u3_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u0_116 n200 hv u1_291
  exact c31607 h h0 u1_291 n200 u2_256 u3_311

theorem c32585 (h : TenSystem T Q) :
    ¬ Q {0, 5, 7, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 1, 5, 8} → T {0, 5, 8} → ¬ Q {0, 5, 8, 9} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → False := by
  classical
  intro n198 n162 n141 a29 n200 n187 n196
  have u0_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c428 h hv n141 n162 n187 n196 n198 n200
  exact c31443 h u0_177 n141 a29 n200 n162 n198 n196

theorem c32586 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → T {1, 3, 9} → False := by
  classical
  intro a198 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u0_210 hv
  have u2_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u3_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31897 h h0 a198 hv
  have u4_54 : ¬ T {1, 4, 9} := by
    intro hv
    exact c12635 h a198 u2_43 a49 hv
  have u5_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c12691 h a198 a49 u1_70 hv
  exact c12710 h a198 u4_54 u5_90 u3_107

private theorem c32587 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 1, 5, 8} → ¬ Q {3, 4, 6, 7} → ¬ T {4, 6, 7} → T {0, 5, 8} → ¬ Q {0, 5, 8, 9} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 4, 5, 6} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → T {1, 2, 7} → ¬ Q {0, 5, 7, 8} → False := by
  classical
  intro n141 n300 n105 a29 n200 n301 n296 n187 n196 a41 n198
  have u0_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u1_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8805 h hv a41 u0_116
  have u2_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27159 h hv a29 a41
  have u3_162 : Q {0, 2, 5, 8} := by
    by_contra hv
    exact c32585 h n198 hv n141 a29 n200 n187 n196
  have u4_78 : T {2, 5, 8} := by
    by_contra hv
    exact c1158 h u3_162 hv
  have u5_177 : Q {0, 3, 5, 8} := by
    by_contra hv
    exact c426 h u3_162 n141 hv n187 n196 n198 n200
  have u6_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16745 h hv a29 u4_78 u0_116
  have u7_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c9647 h u5_177 a41 hv
  have u8_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c1298 h hv u1_171 u6_227 n296 n300 n301 u2_302
  have u9_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c1292 h hv u1_171 u6_227 u8_262 n296 n300 n301 u2_302
  exact c7640 h u3_162 u9_87 n105 u7_107

theorem c32588 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 5, 8} → ¬ Q {0, 5, 8, 9} → T {1, 2, 7} → T {1, 3, 9} → False := by
  classical
  intro a29 n200 a41 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u2_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c32426 h h0 hv a41 u1_43
  have u3_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c32375 h h0 a41 hv u1_43
  have u4_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c31790 h h0 hv a41 u1_43
  have u5_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31880 h h0 a41 u1_43 hv
  have u6_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c32586 h h0 hv a49
  have u7_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c14275 h u0_210 a29 hv
  have u8_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26877 h hv a29 u1_43
  have u9_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27159 h hv a29 a41
  have u10_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u7_105 hv
  have u11_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8805 h hv a41 u10_116
  have u12_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c32587 h h0 hv u8_300 u7_105 a29 n200 u2_301 u3_296 u4_187 u5_196 a41 u6_198
  have u13_4 : T {0, 1, 5} := by
    by_contra hv
    exact c58 h u12_141 hv
  have u14_7 : T {0, 1, 8} := by
    by_contra hv
    exact c99 h u12_141 hv
  have u15_57 : T {1, 5, 8} := by
    by_contra hv
    exact c843 h u12_141 hv
  have u16_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c32229 h h0 hv u14_7 u13_4
  have u17_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21645 h hv a29 u15_57 u10_116
  have u18_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c1296 h hv u11_171 u17_262 u3_296 u8_300 u2_301 u9_302
  have u19_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c1292 h hv u11_171 u18_227 u17_262 u3_296 u8_300 u2_301 u9_302
  have u20_72 : T {2, 4, 6} := by
    by_contra hv
    exact c4694 h u12_141 hv u19_87 u7_105
  have u21_107 : T {4, 6, 9} := by
    by_contra hv
    exact c4700 h u12_141 u19_87 u7_105 hv
  have u22_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c4611 h u12_141 u20_72 hv
  have u23_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9647 h hv a41 u21_107
  have u24_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c4607 h u12_141 hv u21_107
  have u25_95 : T {3, 6, 7} := by
    by_contra hv
    exact c4682 h u12_141 u24_68 hv u22_99
  have u26_162 : Q {0, 2, 5, 8} := by
    by_contra hv
    exact c424 h u12_141 hv u23_177 u4_187 u5_196 u6_198 n200
  have u27_54 : ¬ T {1, 4, 9} := by
    intro hv
    exact c7555 h u26_162 hv u25_95
  have u28_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c806 h hv u27_54
  have u29_191 : Q {0, 4, 6, 9} := by
    by_contra hv
    exact c31459 h h0 u16_282 hv u28_247 u21_107
  exact c31563 h h0 u29_191 u16_282 u28_247 u9_302

private theorem c32589 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 9} → ¬ T {0, 5, 8} → T {1, 2, 7} → Q {1, 2, 3, 9} → False := by
  classical
  intro a107 n29 a41 a210
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c14274 h a210 n29 hv
  have u1_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32517 h h0 hv u0_105
  have u2_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u0_105 hv
  have u3_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c427 h hv n29
  have u4_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u5_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32486 h h0 hv u4_43 a41
  have u6_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32396 h h0 a41 hv u4_43
  have u7_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31640 h h0 a107 hv
  have u8_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32497 h h0 hv a107
  have u9_23 : T {0, 4, 6} := by
    by_contra hv
    exact c14264 h a210 hv u7_114
  have u10_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14374 h a210 n29 hv u7_114
  have u11_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22479 h hv u9_23 u0_105 a107
  have u12_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17579 h hv u9_23 u0_105 a107
  have u13_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c14267 h a210 hv u10_112
  have u14_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv u3_177 u12_233 u11_268 u6_298 u5_307 u8_309 u1_311
  have u15_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv u13_24
  have u16_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24182 h hv n29 u14_93 u2_116
  have u17_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19282 h hv n29 u14_93 u2_116
  exact c31281 h h0 u16_280 u17_245 u0_105 u15_189

theorem c32590 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {3, 5, 8} → ¬ Q {0, 4, 6, 7} → T {4, 6, 7} → ¬ T {0, 5, 8} → False := by
  classical
  intro n93 n189 a105 n29
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 a105 hv
  have u1_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24182 h hv n29 n93 u0_116
  have u2_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19282 h hv n29 n93 u0_116
  exact c31281 h h0 u1_280 u2_245 a105 n189

theorem c32591 (h : TenSystem T Q) :
    ¬ Q {2, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → T {3, 5, 8} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 4, 5, 8} → False := by
  classical
  intro n268 n233 a93 n311 n177 n307 n298
  have u0_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1394 h hv n177 n233 n268 n298 n307 n311
  exact c1382 h a93 n177 n233 n268 n298 n307 u0_309 n311

theorem c32592 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 5, 8} → ¬ T {0, 4, 6} → T {1, 2, 7} → Q {1, 2, 3, 9} → False := by
  classical
  intro a268 n23 a41 a210
  have u0_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u1_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c32426 h h0 hv a41 u0_43
  have u2_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c32375 h h0 a41 hv u0_43
  have u3_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c31769 h h0 a41 hv u0_43
  have u4_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c31820 h h0 a41 hv u0_43
  have u5_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h a210 hv
  have u6_66 : T {2, 3, 5} := by
    by_contra hv
    exact c988 h a268 hv
  have u7_69 : T {2, 3, 8} := by
    by_contra hv
    exact c1029 h a268 hv
  have u8_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c32025 h h0 hv u6_66 u5_70
  have u9_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c31976 h h0 hv u7_69 u5_70
  have u10_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31307 h h0 u8_246 hv u1_301 u4_190
  have u11_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c31538 h h0 hv u3_185 u2_296 u9_241
  have u12_101 : T {4, 5, 6} := by
    by_contra hv
    exact c14332 h a210 n23 hv u10_106
  exact c31261 h h0 u3_185 u9_241 u12_101 u11_276

theorem c32593 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 5, 8} → T {1, 2, 7} → T {1, 3, 9} → False := by
  classical
  intro n29 a41 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u2_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32486 h h0 hv u1_43 a41
  have u3_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32396 h h0 a41 hv u1_43
  have u4_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c427 h hv n29
  have u5_105 : T {4, 6, 7} := by
    by_contra hv
    exact c14274 h u0_210 n29 hv
  have u6_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32517 h h0 hv u5_105
  have u7_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c32589 h h0 hv n29 a41 u0_210
  have u8_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c1597 h hv u7_107
  have u9_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 u7_107 hv
  have u10_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6709 h hv a49 u9_114
  have u11_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c14265 h u0_210 hv u9_114
  have u12_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c341 h hv u11_23
  have u13_93 : T {3, 5, 8} := by
    by_contra hv
    exact c32590 h h0 hv u12_189 u5_105 n29
  have u14_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c32592 h h0 hv u11_23 a41 u0_210
  have u15_233 : Q {1, 3, 5, 8} := by
    by_contra hv
    exact c32591 h u14_268 hv u13_93 u6_311 u4_177 u2_307 u3_298
  have u16_45 : T {1, 3, 5} := by
    by_contra hv
    exact c673 h u15_233 hv
  have u17_48 : T {1, 3, 8} := by
    by_contra hv
    exact c714 h u15_233 hv
  have u18_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c1386 h u15_233 u4_177 u14_268 u3_298 u2_307 hv u6_311
  have u19_72 : T {2, 4, 6} := by
    by_contra hv
    exact c17576 h u15_233 u11_23 hv u7_107
  have u20_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c32215 h h0 u16_45 hv a49
  have u21_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c32225 h h0 hv u16_45 a49
  have u22_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c32176 h h0 hv u17_48 a49
  have u23_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c32505 h h0 u18_309 hv u1_43
  have u24_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c564 h hv u23_38
  have u25_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c1073 h hv u10_156 u24_212 u22_276 u20_280 u21_281 u8_282
  exact c31226 h u21_281 u8_282 u10_156 u19_72 u22_276 u24_212 u25_262

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases114
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases114.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32594 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 5, 8} → T {1, 2, 7} → T {1, 3, 9} → False := by
  classical
  intro a233 a41 a49
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32593 h h0 hv a41 a49
  have u1_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32588 h h0 u0_29 hv a41 a49
  have u2_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c31919 h h0 u1_200 a41 hv
  have u3_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c564 h hv u2_38
  have u4_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c12869 h u1_200 a41 hv
  have u5_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c1297 h hv u4_87
  have u6_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u7_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c14275 h u6_210 u0_29 hv
  have u8_72 : T {2, 4, 6} := by
    by_contra hv
    exact c12984 h u1_200 hv u4_87 u7_105
  have u9_45 : T {1, 3, 5} := by
    by_contra hv
    exact c673 h a233 hv
  have u10_48 : T {1, 3, 8} := by
    by_contra hv
    exact c714 h a233 hv
  have u11_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c32225 h h0 hv u9_45 a49
  have u12_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6727 h hv u9_45 u10_48 a49
  have u13_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c32235 h h0 hv u9_45 u10_48
  have u14_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c32176 h h0 hv u10_48 a49
  exact c31226 h u11_281 u13_282 u12_156 u8_72 u14_276 u3_212 u5_262

theorem c32595 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 6} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → T {1, 2, 7} → T {1, 3, 9} → False := by
  classical
  intro n101 n311 n177 a41 a49
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c32594 h h0 hv a41 a49
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32593 h h0 hv a41 a49
  have u3_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u4_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c14275 h u3_210 u2_29 hv
  have u5_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32588 h h0 u2_29 hv a41 a49
  have u6_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c12869 h u5_200 a41 hv
  have u7_72 : T {2, 4, 6} := by
    by_contra hv
    exact c12984 h u5_200 hv u6_87 u4_105
  have u8_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18339 h hv u2_29 u7_72
  have u9_51 : T {1, 4, 6} := by
    by_contra hv
    exact c12982 h u5_200 hv u6_87 u4_105
  have u10_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c23239 h hv u2_29 u9_51
  have u11_30 : T {0, 5, 9} := by
    by_contra hv
    exact c450 h u5_200 hv
  have u12_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u3_210 hv
  have u13_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32486 h h0 hv u12_43 a41
  have u14_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c32426 h h0 hv a41 u12_43
  have u15_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32396 h h0 a41 hv u12_43
  have u16_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c31820 h h0 a41 hv u12_43
  have u17_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u3_210 hv
  have u18_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31655 h h0 n101 hv u4_105
  have u19_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31657 h h0 n101 hv u4_105
  have u20_23 : T {0, 4, 6} := by
    by_contra hv
    exact c14330 h u3_210 hv n101 u4_105
  have u21_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32507 h h0 hv u18_106
  have u22_246 : Q {1, 4, 6, 8} := by
    by_contra hv
    exact c31307 h h0 hv u18_106 u14_301 u16_190
  have u23_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10585 h hv u9_51 u7_72 u18_106
  have u24_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22477 h hv u20_23 u9_51 u19_107
  have u25_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c29087 h hv u20_23 u9_51 u7_72
  have u26_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c1484 h hv u23_183 u8_239 u10_274 u0_304 u21_310 u25_315
  have u27_281 : Q {2, 4, 6, 8} := by
    by_contra hv
    exact c31560 h h0 u22_246 u16_190 hv u14_301
  have u28_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c32025 h h0 u22_246 hv u17_70
  have u29_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32591 h u24_268 u1_233 hv n311 n177 u13_307 u15_298
  have u30_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c31288 h u21_310 u23_183 u25_315 u10_274 u26_313 hv u8_239
  have u31_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c32225 h h0 u27_281 hv a49
  have u32_4 : T {0, 1, 5} := by
    by_contra hv
    exact c24204 h u27_281 hv u30_99
  have u33_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c24241 h u27_281 u32_4 hv u11_30
  have u34_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11696 h hv u31_45 u28_66 u29_93
  have u35_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c19536 h hv u33_17 u28_66 u29_93
  have u36_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24436 h hv u33_17 u31_45 u29_93
  exact c31459 h h0 u36_282 u34_191 u35_247 u19_107

theorem c32596 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 4, 5, 6} → T {4, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {0, 4, 5, 6} → False := by
  classical
  intro n276 a101 n296 n185
  have u0_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c31537 h h0 hv n276 n296 n185
  exact c31261 h h0 n185 u0_241 a101 n276

theorem c32597 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 1, 2, 9} → T {1, 2, 7} → T {1, 3, 9} → False := by
  classical
  intro n311 n177 n127 a41 a49
  have u0_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c32594 h h0 hv a41 a49
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32593 h h0 hv a41 a49
  have u2_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32588 h h0 u1_29 hv a41 a49
  have u3_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c31919 h h0 u2_200 a41 hv
  have u4_95 : T {3, 6, 7} := by
    by_contra hv
    exact c12864 h u2_200 u3_38 hv
  have u5_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u6_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c14275 h u5_210 u1_29 hv
  have u7_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c12869 h u2_200 a41 hv
  have u8_72 : T {2, 4, 6} := by
    by_contra hv
    exact c12984 h u2_200 hv u7_87 u6_105
  have u9_51 : T {1, 4, 6} := by
    by_contra hv
    exact c12982 h u2_200 hv u7_87 u6_105
  have u10_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c31920 h h0 u2_200 hv a41
  have u11_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u5_210 hv
  have u12_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32486 h h0 hv u11_43 a41
  have u13_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c32375 h h0 a41 hv u11_43
  have u14_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32396 h h0 a41 hv u11_43
  have u15_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c31769 h h0 a41 hv u11_43
  have u16_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u5_210 hv
  have u17_101 : T {4, 5, 6} := by
    by_contra hv
    exact c32595 h h0 hv n311 n177 a41 a49
  have u18_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31628 h h0 u17_101 hv
  have u19_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c31957 h h0 hv u17_101
  have u20_34 : ¬ T {0, 7, 8} := by
    intro hv
    exact c14281 h u5_210 hv u17_101
  have u21_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10583 h hv u9_51 u8_72 u17_101
  have u22_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31269 h h0 u15_185 hv u18_120
  have u23_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c5591 h hv u22_71 u4_95
  have u24_276 : Q {2, 4, 5, 6} := by
    by_contra hv
    exact c32596 h h0 hv u17_101 u13_296 u15_185
  have u25_76 : T {2, 5, 6} := by
    by_contra hv
    exact c1134 h u24_276 hv
  have u26_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31538 h h0 u24_276 u15_185 u13_296 hv
  have u27_62 : T {1, 7, 8} := by
    by_contra hv
    exact c23620 h u24_276 u20_34 hv u18_120
  have u28_48 : ¬ T {1, 3, 8} := by
    intro hv
    exact c32176 h h0 u24_276 hv a49
  have u29_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c23515 h u24_276 hv u27_62
  have u30_98 : T {3, 7, 8} := by
    by_contra hv
    exact c23622 h u24_276 u20_34 hv u18_120
  have u31_138 : ¬ Q {0, 1, 4, 9} := by
    intro hv
    exact c4191 h hv u25_76 u30_98
  have u32_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h u26_241 hv
  have u33_55 : T {1, 5, 6} := by
    by_contra hv
    exact c819 h u26_241 hv
  have u34_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c31976 h h0 u26_241 hv u16_70
  have u35_83 : T {2, 7, 8} := by
    by_contra hv
    exact c18614 h u26_241 u29_21 hv
  have u36_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9801 h hv u27_62 u8_72
  have u37_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6441 h hv u27_62 u17_101
  have u38_188 : ¬ Q {0, 4, 5, 9} := by
    intro hv
    exact c11315 h hv u27_62 u35_83 u30_98
  have u39_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7688 h hv u28_48 u6_105
  have u40_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c303 h hv u29_21
  have u41_142 : ¬ Q {0, 1, 5, 9} := by
    intro hv
    exact c4751 h hv u8_72 u30_98
  have u42_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5171 h hv u22_71 u30_98
  have u43_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8531 h hv u32_50 u4_95
  have u44_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8111 h hv u32_50 u30_98
  have u45_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7131 h hv u33_55 u30_98
  have u46_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c1029 h hv u34_69
  have u47_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12575 h hv u27_62 u35_83 u30_98
  have u48_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c224 h hv n127 u37_154 u45_159 u39_163 u44_166 u43_169
  have u49_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c119 h hv n127 u40_133 u31_138 u41_142 u42_145 u23_148
  have u50_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32591 h u46_268 u0_233 hv n311 n177 u12_307 u14_298
  have u51_199 : Q {0, 5, 7, 9} := by
    by_contra hv
    exact c451 h u2_200 u41_142 u39_163 u36_178 u38_188 u47_197 hv
  have u52_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c11886 h hv u10_40 u50_93
  have u53_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13144 h hv u3_38 u50_93
  exact c522 h u51_199 u49_147 u48_168 u21_183 u52_193 u53_202 u19_204

theorem c32598 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {1, 2, 3, 7} → ¬ T {1, 2, 6} → ¬ T {1, 2, 4} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → T {1, 2, 7} → Q {1, 2, 3, 9} → False := by
  classical
  intro a311 n127 n208 n40 n38 n87 n105 a41 a210
  have u0_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c600 h hv n40
  have u1_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c596 h hv n40
  have u2_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c570 h hv n38
  have u3_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c566 h hv n38
  have u4_24 : T {0, 4, 7} := by
    by_contra hv
    exact c28418 h a311 hv n40
  have u5_31 : T {0, 6, 7} := by
    by_contra hv
    exact c28420 h a311 hv n38
  have u6_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c28417 h a311 hv a41
  have u7_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c28459 h a311 hv u4_24 u5_31
  have u8_114 : T {5, 7, 8} := by
    by_contra hv
    exact c14264 h a210 u6_23 hv
  have u9_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16464 h hv u6_23 n87 n105
  have u10_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15614 h hv u6_23 n87 n105
  have u11_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c78 h hv u7_6
  have u12_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u8_114
  have u13_224 : Q {1, 2, 7, 9} := by
    by_contra hv
    exact c636 h a210 n127 u2_215 u10_219 u0_222 hv u9_225
  have u14_223 : ¬ Q {1, 2, 7, 8} := by
    intro hv
    exact c16184 h hv u6_23 n87 u12_107
  have u15_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c15336 h hv u6_23 n87 u12_107
  exact c616 h u13_224 u11_125 n208 u3_213 u15_217 u1_220 u14_223

theorem c32599 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 5, 8} → ¬ T {1, 2, 6} → False := by
  classical
  intro a177 n40
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_17 : T {0, 3, 5} := by
    by_contra hv
    exact c253 h a177 hv
  have u2_20 : T {0, 3, 8} := by
    by_contra hv
    exact c294 h a177 hv
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c9644 h a177 n40 hv
  have u4_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c32252 h h0 hv u1_17 u2_20
  have u5_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c32052 h h0 u1_17 u2_20 hv
  have u6_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c31573 h h0 hv u4_284 u5_249 u0_304
  exact c31572 h h0 u5_249 u6_193 u3_109 u0_304 u4_284

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases115
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases115.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32600 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → T {1, 2, 7} → T {1, 3, 9} → False := by
  classical
  intro n311 a41 a49
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32593 h h0 hv a41 a49
  have u1_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32588 h h0 u0_29 hv a41 a49
  have u2_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c31920 h h0 u1_200 hv a41
  have u3_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32599 h h0 hv u2_40
  have u4_88 : T {3, 4, 7} := by
    by_contra hv
    exact c12866 h u1_200 u2_40 hv
  have u5_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c31919 h h0 u1_200 a41 hv
  have u6_95 : T {3, 6, 7} := by
    by_contra hv
    exact c12864 h u1_200 u5_38 hv
  have u7_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u8_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u7_210 hv
  have u9_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c32375 h h0 a41 hv u8_43
  have u10_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c31769 h h0 a41 hv u8_43
  have u11_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c32597 h h0 n311 u3_177 hv a41 a49
  have u12_101 : T {4, 5, 6} := by
    by_contra hv
    exact c32595 h h0 hv n311 u3_177 a41 a49
  have u13_98 : ¬ T {3, 7, 8} := by
    intro hv
    exact c2691 h u11_127 u4_88 u6_95 hv
  have u14_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31628 h h0 u12_101 hv
  have u15_34 : ¬ T {0, 7, 8} := by
    intro hv
    exact c14281 h u7_210 hv u12_101
  have u16_276 : Q {2, 4, 5, 6} := by
    by_contra hv
    exact c32596 h h0 hv u12_101 u9_296 u10_185
  exact c23622 h u16_276 u15_34 u13_98 u14_120

theorem c32601 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → T {1, 3, 9} → False := by
  classical
  intro a41 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u2_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32396 h h0 a41 hv u1_43
  have u3_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32486 h h0 hv u1_43 a41
  have u4_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32593 h h0 hv a41 a49
  have u5_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c14275 h u0_210 u4_29 hv
  have u6_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32588 h h0 u4_29 hv a41 a49
  have u7_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c12869 h u6_200 a41 hv
  have u8_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c31919 h h0 u6_200 a41 hv
  have u9_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c31920 h h0 u6_200 hv a41
  have u10_51 : T {1, 4, 6} := by
    by_contra hv
    exact c12982 h u6_200 hv u7_87 u5_105
  have u11_72 : T {2, 4, 6} := by
    by_contra hv
    exact c12984 h u6_200 hv u7_87 u5_105
  have u12_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c12877 h u6_200 u10_51 hv
  have u13_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c1010 h hv u12_68
  have u14_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c32594 h h0 hv a41 a49
  have u15_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32599 h h0 hv u9_40
  have u16_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32600 h h0 hv a41 a49
  have u17_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c28417 h u16_311 hv a41
  have u18_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c32598 h h0 u16_311 hv u13_208 u9_40 u8_38 u7_87 u5_105 a41 u0_210
  have u19_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c32592 h h0 hv u17_23 a41 u0_210
  have u20_8 : T {0, 1, 9} := by
    by_contra hv
    exact c108 h u18_127 hv
  have u21_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c1396 h u16_311 u15_177 u14_233 u19_268 u2_298 u3_307 hv
  exact c28129 h u21_309 u20_8 u11_72

private theorem c32602 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → Q {0, 1, 2, 9} → ¬ Q {3, 5, 7, 8} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 4, 7, 8} → Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → T {1, 2, 9} → False := by
  classical
  intro a200 a127 n309 n157 n136 n186 n192 a311 n177 a43
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_15 : T {0, 2, 9} := by
    by_contra hv
    exact c213 h a127 hv
  have u2_8 : T {0, 1, 9} := by
    by_contra hv
    exact c108 h a127 hv
  have u3_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1734 h a311 hv
  have u4_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32407 h h0 hv u3_116
  have u5_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h a311 hv
  have u6_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11329 h hv a43 u5_93
  have u7_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32517 h h0 a311 hv
  have u8_30 : T {0, 5, 9} := by
    by_contra hv
    exact c450 h a200 hv
  have u9_36 : T {0, 8, 9} := by
    by_contra hv
    exact c536 h a200 hv
  have u10_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c27335 h hv u2_8 u1_15 u8_30
  have u11_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21737 h hv u2_8 u8_30 u9_36
  have u12_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16837 h hv u1_15 u8_30 u9_36
  have u13_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c26497 h hv u2_8 u1_15 u9_36
  have u14_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c1309 h hv u12_228 u11_263 u13_297 u4_300 u10_303 u0_304
  have u15_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c1307 h hv u14_172 u12_228 u11_263 u13_297 u4_300 u10_303 u0_304
  have u16_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c361 h hv n136 n157 u14_172 n186 u6_189 n192
  have u17_112 : T {5, 6, 8} := by
    by_contra hv
    exact c2646 h a127 u15_88 hv
  have u18_40 : T {1, 2, 6} := by
    by_contra hv
    exact c12866 h a200 hv u15_88
  have u19_52 : T {1, 4, 7} := by
    by_contra hv
    exact c12990 h a200 hv u15_88 u7_105
  have u20_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c347 h hv n136 n157 u14_172 n186 u6_189 n192 u16_193
  have u21_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u17_112
  have u22_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32395 h h0 hv a43 u18_40
  have u23_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27855 h hv u1_15 u19_52
  have u24_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22486 h hv u20_24 u7_105 u21_109
  have u25_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17586 h hv u20_24 u7_105 u21_109
  exact c1396 h a311 n177 u25_233 u24_268 u22_298 u23_307 n309

private theorem c32603 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 6} → T {0, 1, 9} → ¬ Q {3, 5, 7, 8} → Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → Q {1, 2, 3, 9} → False := by
  classical
  intro a40 a8 n309 a311 n177 a210
  have u0_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32517 h h0 a311 hv
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u2_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32395 h h0 hv u1_43 a40
  have u3_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c28419 h a311 hv a40
  have u4_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h a210 u3_24 hv
  have u5_73 : T {2, 4, 7} := by
    by_contra hv
    exact c28530 h a311 u3_24 hv u0_105
  have u6_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u4_112
  have u7_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27849 h hv a8 u5_73
  have u8_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17586 h hv u3_24 u0_105 u6_109
  have u9_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22486 h hv u3_24 u0_105 u6_109
  exact c1396 h a311 n177 u8_233 u9_268 u2_298 u7_307 n309

theorem c32604 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 1, 2, 9} → Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro a127 a311 n177 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u2_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u3_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28416 h a311 hv u2_41
  have u4_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28137 h hv u3_23 u1_43
  have u5_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32517 h h0 a311 hv
  have u6_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h u0_210 hv u5_105
  have u7_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1734 h a311 hv
  have u8_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32407 h h0 hv u7_116
  have u9_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1410 h a311 hv
  have u10_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1496 h a311 hv
  have u11_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6929 h hv a49 u9_94 u10_100
  have u12_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u0_210 hv
  have u13_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c3989 h hv u12_70 u9_94 u10_100
  have u14_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c11013 h hv a49 u12_70 u10_100
  have u15_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c11851 h hv a49 u12_70 u9_94
  have u16_8 : T {0, 1, 9} := by
    by_contra hv
    exact c108 h a127 hv
  have u17_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32602 h h0 hv a127 u4_309 u11_157 u13_136 u14_186 u15_192 a311 n177 u1_43
  have u18_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32603 h h0 hv u16_8 u4_309 a311 n177 u0_210
  have u19_24 : T {0, 4, 7} := by
    by_contra hv
    exact c28418 h a311 hv u18_40
  have u20_38 : T {1, 2, 4} := by
    by_contra hv
    exact c28468 h a311 hv u18_40 u2_41
  have u21_25 : ¬ T {0, 4, 8} := by
    intro hv
    exact c14289 h u0_210 u3_23 u19_24 hv
  have u22_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c14283 h u0_210 hv u3_23 u19_24
  have u23_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28445 h a311 hv u3_23 u19_24
  have u24_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c28443 h a311 hv u3_23 u19_24
  have u25_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28701 h hv u6_29 u20_38
  have u26_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9923 h hv u20_38 u7_116
  have u27_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c28421 h a311 hv u20_38
  have u28_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c32475 h h0 hv u20_38 u1_43
  have u29_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c32535 h h0 hv u20_38 u1_43
  have u30_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22690 h hv u24_3 u22_22 u21_25
  have u31_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17790 h hv u23_10 u22_22 u21_25
  have u32_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c1412 h hv u26_179 u31_235 u30_270 u8_300 u28_306 u29_312 u25_313
  exact c32584 h h0 u27_31 u32_95 u5_105 u17_200

theorem c32605 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 2, 6} → ¬ Q {0, 1, 2, 9} → Q {3, 5, 8, 9} → T {1, 3, 9} → False := by
  classical
  intro n40 n127 a311 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32517 h h0 a311 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h u0_210 hv u1_105
  have u3_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1734 h a311 hv
  have u4_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32407 h h0 hv u3_116
  have u5_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u6_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28416 h a311 hv u5_41
  have u7_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h a311 hv
  have u8_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c603 h hv u5_41
  have u9_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u10_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c588 h hv n40
  have u11_24 : T {0, 4, 7} := by
    by_contra hv
    exact c28418 h a311 hv n40
  have u12_38 : T {1, 2, 4} := by
    by_contra hv
    exact c28468 h a311 hv n40 u5_41
  have u13_25 : ¬ T {0, 4, 8} := by
    intro hv
    exact c14289 h u0_210 u6_23 u11_24 hv
  have u14_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c14283 h u0_210 hv u6_23 u11_24
  have u15_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28445 h a311 hv u6_23 u11_24
  have u16_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c28443 h a311 hv u6_23 u11_24
  have u17_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28701 h hv u2_29 u12_38
  have u18_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9923 h hv u12_38 u3_116
  have u19_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13145 h hv u12_38 u7_93
  have u20_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c32475 h h0 hv u12_38 u9_43
  have u21_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c32535 h h0 hv u12_38 u9_43
  have u22_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22690 h hv u16_3 u14_22 u13_25
  have u23_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c138 h hv u15_10
  have u24_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17790 h hv u15_10 u14_22 u13_25
  have u25_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c21022 h hv u15_10 u14_22 u13_25
  have u26_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c1412 h hv u18_179 u24_235 u22_270 u4_300 u20_306 u21_312 u17_313
  have u27_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31500 h h0 u25_258 u17_313 hv u19_202
  have u28_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2620 h hv u26_95 u1_105 u27_118
  have u29_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2176 h hv u26_95 u1_105 u27_118
  exact c31532 h h0 u23_122 u8_125 u10_124 n127 u29_123 u28_126

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases116
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases116.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32606 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro a311 n177 a49
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u2_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c603 h hv u1_41
  have u3_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u4_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u3_210 hv
  have u5_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1410 h a311 hv
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1734 h a311 hv
  have u7_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32517 h h0 a311 hv
  have u8_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32407 h h0 hv u6_116
  have u9_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h u3_210 hv u7_105
  have u10_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c32604 h h0 hv a311 n177 a49
  have u11_40 : T {1, 2, 6} := by
    by_contra hv
    exact c32605 h h0 hv u10_127 a311 a49
  have u12_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c32446 h h0 hv u4_43 u11_40
  have u13_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c32385 h h0 hv u4_43 u11_40
  have u14_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c28419 h a311 hv u11_40
  have u15_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8945 h hv u11_40 u6_116
  have u16_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c32524 h h0 a311 hv u11_40
  have u17_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h u3_210 u14_24 hv
  have u18_108 : T {4, 7, 8} := by
    by_contra hv
    exact c14342 h u3_210 u14_24 u7_105 hv
  have u19_102 : T {4, 5, 7} := by
    by_contra hv
    exact c14338 h u3_210 u14_24 hv u7_105
  have u20_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c558 h hv u16_38
  have u21_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21787 h hv u9_29 u17_112 u6_116
  have u22_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16887 h hv u9_29 u17_112 u6_116
  have u23_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u18_108 hv
  have u24_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2235 h hv u5_94 u18_108
  have u25_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31630 h h0 u19_102 hv
  have u26_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c1307 h hv u15_172 u22_228 u21_263 u13_297 u8_300 u12_303 u0_304
  have u27_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2506 h hv u26_88 u23_113
  have u28_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2084 h hv u26_88 u25_119
  exact c31532 h h0 u20_122 u2_125 u24_124 u10_127 u28_123 u27_126

private theorem c32607 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 7} → ¬ T {4, 6, 7} → T {1, 2, 6} → ¬ Q {3, 5, 8, 9} → Q {1, 2, 3, 9} → False := by
  classical
  intro n24 n105 a40 n311 a210
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u2_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8945 h hv a40 u1_116
  have u3_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h a210 hv n105
  have u4_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u5_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u6_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c32385 h h0 hv u5_43 a40
  have u7_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c32446 h h0 hv u5_43 a40
  have u8_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h a210 n24 hv
  have u9_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21787 h hv u3_29 u8_112 u1_116
  have u10_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16887 h hv u3_29 u8_112 u1_116
  have u11_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c1307 h hv u2_172 u10_228 u9_263 u6_297 u4_300 u7_303 u0_304
  have u12_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20830 h hv n24 u11_88 n105
  have u13_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25730 h hv n24 u11_88 n105
  have u14_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u1_116 hv n311 u13_291
  exact c31604 h h0 u14_200 u13_291 u12_256 n311

private theorem c32608 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {0, 4, 6, 9} → T {1, 4, 7} → ¬ Q {0, 4, 6, 7} → Q {1, 2, 3, 9} → False := by
  classical
  intro a291 n202 n191 a52 n189 a210
  have u0_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h a210 hv
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u2_79 : T {2, 5, 9} := by
    by_contra hv
    exact c1185 h a291 hv
  have u3_85 : T {2, 8, 9} := by
    by_contra hv
    exact c1271 h a291 hv
  have u4_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c25613 h a291 hv a52
  have u5_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13089 h hv u1_43 u0_70 u2_79
  have u6_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11547 h hv u1_43 u0_70 u2_79
  have u7_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c3817 h hv u0_70 u2_79 u3_85
  have u8_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8889 h hv u1_43 u2_79 u3_85
  have u9_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10849 h hv u1_43 u0_70 u3_85
  have u10_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12249 h hv u1_43 u0_70 u3_85
  have u11_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c10011 h hv u1_43 u2_79 u3_85
  have u12_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4939 h hv u0_70 u2_79 u3_85
  have u13_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c336 h hv u7_135 u8_171 u9_185 n189 u6_190 n191
  have u14_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c456 h hv u12_143 u11_179 n189 u10_195 u5_201 n202
  have u15_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c31487 h u8_171 u9_185 n189 u7_135 u13_156 hv n191
  have u16_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c452 h hv u12_143 u14_164 u11_179 n189 u10_195 u5_201 n202
  exact c25652 h a291 u4_18 u15_23 u16_31

private theorem c32609 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → T {1, 2, 6} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro a200 n88 n105 a40 n177 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u2_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32607 h h0 hv n105 a40 u1_311 u0_210
  have u3_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c14267 h u0_210 u2_24 hv
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u3_112
  have u5_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u6_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27857 h hv u2_24 u5_43
  have u7_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c1563 h hv n105
  have u8_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32395 h h0 hv u5_43 a40
  have u9_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u10_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c31918 h h0 a200 a40 hv
  have u11_52 : T {1, 4, 7} := by
    by_contra hv
    exact c12990 h a200 hv n88 n105
  have u12_73 : T {2, 4, 7} := by
    by_contra hv
    exact c12992 h a200 hv n88 n105
  have u13_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22485 h hv u2_24 u11_52 u4_109
  have u14_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17585 h hv u2_24 u12_73 u4_109
  have u15_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32591 h u13_268 u14_233 hv u1_311 n177 u6_307 u8_298
  have u16_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11606 h hv u9_41 u15_93
  have u17_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13144 h hv u10_38 u15_93
  have u18_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c32608 h hv u17_202 u16_191 u11_52 u7_189 u0_210
  have u19_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c31604 h h0 a200 u18_291 hv u1_311
  have u20_58 : T {1, 5, 9} := by
    by_contra hv
    exact c870 h u19_256 hv
  have u21_64 : T {1, 8, 9} := by
    by_contra hv
    exact c956 h u19_256 hv
  have u22_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c20713 h u19_256 hv u12_73
  have u23_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7879 h hv a49 u20_58 u21_64
  have u24_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6757 h hv a49 u20_58 u21_64
  have u25_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9979 h hv u5_43 u20_58 u21_64
  have u26_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13057 h hv u5_43 a49 u20_58
  have u27_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11515 h hv u5_43 a49 u20_58
  have u28_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12217 h hv u5_43 a49 u21_64
  have u29_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8857 h hv u5_43 u20_58 u21_64
  have u30_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10817 h hv u5_43 a49 u21_64
  have u31_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c334 h hv u24_156 u29_171 u30_185 u7_189 u27_190 u16_191
  have u32_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c31487 h u29_171 u30_185 u7_189 u31_135 u24_156 hv u16_191
  have u33_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c454 h hv u23_164 u25_179 u7_189 u28_195 u26_201 u17_202
  have u34_31 : T {0, 6, 7} := by
    by_contra hv
    exact c20752 h u19_256 u22_18 u32_23 hv
  exact c452 h u34_31 u33_143 u23_164 u25_179 u7_189 u28_195 u26_201 u17_202

private theorem c32610 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 8, 9} → ¬ T {4, 6, 7} → T {1, 2, 6} → ¬ Q {3, 5, 8, 9} → T {1, 3, 9} → False := by
  classical
  intro n200 n105 a40 n311 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32607 h h0 hv n105 a40 n311 u0_210
  have u2_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u3_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8945 h hv a40 u2_116
  have u4_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c1563 h hv n105
  have u5_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u6_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c31840 h h0 hv u5_43 a40
  have u7_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c31779 h h0 hv u5_43 a40
  have u8_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u0_210 hv
  have u9_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u2_116 n200 n311 hv
  have u10_79 : T {2, 5, 9} := by
    by_contra hv
    exact c1185 h u9_291 hv
  have u11_85 : T {2, 8, 9} := by
    by_contra hv
    exact c1271 h u9_291 hv
  have u12_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c31606 h h0 u9_291 hv n200 n311
  have u13_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c3957 h hv u8_70 u10_79 u11_85
  have u14_58 : T {1, 5, 9} := by
    by_contra hv
    exact c870 h u12_256 hv
  have u15_64 : T {1, 8, 9} := by
    by_contra hv
    exact c956 h u12_256 hv
  have u16_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6897 h hv a49 u14_58 u15_64
  have u17_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c361 h hv u13_136 u16_157 u3_172 u7_186 u4_189 u6_192
  exact c347 h u1_24 u13_136 u16_157 u3_172 u7_186 u4_189 u6_192 u17_193

theorem c32611 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 7} → T {1, 2, 6} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro n105 a40 n177 a49
  have u0_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u1_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32610 h h0 hv n105 a40 u0_311 a49
  have u2_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c12867 h u1_200 a40 hv
  exact c32609 h h0 u1_200 u2_88 n105 a40 n177 a49

private theorem c32612 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 4, 7} → T {3, 5, 8} → T {4, 6, 7} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → Q {1, 2, 3, 9} → False := by
  classical
  intro a24 a93 a105 n309 n298 n311 n177 a210
  have u0_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u1_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c14267 h a210 a24 hv
  have u2_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27857 h hv a24 u0_43
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u1_112
  have u4_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22487 h hv a24 a105 u3_109
  have u5_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17587 h hv a24 a105 u3_109
  exact c1382 h a93 n177 u5_233 u4_268 n298 u2_307 n309 n311

theorem c32615 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 4, 7} → T {4, 6, 7} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → Q {1, 2, 3, 9} → False := by
  classical
  intro a24 a105 n309 n298 n311 n177 a210
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c14275 h a210 hv a105
  have u2_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c14267 h a210 a24 hv
  have u3_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32612 h h0 a24 hv a105 n309 n298 n311 n177 a210
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u2_112
  have u5_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c24750 h hv u1_29 u3_93 u2_112
  have u6_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19850 h hv u1_29 u3_93 u2_112
  have u7_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c31573 h h0 hv u5_284 u6_249 u0_304
  exact c31572 h h0 u6_249 u7_193 u4_109 u0_304 u5_284

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases117
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases117.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32616 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {0, 4, 6, 7} → T {4, 6, 7} → False := by
  classical
  intro n280 n300 n189 a105
  have u0_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 n280 hv a105 n189
  exact c31556 h h0 u0_245 n300 n280 n189

private theorem c32617 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 4, 6, 7} → T {1, 2, 6} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro n300 a40 n177 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32611 h h0 hv a40 n177 a49
  have u2_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c14275 h u0_210 hv u1_105
  have u3_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u4_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u5_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32395 h h0 hv u4_43 a40
  have u6_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32506 h h0 hv u4_43 a40
  have u7_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c32615 h h0 hv u1_105 u6_309 u5_298 u3_311 n177 u0_210
  have u8_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv u7_24
  have u9_93 : T {3, 5, 8} := by
    by_contra hv
    exact c32590 h h0 hv u8_189 u1_105 u2_29
  have u10_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u0_210 hv
  have u11_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 hv n300 u8_189 u1_105
  have u12_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u11_280 hv u8_189 n300
  have u13_48 : ¬ T {1, 3, 8} := by
    intro hv
    exact c32216 h h0 u11_280 hv a49
  have u14_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c32016 h h0 hv u12_245 u10_70
  have u15_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c714 h hv u13_48
  have u16_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c1029 h hv u14_69
  have u17_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1392 h hv n177 u15_233 u16_268 u5_298 u6_309 u3_311
  exact c32591 h u16_268 u15_233 u9_93 u3_311 n177 u17_307 u5_298

private theorem c32618 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 8, 9} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 2, 3, 6} → T {5, 6, 8} → ¬ T {5, 8, 9} → T {1, 2, 6} → ¬ Q {0, 1, 2, 9} → T {1, 3, 9} → False := by
  classical
  intro n222 n219 n216 n225 n221 n207 a112 n116 a40 n127 a49
  have u0_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u1_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c615 h hv u0_41
  have u2_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c611 h hv u0_41
  have u3_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u4_215 : Q {1, 2, 4, 9} := by
    by_contra hv
    exact c636 h u3_210 n127 hv n219 n222 u1_224 n225
  have u5_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c14967 h u4_215 hv a112
  have u6_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c14544 h hv u5_19 n116
  have u7_124 : Q {0, 1, 2, 6} := by
    by_contra hv
    exact c31365 h n222 u2_220 n207 hv n221 u6_212 a40
  exact c589 h u7_124 n207 u6_212 n216 u2_220 n221 n222

private theorem c32620 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 3, 7} → Q {1, 2, 6, 9} → Q {3, 4, 6, 7} → T {5, 6, 8} → ¬ T {0, 4, 7} → ¬ Q {3, 4, 6, 9} → ¬ Q {0, 3, 4, 6} → ¬ T {0, 5, 8} → ¬ T {5, 8, 9} → T {1, 2, 9} → False := by
  classical
  intro n19 a222 a300 a112 n24 n302 n171 n29 n116 a43
  have u0_103 : T {4, 5, 8} := by
    by_contra hv
    exact c15946 h a222 n19 hv
  have u1_34 : T {0, 7, 8} := by
    by_contra hv
    exact c15988 h a222 n19 n24 hv
  have u2_28 : T {0, 5, 7} := by
    by_contra hv
    exact c15986 h a222 n19 n24 hv
  have u3_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31704 h h0 a112 u0_103 hv
  have u4_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26317 h hv u1_34 a43
  have u5_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27017 h hv u2_28 a43
  have u6_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16746 h hv n29 u3_114 n116
  have u7_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21646 h hv n29 u3_114 n116
  exact c1302 h a300 n171 u6_227 u7_262 u4_296 u5_301 n302

theorem c32621 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 6} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro a40 n127 n177 a49
  have u0_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u1_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u2_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u3_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u2_210 hv
  have u4_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32395 h h0 hv u3_43 a40
  have u5_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32506 h h0 hv u3_43 a40
  have u6_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32611 h h0 hv a40 n177 a49
  have u7_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u6_105 hv
  have u8_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c14275 h u2_210 hv u6_105
  have u9_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8804 h hv u1_41 u7_116
  have u10_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27158 h hv u8_29 u1_41
  have u11_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c32615 h h0 hv u6_105 u5_309 u4_298 u0_311 n177 u2_210
  have u12_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv u11_24
  have u13_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h u2_210 u11_24 hv
  have u14_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13844 h hv u11_24 u7_116
  have u15_93 : T {3, 5, 8} := by
    by_contra hv
    exact c32590 h h0 hv u12_189 u6_105 u8_29
  have u16_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c32617 h h0 hv a40 n177 a49
  have u17_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c32416 h h0 hv u16_300 u3_43
  have u18_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c32415 h h0 hv u16_300 u3_43
  have u19_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c626 h hv u17_42
  have u20_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c630 h hv u17_42
  have u21_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c579 h hv u18_39
  have u22_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c585 h hv u18_39
  have u23_222 : Q {1, 2, 6, 9} := by
    by_contra hv
    exact c32618 h h0 hv u22_219 u21_216 u20_225 u19_221 u14_207 u13_112 u7_116 a40 n127 a49
  have u24_19 : T {0, 3, 7} := by
    by_contra hv
    exact c32620 h h0 hv u23_222 u16_300 u13_112 u11_24 u10_302 u9_171 u8_29 u7_116 u3_43
  have u25_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c15947 h u23_222 u24_19 hv
  have u26_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 u25_103 hv
  have u27_31 : T {0, 6, 7} := by
    by_contra hv
    exact c14276 h u2_210 hv u25_103
  have u28_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17603 h hv u27_31 u6_105 u26_118
  have u29_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22503 h hv u27_31 u6_105 u26_118
  have u30_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1392 h hv n177 u28_233 u29_268 u4_298 u5_309 u0_311
  exact c32591 h u29_268 u28_233 u15_93 u0_311 n177 u30_307 u4_298

theorem c32622 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 8, 9} → T {0, 3, 7} → ¬ T {0, 4, 7} → T {4, 6, 7} → ¬ Q {1, 2, 5, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 2, 9} → T {1, 3, 9} → False := by
  classical
  intro a225 a19 n24 a105 n216 n124 n127 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h u0_210 n24 hv
  have u2_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u1_112
  have u3_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c14275 h u0_210 hv a105
  have u4_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u5_93 : T {3, 5, 8} := by
    by_contra hv
    exact c32590 h h0 hv u4_189 a105 u3_29
  have u6_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c431 h hv u3_29
  have u7_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 a105 hv
  have u8_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u9_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c603 h hv u8_41
  have u10_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u0_210 hv
  have u11_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u12_42 : T {1, 2, 8} := by
    by_contra hv
    exact c630 h a225 hv
  have u13_64 : T {1, 8, 9} := by
    by_contra hv
    exact c950 h a225 hv
  have u14_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c16365 h a225 hv a105
  have u15_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c16369 h a225 a19 hv
  have u16_91 : T {3, 5, 6} := by
    by_contra hv
    exact c16374 h a225 n24 hv
  have u17_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32416 h h0 u12_42 hv u11_43
  have u18_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31627 h h0 u15_101 hv
  have u19_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1943 h hv u16_91 u18_120
  have u20_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 hv u17_300 u4_189 a105
  have u21_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u20_280 hv u4_189 u17_300
  have u22_48 : ¬ T {1, 3, 8} := by
    intro hv
    exact c32216 h h0 u20_280 hv a49
  have u23_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c32215 h h0 hv u20_280 a49
  have u24_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24180 h u20_280 u3_29 hv u7_116
  have u25_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c24075 h u20_280 hv u24_57
  have u26_58 : ¬ T {1, 5, 9} := by
    intro hv
    exact c24153 h u20_280 a49 hv u13_64
  have u27_94 : T {3, 5, 9} := by
    by_contra hv
    exact c24156 h u20_280 u14_17 u23_45 hv
  have u28_20 : T {0, 3, 8} := by
    by_contra hv
    exact c24096 h u20_280 u14_17 hv u25_21
  have u29_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c32016 h h0 hv u21_245 u10_70
  have u30_78 : T {2, 5, 8} := by
    by_contra hv
    exact c19280 h u21_245 u3_29 hv u7_116
  have u31_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c25196 h hv n24 u22_48
  have u32_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c7266 h hv u22_48 u2_109
  have u33_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24353 h hv a19 u24_57
  have u34_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c866 h hv u26_58
  have u35_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2515 h hv u27_94 a105
  have u36_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c32033 h h0 u28_20 a19 hv
  have u37_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c4326 h hv u29_69 u2_109
  have u38_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11727 h hv u24_57 u30_78 u5_93
  have u39_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31459 h h0 u33_282 u38_191 u36_247 hv
  have u40_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31377 h h0 u1_112 u32_160 u6_196 u37_139 u0_210 hv u34_253 u31_288 n216 u18_120
  have u41_123 : Q {0, 1, 2, 5} := by
    by_contra hv
    exact c31532 h h0 u19_122 u9_125 n124 n127 hv u35_126
  have u42_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31685 h h0 hv u2_109 u39_107
  have u43_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31737 h h0 hv u40_113 u39_107
  exact c2221 h u41_123 u42_110 u43_119 u18_120

theorem c32623 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 5, 9} → ¬ T {0, 4, 7} → T {4, 6, 7} → T {1, 3, 9} → False := by
  classical
  intro a219 n24 a105 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h u0_210 n24 hv
  have u2_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u1_112
  have u3_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u4_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c14275 h u0_210 hv a105
  have u5_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c431 h hv u4_29
  have u6_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 a105 hv
  have u7_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u0_210 hv
  have u8_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u9_39 : T {1, 2, 5} := by
    by_contra hv
    exact c585 h a219 hv
  have u10_58 : T {1, 5, 9} := by
    by_contra hv
    exact c860 h a219 hv
  have u11_96 : T {3, 6, 8} := by
    by_contra hv
    exact c15532 h a219 n24 hv
  have u12_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c15529 h a219 hv a105
  have u13_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c31819 h h0 u9_39 hv u8_43
  have u14_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c32536 h h0 hv u9_39 u8_43
  have u15_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c31930 h h0 hv u9_39 u8_43
  have u16_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c32425 h h0 hv u9_39 u8_43
  have u17_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32415 h h0 u9_39 hv u8_43
  have u18_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c296 h hv u12_20
  have u19_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 hv u17_300 u3_189 a105
  have u20_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u19_280 hv u3_189 u17_300
  have u21_48 : ¬ T {1, 3, 8} := by
    intro hv
    exact c32216 h h0 u19_280 hv a49
  have u22_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c32215 h h0 hv u19_280 a49
  have u23_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24180 h u19_280 u4_29 hv u6_116
  have u24_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c24153 h u19_280 a49 u10_58 hv
  have u25_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c24135 h u19_280 hv u23_57 u10_58
  have u26_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c32015 h h0 hv u20_245 u7_70
  have u27_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c716 h hv u21_48
  have u28_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c7964 h hv u22_45 u2_109
  have u29_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26038 h hv n24 u22_45
  have u30_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c958 h hv u24_64
  have u31_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22804 h hv u25_4 u2_109
  have u32_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5024 h hv u26_66 u2_109
  have u33_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c481 h hv u32_144 u28_165 u18_180 u13_190 u5_196 u15_201
  have u34_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c31621 h h0 hv u30_259 u33_203 u29_294
  have u35_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c31327 h u34_314 u18_180 u14_312 u11_96 u31_271 hv u27_236
  exact c1437 h u35_307 u18_180 u27_236 u31_271 u16_301 u14_312 u34_314

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases118
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases118.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32624 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 4, 9} → ¬ T {0, 4, 7} → T {4, 6, 7} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → Q {1, 2, 3, 9} → False := by
  classical
  intro a215 n24 a105 n311 n177 a210
  have u0_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c14275 h a210 hv a105
  have u1_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u2_93 : T {3, 5, 8} := by
    by_contra hv
    exact c32590 h h0 hv u1_189 a105 u0_29
  have u3_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h a210 n24 hv
  have u4_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u5_38 : T {1, 2, 4} := by
    by_contra hv
    exact c570 h a215 hv
  have u6_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c15077 h a215 u2_93 u3_112 hv
  have u7_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32485 h h0 hv u5_38 u4_43
  have u8_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32505 h h0 hv u5_38 u4_43
  have u9_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u6_114
  have u10_23 : T {0, 4, 6} := by
    by_contra hv
    exact c14264 h a210 hv u6_114
  have u11_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22479 h hv u10_23 a105 u9_107
  have u12_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17579 h hv u10_23 a105 u9_107
  have u13_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c32591 h u11_268 u12_233 u2_93 n311 n177 u7_307 hv
  exact c1390 h u13_298 n177 u12_233 u11_268 u7_307 u8_309 n311

private theorem c32625 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 7} → T {4, 6, 7} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro n24 a105 n127 n177 a49
  have u0_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32621 h h0 hv n127 n177 a49
  have u1_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c600 h hv u0_40
  have u2_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c594 h hv u0_40
  have u3_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c588 h hv u0_40
  have u4_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u5_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u6_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c615 h hv u5_41
  have u7_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c32586 h h0 hv a49
  have u8_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u9_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c32623 h h0 hv n24 a105 a49
  have u10_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c32624 h h0 hv n24 a105 u4_311 n177 u8_210
  have u11_225 : Q {1, 2, 8, 9} := by
    by_contra hv
    exact c636 h u8_210 n127 u10_215 u9_219 u1_222 u6_224 hv
  have u12_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c16365 h u11_225 hv a105
  have u13_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c32622 h h0 u11_225 hv n24 a105 u2_216 u3_124 n127 a49
  have u14_101 : T {4, 5, 6} := by
    by_contra hv
    exact c16368 h u11_225 u13_19 hv
  have u15_16 : T {0, 3, 4} := by
    by_contra hv
    exact c16384 h u11_225 hv u12_17 u13_19
  have u16_18 : T {0, 3, 6} := by
    by_contra hv
    exact c16388 h u11_225 u12_17 hv u13_19
  have u17_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c14331 h u8_210 hv u14_101 a105
  have u18_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c32301 h h0 u15_16 u16_18 hv
  have u19_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c32101 h h0 u15_16 hv u16_18
  have u20_114 : T {5, 7, 8} := by
    by_contra hv
    exact c14264 h u8_210 u17_23 hv
  have u21_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c31599 h h0 hv u19_254 u18_289 u7_198
  exact c31595 h h0 u19_254 u18_289 u21_309 u7_198 u20_114

theorem c32626 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 7} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro a105 n127 n177 a49
  have u0_304 : ¬ Q {3, 4, 7, 9} := c32583 h h0
  have u1_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32621 h h0 hv n127 n177 a49
  have u2_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u3_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u4_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u3_210 hv
  have u5_116 : ¬ T {5, 8, 9} := c31636 h h0 a105
  have u6_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c14275 h u3_210 hv a105
  have u7_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8944 h hv u1_40 u5_116
  have u8_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32625 h h0 hv a105 n127 n177 a49
  have u9_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c14267 h u3_210 u8_24 hv
  have u10_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27857 h hv u8_24 u4_43
  have u11_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c14343 h u3_210 u8_24 a105 hv
  have u12_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c14339 h u3_210 u8_24 hv a105
  have u13_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u9_112
  have u14_103 : T {4, 5, 8} := by
    by_contra hv
    exact c14370 h u3_210 u6_29 hv u9_112
  have u15_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21786 h hv u6_29 u9_112 u5_116
  have u16_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16886 h hv u6_29 u9_112 u5_116
  have u17_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c1614 h hv u11_108
  have u18_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c1524 h hv u12_102
  have u19_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22487 h hv u8_24 a105 u13_109
  have u20_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17587 h hv u8_24 a105 u13_109
  have u21_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c14277 h u3_210 hv u14_103
  have u22_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1317 h hv u7_172 u16_228 u15_263 u18_297 u17_303 u0_304
  have u23_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c459 h hv u21_31
  have u24_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 hv u22_300 u23_189 a105
  have u25_93 : T {3, 5, 8} := by
    by_contra hv
    exact c32590 h h0 hv u23_189 a105 u6_29
  have u26_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u24_280 hv u23_189 u22_300
  have u27_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24180 h u24_280 u6_29 hv u5_116
  have u28_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c32591 h u19_268 u20_233 u25_93 u2_311 n177 u10_307 hv
  have u29_78 : T {2, 5, 8} := by
    by_contra hv
    exact c19280 h u26_245 u6_29 hv u5_116
  have u30_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c12007 h hv u27_57 u29_78 u25_93
  have u31_35 : T {0, 7, 9} := by
    by_contra hv
    exact c26600 h u28_298 hv u1_40
  have u32_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u30_193 u13_109 hv u0_304
  have u33_63 : T {1, 7, 9} := by
    by_contra hv
    exact c939 h u32_249 hv
  have u34_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c31574 h h0 u32_249 hv u30_193 u0_304
  have u35_84 : ¬ T {2, 7, 9} := by
    intro hv
    exact c26715 h u28_298 u31_35 u33_63 hv
  exact c1254 h u34_284 u35_84

theorem c32627 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ T {4, 6, 7} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → Q {1, 2, 3, 9} → False := by
  classical
  intro a298 n307 n105 n311 n177 a210
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h a210 hv n105
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u2_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1539 h a298 hv
  have u3_118 : ¬ T {6, 7, 9} := c32387 h h0 a298
  have u4_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c26597 h a298 hv u1_43
  have u5_114 : ¬ T {5, 7, 8} := c14373 h a210 u0_29 u2_103
  have u6_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17602 h hv u4_31 n105 u3_118
  have u7_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22502 h hv u4_31 n105 u3_118
  have u8_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1704 h hv u5_114
  exact c1390 h a298 n177 u6_233 u7_268 n307 u8_309 n311

theorem c32628 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 5, 8} → T {3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ T {4, 6, 7} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → T {1, 2, 9} → False := by
  classical
  intro n233 a93 n298 n307 n105 n311 n177 a43
  have u0_268 : Q {2, 3, 5, 8} := by
    by_contra hv
    exact c32591 h hv n233 a93 n311 n177 n307 n298
  have u1_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c1388 h u0_268 n177 n233 n298 n307 hv n311
  have u2_8 : T {0, 1, 9} := by
    by_contra hv
    exact c22388 h u0_268 hv n105
  have u3_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c32497 h h0 u1_309 hv
  have u4_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c28137 h u1_309 hv a43
  have u5_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28242 h u1_309 u4_23 hv u3_107
  exact c28129 h u1_309 u2_8 u5_72

theorem c32629 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 5, 8} → T {0, 4, 7} → T {0, 5, 8} → T {5, 8, 9} → ¬ Q {1, 2, 4, 6} → T {1, 3, 9} → False := by
  classical
  intro a233 a24 a29 a116 n212 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c14267 h u0_210 a24 hv
  have u2_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u1_112
  have u3_45 : T {1, 3, 5} := by
    by_contra hv
    exact c673 h a233 hv
  have u4_48 : T {1, 3, 8} := by
    by_contra hv
    exact c714 h a233 hv
  have u5_57 : T {1, 5, 8} := by
    by_contra hv
    exact c847 h a233 hv
  have u6_82 : ¬ T {2, 6, 9} := by
    intro hv
    exact c17493 h a233 a24 hv
  have u7_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17485 h a233 hv u2_109
  have u8_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c32225 h h0 hv u3_45 a49
  have u9_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6727 h hv u3_45 u4_48 a49
  have u10_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c32235 h h0 hv u3_45 u4_48
  have u11_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c32176 h h0 hv u4_48 a49
  have u12_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21645 h hv a29 u5_57 a116
  have u13_72 : T {2, 4, 6} := by
    by_contra hv
    exact c17552 h a233 u7_12 hv u6_82
  exact c31226 h u8_281 u10_282 u9_156 u13_72 u11_276 n212 u12_262

theorem c32630 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 4, 7} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro a24 n127 n177 a49
  have u0_304 : ¬ Q {3, 4, 7, 9} := c32583 h h0
  have u1_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u2_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32626 h h0 hv n127 n177 a49
  have u3_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h u1_210 hv u2_105
  have u4_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u2_105 hv
  have u5_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32621 h h0 hv n127 n177 a49
  have u6_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c592 h hv u5_40
  have u7_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u8_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c32586 h h0 hv a49
  have u9_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u1_210 hv
  have u10_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u1_210 hv
  have u11_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25057 h hv a24 a49
  have u12_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c14267 h u1_210 a24 hv
  have u13_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27857 h hv a24 u10_43
  have u14_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20157 h hv a24 u9_70
  have u15_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31586 h h0 hv u11_287 u14_252 u13_307
  have u16_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u12_112
  have u17_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32627 h h0 hv u13_307 u2_105 u7_311 n177 u1_210
  have u18_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c32629 h h0 hv a24 u3_29 u4_116 u6_212 a49
  have u19_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32628 h h0 u18_233 hv u17_298 u13_307 u2_105 u7_311 n177 u10_43
  have u20_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c11886 h hv u5_40 u19_93
  have u21_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u20_193 u16_109 hv u0_304
  have u22_54 : T {1, 4, 9} := by
    by_contra hv
    exact c808 h u21_249 hv
  have u23_63 : T {1, 7, 9} := by
    by_contra hv
    exact c939 h u21_249 hv
  have u24_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c31574 h h0 u21_249 hv u20_193 u0_304
  have u25_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7597 h hv a49 u22_54 u23_63
  have u26_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11097 h hv u10_43 a49 u23_63
  have u27_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1123 h u24_284 hv
  have u28_84 : T {2, 7, 9} := by
    by_contra hv
    exact c1254 h u24_284 hv
  have u29_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4657 h hv u9_70 u27_75 u28_84
  have u30_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32585 h u8_198 u25_162 u29_141 u3_29 hv u26_187 u15_196
  exact c436 h u30_200 u29_141 u25_162 n177 u26_187 u15_196 u8_198

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases119
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases119.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32631 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {0, 5, 6, 8} → T {5, 6, 8} → False := by
  classical
  intro n252 n307 n196 a112
  have u0_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c31588 h h0 hv n196 n252 n307
  exact c31585 h h0 n196 u0_287 n252 n307 a112

private theorem c32632 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 3, 4} → T {2, 4, 7} → Q {2, 5, 6, 8} → Q {1, 5, 6, 8} → ¬ T {0, 6, 9} → ¬ Q {2, 3, 4, 7} → ¬ Q {2, 4, 7, 9} → ¬ Q {0, 2, 4, 7} → ¬ Q {2, 4, 6, 7} → T {1, 3, 9} → False := by
  classical
  intro n16 a73 a287 a252 n33 n263 n284 n157 n280 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u0_210 hv
  have u2_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c32085 h h0 a252 hv u1_70
  have u3_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u4_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c607 h hv u3_41
  have u5_88 : T {3, 4, 7} := by
    by_contra hv
    exact c20234 h a252 n16 u2_65 hv
  have u6_90 : T {3, 4, 9} := by
    by_contra hv
    exact c20236 h a252 n16 u2_65 hv
  have u7_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c20251 h a252 hv u1_70 u6_90
  have u8_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c25049 h a287 hv u5_88
  have u9_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c24536 h hv u8_8 u7_21 n33
  have u10_277 : Q {2, 4, 5, 7} := by
    by_contra hv
    exact c1082 h a73 n157 u4_213 n263 hv n280 u9_283 n284
  exact c23694 h u10_277 u8_8 u7_21 n33

private theorem c32633 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 1, 2, 9} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro n127 n177 a49
  have u0_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u1_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u2_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u3_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32621 h h0 hv n127 n177 a49
  have u4_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32626 h h0 hv n127 n177 a49
  have u5_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1567 h hv u4_105
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u4_105 hv
  have u7_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h u2_210 hv u4_105
  have u8_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c32630 h h0 hv n127 n177 a49
  have u9_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c350 h hv u8_24
  have u10_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c352 h hv u8_24
  have u11_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h u2_210 u8_24 hv
  have u12_108 : T {4, 7, 8} := by
    by_contra hv
    exact c14342 h u2_210 u8_24 u4_105 hv
  have u13_102 : T {4, 5, 7} := by
    by_contra hv
    exact c14338 h u2_210 u8_24 hv u4_105
  have u14_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u11_112
  have u15_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c32247 h h0 hv u11_112
  have u16_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31706 h h0 u11_112 hv u6_116
  have u17_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31710 h h0 u11_112 hv u6_116
  have u18_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21787 h hv u7_29 u11_112 u6_116
  have u19_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u12_108 hv
  have u20_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c31887 h h0 hv u12_108
  have u21_27 : ¬ T {0, 5, 6} := by
    intro hv
    exact c14271 h u2_210 hv u12_108
  have u22_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31630 h h0 u13_102 hv
  have u23_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c31947 h h0 hv u13_102
  have u24_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17586 h hv u8_24 u4_105 u14_109
  have u25_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22486 h hv u8_24 u4_105 u14_109
  have u26_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv u16_103
  have u27_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c31458 h h0 hv u0_311 u17_114 u16_103
  have u28_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10206 h hv u1_41 u16_103
  have u29_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1704 h hv u17_114
  have u30_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9224 h hv u3_40 u17_114
  have u31_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9086 h hv u1_41 u19_113
  have u32_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c403 h hv u21_27
  have u33_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8664 h hv u1_41 u22_119
  have u34_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1392 h hv n177 u24_233 u25_268 u26_298 u29_309 u0_311
  have u35_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv n177 u24_233 u25_268 u26_298 u34_307 u29_309 u0_311
  have u36_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11606 h hv u1_41 u35_93
  have u37_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5292 h hv u35_93 u16_103 u17_114
  have u38_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c494 h hv u37_145 u27_166 u28_181 u36_191 u20_197 u23_203
  have u39_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c482 h hv u37_145 u27_166 u28_181 u36_191 u20_197 u38_202 u23_203
  have u40_252 : Q {1, 5, 6, 8} := by
    by_contra hv
    exact c32631 h h0 hv u34_307 u32_196 u11_112
  have u41_57 : T {1, 5, 8} := by
    by_contra hv
    exact c851 h u40_252 hv
  have u42_287 : Q {2, 5, 6, 8} := by
    by_contra hv
    exact c31587 h h0 u40_252 u34_307 u32_196 hv
  have u43_73 : T {2, 4, 7} := by
    by_contra hv
    exact c20260 h u40_252 u8_24 hv u14_109
  have u44_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5801 h hv u41_57 u11_112 u6_116
  have u45_78 : T {2, 5, 8} := by
    by_contra hv
    exact c1166 h u42_287 hv
  have u46_16 : T {0, 3, 4} := by
    by_contra hv
    exact c32632 h h0 hv u43_73 u42_287 u40_252 u39_33 u18_263 u15_284 u9_157 u5_280 a49
  have u47_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c2861 h hv u45_78 u11_112 u6_116
  have u48_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8905 h hv u41_57 u45_78 u6_116
  exact c227 h u46_16 u47_128 u44_149 u33_170 u48_171 u10_172 u31_173 u30_174

theorem c32634 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → T {5, 6, 8} → False := by
  classical
  intro n307 n252 n287 a112
  have u0_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32631 h h0 n252 n307 hv a112
  exact c31586 h h0 u0_196 n287 n252 n307

private theorem c32635 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 7} → Q {0, 1, 2, 9} → Q {1, 2, 3, 9} → False := by
  classical
  intro n24 a127 a210
  have u0_15 : T {0, 2, 9} := by
    by_contra hv
    exact c213 h a127 hv
  have u1_8 : T {0, 1, 9} := by
    by_contra hv
    exact c108 h a127 hv
  have u2_112 : T {5, 6, 8} := by
    by_contra hv
    exact c14266 h a210 n24 hv
  have u3_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u2_112
  have u4_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c2647 h a127 hv u2_112
  have u5_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25162 h hv n24 u4_88 u3_109
  have u6_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20262 h hv n24 u4_88 u3_109
  have u7_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c32634 h h0 hv u6_252 u5_287 u2_112
  have u8_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c32479 h h0 u7_307 hv u1_8
  have u9_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c32482 h h0 u7_307 u0_15 hv
  exact c27878 h u7_307 u8_3 u9_10 n24

private theorem c32636 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 7} → ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro n105 n177 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u0_210 hv
  have u2_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c32633 h h0 hv n177 a49
  have u3_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32635 h h0 hv u2_127 u0_210
  have u4_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27857 h hv u3_24 u1_43
  have u5_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u7_29 : T {0, 5, 8} := by
    by_contra hv
    exact c14274 h u0_210 hv n105
  have u8_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32611 h h0 n105 hv n177 a49
  have u9_93 : T {3, 5, 8} := by
    by_contra hv
    exact c2654 h u2_127 hv n105
  have u10_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32627 h h0 hv u4_307 n105 u5_311 n177 u0_210
  have u11_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c592 h hv u8_40
  have u12_233 : Q {1, 3, 5, 8} := by
    by_contra hv
    exact c32628 h h0 hv u9_93 u10_298 u4_307 n105 u5_311 n177 u1_43
  exact c32629 h h0 u12_233 u3_24 u7_29 u6_116 u11_212 a49

private theorem c32637 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 3, 5, 8} → T {1, 3, 9} → False := by
  classical
  intro n177 a49
  have u0_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u1_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32606 h h0 hv n177 a49
  have u2_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c32633 h h0 hv n177 a49
  have u3_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32635 h h0 hv u2_127 u0_210
  have u4_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32636 h h0 hv n177 a49
  have u5_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c2655 h u2_127 hv u4_105
  have u6_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1389 h hv u5_93
  have u7_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1393 h hv u5_93
  exact c32615 h h0 u3_24 u4_105 u7_309 u6_298 u1_311 n177 u0_210

theorem c32638 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 3, 9} → False := by
  classical
  intro a49
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 a49 hv
  have u2_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u1_210 hv
  have u3_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32601 h h0 hv a49
  have u4_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c615 h hv u3_41
  have u5_177 : Q {0, 3, 5, 8} := by
    by_contra hv
    exact c32637 h h0 hv a49
  have u6_17 : T {0, 3, 5} := by
    by_contra hv
    exact c253 h u5_177 hv
  have u7_29 : T {0, 5, 8} := by
    by_contra hv
    exact c427 h u5_177 hv
  have u8_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c9649 h u5_177 u2_43 hv
  have u9_40 : T {1, 2, 6} := by
    by_contra hv
    exact c32599 h h0 u5_177 hv
  have u10_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26877 h hv u7_29 u2_43
  have u11_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u8_105 hv
  have u12_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c9645 h u5_177 u9_40 hv
  have u13_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c9665 h u5_177 hv u9_40 u2_43
  have u14_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c32446 h h0 hv u2_43 u9_40
  have u15_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c32385 h h0 hv u2_43 u9_40
  have u16_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8945 h hv u9_40 u11_116
  have u17_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 u12_109 hv
  have u18_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31669 h h0 hv u12_109 u8_105
  have u19_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31665 h h0 hv u12_109 u8_105
  have u20_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c570 h hv u13_38
  have u21_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c14267 h u1_210 hv u17_112
  have u22_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21787 h hv u7_29 u17_112 u11_116
  have u23_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16887 h hv u7_29 u17_112 u11_116
  have u24_27 : ¬ T {0, 5, 6} := by
    intro hv
    exact c14271 h u1_210 hv u18_108
  have u25_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c15945 h hv u6_17 u18_108
  have u26_32 : ¬ T {0, 6, 8} := by
    intro hv
    exact c14279 h u1_210 hv u19_102
  have u27_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c32635 h h0 u21_24 hv u1_210
  have u28_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c1307 h hv u16_172 u23_228 u22_263 u15_297 u10_300 u14_303 u0_304
  have u29_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16376 h hv u24_27 u28_88
  have u30_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15538 h hv u26_32 u28_88
  exact c636 h u1_210 u27_127 u20_215 u30_219 u25_222 u4_224 u29_225

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases120
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases120.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32639 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 1, 3, 9} → False := by
  classical
  intro a133
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c723 h a133 u0_49

theorem c32640 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 3, 9} → False := by
  classical
  intro a210
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c725 h a210 u0_49

theorem c32641 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 4, 9} → False := by
  classical
  intro a230
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c727 h a230 u0_49

theorem c32642 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 5, 9} → False := by
  classical
  intro a234
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c729 h a234 u0_49

theorem c32643 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 6, 9} → False := by
  classical
  intro a237
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c731 h a237 u0_49

theorem c32644 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 7, 9} → False := by
  classical
  intro a239
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c733 h a239 u0_49

theorem c32645 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 8, 9} → False := by
  classical
  intro a240
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c735 h a240 u0_49

theorem c32646 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 5, 8} → ¬ T {0, 4, 7} → False := by
  classical
  intro a177 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u3_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c352 h hv n24
  have u4_17 : T {0, 3, 5} := by
    by_contra hv
    exact c253 h a177 hv
  have u5_20 : T {0, 3, 8} := by
    by_contra hv
    exact c294 h a177 hv
  have u6_29 : T {0, 5, 8} := by
    by_contra hv
    exact c427 h a177 hv
  have u7_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1383 h a177 hv
  have u8_40 : T {1, 2, 6} := by
    by_contra hv
    exact c32599 h h0 a177 hv
  have u9_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c32211 h h0 hv u5_20 u4_17
  have u10_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c32011 h h0 u5_20 u4_17 hv
  have u11_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c9645 h a177 u8_40 hv
  have u12_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31281 h h0 u9_280 u10_245 hv u2_189
  have u13_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c31558 h h0 hv u10_245 u2_189 u9_280
  have u14_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 u11_109 hv
  have u15_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31669 h h0 hv u11_109 u12_105
  have u16_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u12_105 hv
  have u17_43 : T {1, 2, 9} := by
    by_contra hv
    exact c9648 h a177 hv u12_105
  have u18_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16349 h hv u6_29 u7_93 u14_112
  have u19_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21787 h hv u6_29 u14_112 u16_116
  have u20_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16887 h hv u6_29 u14_112 u16_116
  have u21_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c15071 h hv u6_29 u7_93 u14_112
  have u22_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c15945 h hv u4_17 u15_108
  have u23_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c32446 h h0 hv u17_43 u8_40
  have u24_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c32385 h h0 hv u17_43 u8_40
  have u25_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c1307 h hv u3_172 u20_228 u19_263 u24_297 u13_300 u23_303 u0_304
  have u26_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16472 h hv n24 u25_88 u12_105
  have u27_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15622 h hv n24 u25_88 u12_105
  exact c31390 h u22_222 u17_43 u26_225 u18_224 u21_215 u1_210 u27_219

private theorem c32647 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → ¬ Q {3, 4, 5, 7} → ¬ Q {3, 4, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 4, 5, 8} → T {0, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro a112 n297 n303 n198 n187 a29 n105 n24
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u3_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 n105
  have u4_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u5_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u6_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32646 h h0 hv n24
  have u7_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c352 h hv n24
  have u8_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u9_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14087 h hv a29 a112 u4_116
  have u10_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13641 h hv a29 a112 u4_116
  have u11_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21787 h hv a29 a112 u4_116
  have u12_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16887 h hv a29 a112 u4_116
  have u13_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31669 h h0 hv u8_109 n105
  have u14_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13772 h hv n24 n105 u8_109
  have u15_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14202 h hv n24 n105 u8_109
  have u16_207 : Q {1, 2, 3, 6} := by
    by_contra hv
    exact c31535 h h0 u14_206 u15_209 u1_210 hv u9_208 u10_205
  have u17_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c1307 h hv u7_172 u12_228 u11_263 n297 u5_300 n303 u2_304
  have u18_30 : ¬ T {0, 5, 9} := by
    intro hv
    exact c13855 h u16_207 hv u13_108
  have u19_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4708 h hv u17_88 n105 u8_109
  have u20_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c450 h hv u18_30
  have u21_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c432 h hv u19_141 u3_162 u6_177 n187 n198 u20_200
  exact c422 h a29 u19_141 u3_162 u6_177 n187 u21_196 n198 u20_200

theorem c32648 (h : TenSystem T Q) :
    ¬ Q {0, 1, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → T {0, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 2, 5, 8} → False := by
  classical
  intro n141 n187 n196 n198 a29 n177 n162
  have u0_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c422 h a29 n141 n162 n177 n187 n196 n198 hv
  exact c436 h u0_200 n141 n162 n177 n187 n196 n198

private theorem c32649 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 9} → T {1, 2, 6} → T {0, 5, 8} → T {3, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro a43 a40 a29 a93 n105 n24
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u2_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 n105
  have u3_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32646 h h0 hv n24
  have u4_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u5_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c31789 h h0 hv a40 a43
  have u6_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c31900 h h0 hv a40 a43
  have u7_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c32446 h h0 hv a43 a40
  have u8_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c32385 h h0 hv a43 a40
  have u9_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32647 h h0 hv u8_297 u7_303 u6_198 u5_187 a29 n105 n24
  have u10_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c1668 h hv u9_112
  have u11_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u9_112
  have u12_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u4_193 u11_109 hv u1_304
  have u13_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c31574 h h0 u12_249 hv u4_193 u1_304
  have u14_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c24747 h u13_284 a29 hv a93
  have u15_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c843 h hv u14_57
  exact c32648 h u15_141 u5_187 u10_196 u6_198 a29 u3_177 u2_162

private theorem c32650 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 8} → ¬ Q {1, 2, 6, 9} → T {1, 2, 6} → T {0, 5, 8} → T {3, 5, 8} → ¬ T {4, 6, 7} → ¬ Q {0, 4, 7, 9} → False := by
  classical
  intro n112 n222 a40 a29 a93 n105 n193
  have u0_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c32639 h h0 hv
  have u1_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u2_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u3_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u4_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u5_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15781 h hv a29 a93 u4_116
  have u6_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c14645 h hv a29 a93 u4_116
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv n112
  have u8_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13853 h hv a29 u7_109
  have u9_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2233 h hv a93 u7_109
  have u10_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 n193 u7_109 hv u2_304
  have u11_221 : Q {1, 2, 6, 8} := by
    by_contra hv
    exact c31365 h n222 u5_220 u8_207 u9_124 hv u6_212 a40
  have u12_52 : T {1, 4, 7} := by
    by_contra hv
    exact c780 h u10_249 hv
  have u13_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c31574 h h0 u10_249 hv n193 u2_304
  have u14_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c19739 h u10_249 a29 hv
  have u15_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c19847 h u10_249 a29 hv a93
  have u16_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c19727 h u10_249 hv a93
  have u17_81 : T {2, 6, 8} := by
    by_contra hv
    exact c19800 h u10_249 u16_12 u14_67 hv
  have u18_42 : T {1, 2, 8} := by
    by_contra hv
    exact c626 h u11_221 hv
  have u19_216 : Q {1, 2, 5, 6} := by
    by_contra hv
    exact c599 h u11_221 u9_124 u8_207 u6_212 hv u5_220 n222
  have u20_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c24747 h u13_284 a29 hv a93
  have u21_76 : T {2, 5, 6} := by
    by_contra hv
    exact c19798 h u10_249 u16_12 u14_67 hv
  have u22_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9793 h hv u12_52 u17_81
  have u23_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32516 h h0 hv u18_42 a40
  have u24_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32405 h h0 hv a40 u18_42
  have u25_39 : T {1, 2, 5} := by
    by_contra hv
    exact c579 h u19_216 hv
  have u26_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6434 h hv u20_57 n105
  have u27_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9330 h hv u20_57 u15_78 n112
  have u28_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10608 h hv u20_57 u15_78 n112
  have u29_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10635 h hv u12_52 u21_76
  have u30_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c32464 h h0 u25_39 hv a40
  have u31_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c32566 h h0 u25_39 hv a40
  have u32_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c32435 h h0 u25_39 u18_42 hv
  have u33_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c32546 h h0 u25_39 u18_42 hv
  have u34_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c31485 h u22_178 hv u28_183 u29_184 u0_133 u26_154 u27_174
  have u35_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c1343 h hv u27_174 u1_230 u24_299 u32_302 u2_304 u30_305
  have u36_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c1337 h hv u27_174 u1_230 u35_265 u24_299 u32_302 u2_304 u30_305
  have u37_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c1478 h hv u28_183 u3_239 u2_304 u23_310 u33_313 u31_315
  have u38_99 : T {3, 7, 9} := by
    by_contra hv
    exact c15888 h u11_221 u34_21 u36_90 hv
  exact c31288 h u23_310 u28_183 u31_315 u37_274 u33_313 u38_99 u3_239

theorem c32651 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 6} → T {0, 5, 8} → T {3, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro a40 a29 a93 n105 n24
  have u0_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u1_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32646 h h0 hv n24
  have u2_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u3_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c32649 h h0 hv a40 a29 a93 n105 n24
  have u4_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c641 h hv u3_43
  have u5_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27856 h hv n24 u3_43
  have u6_112 : T {5, 6, 8} := by
    by_contra hv
    exact c32650 h h0 hv u4_222 a40 a29 a93 n105 u2_193
  have u7_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u6_112
  have u8_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31706 h h0 u6_112 hv u0_116
  have u9_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31710 h h0 u6_112 hv u0_116
  have u10_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17586 h hv n24 n105 u7_109
  have u11_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22486 h hv n24 n105 u7_109
  have u12_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv u8_103
  have u13_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1704 h hv u9_114
  have u14_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32591 h u11_268 u10_233 a93 hv u1_177 u5_307 u12_298
  exact c1396 h u14_311 u1_177 u10_233 u11_268 u12_298 u5_307 u13_309

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases121
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases121.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32652 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → ¬ Q {1, 2, 3, 6} → T {0, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro a112 n207 a29 n105 n24
  have u0_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u1_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u2_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u3_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14087 h hv a29 a112 u1_116
  have u4_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13641 h hv a29 a112 u1_116
  have u5_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13772 h hv n24 n105 u2_109
  have u6_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14202 h hv n24 n105 u2_109
  exact c31535 h h0 u5_206 u6_209 u0_210 n207 u3_208 u4_205

private theorem c32653 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 5, 8} → T {3, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro a29 a93 n105 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u2_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u3_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32651 h h0 hv a29 a93 n105 n24
  have u4_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c590 h hv u3_40
  have u5_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28418 h hv n24 u3_40
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32652 h h0 hv u4_207 a29 n105 n24
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u6_112
  have u8_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u2_193 u7_109 hv u0_304
  have u9_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c19739 h u8_249 a29 hv
  have u10_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c19847 h u8_249 a29 hv a93
  have u11_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20718 h hv n24 u9_67
  have u12_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c1170 h hv u10_78
  have u13_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u1_116 hv u5_311 u12_291
  exact c31604 h h0 u13_200 u12_291 u11_256 u5_311

private theorem c32654 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → T {3, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro n311 a93 n105 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c32653 h h0 hv a93 n105 n24
  have u2_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv u1_29
  have u3_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u4_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u5_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c352 h hv n24
  have u6_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u3_116 u2_200 n311 hv
  have u7_78 : T {2, 5, 8} := by
    by_contra hv
    exact c1170 h u6_291 hv
  have u8_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c31606 h h0 u6_291 hv u2_200 n311
  have u9_88 : T {3, 4, 7} := by
    by_contra hv
    exact c25730 h u6_291 n24 hv n105
  have u10_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c25607 h u6_291 hv u9_88
  have u11_46 : T {1, 3, 6} := by
    by_contra hv
    exact c25618 h u6_291 n24 hv
  have u12_52 : T {1, 4, 7} := by
    by_contra hv
    exact c25728 h u6_291 n24 hv n105
  have u13_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10213 h hv u12_52 u7_78
  have u14_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5179 h hv u7_78 u9_88
  have u15_57 : T {1, 5, 8} := by
    by_contra hv
    exact c855 h u8_256 hv
  have u16_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c20707 h u8_256 hv u9_88
  have u17_67 : T {2, 3, 6} := by
    by_contra hv
    exact c20718 h u8_256 n24 hv
  have u18_73 : T {2, 4, 7} := by
    by_contra hv
    exact c20828 h u8_256 n24 hv n105
  have u19_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12559 h hv u12_52 u18_73 u9_88
  have u20_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13407 h hv u12_52 u18_73 u9_88
  have u21_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c32324 h h0 u11_46 hv u6_291
  have u22_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8113 h hv u12_52 a93
  have u23_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13275 h hv u15_57 u7_78 a93
  have u24_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11727 h hv u15_57 u7_78 a93
  have u25_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c32126 h h0 u17_67 hv u8_256
  have u26_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c482 h hv u14_145 u22_166 u13_181 u24_191 u19_197 u23_202 u20_203
  have u27_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c656 h hv u21_44
  have u28_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c1012 h hv u25_68
  have u29_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c27328 h hv u10_5 u16_12 u26_33
  have u30_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c26480 h hv u10_5 u16_12 u26_33
  exact c1307 h u9_88 u5_172 u27_228 u28_263 u30_297 u4_300 u29_303 u0_304

private theorem c32655 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 8, 9} → T {2, 5, 8} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 1, 4, 6} → T {0, 4, 6} → T {0, 6, 7} → ¬ Q {3, 6, 7, 9} → ¬ T {0, 5, 8} → T {3, 5, 8} → T {5, 8, 9} → ¬ Q {0, 4, 6, 7} → False := by
  classical
  intro a256 a78 n156 n135 a23 a31 n313 n29 a93 a116 n189
  have u0_57 : T {1, 5, 8} := by
    by_contra hv
    exact c855 h a256 hv
  have u1_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c20721 h a256 a31 hv
  have u2_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13275 h hv u0_57 a78 a93
  have u3_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11727 h hv u0_57 a78 a93
  have u4_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8905 h hv u0_57 a78 a116
  have u5_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c21000 h hv n29 u1_65
  have u6_185 : Q {0, 4, 5, 6} := by
    by_contra hv
    exact c31487 h u4_171 hv n189 n135 n156 a23 u3_191
  have u7_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31500 h h0 u5_258 n313 hv u2_202
  have u8_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31767 h h0 u6_185 hv
  have u9_190 : Q {0, 4, 6, 8} := by
    by_contra hv
    exact c340 h u6_185 n135 n156 u4_171 n189 hv u3_191
  have u10_115 : T {5, 7, 9} := by
    by_contra hv
    exact c31757 h h0 hv u8_120 u7_118
  exact c31817 h h0 u9_190 u10_115

private theorem c32656 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 5, 8} → ¬ Q {2, 4, 6, 9} → ¬ Q {2, 6, 7, 9} → ¬ Q {0, 6, 8, 9} → ¬ Q {0, 5, 6, 9} → ¬ T {0, 3, 6} → Q {2, 5, 8, 9} → ¬ Q {0, 3, 6, 9} → T {2, 5, 8} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {0, 2, 6, 9} → ¬ T {0, 1, 6} → ¬ Q {0, 1, 6, 9} → T {3, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {2, 5, 6, 8} → False := by
  classical
  intro a57 n282 n293 n203 n197 n18 a291 n181 a78 n302 n313 n166 n5 n145 a93 n162 n287
  have u0_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13275 h hv a57 a78 a93
  have u1_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11727 h hv a57 a78 a93
  have u2_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c482 h hv n145 n166 n181 u1_191 n197 u0_202 n203
  have u3_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c31614 h h0 n293 u0_202 n313 hv
  have u4_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c31564 h h0 n302 hv n282 u1_191
  have u5_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31459 h h0 n282 u1_191 u4_247 hv
  have u6_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c23820 h hv n5 n18 u2_33
  have u7_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25368 h hv n5 n18 u2_33
  have u8_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31500 h h0 u3_258 n313 hv u0_202
  have u9_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15510 h hv u2_33 u5_107 u8_118
  have u10_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22510 h hv u2_33 u5_107 u8_118
  exact c1171 h a291 n162 u9_218 u10_268 u6_278 n287 u7_289

private theorem c32657 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 5, 8} → T {3, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro a78 a93 n105 n24
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u2_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32654 h h0 hv a93 n105 n24
  have u3_52 : T {1, 4, 7} := by
    by_contra hv
    exact c28528 h u2_311 n24 hv n105
  have u4_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28413 h u2_311 hv u3_52
  have u5_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c172 h hv u4_12
  have u6_73 : T {2, 4, 7} := by
    by_contra hv
    exact c28530 h u2_311 n24 hv n105
  have u7_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28407 h u2_311 hv u6_73
  have u8_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c67 h hv u7_5
  have u9_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28418 h u2_311 n24 hv
  have u10_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32526 h h0 hv u2_311 u9_40
  have u11_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28416 h u2_311 hv u10_41
  have u12_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c32653 h h0 hv a93 n105 n24
  have u13_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27158 h hv u12_29 u10_41
  have u14_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c32524 h h0 u2_311 hv u9_40
  have u15_31 : T {0, 6, 7} := by
    by_contra hv
    exact c28420 h u2_311 hv u14_38
  have u16_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28700 h hv u12_29 u14_38
  have u17_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8113 h hv u3_52 a93
  have u18_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5173 h hv u6_73 a93
  have u19_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv u12_29
  have u20_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c431 h hv u12_29
  have u21_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 n105
  have u22_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u23_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25056 h hv n24 u0_49
  have u24_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u25_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u26_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10213 h hv u3_52 a78
  have u27_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32655 h h0 hv a78 u5_156 u8_135 u11_23 u15_31 u16_313 u12_29 a93 u22_116 u25_189
  have u28_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31607 h h0 hv u19_200 u27_256 u2_311
  have u29_88 : T {3, 4, 7} := by
    by_contra hv
    exact c25730 h u28_291 n24 hv n105
  have u30_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c25613 h u28_291 hv u3_52
  have u31_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c25621 h u28_291 u15_31 hv
  have u32_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c25617 h u28_291 u11_23 hv
  have u33_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12559 h hv u3_52 u6_73 u29_88
  have u34_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13407 h hv u3_52 u6_73 u29_88
  have u35_293 : ¬ Q {2, 6, 7, 9} := by
    intro hv
    exact c25900 h hv u12_29 u31_44
  have u36_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24358 h hv u12_29 u32_47
  have u37_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c32656 h h0 hv u36_282 u35_293 u34_203 u33_197 u30_18 u28_291 u26_181 a78 u13_302 u16_313 u17_166 u7_5 u18_145 a93 u21_162 u23_287
  have u38_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c851 h hv u37_57
  have u39_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c24632 h hv u30_18 u37_57
  have u40_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c31589 h h0 hv u38_252 u20_196 u23_287
  have u41_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c31574 h h0 hv u39_284 u24_193 u1_304
  have u42_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32634 h h0 u40_307 u38_252 u23_287 hv
  have u43_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31572 h h0 u41_249 u24_193 hv u1_304 u39_284
  exact c31643 h h0 u43_109 u42_112

theorem c32658 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {3, 5, 8} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro a93 n105 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u3_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c32653 h h0 hv a93 n105 n24
  have u4_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv u3_29
  have u5_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32654 h h0 hv a93 n105 n24
  have u6_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28418 h u5_311 n24 hv
  have u7_73 : T {2, 4, 7} := by
    by_contra hv
    exact c28530 h u5_311 n24 hv n105
  have u8_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c32524 h h0 u5_311 hv u6_40
  have u9_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32526 h h0 hv u5_311 u6_40
  have u10_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv u8_38
  have u11_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c605 h hv u9_41
  have u12_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c32657 h h0 hv a93 n105 n24
  have u13_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c1170 h hv u12_78
  have u14_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c31607 h h0 u13_291 u4_200 hv u5_311
  have u15_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c20713 h u14_256 hv u7_73
  have u16_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19732 h hv u15_18 u12_78
  have u17_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31322 h h0 u2_193 hv u16_249 u0_304
  have u18_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13772 h hv n24 n105 u17_109
  have u19_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14202 h hv n24 n105 u17_109
  have u20_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13852 h hv u3_29 u17_109
  exact c31535 h h0 u18_206 u19_209 u1_210 u20_207 u11_208 u10_205

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases122
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases122.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32659 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 5, 8, 9} → ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro n291 n105 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32658 h h0 hv n105 n24
  have u2_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1395 h hv u1_93
  have u3_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u4_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u5_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u3_116 hv u2_311 n291
  have u6_29 : T {0, 5, 8} := by
    by_contra hv
    exact c435 h u5_200 hv
  have u7_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c31604 h h0 u5_200 n291 hv u2_311
  have u8_88 : T {3, 4, 7} := by
    by_contra hv
    exact c20830 h u7_256 n24 hv n105
  have u9_67 : T {2, 3, 6} := by
    by_contra hv
    exact c20718 h u7_256 n24 hv
  have u10_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c12867 h u5_200 hv u8_88
  have u11_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19739 h hv u6_29 u9_67
  have u12_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c590 h hv u10_40
  have u13_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31322 h h0 u4_193 hv u11_249 u0_304
  have u14_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32652 h h0 hv u12_207 u6_29 n105 n24
  exact c31643 h h0 u13_109 u14_112

theorem c32660 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 7} → ¬ T {0, 4, 7} → False := by
  classical
  intro n105 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25056 h hv n24 u1_49
  have u3_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u4_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32658 h h0 hv n105 n24
  have u5_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1391 h hv u4_93
  have u6_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c32659 h h0 hv n105 n24
  have u7_88 : T {3, 4, 7} := by
    by_contra hv
    exact c25730 h u6_291 n24 hv n105
  have u8_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c25607 h u6_291 hv u7_88
  have u9_46 : T {1, 3, 6} := by
    by_contra hv
    exact c25618 h u6_291 n24 hv
  have u10_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c24626 h hv u8_5 u4_93
  have u11_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c32324 h h0 u9_46 hv u6_291
  have u12_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c32326 h h0 u9_46 hv u6_291
  have u13_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c31574 h h0 hv u10_284 u3_193 u0_304
  have u14_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31572 h h0 u13_249 u3_193 hv u0_304 u10_284
  have u15_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12336 h hv u11_44 u12_47 u1_49
  have u16_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 u14_109 hv
  have u17_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c31587 h h0 hv u5_307 u15_196 u2_287
  exact c32634 h h0 u5_307 u17_252 u2_287 u16_112

private theorem c32661 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 3, 4} → ¬ Q {0, 1, 3, 5} → ¬ Q {0, 1, 3, 8} → ¬ T {2, 5, 8} → ¬ Q {0, 1, 5, 7} → ¬ Q {0, 1, 7, 8} → T {3, 5, 9} → T {3, 8, 9} → ¬ Q {1, 2, 7, 9} → ¬ T {0, 2, 9} → Q {0, 5, 6, 8} → Q {1, 5, 6, 8} → ¬ T {4, 7, 9} → ¬ T {0, 4, 7} → False := by
  classical
  intro n44 n129 n132 n78 n140 n146 a94 a100 n224 n15 a196 a252 n109 n24
  have u0_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c32639 h h0 hv
  have u1_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u2_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3072 h hv n78 n109
  have u3_70 : T {2, 3, 9} := by
    by_contra hv
    exact c20156 h a252 n24 hv
  have u4_32 : T {0, 6, 8} := by
    by_contra hv
    exact c476 h a196 hv
  have u5_242 : ¬ Q {1, 4, 5, 7} := by
    intro hv
    exact c18757 h hv u4_32 u3_70
  have u6_27 : T {0, 5, 6} := by
    by_contra hv
    exact c403 h a196 hv
  have u7_248 : ¬ Q {1, 4, 7, 8} := by
    intro hv
    exact c19597 h hv u6_27 u3_70
  have u8_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u9_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u8_105 hv
  have u10_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c32085 h h0 a252 hv u3_70
  have u11_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4882 h hv u10_65 u9_116
  have u12_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c12317 h a196 hv u3_70
  have u13_73 : T {2, 4, 7} := by
    by_contra hv
    exact c20260 h a252 n24 hv n109
  have u14_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 n109 hv
  have u15_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c1625 h hv n109
  have u16_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c348 h hv n24
  have u17_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c648 h hv n44
  have u18_38 : T {1, 2, 4} := by
    by_contra hv
    exact c12338 h a196 hv n44 u12_52
  have u19_84 : T {2, 7, 9} := by
    by_contra hv
    exact c12310 h a196 n44 hv
  have u20_90 : T {3, 4, 9} := by
    by_contra hv
    exact c12396 h a196 n44 u10_65 hv
  have u21_131 : Q {0, 1, 3, 7} := by
    by_contra hv
    exact c31533 h h0 n129 n132 u17_128 u0_133 hv u2_130
  have u22_75 : ¬ T {2, 4, 9} := by
    intro hv
    exact c12375 h a196 u18_38 u13_73 hv
  have u23_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c20151 h a252 hv u19_84
  have u24_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2369 h hv u20_90 u14_112
  have u25_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20957 h hv u3_70 u20_90 a94
  have u26_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20117 h hv u3_70 u20_90 a100
  have u27_223 : ¬ Q {1, 2, 7, 8} := by
    intro hv
    exact c16097 h hv u6_27 u20_90
  have u28_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c15257 h hv u4_32 u20_90
  have u29_147 : Q {0, 1, 7, 9} := by
    by_contra hv
    exact c81 h u21_131 u24_125 u16_136 n140 u11_143 n146 hv
  have u30_103 : T {4, 5, 8} := by
    by_contra hv
    exact c3304 h u21_131 n78 hv u9_116
  have u31_82 : ¬ T {2, 6, 9} := by
    intro hv
    exact c3219 h u21_131 hv u30_103
  have u32_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20510 h hv n15 u22_75 u31_82
  have u33_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18268 h hv n15 u22_75 u31_82
  have u34_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17426 h hv n15 u22_75 u31_82
  have u35_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c20990 h hv u23_16 n78
  have u36_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c931 h hv n146 u27_223 u33_238 u7_248 u32_254 u25_257
  have u37_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c841 h hv n140 u28_217 u34_232 u5_242 u26_251 u32_254
  exact c934 h u29_147 n224 u1_239 u15_249 u37_255 u35_258 u36_260

theorem c32662 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {3, 5, 8} → T {3, 4, 7} → ¬ T {4, 7, 9} → ¬ T {0, 4, 7} → False := by
  classical
  intro n93 a88 n109 n24
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u2_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 n109 hv
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u4_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u3_105 hv
  have u5_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13844 h hv n24 u4_116
  have u6_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25056 h hv n24 u0_49
  have u7_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u8_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1391 h hv n93
  have u9_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32590 h h0 n93 u7_189 u3_105 hv
  have u10_252 : Q {1, 5, 6, 8} := by
    by_contra hv
    exact c32634 h h0 u8_307 hv u6_287 u2_112
  have u11_57 : T {1, 5, 8} := by
    by_contra hv
    exact c851 h u10_252 hv
  have u12_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c31587 h h0 u10_252 u8_307 hv u6_287
  have u13_70 : T {2, 3, 9} := by
    by_contra hv
    exact c20156 h u10_252 n24 hv
  have u14_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c32085 h h0 u10_252 hv u13_70
  have u15_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c32086 h h0 u10_252 u13_70 hv
  have u16_73 : T {2, 4, 7} := by
    by_contra hv
    exact c20260 h u10_252 n24 hv n109
  have u17_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c20155 h u10_252 hv u16_73
  have u18_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c20149 h u10_252 hv a88
  have u19_26 : T {0, 4, 9} := by
    by_contra hv
    exact c20158 h u10_252 hv u15_68
  have u20_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10219 h hv u11_57 u16_73
  have u21_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c12309 h u12_196 hv a88
  have u22_54 : T {1, 4, 9} := by
    by_contra hv
    exact c12354 h u12_196 u21_43 u0_49 hv
  have u23_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c12317 h u12_196 hv u13_70
  have u24_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19177 h hv u9_29 u13_70
  have u25_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c969 h hv u14_65
  have u26_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c1016 h hv u15_68
  have u27_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c643 h hv u21_43
  have u28_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6004 h hv u23_52 u4_116
  have u29_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22904 h hv n24 u23_52 n109
  have u30_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22196 h hv n24 u23_52 n109
  have u31_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 hv u24_245 u3_105 u7_189
  have u32_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c1006 h hv u28_151 u5_207 u25_262 u30_266 u26_270 u29_271
  have u33_72 : T {2, 4, 6} := by
    by_contra hv
    exact c1076 h u31_280 hv
  have u34_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u31_280 u24_245 u7_189 hv
  have u35_100 : T {3, 8, 9} := by
    by_contra hv
    exact c24172 h u31_280 u17_21 u0_49 hv
  have u36_8 : T {0, 1, 9} := by
    by_contra hv
    exact c24068 h u31_280 hv n93
  have u37_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c32210 h h0 u31_280 hv u36_8
  have u38_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c32209 h h0 u31_280 hv u36_8
  have u39_94 : T {3, 5, 9} := by
    by_contra hv
    exact c24170 h u31_280 u17_21 u0_49 hv
  have u40_146 : ¬ Q {0, 1, 7, 8} := by
    intro hv
    exact c5313 h hv u33_72 u39_94
  have u41_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c4471 h hv u33_72 u35_100
  have u42_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c26979 h u34_300 u9_29 u11_57 hv
  have u43_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c95 h hv u37_7
  have u44_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c50 h hv u38_4
  have u45_44 : T {1, 3, 4} := by
    by_contra hv
    exact c32661 h h0 hv u44_129 u43_132 u42_78 u41_140 u40_146 u39_94 u35_100 u27_224 u18_15 u12_196 u10_252 n109 n24
  have u46_84 : ¬ T {2, 7, 9} := by
    intro hv
    exact c12311 h u12_196 u45_44 hv
  have u47_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c31881 h h0 u45_44 hv u12_196
  have u48_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c12399 h u12_196 u45_44 a88 hv
  have u49_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c12341 h u12_196 hv u45_44 u22_54
  have u50_41 : T {1, 2, 7} := by
    by_contra hv
    exact c12380 h u12_196 hv u15_68 u46_84
  have u51_75 : T {2, 4, 9} := by
    by_contra hv
    exact c12390 h u12_196 u21_43 hv u46_84
  have u52_13 : T {0, 2, 7} := by
    by_contra hv
    exact c20220 h u10_252 hv u15_68 u46_84
  have u53_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c701 h hv u47_47
  have u54_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c1346 h hv u48_90
  have u55_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9922 h hv u49_38 u4_116
  have u56_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c28083 h hv u52_13 u50_41 u16_73
  have u57_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28931 h hv u52_13 u50_41 u16_73
  have u58_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c27827 h hv u19_26 u22_54 u51_75
  have u59_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c28667 h hv u19_26 u22_54 u51_75
  have u60_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c1454 h hv u20_181 u1_237 u32_272 u54_302 u56_308 u57_314
  exact c1420 h u34_300 u55_179 u53_235 u26_270 u58_306 u59_312 u60_313

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases123
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases123.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32663 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 6, 8} → T {3, 5, 8} → T {5, 6, 8} → ¬ T {0, 4, 7} → False := by
  classical
  intro n307 a93 a112 n24
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u2_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25056 h hv n24 u0_49
  have u3_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u4_252 : Q {1, 5, 6, 8} := by
    by_contra hv
    exact c32634 h h0 n307 hv u2_287 a112
  have u5_57 : T {1, 5, 8} := by
    by_contra hv
    exact c851 h u4_252 hv
  have u6_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c31587 h h0 u4_252 n307 hv u2_287
  have u7_70 : T {2, 3, 9} := by
    by_contra hv
    exact c20156 h u4_252 n24 hv
  have u8_29 : T {0, 5, 8} := by
    by_contra hv
    exact c431 h u6_196 hv
  have u9_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19177 h hv u8_29 u7_70
  have u10_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24179 h hv u8_29 u5_57 a93
  exact c31281 h h0 u10_280 u9_245 u1_105 u3_189

private theorem c32664 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 5, 8} → T {2, 3, 9} → T {1, 5, 8} → T {3, 5, 8} → ¬ T {0, 4, 7} → False := by
  classical
  intro a29 a70 a57 a93 n24
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u1_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u2_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24179 h hv a29 a57 a93
  have u3_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19177 h hv a29 a70
  exact c31281 h h0 u2_280 u3_245 u0_105 u1_189

theorem c32665 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 3, 5, 9} → T {2, 3, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {2, 3, 8, 9} → False := by
  classical
  intro n269 a70 n154 n274 n265 n275
  have u0_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u1_272 : Q {2, 3, 6, 9} := by
    by_contra hv
    exact c1037 h a70 n154 u0_210 n265 n269 hv n274 n275
  exact c1047 h u1_272 n154 u0_210 n265 n269 n274 n275

private theorem c32666 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {3, 4, 7} → ¬ T {4, 7, 9} → ¬ T {0, 4, 7} → False := by
  classical
  intro a88 n109 n24
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 n109 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u3_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25056 h hv n24 u0_49
  have u4_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u5_93 : T {3, 5, 8} := by
    by_contra hv
    exact c32662 h h0 hv a88 n109 n24
  have u6_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c32663 h h0 hv u5_93 u1_112 n24
  have u7_43 : T {1, 2, 9} := by
    by_contra hv
    exact c27856 h u6_307 n24 hv
  have u8_52 : T {1, 4, 7} := by
    by_contra hv
    exact c27960 h u6_307 n24 hv n109
  have u9_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12309 h hv u7_43 a88
  have u10_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6427 h hv u8_52 u1_112
  have u11_252 : Q {1, 5, 6, 8} := by
    by_contra hv
    exact c31589 h h0 u6_307 hv u9_196 u3_287
  have u12_55 : T {1, 5, 6} := by
    by_contra hv
    exact c823 h u11_252 hv
  have u13_57 : T {1, 5, 8} := by
    by_contra hv
    exact c851 h u11_252 hv
  have u14_60 : T {1, 6, 8} := by
    by_contra hv
    exact c896 h u11_252 hv
  have u15_70 : T {2, 3, 9} := by
    by_contra hv
    exact c20156 h u11_252 n24 hv
  have u16_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c32085 h h0 u11_252 hv u15_70
  have u17_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c32086 h h0 u11_252 u15_70 hv
  have u18_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c975 h hv u16_65
  have u19_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c1020 h hv u17_68
  have u20_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c32664 h h0 hv u15_70 u13_57 u5_93 n24
  have u21_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv u20_29 u0_49
  have u22_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u21_280 hv u2_105 u4_189
  have u23_51 : T {1, 4, 6} := by
    by_contra hv
    exact c761 h u22_245 hv
  have u24_59 : T {1, 6, 7} := by
    by_contra hv
    exact c879 h u22_245 hv
  have u25_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23445 h hv u23_51 u12_55 u24_59
  have u26_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22597 h hv u23_51 u24_59 u14_60
  exact c32665 h h0 u26_269 u15_70 u10_154 u19_274 u18_265 u25_275

private theorem c32667 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 3, 4} → ¬ Q {0, 2, 3, 5} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 3, 6} → T {1, 8, 9} → T {1, 5, 9} → ¬ Q {0, 2, 3, 9} → T {0, 4, 9} → T {3, 4, 9} → ¬ Q {1, 2, 6, 7} → Q {0, 5, 6, 8} → ¬ T {1, 2, 4} → T {0, 5, 8} → Q {1, 4, 6, 7} → ¬ T {5, 8, 9} → False := by
  classical
  intro n65 n150 n153 n151 a64 a58 n154 a26 a90 n220 a196 n38 a29 a245 n116
  have u0_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c963 h hv n65
  have u1_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4882 h hv n65 n116
  have u2_75 : T {2, 4, 9} := by
    by_contra hv
    exact c12372 h a196 n38 n65 hv
  have u3_152 : Q {0, 2, 3, 7} := by
    by_contra hv
    exact c31534 h h0 n153 n150 u0_149 n154 hv n151
  have u4_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17777 h hv a29 u2_75
  have u5_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20127 h hv a26 u2_75 a90
  have u6_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20967 h hv a26 u2_75 a90
  have u7_61 : ¬ T {1, 6, 9} := by
    intro hv
    exact c6201 h u3_152 a58 hv a64
  have u8_258 : Q {1, 6, 7, 9} := by
    by_contra hv
    exact c880 h a245 u1_143 n220 u4_235 u5_251 u6_257 hv
  exact c913 h u8_258 u7_61

theorem c32668 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 9} → ¬ T {0, 4, 7} → False := by
  classical
  intro n109 n24
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u2_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u1_105 hv
  have u3_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25056 h hv n24 u0_49
  have u4_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c356 h hv n24
  have u5_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 n109 hv
  have u6_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c32666 h h0 hv n109 n24
  have u7_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1316 h hv u6_88
  have u8_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20262 h hv n24 u6_88 n109
  have u9_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 hv u7_300 u4_189 u1_105
  have u10_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c32634 h h0 hv u8_252 u3_287 u5_112
  have u11_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u9_280 hv
  have u12_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u9_280 hv u4_189 u7_300
  have u13_29 : T {0, 5, 8} := by
    by_contra hv
    exact c24076 h u9_280 hv u0_49
  have u14_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1391 h u10_307 hv
  have u15_43 : T {1, 2, 9} := by
    by_contra hv
    exact c27856 h u10_307 n24 hv
  have u16_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c32485 h h0 u10_307 hv u15_43
  have u17_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32486 h h0 u10_307 u15_43 hv
  have u18_52 : T {1, 4, 7} := by
    by_contra hv
    exact c27960 h u10_307 n24 hv n109
  have u19_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c31589 h h0 u10_307 u8_252 hv u3_287
  have u20_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c27849 h u10_307 hv u11_73
  have u21_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c19169 h u12_245 hv u14_93
  have u22_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c24179 h u9_280 u13_29 hv u14_93
  have u23_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c19177 h u12_245 u13_29 hv
  have u24_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c564 h hv u16_38
  have u25_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c611 h hv u17_41
  have u26_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8804 h hv u17_41 u2_116
  have u27_90 : T {3, 4, 9} := by
    by_contra hv
    exact c12306 h u19_196 u17_41 hv
  have u28_26 : T {0, 4, 9} := by
    by_contra hv
    exact c27858 h u10_307 hv u17_41
  have u29_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6427 h hv u18_52 u5_112
  have u30_58 : T {1, 5, 9} := by
    by_contra hv
    exact c24146 h u9_280 u20_8 u0_49 hv
  have u31_64 : T {1, 8, 9} := by
    by_contra hv
    exact c24148 h u9_280 u20_8 u0_49 hv
  have u32_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6012 h hv u22_57 n109
  have u33_79 : T {2, 5, 9} := by
    by_contra hv
    exact c19246 h u12_245 u21_15 u23_70 hv
  have u34_85 : T {2, 8, 9} := by
    by_contra hv
    exact c19248 h u12_245 u21_15 u23_70 hv
  have u35_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c24073 h u9_280 hv u30_58
  have u36_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6295 h hv u30_58 u1_105
  have u37_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5881 h hv u31_64 u1_105
  have u38_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c24071 h u9_280 hv u31_64
  have u39_65 : T {2, 3, 4} := by
    by_contra hv
    exact c32667 h h0 hv u37_150 u36_153 u32_151 u31_64 u30_58 u29_154 u28_26 u27_90 u25_220 u19_196 u16_38 u13_29 u12_245 u2_116
  have u40_63 : ¬ T {1, 7, 9} := by
    intro hv
    exact c12321 h u19_196 hv u39_65
  have u41_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c31884 h h0 u39_65 u19_196 hv
  have u42_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c12397 h u19_196 hv u39_65 u27_90
  have u43_75 : ¬ T {2, 4, 9} := by
    intro hv
    exact c12377 h u19_196 u39_65 u11_73 hv
  have u44_84 : T {2, 7, 9} := by
    by_contra hv
    exact c12436 h u19_196 u40_63 hv n109
  have u45_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24210 h hv u38_17 u40_63
  have u46_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23512 h hv u35_20 u40_63
  have u47_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c3764 h hv u41_68 u2_116
  have u48_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11618 h hv u22_57 u41_68
  have u49_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c654 h hv u42_44
  have u50_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c1121 h hv u43_75
  have u51_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c27947 h u10_307 hv u11_73 u44_84
  have u52_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27117 h hv u15_43 u33_79 u44_84
  have u53_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11551 h hv u15_43 u33_79 u44_84
  have u54_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26417 h hv u15_43 u44_84 u34_85
  have u55_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10851 h hv u15_43 u44_84 u34_85
  have u56_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c336 h hv u47_135 u26_171 u55_185 u4_189 u53_190 u48_191
  have u57_262 : Q {2, 3, 4, 6} := by
    by_contra hv
    exact c1077 h u9_280 u56_156 u24_212 hv u46_276 u45_281 u50_282
  have u58_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27152 h hv u51_13 u22_57
  exact c1298 h u57_262 u26_171 u49_227 u54_296 u7_300 u52_301 u58_302

theorem c32669 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 5, 8} → ¬ Q {0, 2, 3, 9} → ¬ T {0, 4, 7} → False := by
  classical
  intro a29 n154 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_109 : T {4, 7, 9} := by
    by_contra hv
    exact c32668 h h0 hv n24
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u4_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u5_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u4_193 u2_109 hv u0_304
  have u6_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c31574 h h0 u5_249 hv u4_193 u0_304
  have u7_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1095 h u6_284 hv
  have u8_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4707 h hv u7_73 u3_105 u2_109
  have u9_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1123 h u6_284 hv
  have u10_52 : T {1, 4, 7} := by
    by_contra hv
    exact c780 h u5_249 hv
  have u11_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6363 h hv u10_52 u3_105 u2_109
  have u12_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5933 h hv u10_52 u3_105 u2_109
  have u13_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7647 h hv u10_52 u3_105 u2_109
  have u14_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u3_105 hv
  have u15_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31644 h h0 u2_109 hv
  have u16_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31705 h h0 u14_116 hv u15_112
  have u17_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31632 h h0 u16_103 hv
  have u18_54 : T {1, 4, 9} := by
    by_contra hv
    exact c808 h u5_249 hv
  have u19_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u14_116 hv u15_112
  have u20_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6009 h hv u18_54 u19_114
  have u21_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u2_109
  have u22_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c31917 h h0 hv u3_105
  have u23_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32646 h h0 hv n24
  have u24_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c24639 h u6_284 a29 hv
  have u25_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31443 h u23_177 u8_141 a29 u22_200 u13_162 hv u21_196
  have u26_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c434 h u25_198 u8_141 u13_162 u23_177 hv u21_196 u22_200
  have u27_72 : T {2, 4, 6} := by
    by_contra hv
    exact c12594 h u25_198 u1_49 hv
  have u28_44 : T {1, 3, 4} := by
    by_contra hv
    exact c12616 h u25_198 hv u24_46 u1_49
  have u29_82 : ¬ T {2, 6, 9} := by
    intro hv
    exact c12591 h u25_198 u28_44 hv
  have u30_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c12657 h u25_198 hv u27_72 u9_75
  have u31_61 : T {1, 6, 9} := by
    by_contra hv
    exact c11168 h u26_187 hv u29_82 u17_118
  have u32_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c963 h hv u30_65
  have u33_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6159 h hv u31_61 u16_103
  exact c31534 h h0 u11_153 u12_150 u32_149 n154 u33_152 u20_151

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases124
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases124.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32670 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 5, 8} → ¬ T {0, 4, 7} → False := by
  classical
  intro n29 n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c32668 h h0 hv n24
  have u4_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u2_105 u3_109
  have u5_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c1522 h hv u4_102
  have u6_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u2_105 u3_109
  have u7_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c1612 h hv u6_108
  have u8_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u9_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u8_193 u3_109 hv u0_304
  have u10_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c31574 h h0 u9_249 hv u8_193 u0_304
  have u11_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31644 h h0 u3_109 hv
  have u12_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u2_105 hv
  have u13_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c350 h hv n24
  have u14_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv n29 u1_49
  have u15_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14786 h hv n29 u11_112 u12_116
  have u16_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21786 h hv n29 u11_112 u12_116
  exact c1096 h u10_284 u13_157 u15_213 u16_263 u5_277 u14_280 u7_283

theorem c32671 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 7} → False := by
  classical
  intro n24
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c360 h hv n24
  have u2_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32646 h h0 hv n24
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32660 h h0 hv n24
  have u4_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u3_105 hv
  have u5_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c31917 h h0 hv u3_105
  have u6_109 : T {4, 7, 9} := by
    by_contra hv
    exact c32668 h h0 hv n24
  have u7_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31644 h h0 u6_109 hv
  have u8_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31877 h h0 hv u6_109
  have u9_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u1_193 u6_109 hv u0_304
  have u10_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv u3_105 u6_109
  have u11_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv u3_105 u6_109
  have u12_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u4_116 hv u7_112
  have u13_52 : T {1, 4, 7} := by
    by_contra hv
    exact c780 h u9_249 hv
  have u14_54 : T {1, 4, 9} := by
    by_contra hv
    exact c808 h u9_249 hv
  have u15_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c31574 h h0 u9_249 hv u1_193 u0_304
  have u16_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7647 h hv u13_52 u3_105 u6_109
  have u17_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1095 h u15_284 hv
  have u18_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1123 h u15_284 hv
  have u19_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4707 h hv u17_73 u3_105 u6_109
  have u20_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32670 h h0 hv n24
  have u21_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c19739 h u9_249 u20_29 hv
  have u22_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c24639 h u15_284 u20_29 hv
  have u23_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31443 h u2_177 u19_141 u20_29 u5_200 u16_162 hv u8_196
  have u24_154 : Q {0, 2, 3, 9} := by
    by_contra hv
    exact c32669 h h0 u20_29 hv n24
  have u25_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c434 h u23_198 u19_141 u16_162 u2_177 hv u8_196 u5_200
  have u26_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c12707 h u23_198 u14_54 u18_75 hv
  have u27_97 : T {3, 6, 9} := by
    by_contra hv
    exact c12684 h u23_198 u22_46 u21_67 hv
  have u28_87 : T {3, 4, 6} := by
    by_contra hv
    exact c12682 h u23_198 u22_46 u21_67 hv
  have u29_60 : T {1, 6, 8} := by
    by_contra hv
    exact c6438 h u24_154 hv u11_102
  have u30_55 : T {1, 5, 6} := by
    by_contra hv
    exact c6430 h u24_154 hv u10_108
  have u31_95 : T {3, 6, 7} := by
    by_contra hv
    exact c11134 h u25_187 u22_46 u21_67 hv
  have u32_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2368 h hv u26_90 u7_112
  have u33_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1955 h hv u27_97 u12_114
  have u34_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2543 h hv u28_87 u31_95 u27_97
  have u35_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2113 h hv u28_87 u31_95 u27_97
  have u36_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2645 h hv u28_87 u12_114
  have u37_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c24703 h u15_284 hv u30_55 u29_60
  have u38_124 : Q {0, 1, 2, 6} := by
    by_contra hv
    exact c31532 h h0 u33_122 u32_125 hv u36_127 u35_123 u34_126
  exact c63 h u38_124 u37_5

theorem c32672 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → ¬ Q {3, 6, 8, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {0, 3, 5, 8} → T {1, 4, 7} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 1, 5, 8} → ¬ T {1, 3, 6} → ¬ T {5, 6, 8} → T {4, 7, 9} → T {0, 5, 8} → T {2, 3, 9} → False := by
  classical
  intro a280 n314 n308 n177 a52 n196 n141 n46 n112 a109 a29 a70
  have u0_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u1_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c22959 h hv a29 a52
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1567 h a280 hv
  have u3_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32207 h h0 a280 hv
  have u4_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c31917 h h0 hv u2_105
  have u5_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7647 h hv a52 u2_105 a109
  have u6_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u3_116 hv n112
  have u7_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31705 h h0 u3_116 hv n112
  have u8_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31443 h n177 n141 a29 u4_200 u5_162 hv n196
  have u9_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c32427 h h0 hv u6_114
  have u10_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c32537 h h0 hv u7_103
  have u11_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c31906 h h0 u8_198 hv a70
  have u12_97 : T {3, 6, 9} := by
    by_contra hv
    exact c12684 h u8_198 n46 u11_67 hv
  have u13_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c1444 h hv u0_237 u1_272 u9_302 n308 u10_313 n314
  exact c1442 h u12_97 u13_181 u0_237 u1_272 u9_302 n308 u10_313 n314

private theorem c32673 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ Q {2, 4, 6, 7} → Q {2, 4, 7, 9} → ¬ Q {1, 4, 6, 7} → Q {0, 2, 3, 9} → False := by
  classical
  intro n116 n280 a284 n245 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1627 h a284 hv
  have u3_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32247 h h0 a284 hv
  have u4_52 : T {1, 4, 7} := by
    by_contra hv
    exact c6426 h a154 hv u3_112
  have u5_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22485 h hv u0_24 u4_52 u2_109
  have u6_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c32277 h h0 hv u2_109
  have u7_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u8_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u9_84 : T {2, 7, 9} := by
    by_contra hv
    exact c1254 h a284 hv
  have u10_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c18969 h hv u7_15 u8_70 u9_84
  have u11_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1123 h a284 hv
  have u12_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20507 h hv u7_15 u8_70 u11_75
  have u13_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4657 h hv u8_70 u11_75 u9_84
  have u14_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1095 h a284 hv
  have u15_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17585 h hv u0_24 u14_73 u2_109
  have u16_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20157 h hv u0_24 u8_70
  have u17_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u18_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c1730 h hv n116
  have u19_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c1732 h hv n116
  have u20_105 : T {4, 6, 7} := by
    by_contra hv
    exact c31635 h h0 hv n116
  have u21_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c846 h hv u13_141 u15_233 u10_243 u16_252 u12_254 u18_256
  have u22_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c6435 h a154 hv u20_105
  have u23_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 n280 n245 u20_105 hv
  have u24_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7647 h hv u4_52 u20_105 u2_109
  have u25_18 : T {0, 3, 6} := by
    by_contra hv
    exact c24632 h a284 hv u22_57
  have u26_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u23_189 u1_49 hv
  have u27_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c32303 h h0 u25_18 u17_21 hv
  have u28_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c32192 h h0 hv u25_18 u17_21
  exact c1157 h u26_78 u24_162 u21_218 u5_268 u28_278 u6_287 u27_289 u19_291

theorem c32674 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 7, 9} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro a284 a29 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c32642 h h0 hv
  have u2_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c32639 h h0 hv
  have u3_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u4_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19177 h hv a29 u3_70
  have u5_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u6_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1095 h a284 hv
  have u7_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1123 h a284 hv
  have u8_84 : T {2, 7, 9} := by
    by_contra hv
    exact c1254 h a284 hv
  have u9_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1627 h a284 hv
  have u10_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32247 h h0 a284 hv
  have u11_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c24639 h a284 a29 hv
  have u12_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c18005 h hv u0_24 u6_73 u9_109
  have u13_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27955 h hv u5_15 u7_75 u8_84
  have u14_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4657 h hv u3_70 u7_75 u8_84
  have u15_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12393 h hv u3_70 u7_75 u8_84
  have u16_52 : T {1, 4, 7} := by
    by_contra hv
    exact c6426 h a154 hv u10_112
  have u17_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9745 h hv u16_52 u6_73 u9_109
  have u18_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22905 h hv u0_24 u16_52 u9_109
  have u19_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28527 h hv u0_24 u16_52 u6_73
  have u20_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c28099 h hv u0_24 u16_52 u6_73
  have u21_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28947 h hv u0_24 u16_52 u6_73
  have u22_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10165 h hv u16_52 u6_73 u9_109
  have u23_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c32672 h h0 hv u21_314 u20_308 u17_177 u16_52 u15_196 u14_141 u11_46 u10_112 u9_109 a29 u3_70
  have u24_116 : T {5, 8, 9} := by
    by_contra hv
    exact c32673 h h0 hv u23_280 a284 u4_245 a154
  have u25_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31636 h h0 hv u24_116
  have u26_57 : T {1, 5, 8} := by
    by_contra hv
    exact c6434 h a154 hv u25_105
  have u27_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c24747 h a284 a29 u26_57 hv
  have u28_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10219 h hv u26_57 u6_73
  have u29_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c24633 h a284 hv u26_57
  have u30_5 : T {0, 1, 6} := by
    by_contra hv
    exact c24626 h a284 hv u27_93
  have u31_96 : T {3, 6, 8} := by
    by_contra hv
    exact c24724 h a284 u29_18 u11_46 hv
  have u32_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c32248 h h0 hv a284 u30_5
  have u33_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c32250 h h0 hv a284 u30_5
  have u34_312 : Q {3, 6, 7, 8} := by
    by_contra hv
    exact c31327 h u21_314 u22_180 hv u31_96 u18_271 u13_307 u12_236
  have u35_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22528 h hv u33_7 u25_105
  have u36_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1749 h u34_312 hv
  have u37_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c32527 h h0 u34_312 hv
  have u38_301 : Q {3, 4, 6, 8} := by
    by_contra hv
    exact c1439 h u34_312 u22_180 u12_236 u18_271 hv u13_307 u21_314
  have u39_50 : ¬ T {1, 4, 5} := by
    intro hv
    exact c28555 h u34_312 u5_15 hv
  have u40_39 : T {1, 2, 5} := by
    by_contra hv
    exact c28618 h u34_312 u32_4 hv u39_50
  have u41_79 : ¬ T {2, 5, 9} := by
    intro hv
    exact c28655 h u34_312 u5_15 u7_75 hv
  have u42_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32397 h h0 hv u36_117
  have u43_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9223 h hv u40_39 u36_117
  have u44_58 : T {1, 5, 9} := by
    by_contra hv
    exact c28680 h u34_312 hv u41_79 u37_104
  have u45_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1584 h u38_301 hv
  have u46_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c27013 h u38_301 hv u44_58
  have u47_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32424 h h0 u38_301 u40_39 hv
  have u48_77 : T {2, 5, 7} := by
    by_contra hv
    exact c27102 h u38_301 u46_13 u47_41 hv
  have u49_71 : T {2, 4, 5} := by
    by_contra hv
    exact c28664 h u34_312 u39_50 hv u37_104
  have u50_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10485 h hv u40_39 u45_106
  have u51_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32507 h h0 hv u45_106
  have u52_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10693 h hv u40_39 u49_71 u48_77
  have u53_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c1399 h hv u1_234 u35_269 u42_299 u20_308 u51_310 u19_311
  exact c306 h a154 u2_133 u43_174 u53_178 u28_181 u50_183 u52_184

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases125
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases125.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32680 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 4, 7, 9} → T {4, 7, 9} → ¬ Q {2, 4, 7, 9} → False := by
  classical
  intro n193 a109 n284
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 n193 a109 hv u0_304
  exact c31574 h h0 u1_249 n284 n193 u0_304

private theorem c32681 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 3, 6} → ¬ T {2, 3, 6} → T {5, 8, 9} → Q {0, 4, 7, 9} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro n46 n67 a116 a193 a29 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u2_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31636 h h0 hv a116
  have u3_57 : T {1, 5, 8} := by
    by_contra hv
    exact c6434 h a154 hv u2_105
  have u4_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21785 h hv a29 u3_57 a116
  have u5_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32407 h h0 hv a116
  have u6_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h a193 hv
  have u7_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u8_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h a193 hv
  have u9_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c15857 h hv u7_21 u6_26 u8_35
  have u10_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15155 h hv u7_21 u6_26 u8_35
  have u11_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u12_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19357 h hv u11_15 u7_21 u8_35
  have u13_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18655 h hv u11_15 u7_21 u8_35
  have u14_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20055 h hv u11_15 u7_21 u6_26
  have u15_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20895 h hv u11_15 u7_21 u6_26
  have u16_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c32674 h h0 hv a29 a154
  have u17_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31573 h h0 a193 u16_284 hv u1_304
  have u18_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u19_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20157 h hv u0_24 u18_70
  have u20_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c684 h hv n46
  have u21_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c688 h hv n46
  have u22_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11892 h a193 n46 hv
  have u23_91 : T {3, 5, 6} := by
    by_contra hv
    exact c11982 h a193 n46 n67 hv
  have u24_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c12007 h a193 u3_57 u22_78 hv
  have u25_96 : T {3, 6, 8} := by
    by_contra hv
    exact c11984 h a193 n46 n67 hv
  have u26_12 : T {0, 2, 6} := by
    by_contra hv
    exact c19726 h u17_249 hv u24_93
  have u27_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c19725 h u17_249 hv u25_96
  have u28_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c19729 h u17_249 hv u23_91
  have u29_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9045 h hv u3_57 u22_78 a116
  have u30_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16885 h hv a29 u22_78 a116
  have u31_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c32382 h h0 hv u26_12 u11_15
  have u32_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c32443 h h0 hv u26_12 u11_15
  have u33_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c1307 h hv u29_172 u30_228 u4_263 u31_297 u5_300 u32_303 u1_304
  have u34_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21126 h hv u27_11 u33_88
  have u35_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20288 h hv u28_14 u33_88
  have u36_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c889 h hv u9_221 u21_236 u12_246 u19_252 u15_257 u34_259
  have u37_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c814 h hv u10_216 u20_231 u13_241 u14_251 u19_252 u35_253
  have u38_60 : ¬ T {1, 6, 8} := by
    intro hv
    exact c887 h hv u36_144 u9_221 u21_236 u12_246 u19_252 u15_257 u34_259
  have u39_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c812 h hv u37_139 u10_216 u20_231 u13_241 u14_251 u19_252 u35_253
  exact c11932 h a193 n46 u39_55 u38_60

private theorem c32682 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 8, 9} → ¬ T {5, 6, 8} → ¬ Q {2, 4, 6, 7} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro a116 n112 n280 a29 a154
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u3_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c32674 h h0 hv a29 a154
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv n112
  have u5_193 : Q {0, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 hv u4_109 u3_284
  have u6_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h u5_193 hv
  have u7_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u8_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h u5_193 hv
  have u9_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c17957 h hv u7_15 u8_26 u6_35
  have u10_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17255 h hv u7_15 u8_26 u6_35
  have u11_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u12_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c15857 h hv u11_21 u8_26 u6_35
  have u13_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15155 h hv u11_21 u8_26 u6_35
  have u14_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19357 h hv u7_15 u11_21 u6_35
  have u15_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18655 h hv u7_15 u11_21 u6_35
  have u16_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20055 h hv u7_15 u11_21 u8_26
  have u17_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20895 h hv u7_15 u11_21 u8_26
  have u18_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31573 h h0 u5_193 u3_284 hv u2_304
  have u19_52 : T {1, 4, 7} := by
    by_contra hv
    exact c6426 h a154 hv n112
  have u20_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c22959 h hv a29 u19_52
  have u21_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22197 h hv u1_24 u19_52 u4_109
  have u22_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22905 h hv u1_24 u19_52 u4_109
  have u23_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13853 h hv a29 u4_109
  have u24_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u0_49 n112
  have u25_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u26_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20157 h hv u1_24 u25_70
  have u27_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31636 h h0 hv a116
  have u28_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6005 h hv u19_52 a116
  have u29_57 : T {1, 5, 8} := by
    by_contra hv
    exact c6434 h a154 hv u27_105
  have u30_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21645 h hv a29 u29_57 a116
  have u31_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21785 h hv a29 u29_57 a116
  have u32_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22781 h hv a29 u29_57 a116
  have u33_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c992 h hv u28_151 u23_207 u30_262 u21_266 u32_270 u22_271 u20_272
  have u34_46 : T {1, 3, 6} := by
    by_contra hv
    exact c32681 h h0 hv u33_67 a116 u5_193 a29 a154
  have u35_48 : ¬ T {1, 3, 8} := by
    intro hv
    exact c31853 h h0 u5_193 hv u34_46
  have u36_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c31851 h h0 u5_193 hv u34_46
  have u37_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c11893 h u5_193 u34_46 hv
  have u38_76 : T {2, 5, 6} := by
    by_contra hv
    exact c11894 h u5_193 u35_48 hv
  have u39_81 : T {2, 6, 8} := by
    by_contra hv
    exact c11890 h u5_193 u36_45 hv
  have u40_18 : T {0, 3, 6} := by
    by_contra hv
    exact c19732 h u18_249 hv u37_78
  have u41_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c19735 h u18_249 hv u38_76
  have u42_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c11963 h u5_193 hv u38_76 u39_81
  have u43_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c19731 h u18_249 hv u39_81
  have u44_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14685 h hv u40_18 a116
  have u45_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c32182 h h0 hv u40_18 u11_21
  have u46_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c32243 h h0 hv u40_18 u11_21
  have u47_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c1082 h hv u24_157 u44_213 u31_263 u45_277 n280 u46_283 u3_284
  have u48_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20294 h hv u41_20 u47_73
  have u49_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21132 h hv u43_17 u47_73
  have u50_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c814 h hv u13_216 u10_231 u15_241 u16_251 u26_252 u48_253
  have u51_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c889 h hv u12_221 u9_236 u14_246 u26_252 u17_257 u49_259
  have u52_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c812 h hv u50_139 u13_216 u10_231 u15_241 u16_251 u26_252 u48_253
  have u53_60 : ¬ T {1, 6, 8} := by
    intro hv
    exact c887 h hv u51_144 u12_221 u9_236 u14_246 u26_252 u17_257 u49_259
  exact c11930 h u5_193 u42_40 u52_55 u53_60

private theorem c32683 (h : TenSystem T Q) :
    ¬ Q {1, 5, 8, 9} → ¬ Q {1, 5, 7, 8} → T {1, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 2, 5, 8} → False := by
  classical
  intro n256 n254 a57 n243 n252 n233 n218
  have u0_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c842 h a57 hv n218 n233 n243 n252 n254 n256
  exact c844 h u0_141 n218 n233 n243 n252 n254 n256

theorem c32684 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 8} → ¬ Q {2, 4, 6, 7} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro n112 n280 a29 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u2_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c32674 h h0 hv a29 a154
  have u3_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u4_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20157 h hv u0_24 u3_70
  have u5_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u6_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv n112
  have u8_193 : Q {0, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 hv u7_109 u2_284
  have u9_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h u8_193 hv
  have u10_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h u8_193 hv
  have u11_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31573 h h0 u8_193 u2_284 hv u1_304
  have u12_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20475 h hv u6_15 u5_21 u9_26
  have u13_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c18937 h hv u6_15 u5_21 u10_35
  have u14_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17537 h hv u6_15 u9_26 u10_35
  have u15_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15437 h hv u5_21 u9_26 u10_35
  have u16_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32682 h h0 hv n112 n280 a29 a154
  have u17_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c19739 h u11_249 a29 hv
  have u18_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c1730 h hv u16_116
  have u19_57 : T {1, 5, 8} := by
    by_contra hv
    exact c11898 h u8_193 hv u17_67
  exact c32683 h u18_256 u12_254 u19_57 u13_243 u4_252 u14_233 u15_218

private theorem c32686 (h : TenSystem T Q) :
    ¬ T {2, 3, 6} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ T {1, 4, 7} → ¬ T {4, 7, 9} → T {0, 5, 8} → False := by
  classical
  intro n67 n187 n198 n177 n162 n52 n109 a29
  have u0_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4604 h hv n67 n109
  have u1_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12878 h hv n52 n67
  have u2_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32648 h u0_141 n187 hv n198 a29 n177 n162
  exact c432 h u2_196 u0_141 n162 n177 n187 n198 u1_200

theorem c32687 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 5, 8} → T {5, 6, 8} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro a57 a112 a29 a154
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c6427 h a154 hv a112
  have u3_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u4_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c3909 h hv u3_70 a112
  have u5_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c31847 h h0 hv a112
  have u6_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u7_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c6435 h a154 a57 hv
  have u8_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11337 h hv a57 u3_70
  have u9_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c6535 h a154 a57 a112 hv
  have u10_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c6531 h a154 a57 hv a112
  have u11_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u7_105 hv
  have u12_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 u7_105
  have u13_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9746 h hv u2_52 u7_105 u6_109
  have u14_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u9_114
  have u15_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c1533 h hv u10_103
  have u16_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6947 h hv a57 a112 u11_116
  have u17_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9047 h hv a57 a112 u11_116
  have u18_67 : T {2, 3, 6} := by
    by_contra hv
    exact c32686 h hv u15_187 u14_198 u13_177 u12_162 u2_52 u6_109 a29
  have u19_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c31785 h h0 hv u18_67 u3_70
  have u20_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c31846 h h0 hv u18_67 u3_70
  exact c347 h u1_24 u4_136 u16_157 u17_172 u19_186 u8_189 u20_192 u5_193

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases126
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases126.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32688 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → ¬ Q {2, 4, 6, 7} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro n103 n280 a29 a154
  have u0_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u1_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19177 h hv a29 u0_70
  have u2_112 : T {5, 6, 8} := by
    by_contra hv
    exact c32684 h h0 hv n280 a29 a154
  have u3_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c32687 h h0 hv u2_112 a29 a154
  have u4_105 : T {4, 6, 7} := by
    by_contra hv
    exact c6434 h a154 u3_57 hv
  have u5_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 n280 u1_245 u4_105 hv
  have u6_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c31815 h h0 u5_189 hv u0_70
  have u7_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c988 h hv u6_66
  have u8_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c31555 h h0 u5_189 hv n280 u1_245
  have u9_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1419 h u8_300 hv
  have u10_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u4_105 hv
  have u11_93 : T {3, 5, 8} := by
    by_contra hv
    exact c11442 h u5_189 u3_57 hv u10_116
  have u12_31 : T {0, 6, 7} := by
    by_contra hv
    exact c459 h u5_189 hv
  have u13_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c14977 h hv u12_31 u11_93
  have u14_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32517 h h0 hv u4_105
  have u15_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c847 h hv u3_57
  have u16_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u17_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14689 h hv u16_21 u2_112
  have u18_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u2_112
  have u19_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c32674 h h0 hv a29 a154
  have u20_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u21_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv n103
  have u22_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 n103 hv
  have u23_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31707 h h0 u10_116 hv n103
  have u24_59 : T {1, 6, 7} := by
    by_contra hv
    exact c6436 h a154 hv n103
  have u25_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13567 h hv a29 u22_118
  have u26_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1947 h hv u11_93 u22_118
  have u27_214 : ¬ Q {1, 2, 4, 8} := by
    intro hv
    exact c14941 h hv u12_31 u9_95 u22_118
  have u28_211 : ¬ Q {1, 2, 4, 5} := by
    intro hv
    exact c14497 h hv u12_31 u9_95 u22_118
  have u29_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c32227 h h0 hv u23_114
  have u30_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22075 h hv a29 u2_112 u23_114
  have u31_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7237 h hv u11_93 u2_112 u23_114
  have u32_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c14549 h hv u16_21 u23_114
  have u33_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9763 h hv u24_59 u4_105 u22_118
  have u34_285 : ¬ Q {2, 4, 8, 9} := by
    intro hv
    exact c24895 h hv u12_31 u24_59 u9_95
  have u35_279 : ¬ Q {2, 4, 5, 9} := by
    intro hv
    exact c24039 h hv u12_31 u24_59 u9_95
  have u36_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c557 h hv u26_122 u25_205 u28_211 u32_212 u17_213 u27_214 u13_215
  have u37_75 : ¬ T {2, 4, 9} := by
    intro hv
    exact c1112 h hv u31_159 u13_215 u30_265 u35_279 u29_282 u19_284 u34_285
  have u38_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c32591 h u7_268 u15_233 u11_93 u14_311 u33_177 hv u21_298
  have u39_26 : T {0, 4, 9} := by
    by_contra hv
    exact c27970 h u38_307 hv u37_75 u18_109
  have u40_35 : T {0, 7, 9} := by
    by_contra hv
    exact c27860 h u38_307 hv u36_38
  exact c27901 h u38_307 u20_15 u39_26 u40_35

theorem c32689 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 4, 6, 7} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro n280 a29 a154
  have u0_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c32674 h h0 hv a29 a154
  have u1_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u2_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19177 h hv a29 u1_70
  have u3_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u4_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u5_112 : T {5, 6, 8} := by
    by_contra hv
    exact c32684 h h0 hv n280 a29 a154
  have u6_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14689 h hv u3_21 u5_112
  have u7_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c32687 h h0 hv u5_112 a29 a154
  have u8_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c843 h hv u7_57
  have u9_105 : T {4, 6, 7} := by
    by_contra hv
    exact c6434 h a154 u7_57 hv
  have u10_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u9_105 hv
  have u11_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c31917 h h0 hv u9_105
  have u12_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 n280 u2_245 u9_105 hv
  have u13_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h u12_189 hv
  have u14_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c31555 h h0 u12_189 hv n280 u2_245
  have u15_93 : T {3, 5, 8} := by
    by_contra hv
    exact c11442 h u12_189 u7_57 hv u10_116
  have u16_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16233 h hv u13_23 u15_93
  have u17_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h u14_300 hv
  have u18_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c32412 h h0 u14_300 u4_15 hv
  have u19_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c163 h hv u18_11
  have u20_103 : T {4, 5, 8} := by
    by_contra hv
    exact c32688 h h0 hv n280 a29 a154
  have u21_293 : ¬ Q {2, 6, 7, 9} := by
    intro hv
    exact c32337 h h0 hv u20_103
  have u22_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31704 h h0 u5_112 u20_103 hv
  have u23_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c23351 h hv a29 u20_103 u5_112
  have u24_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8513 h hv u15_93 u20_103 u5_112
  have u25_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14083 h hv a29 u20_103 u5_112
  have u26_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15669 h hv u3_21 u20_103
  have u27_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2463 h hv u15_93 u20_103 u5_112
  have u28_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u22_114
  have u29_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u22_114
  have u30_51 : T {1, 4, 6} := by
    by_contra hv
    exact c6424 h a154 hv u22_114
  have u31_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9739 h hv u30_51 u9_105 u29_107
  have u32_223 : ¬ Q {1, 2, 7, 8} := by
    intro hv
    exact c16185 h hv u13_23 u17_87 u29_107
  have u33_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c15337 h hv u13_23 u17_87 u29_107
  have u34_290 : ¬ Q {2, 5, 7, 9} := by
    intro hv
    exact c25579 h hv u13_23 u30_51 u17_87
  have u35_295 : ¬ Q {2, 7, 8, 9} := by
    intro hv
    exact c26287 h hv u13_23 u30_51 u17_87
  have u36_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c31443 h u31_177 u8_141 a29 u11_200 u19_162 u28_198 hv
  have u37_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c602 h hv u27_125 u25_208 u6_213 u33_217 u26_220 u32_223 u16_224
  have u38_84 : ¬ T {2, 7, 9} := by
    intro hv
    exact c1247 h hv u24_168 u16_224 u23_274 u0_284 u34_290 u21_293 u35_295
  have u39_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c31886 h h0 hv u1_70 u36_196
  exact c12380 h u36_196 u37_41 u39_68 u38_84

private theorem c32690 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 8} → T {5, 6, 8} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro a103 a112 a29 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u2_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c6427 h a154 hv a112
  have u3_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u4_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32689 h h0 hv a29 a154
  have u5_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u4_280 hv
  have u6_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32207 h h0 u4_280 hv
  have u7_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u8_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c24075 h u4_280 u7_21 hv
  have u9_93 : T {3, 5, 8} := by
    by_contra hv
    exact c24184 h u4_280 u8_57 hv u6_116
  have u10_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5173 h hv u5_73 u9_93
  have u11_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c15953 h hv u0_24 u9_93
  have u12_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c32212 h h0 u4_280 hv u7_21
  have u13_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c253 h hv u12_17
  have u14_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u15_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1567 h u4_280 hv
  have u16_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4609 h hv u14_70 u15_105
  have u17_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c31917 h h0 hv u15_105
  have u18_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c32137 h h0 hv a103
  have u19_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31704 h h0 a112 a103 hv
  have u20_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u19_114
  have u21_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u19_114
  have u22_51 : T {1, 4, 6} := by
    by_contra hv
    exact c6424 h a154 hv u19_114
  have u23_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7639 h hv u22_51 u15_105 u21_107
  have u24_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c31443 h u13_177 u16_141 a29 u17_200 u23_162 u20_198 hv
  have u25_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c31886 h h0 hv u14_70 u24_196
  have u26_88 : T {3, 4, 7} := by
    by_contra hv
    exact c12422 h u24_196 u2_52 hv u3_109
  have u27_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c432 h u24_196 u16_141 u23_162 u13_177 hv u20_198 u17_200
  have u28_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20399 h hv u0_24 u5_73 u26_88
  have u29_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21247 h hv u0_24 u5_73 u26_88
  have u30_61 : T {1, 6, 9} := by
    by_contra hv
    exact c11058 h u27_187 hv u25_68
  have u31_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c910 h hv u10_145 u11_222 u1_237 u28_253 u18_258 u29_259
  exact c902 h u30_61 u10_145 u11_222 u1_237 u31_247 u28_253 u18_258 u29_259

theorem c32691 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro a112 a29 a154
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32689 h h0 hv a29 a154
  have u3_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u4_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c32213 h h0 u2_280 hv u3_21
  have u5_58 : T {1, 5, 9} := by
    by_contra hv
    exact c24072 h u2_280 u4_20 hv
  have u6_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c32212 h h0 u2_280 hv u3_21
  have u7_64 : T {1, 8, 9} := by
    by_contra hv
    exact c24070 h u2_280 u6_17 hv
  have u8_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c24151 h u2_280 hv u5_58 u7_64
  have u9_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32207 h h0 u2_280 hv
  have u10_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c24075 h u2_280 u3_21 hv
  have u11_93 : T {3, 5, 8} := by
    by_contra hv
    exact c24184 h u2_280 u10_57 hv u9_116
  have u12_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c253 h hv u6_17
  have u13_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1567 h u2_280 hv
  have u14_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32517 h h0 hv u13_105
  have u15_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u2_280 hv
  have u16_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17583 h hv u1_24 u15_73 u13_105
  have u17_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u18_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19177 h hv a29 u17_70
  have u19_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u20_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32690 h h0 hv a112 a29 a154
  have u21_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv u20_103
  have u22_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 u20_103 hv
  have u23_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31707 h h0 u9_116 hv u20_103
  have u24_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7828 h hv u0_49 u20_103
  have u25_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c10042 h hv u10_57 u20_103 u9_116
  have u26_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22784 h hv u10_57 u20_103 u9_116
  have u27_59 : T {1, 6, 7} := by
    by_contra hv
    exact c6436 h a154 hv u20_103
  have u28_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13567 h hv a29 u22_118
  have u29_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31722 h h0 hv u13_105 u22_118
  have u30_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c31724 h h0 hv u13_105 u22_118
  have u31_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22075 h hv a29 a112 u23_114
  have u32_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22505 h hv u27_59 u13_105 u22_118
  have u33_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c1653 h hv u29_111
  have u34_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c1659 h hv u29_111
  have u35_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21828 h hv u8_8 u29_111
  have u36_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c1743 h hv u30_117
  have u37_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c1749 h hv u30_117
  have u38_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c21408 h hv u8_8 u30_117
  have u39_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c32591 h u32_268 u16_233 u11_93 u14_311 u12_177 hv u21_298
  have u40_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c27857 h u39_307 u1_24 hv
  have u41_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c32482 h h0 u39_307 u19_15 hv
  have u42_63 : T {1, 7, 9} := by
    by_contra hv
    exact c27928 h u39_307 u8_8 u40_43 hv
  have u43_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c140 h hv u41_10
  have u44_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28690 h hv u41_10 u10_57
  have u45_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17762 h hv u41_10 u9_116
  have u46_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21553 h hv a29 u42_63
  have u47_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c972 h hv u43_149 u28_205 u38_261 u46_262 u35_264 u31_265
  have u48_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c962 h hv u43_149 u28_205 u38_261 u46_262 u47_263 u35_264 u31_265
  have u49_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1420 h hv u25_179 u45_235 u26_270 u34_306 u37_312 u44_313
  have u50_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4882 h hv u48_65 u9_116
  have u51_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13160 h hv u10_57 u48_65
  have u52_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u2_280 u18_245 hv u49_300
  exact c460 h u52_189 u50_143 u24_164 u25_179 u33_195 u36_201 u51_202

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases127
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases127.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32692 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 5, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro a29 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u2_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u3_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u4_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u5_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32689 h h0 hv a29 a154
  have u6_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u5_280 hv
  have u7_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1567 h u5_280 hv
  have u8_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32207 h h0 u5_280 hv
  have u9_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c32212 h h0 u5_280 hv u3_21
  have u10_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4609 h hv u2_70 u7_105
  have u11_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c253 h hv u9_17
  have u12_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32691 h h0 hv a29 a154
  have u13_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c1668 h hv u12_112
  have u14_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u12_112
  have u15_52 : T {1, 4, 7} := by
    by_contra hv
    exact c6426 h a154 hv u12_112
  have u16_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31709 h h0 u8_116 hv u12_112
  have u17_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31705 h h0 u8_116 hv u12_112
  have u18_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13853 h hv a29 u14_109
  have u19_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17297 h hv u0_24 u6_73 u14_109
  have u20_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c18005 h hv u0_24 u6_73 u14_109
  have u21_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c28099 h hv u0_24 u15_52 u6_73
  have u22_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28947 h hv u0_24 u15_52 u6_73
  have u23_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16649 h hv u4_15 u16_114
  have u24_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17769 h hv u4_15 u17_103
  have u25_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c679 h hv u18_207 u23_227 u19_231 u24_235 u20_236 u1_237
  have u26_46 : T {1, 3, 6} := by
    by_contra hv
    exact c32672 h h0 u5_280 u22_314 u21_308 u11_177 u15_52 u13_196 u10_141 hv u12_112 u14_109 a29 u2_70
  exact c677 h u26_46 u25_130 u18_207 u23_227 u19_231 u24_235 u20_236 u1_237

private theorem c32693 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 7} → ¬ T {5, 6, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro a105 n112 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv n112
  have u3_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c32692 h h0 hv a154
  have u4_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 a105 hv
  have u5_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c6435 h a154 hv a105
  have u6_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv a105 u2_109
  have u7_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv a105 u2_109
  have u8_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13773 h hv u0_24 a105 u2_109
  have u9_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14203 h hv u0_24 a105 u2_109
  have u10_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14086 h hv u3_29 n112 u4_116
  have u11_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13640 h hv u3_29 n112 u4_116
  have u12_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c24748 h hv u3_29 u5_57 n112
  have u13_55 : T {1, 5, 6} := by
    by_contra hv
    exact c6430 h a154 hv u6_108
  have u14_60 : T {1, 6, 8} := by
    by_contra hv
    exact c6438 h a154 hv u7_102
  have u15_207 : Q {1, 2, 3, 6} := by
    by_contra hv
    exact c31535 h h0 u8_206 u9_209 u1_210 hv u10_208 u11_205
  have u16_193 : Q {0, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 hv u2_109 u12_284
  have u17_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c11933 h u16_193 hv u13_55 u14_60
  exact c680 h u15_207 u17_46

private theorem c32694 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 4, 7, 9} → T {1, 5, 8} → T {4, 7, 9} → ¬ T {0, 5, 8} → False := by
  classical
  intro n284 a57 a109 n29
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_193 : Q {0, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 hv a109 n284
  have u2_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31573 h h0 u1_193 n284 hv u0_304
  have u3_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c11899 h u1_193 a57 hv
  exact c19738 h u2_249 n29 u3_67

private theorem c32695 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 8} → Q {0, 2, 3, 9} → False := by
  classical
  intro n112 a154
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c32692 h h0 hv a154
  have u2_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv u1_29
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv n112
  have u4_52 : T {1, 4, 7} := by
    by_contra hv
    exact c6426 h a154 hv n112
  have u5_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32693 h h0 hv n112 a154
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u5_105 hv
  have u7_57 : T {1, 5, 8} := by
    by_contra hv
    exact c6434 h a154 hv u5_105
  have u8_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c32694 h h0 hv u7_57 u3_109 u1_29
  have u9_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1095 h u8_284 hv
  have u10_46 : T {1, 3, 6} := by
    by_contra hv
    exact c24638 h u8_284 u1_29 hv
  have u11_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28527 h hv u0_24 u4_52 u9_73
  have u12_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25619 h hv u0_24 u10_46
  exact c31353 h h0 u6_116 u2_200 u11_311 u12_291

theorem c32696 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 3, 9} → False := by
  classical
  intro a154
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u3_15 : T {0, 2, 9} := by
    by_contra hv
    exact c215 h a154 hv
  have u4_21 : T {0, 3, 9} := by
    by_contra hv
    exact c305 h a154 hv
  have u5_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1038 h a154 hv
  have u6_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20157 h hv u1_24 u5_70
  have u7_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c32692 h h0 hv a154
  have u8_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c431 h hv u7_29
  have u9_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv u7_29 u0_49
  have u10_112 : T {5, 6, 8} := by
    by_contra hv
    exact c32695 h h0 hv a154
  have u11_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u10_112
  have u12_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c6427 h a154 hv u10_112
  have u13_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16789 h hv u3_15 u10_112
  have u14_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14689 h hv u4_21 u10_112
  have u15_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c32631 h h0 u6_252 hv u8_196 u10_112
  have u16_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c776 h hv u12_52
  have u17_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1391 h u15_307 hv
  have u18_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c27857 h u15_307 u1_24 hv
  have u19_73 : T {2, 4, 7} := by
    by_contra hv
    exact c27964 h u15_307 u12_52 hv u11_109
  have u20_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c32482 h h0 u15_307 u3_15 hv
  have u21_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c32483 h h0 u15_307 u3_15 hv
  have u22_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c27849 h u15_307 hv u19_73
  have u23_287 : Q {2, 5, 6, 8} := by
    by_contra hv
    exact c31589 h h0 u15_307 u6_252 u8_196 hv
  have u24_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5173 h hv u19_73 u17_93
  have u25_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c637 h hv u18_43
  have u26_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26876 h hv u7_29 u18_43
  have u27_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c138 h hv u20_10
  have u28_78 : T {2, 5, 8} := by
    by_contra hv
    exact c1166 h u23_287 hv
  have u29_88 : T {3, 4, 7} := by
    by_contra hv
    exact c25048 h u23_287 u22_8 hv
  have u30_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c32283 h h0 u23_287 hv u4_21
  have u31_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c32282 h h0 u23_287 hv u4_21
  have u32_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c31555 h h0 hv u26_300 u9_280 u16_245
  have u33_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c228 h hv u31_16
  have u34_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31281 h h0 u9_280 u16_245 hv u32_189
  have u35_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u34_105 hv
  have u36_57 : T {1, 5, 8} := by
    by_contra hv
    exact c6434 h a154 hv u34_105
  have u37_108 : T {4, 7, 8} := by
    by_contra hv
    exact c6502 h a154 u12_52 u34_105 hv
  have u38_102 : T {4, 5, 7} := by
    by_contra hv
    exact c6498 h a154 u12_52 hv u34_105
  have u39_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31710 h h0 u10_112 hv u35_116
  have u40_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c3865 h hv u28_78 u17_93 u35_116
  have u41_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10219 h hv u36_57 u19_73
  have u42_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13275 h hv u36_57 u28_78 u17_93
  have u43_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11727 h hv u36_57 u28_78 u17_93
  have u44_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8119 h hv u36_57 u29_88
  have u45_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u37_108 hv
  have u46_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c31887 h h0 hv u37_108
  have u47_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c6431 h a154 hv u37_108
  have u48_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31630 h h0 u38_102 hv
  have u49_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c31947 h h0 hv u38_102
  have u50_60 : ¬ T {1, 6, 8} := by
    intro hv
    exact c6439 h a154 hv u38_102
  have u51_51 : T {1, 4, 6} := by
    by_contra hv
    exact c6424 h a154 hv u39_114
  have u52_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c482 h hv u24_145 u44_166 u41_181 u43_191 u46_197 u42_202 u49_203
  have u53_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c16926 h hv u21_13 u45_113
  have u54_214 : ¬ Q {1, 2, 4, 8} := by
    intro hv
    exact c14826 h hv u30_19 u45_113
  have u55_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c819 h hv u47_55
  have u56_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16504 h hv u21_13 u48_119
  have u57_211 : ¬ Q {1, 2, 4, 5} := by
    intro hv
    exact c14404 h hv u30_19 u48_119
  have u58_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c894 h hv u50_60
  have u59_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13574 h hv u52_33 u39_114
  have u60_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c655 h hv u33_128 u59_205 u56_226 u13_228 u53_229 u2_230
  have u61_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c565 h hv u27_122 u59_205 u57_211 u14_213 u54_214 u25_215
  have u62_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c766 h hv u40_135 u61_212 u60_227 u55_241 u16_245 u58_246
  exact c752 h u51_51 u40_135 u61_212 u60_227 u55_241 u16_245 u58_246 u62_247

theorem c32697 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → T {5, 8, 9} → ¬ Q {0, 5, 8, 9} → False := by
  classical
  intro n311 n256 a116 n200
  have u0_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 a116 n200 n311 hv
  exact c31606 h h0 u0_291 n256 n200 n311

theorem c32698 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 4, 7} → T {1, 5, 8} → ¬ T {1, 3, 6} → ¬ T {4, 6, 7} → T {5, 6, 8} → ¬ Q {0, 5, 8, 9} → False := by
  classical
  intro n52 a57 n46 n105 a112 n200
  have u0_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u3_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u4_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u5_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6247 h hv a57 a112 u4_116
  have u6_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5801 h hv a57 a112 u4_116
  have u7_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c686 h hv n46
  have u8_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c682 h hv n46
  have u9_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u10_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31665 h h0 hv u9_109 n105
  have u11_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31630 h h0 u10_102 hv
  have u12_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31669 h h0 hv u9_109 n105
  have u13_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u12_108 hv
  have u14_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c772 h hv n52
  have u15_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5932 h hv n52 n105 u9_109
  have u16_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6362 h hv n52 n105 u9_109
  have u17_151 : Q {0, 2, 3, 6} := by
    by_contra hv
    exact c31534 h h0 u16_153 u15_150 u6_149 u0_154 u5_152 hv
  have u18_12 : T {0, 2, 6} := by
    by_contra hv
    exact c170 h u17_151 hv
  have u19_67 : T {2, 3, 6} := by
    by_contra hv
    exact c993 h u17_151 hv
  have u20_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20719 h hv u1_24 u19_67
  have u21_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32697 h h0 hv u20_256 u4_116 n200
  have u22_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31607 h h0 hv n200 u20_256 u21_311
  have u23_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c32521 h h0 hv u18_12 u21_311
  have u24_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c32523 h h0 hv u18_12 u21_311
  have u25_78 : T {2, 5, 8} := by
    by_contra hv
    exact c1170 h u22_291 hv
  have u26_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18182 h hv u23_10 u13_113
  have u27_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17342 h hv u23_10 u11_119
  have u28_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c16926 h hv u24_13 u13_113
  have u29_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16504 h hv u24_13 u11_119
  have u30_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3307 h hv u25_78 a112 u4_116
  have u31_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c2861 h hv u25_78 a112 u4_116
  have u32_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c651 h hv u31_128 u29_226 u8_227 u14_228 u28_229 u2_230
  have u33_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c647 h hv u31_128 u32_205 u29_226 u8_227 u14_228 u28_229 u2_230
  have u34_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c696 h hv u30_131 u14_228 u27_232 u7_235 u26_238 u3_239
  have u35_47 : T {1, 3, 7} := by
    by_contra hv
    exact c25668 h u22_291 u33_44 n46 hv
  exact c31315 h u26_238 u35_47 u3_239 u14_228 u27_232 u7_235 u34_208

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases128
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases128.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32699 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → T {1, 4, 7} → ¬ Q {0, 1, 3, 6} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  classical
  intro a311 a52 n130 n105 n109
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c32639 h h0 hv
  have u2_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u3_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c28419 h a311 u0_24 hv
  have u4_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c28527 h a311 u0_24 a52 hv
  have u5_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28413 h a311 hv a52
  have u6_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28502 h a311 u5_12 u3_40 hv
  have u7_80 : T {2, 6, 7} := by
    by_contra hv
    exact c28504 h a311 u5_12 u3_40 hv
  have u8_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c2992 h hv u4_73 n105 n109
  have u9_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3422 h hv u4_73 n105 n109
  have u10_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3205 h hv u6_72 u2_116
  have u11_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c2791 h hv u7_80 u2_116
  exact c31533 h h0 u8_129 u9_132 u11_128 u1_133 u10_131 n130

private theorem c32700 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 4, 7} → ¬ T {1, 3, 6} → ¬ T {4, 6, 7} → T {5, 6, 8} → ¬ Q {0, 5, 8, 9} → False := by
  classical
  intro a52 n46 n105 a112 n200
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u2_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u3_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c686 h hv n46
  have u4_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c682 h hv n46
  have u5_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c678 h hv n46
  have u6_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u7_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31665 h h0 hv u6_109 n105
  have u8_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31630 h h0 u7_102 hv
  have u9_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31669 h h0 hv u6_109 n105
  have u10_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u9_108 hv
  have u11_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u12_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32699 h h0 hv a52 u5_130 n105 u6_109
  have u13_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u11_116 n200 u12_311 hv
  have u14_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c32697 h h0 u12_311 hv u11_116 n200
  have u15_78 : T {2, 5, 8} := by
    by_contra hv
    exact c1170 h u13_291 hv
  have u16_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c25613 h u13_291 hv a52
  have u17_87 : T {3, 4, 6} := by
    by_contra hv
    exact c25702 h u13_291 u16_18 n46 hv
  have u18_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c20719 h u14_256 u0_24 hv
  have u19_95 : T {3, 6, 7} := by
    by_contra hv
    exact c20804 h u14_256 u16_18 u18_67 hv
  have u20_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16889 h hv u15_78 a112 u11_116
  have u21_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3307 h hv u15_78 a112 u11_116
  have u22_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c2861 h hv u15_78 a112 u11_116
  have u23_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c20709 h u14_256 hv u17_87
  have u24_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c20705 h u14_256 hv u19_95
  have u25_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c16926 h hv u23_13 u10_113
  have u26_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16504 h hv u23_13 u8_119
  have u27_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18182 h hv u24_10 u10_113
  have u28_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17342 h hv u24_10 u8_119
  have u29_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c651 h hv u22_128 u26_226 u4_227 u20_228 u25_229 u1_230
  have u30_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c647 h hv u22_128 u29_205 u26_226 u4_227 u20_228 u25_229 u1_230
  have u31_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c696 h hv u21_131 u20_228 u28_232 u3_235 u27_238 u2_239
  have u32_47 : T {1, 3, 7} := by
    by_contra hv
    exact c25668 h u13_291 u30_44 n46 hv
  exact c31315 h u27_238 u32_47 u2_239 u20_228 u28_232 u3_235 u31_208

private theorem c32701 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 3, 6} → ¬ T {4, 6, 7} → T {5, 6, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro n46 n105 a112 n29
  have u0_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u3_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31665 h h0 hv u2_109 n105
  have u4_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c32347 h h0 hv u3_102
  have u5_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c32547 h h0 hv u3_102
  have u6_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31630 h h0 u3_102 hv
  have u7_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31669 h h0 hv u2_109 n105
  have u8_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23047 h hv u1_24 u3_102 u7_108
  have u9_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c16047 h hv u1_24 u3_102 u7_108
  have u10_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c32287 h h0 hv u7_108
  have u11_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c32487 h h0 hv u7_108
  have u12_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u7_108 hv
  have u13_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u14_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31710 h h0 a112 hv u13_116
  have u15_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31706 h h0 a112 hv u13_116
  have u16_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c1563 h hv n105
  have u17_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c31847 h h0 hv a112
  have u18_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv n29
  have u19_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c32700 h h0 hv n46 n105 a112 u18_200
  have u20_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c768 h hv u19_52
  have u21_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c32698 h h0 u19_52 hv n46 n105 a112 u18_200
  have u22_293 : ¬ Q {2, 6, 7, 9} := by
    intro hv
    exact c26016 h hv n29 u21_57 u15_103
  have u23_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28816 h hv n29 u21_57 u15_103
  have u24_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27268 h hv n29 u21_57 u14_114
  have u25_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24468 h hv n29 u21_57 u14_114
  have u26_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10330 h hv u21_57 u15_103 u14_114
  have u27_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8230 h hv u21_57 u15_103 u14_114
  have u28_82 : ¬ T {2, 6, 9} := by
    intro hv
    exact c1217 h hv u27_166 u9_222 u8_272 u25_282 u10_288 u22_293 u4_294
  have u29_97 : ¬ T {3, 6, 9} := by
    intro hv
    exact c1442 h hv u26_181 u0_237 u8_272 u24_302 u11_308 u23_313 u5_314
  have u30_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8952 h hv u21_57 u28_82
  have u31_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6852 h hv u21_57 u29_97
  have u32_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c11032 h hv u28_82 u29_97 u6_119
  have u33_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c11880 h hv u28_82 u29_97 u12_113
  exact c347 h u1_24 u20_136 u31_157 u30_172 u32_186 u16_189 u33_192 u17_193

private theorem c32702 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 4, 7} → ¬ Q {0, 2, 3, 6} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 3, 4} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  classical
  intro n52 n151 n152 n149 n105 n109
  have u0_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u1_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5932 h hv n52 n105 n109
  have u2_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6362 h hv n52 n105 n109
  exact c31534 h h0 u2_153 u1_150 n149 u0_154 n152 n151

theorem c32703 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 7} → T {5, 6, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro n105 a112 n29
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u2_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u3_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv n29
  have u4_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c1565 h hv n105
  have u5_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u7_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31669 h h0 hv u2_109 n105
  have u8_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31665 h h0 hv u2_109 n105
  have u9_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31706 h h0 a112 hv u6_116
  have u10_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31710 h h0 a112 hv u6_116
  have u11_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 u9_103 hv
  have u12_46 : T {1, 3, 6} := by
    by_contra hv
    exact c32701 h h0 hv n105 a112 n29
  have u13_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25619 h hv u0_24 u12_46
  have u14_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7685 h hv u12_46 u7_108
  have u15_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8527 h hv u12_46 u8_102
  have u16_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u6_116 u3_200 hv u13_291
  have u17_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h u16_311 hv
  have u18_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c28419 h u16_311 u0_24 hv
  have u19_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c31607 h h0 u13_291 u3_200 hv u16_311
  have u20_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c596 h hv u18_40
  have u21_57 : T {1, 5, 8} := by
    by_contra hv
    exact c855 h u19_256 hv
  have u22_58 : T {1, 5, 9} := by
    by_contra hv
    exact c870 h u19_256 hv
  have u23_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c20719 h u19_256 u0_24 hv
  have u24_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7231 h hv u21_57 u17_93 a112
  have u25_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8509 h hv u21_57 u17_93 a112
  have u26_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5801 h hv u21_57 a112 u6_116
  have u27_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6247 h hv u21_57 a112 u6_116
  have u28_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6015 h hv u22_58 u7_108
  have u29_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c1001 h hv u23_67
  have u30_52 : T {1, 4, 7} := by
    by_contra hv
    exact c32702 h h0 hv u28_151 u27_152 u26_149 n105 u2_109
  have u31_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8207 h hv u30_52 u8_102 u7_108
  have u32_130 : Q {0, 1, 3, 6} := by
    by_contra hv
    exact c32699 h h0 u16_311 u30_52 hv n105 u2_109
  have u33_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c214 h hv u1_154 u24_159 u14_163 u31_166 u25_168 u15_169
  have u34_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c31473 h u31_166 u24_159 u14_163 u33_127 u1_154 u15_169 hv
  have u35_5 : T {0, 1, 6} := by
    by_contra hv
    exact c65 h u32_130 hv
  have u36_18 : T {0, 3, 6} := by
    by_contra hv
    exact c258 h u32_130 hv
  have u37_75 : T {2, 4, 9} := by
    by_contra hv
    exact c3068 h u32_130 hv u10_114
  have u38_78 : T {2, 5, 8} := by
    by_contra hv
    exact c3072 h u32_130 hv u2_109
  have u39_79 : ¬ T {2, 5, 9} := by
    intro hv
    exact c3075 h u32_130 hv u7_108
  have u40_85 : ¬ T {2, 8, 9} := by
    intro hv
    exact c3081 h u32_130 hv u8_102
  have u41_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17768 h hv u34_15 u9_103
  have u42_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c32518 h h0 hv u35_5 u16_311
  have u43_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c32121 h h0 hv u36_18 u19_256
  have u44_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9937 h hv u21_57 u37_75
  have u45_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4895 h hv u37_75 u17_93
  have u46_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13275 h hv u21_57 u38_78 u17_93
  have u47_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20850 h hv u43_16 u39_79
  have u48_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c27704 h hv u42_3 u40_85
  have u49_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20010 h hv u43_16 u40_85
  have u50_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c28544 h hv u42_3 u39_79
  have u51_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c886 h hv u45_143 u20_220 u41_235 u4_245 u49_251 u47_257
  have u52_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c1426 h hv u44_179 u41_235 u29_270 u5_300 u48_306 u50_312
  exact c31500 h h0 u51_258 u52_313 u11_118 u46_202

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases129
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases129.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32707 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 4, 6, 7} → T {1, 5, 8} → T {4, 6, 7} → ¬ T {0, 5, 8} → False := by
  classical
  intro n300 a57 a105 n29
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv n29 u0_49
  have u2_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 u1_280 n300 hv a105
  have u3_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31555 h h0 u2_189 n300 u1_280 hv
  have u4_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c11337 h u2_189 a57 hv
  exact c19176 h u3_245 n29 u4_70

theorem c32708 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 2, 7, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {0, 1, 2, 9} → T {1, 2, 9} → False := by
  classical
  intro n224 n222 n225 n219 n127 a43
  have u0_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u1_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c638 h hv n127 u0_210 n219 n222 n224 n225
  exact c31390 h n222 a43 n225 n224 u1_215 u0_210 n219

private theorem c32709 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 5, 8} → T {5, 6, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro a57 a112 n29
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32703 h h0 hv a112 n29
  have u4_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u3_105 hv
  have u5_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u6_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13852 h hv n29 u5_109
  have u7_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv n29 u0_49
  have u8_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c431 h hv n29
  have u9_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c32707 h h0 hv a57 u3_105 n29
  have u10_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h u9_300 hv
  have u11_78 : T {2, 5, 8} := by
    by_contra hv
    exact c26982 h u9_300 n29 hv u4_116
  have u12_43 : T {1, 2, 9} := by
    by_contra hv
    exact c26876 h u9_300 n29 hv
  have u13_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c26875 h u9_300 hv a57
  have u14_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2647 h hv u10_88 a112
  have u15_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c26869 h u9_300 hv u11_78
  have u16_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27857 h hv u1_24 u12_43
  have u17_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c32416 h h0 hv u9_300 u12_43
  have u18_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c32415 h h0 hv u9_300 u12_43
  have u19_30 : T {0, 5, 9} := by
    by_contra hv
    exact c26914 h u9_300 u15_8 u13_15 hv
  have u20_36 : T {0, 8, 9} := by
    by_contra hv
    exact c26916 h u9_300 u15_8 u13_15 hv
  have u21_252 : Q {1, 5, 6, 8} := by
    by_contra hv
    exact c32631 h h0 hv u16_307 u8_196 a112
  have u22_287 : Q {2, 5, 6, 8} := by
    by_contra hv
    exact c31587 h h0 u21_252 u16_307 u8_196 hv
  have u23_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15623 h hv u1_24 u10_88 u3_105
  have u24_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16473 h hv u1_24 u10_88 u3_105
  have u25_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c626 h hv u17_42
  have u26_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9366 h hv u17_42 u5_109
  have u27_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c579 h hv u18_39
  have u28_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10064 h hv u18_39 u5_109
  have u29_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c20157 h u21_252 u1_24 hv
  have u30_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c20259 h u21_252 u1_24 hv u10_88
  have u31_21 : T {0, 3, 9} := by
    by_contra hv
    exact c20154 h u21_252 hv u30_73
  have u32_84 : T {2, 7, 9} := by
    by_contra hv
    exact c20228 h u21_252 u13_15 u29_70 hv
  have u33_75 : T {2, 4, 9} := by
    by_contra hv
    exact c20226 h u21_252 u13_15 u29_70 hv
  have u34_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c25159 h u22_287 u1_24 hv u10_88
  have u35_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19176 h hv n29 u29_70
  have u36_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3064 h hv u30_73 u4_116
  have u37_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15719 h hv u31_21 u19_30 u20_36
  have u38_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c14597 h hv u31_21 u19_30 u20_36
  have u39_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8813 h hv a57 u32_84
  have u40_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9937 h hv a57 u33_75
  have u41_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6004 h hv u34_52 u4_116
  have u42_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u7_280 u35_245 u3_105 hv
  have u43_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c271 h hv u36_130 u41_151 u39_171 u26_175 u40_179 u28_180
  have u44_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c257 h hv u36_130 u41_151 u39_171 u26_175 u40_179 u28_180 u43_181
  have u45_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c11439 h u42_189 a57 u11_78 hv
  have u46_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2232 h hv u45_93 u5_109
  have u47_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c601 h hv u46_124 u6_207 u38_212 u27_216 u37_220 u25_221
  have u48_224 : Q {1, 2, 7, 9} := by
    by_contra hv
    exact c32708 h h0 hv u47_222 u24_225 u23_219 u14_127 u12_43
  have u49_215 : Q {1, 2, 4, 9} := by
    by_contra hv
    exact c644 h u48_224 u14_127 u2_210 hv u23_219 u47_222 u24_225
  have u50_103 : T {4, 5, 8} := by
    by_contra hv
    exact c16226 h u48_224 u44_18 hv
  have u51_114 : T {5, 7, 8} := by
    by_contra hv
    exact c15072 h u49_215 n29 u45_93 hv
  exact c31704 h h0 a112 u50_103 u51_114

theorem c32710 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 3, 4, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 3, 8, 9} → T {2, 3, 9} → False := by
  classical
  intro n265 n272 n269 n275 a70
  have u0_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u1_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u2_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c1049 h hv u1_154 u0_210 n265 n269 n272 n275
  exact c32665 h h0 n269 a70 u1_154 u2_274 n265 n275

theorem c32711 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro a112 n29
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u3_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u4_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv n29 u0_49
  have u5_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c431 h hv n29
  have u6_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv a112
  have u7_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13852 h hv n29 u6_109
  have u8_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32703 h h0 hv a112 n29
  have u9_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 u8_105 hv
  have u10_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c32709 h h0 hv a112 n29
  have u11_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c851 h hv u10_57
  have u12_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26980 h hv n29 u10_57 u9_116
  have u13_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22780 h hv n29 u10_57 u9_116
  have u14_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21644 h hv n29 u10_57 u9_116
  have u15_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6012 h hv u10_57 u6_109
  have u16_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c32631 h h0 u11_252 hv u5_196 a112
  have u17_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 u4_280 u12_300 hv u8_105
  have u18_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1391 h u16_307 hv
  have u19_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c27857 h u16_307 u1_24 hv
  have u20_287 : Q {2, 5, 6, 8} := by
    by_contra hv
    exact c31589 h h0 u16_307 u11_252 u5_196 hv
  have u21_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h u17_189 hv
  have u22_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31555 h h0 u17_189 u12_300 u4_280 hv
  have u23_70 : T {2, 3, 9} := by
    by_contra hv
    exact c11336 h u17_189 u10_57 hv
  have u24_64 : T {1, 8, 9} := by
    by_contra hv
    exact c11376 h u17_189 u19_43 u0_49 hv
  have u25_58 : T {1, 5, 9} := by
    by_contra hv
    exact c11374 h u17_189 u19_43 u0_49 hv
  have u26_51 : T {1, 4, 6} := by
    by_contra hv
    exact c761 h u22_245 hv
  have u27_52 : T {1, 4, 7} := by
    by_contra hv
    exact c776 h u22_245 hv
  have u28_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c19169 h u22_245 hv u18_93
  have u29_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c32016 h h0 hv u22_245 u23_70
  have u30_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c32015 h h0 hv u22_245 u23_70
  have u31_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22111 h hv u1_24 u24_64
  have u32_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22813 h hv u1_24 u25_58
  have u33_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23465 h hv u21_23 u26_51 u8_105
  have u34_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22615 h hv u21_23 u26_51 u8_105
  have u35_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c25159 h u20_287 u1_24 u27_52 hv
  have u36_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c27959 h u16_307 u1_24 u27_52 hv
  have u37_84 : T {2, 7, 9} := by
    by_contra hv
    exact c27952 h u16_307 u28_15 u19_43 hv
  have u38_75 : T {2, 4, 9} := by
    by_contra hv
    exact c27950 h u16_307 u28_15 u19_43 hv
  have u39_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c4326 h hv u29_69 u6_109
  have u40_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5024 h hv u30_66 u6_109
  have u41_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c1006 h hv u15_151 u7_207 u14_262 u31_266 u13_270 u32_271
  have u42_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2224 h hv u35_88 u9_116
  have u43_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3064 h hv u36_73 u9_116
  have u44_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c3779 h hv u37_84 u18_93
  have u45_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4895 h hv u38_75 u18_93
  have u46_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c76 h hv u42_124 u43_130 u44_135 u39_139 u45_143 u40_144
  have u47_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c31254 h hv u39_139 u42_124 u43_130 u46_145 u45_143 u40_144
  have u48_265 : Q {2, 3, 4, 9} := by
    by_contra hv
    exact c32710 h h0 hv u41_272 u34_269 u33_275 u23_70
  have u49_114 : T {5, 7, 8} := by
    by_contra hv
    exact c21964 h u48_265 u47_5 hv
  have u50_274 : Q {2, 3, 7, 9} := by
    by_contra hv
    exact c1043 h u48_265 u3_154 u2_210 u34_269 u41_272 hv u33_275
  have u51_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31704 h h0 a112 hv u49_114
  exact c23226 h u50_274 u47_5 u51_103

theorem c32712 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 7} → ¬ T {0, 5, 8} → False := by
  classical
  intro a105 n29
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u3_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u4_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u0_49 u3_112
  have u5_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u3_112
  have u6_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv n29 u0_49
  have u7_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31636 h h0 a105 hv
  have u8_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31670 h h0 hv a105 u5_109
  have u9_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31666 h h0 hv a105 u5_109
  have u10_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13773 h hv u1_24 a105 u5_109
  have u11_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14203 h hv u1_24 a105 u5_109
  have u12_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31705 h h0 u7_116 hv u3_112
  have u13_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14786 h hv n29 u3_112 u7_116
  have u14_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14086 h hv n29 u3_112 u7_116
  have u15_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21786 h hv n29 u3_112 u7_116
  have u16_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13640 h hv n29 u3_112 u7_116
  have u17_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c1612 h hv u8_108
  have u18_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c1522 h hv u9_102
  have u19_207 : Q {1, 2, 3, 6} := by
    by_contra hv
    exact c31535 h h0 u10_206 u11_209 u2_210 hv u14_208 u16_205
  have u20_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c1096 h hv u4_157 u13_213 u15_263 u18_277 u6_280 u17_283
  have u21_35 : ¬ T {0, 7, 9} := by
    intro hv
    exact c13859 h u19_207 hv u12_103
  have u22_193 : Q {0, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 hv u5_109 u20_284
  exact c519 h u22_193 u21_35

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases130
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases130.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32713 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 9} → ¬ T {4, 7, 8} → T {4, 5, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro a193 n108 a103 n29
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32712 h h0 hv n29
  have u4_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u3_105 hv
  have u5_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31708 h h0 hv u4_116 a103
  have u6_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31745 h h0 n108 hv u5_114
  have u7_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c31967 h h0 hv u6_120
  have u8_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c32167 h h0 hv u6_120
  have u9_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31632 h h0 a103 hv
  have u10_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31721 h h0 hv u3_105 u9_118
  have u11_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 n108 hv
  have u12_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c31690 h h0 hv u11_113 u10_111
  have u13_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u5_114
  have u14_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31738 h h0 hv u11_113 u13_107
  have u15_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14127 h hv u0_24 u11_113
  have u16_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c31646 h h0 hv u10_111
  have u17_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31677 h h0 hv n108 u16_110
  have u18_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c7268 h hv u2_49 n108
  have u19_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31663 h h0 hv n108 u3_105
  have u20_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31723 h h0 hv u3_105 u9_118
  have u21_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31634 h h0 hv u20_117
  have u22_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u23_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22074 h hv n29 u22_112 u5_114
  have u24_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13566 h hv n29 u9_118
  have u25_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u0_24 u4_116
  have u26_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u22_112
  have u27_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c1672 h hv u22_112
  have u28_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c1670 h hv u22_112
  have u29_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h a193 hv
  have u30_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h a193 hv
  have u31_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13787 h hv u29_26 u13_107 u26_109
  have u32_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15231 h hv u30_35 u26_109 u6_120
  have u33_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17331 h hv u30_35 u26_109 u6_120
  have u34_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22231 h hv u30_35 u26_109 u6_120
  have u35_208 : Q {1, 2, 3, 7} := by
    by_contra hv
    exact c31535 h h0 u31_206 u15_209 u1_210 u25_207 hv u24_205
  have u36_32 : T {0, 6, 8} := by
    by_contra hv
    exact c13996 h u35_208 hv u21_104
  have u37_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c14107 h u35_208 hv u13_107 u11_113
  have u38_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c13985 h u35_208 hv u4_116
  have u39_25 : ¬ T {0, 4, 8} := by
    intro hv
    exact c13987 h u35_208 hv u11_113
  have u40_22 : T {0, 4, 5} := by
    by_contra hv
    exact c13982 h u35_208 hv u14_119
  have u41_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22651 h hv u36_32 u17_106 u20_117
  have u42_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c491 h hv u37_33
  have u43_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23466 h hv u38_23 u12_101 u3_105
  have u44_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24916 h hv u39_25 u2_49
  have u45_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23039 h hv u40_22 u19_102 a103
  have u46_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c1141 h hv u18_160 u32_216 u34_266 u8_276 u44_286 u27_287
  have u47_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c32710 h h0 u23_265 u45_272 u41_269 u43_275 hv
  have u48_253 : Q {1, 5, 6, 9} := by
    by_contra hv
    exact c31376 h h0 u42_197 u11_113 hv u46_288
  have u49_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c4328 h hv u47_70 n108
  have u50_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20016 h hv u39_25 u47_70
  exact c826 h u48_253 u49_139 u32_216 u33_231 u7_241 u50_251 u28_252

private theorem c32714 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 8} → T {4, 5, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro n108 a103 n29
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u2_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u3_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32712 h h0 hv n29
  have u4_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31632 h h0 a103 hv
  have u5_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31723 h h0 hv u3_105 u4_118
  have u6_188 : ¬ Q {0, 4, 5, 9} := by
    intro hv
    exact c31797 h h0 hv u5_117
  have u7_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u3_105 hv
  have u8_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31708 h h0 hv u7_116 a103
  have u9_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c1563 h hv u3_105
  have u10_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u11_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u0_49 u10_112
  have u12_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u10_112
  have u13_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c429 h hv n29
  have u14_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c1608 h hv n108
  have u15_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31745 h h0 n108 hv u8_114
  have u16_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c31767 h h0 hv u15_120
  have u17_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c32713 h h0 hv n108 a103 n29
  have u18_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u17_193 u12_109 hv u1_304
  have u19_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 u17_193 u12_109 hv
  have u20_63 : T {1, 7, 9} := by
    by_contra hv
    exact c939 h u18_249 hv
  have u21_93 : T {3, 5, 8} := by
    by_contra hv
    exact c19850 h u18_249 n29 hv u10_112
  have u22_78 : T {2, 5, 8} := by
    by_contra hv
    exact c19848 h u18_249 n29 hv u10_112
  have u23_67 : T {2, 3, 6} := by
    by_contra hv
    exact c19738 h u18_249 n29 hv
  have u24_84 : T {2, 7, 9} := by
    by_contra hv
    exact c1254 h u19_284 hv
  have u25_46 : T {1, 3, 6} := by
    by_contra hv
    exact c24638 h u19_284 n29 hv
  have u26_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24748 h u19_284 n29 hv u10_112
  have u27_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8789 h hv u20_63 u24_84 u15_120
  have u28_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c4005 h hv u22_78 u21_93 u7_116
  have u29_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9045 h hv u26_57 u22_78 u7_116
  have u30_134 : ¬ Q {0, 1, 4, 5} := by
    intro hv
    exact c3623 h hv u23_67 u15_120
  have u31_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c6563 h hv u25_46 u15_120
  have u32_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c327 h hv u30_134 u31_155 u27_170 u16_185 u13_187 u6_188
  exact c347 h u2_24 u28_136 u11_157 u29_172 u32_186 u9_189 u14_192 u17_193

private theorem c32715 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 4, 7, 9} → T {4, 5, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro n193 a103 n29
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u2_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u3_108 : T {4, 7, 8} := by
    by_contra hv
    exact c32714 h h0 hv a103 n29
  have u4_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31672 h h0 u3_108 hv a103
  have u5_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c1578 h hv u4_106
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u6_112
  have u8_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31668 h h0 hv u3_108 u7_109
  have u9_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c1518 h hv u8_102
  have u10_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32712 h h0 hv n29
  have u11_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31632 h h0 a103 hv
  have u12_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31723 h h0 hv u10_105 u11_118
  have u13_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31634 h h0 hv u12_117
  have u14_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u3_108 hv
  have u15_115 : T {5, 7, 9} := by
    by_contra hv
    exact c31711 h h0 u14_113 hv u13_104
  have u16_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31721 h h0 hv u10_105 u11_118
  have u17_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c31857 h h0 hv u16_111
  have u18_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u10_105 hv
  have u19_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c1563 h hv u10_105
  have u20_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u0_49 u6_112
  have u21_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c429 h hv n29
  have u22_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 n193 u7_109 hv u1_304
  have u23_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 n193 u7_109 hv
  have u24_63 : T {1, 7, 9} := by
    by_contra hv
    exact c939 h u22_249 hv
  have u25_93 : T {3, 5, 8} := by
    by_contra hv
    exact c19850 h u22_249 n29 hv u6_112
  have u26_78 : T {2, 5, 8} := by
    by_contra hv
    exact c19848 h u22_249 n29 hv u6_112
  have u27_67 : T {2, 3, 6} := by
    by_contra hv
    exact c19738 h u22_249 n29 hv
  have u28_84 : T {2, 7, 9} := by
    by_contra hv
    exact c1254 h u23_284 hv
  have u29_46 : T {1, 3, 6} := by
    by_contra hv
    exact c24638 h u23_284 n29 hv
  have u30_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24748 h u23_284 n29 hv u6_112
  have u31_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9215 h hv u24_63 u28_84 u15_115
  have u32_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c4005 h hv u26_78 u25_93 u18_116
  have u33_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9045 h hv u30_57 u26_78 u18_116
  have u34_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4045 h hv u27_67 u15_115
  have u35_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c6985 h hv u29_46 u15_115
  have u36_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c374 h hv u34_137 u35_158 u31_173 u21_187 u5_190 u17_194
  exact c347 h u2_24 u32_136 u20_157 u33_172 u9_186 u19_189 u36_192 n193

theorem c32716 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 8} → ¬ T {0, 5, 8} → False := by
  classical
  intro a103 n29
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32712 h h0 hv n29
  have u4_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u3_105 hv
  have u5_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u0_24 u4_116
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u6_112
  have u8_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c1672 h hv u6_112
  have u9_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c1670 h hv u6_112
  have u10_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31632 h h0 a103 hv
  have u11_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31708 h h0 hv u4_116 a103
  have u12_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31721 h h0 hv u3_105 u10_118
  have u13_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31723 h h0 hv u3_105 u10_118
  have u14_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13566 h hv n29 u10_118
  have u15_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u11_114
  have u16_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22074 h hv n29 u6_112 u11_114
  have u17_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c31646 h h0 hv u12_111
  have u18_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31634 h h0 hv u13_117
  have u19_108 : T {4, 7, 8} := by
    by_contra hv
    exact c32714 h h0 hv a103 n29
  have u20_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u19_108 hv
  have u21_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31668 h h0 hv u19_108 u7_109
  have u22_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13775 h hv u0_24 u19_108 u7_109
  have u23_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31672 h h0 u19_108 hv a103
  have u24_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31691 h h0 u20_113 hv u6_112
  have u25_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31741 h h0 hv u20_113 u10_118
  have u26_115 : T {5, 7, 9} := by
    by_contra hv
    exact c31711 h h0 u20_113 hv u18_104
  have u27_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c7968 h hv u2_49 u21_102
  have u28_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c1580 h hv u23_106
  have u29_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c1582 h hv u23_106
  have u30_193 : Q {0, 4, 7, 9} := by
    by_contra hv
    exact c32715 h h0 hv a103 n29
  have u31_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h u30_193 hv
  have u32_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h u30_193 hv
  have u33_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14211 h hv u31_26 u15_107 u7_109
  have u34_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c15939 h hv u32_35 u7_109 u26_115
  have u35_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c18039 h hv u32_35 u7_109 u26_115
  have u36_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22939 h hv u32_35 u7_109 u26_115
  have u37_208 : Q {1, 2, 3, 7} := by
    by_contra hv
    exact c31535 h h0 u22_206 u33_209 u1_210 u5_207 hv u14_205
  have u38_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c14109 h u37_208 hv u15_107 u25_119
  have u39_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c13985 h u37_208 hv u4_116
  have u40_25 : T {0, 4, 8} := by
    by_contra hv
    exact c14062 h u37_208 hv u23_106 u17_110
  have u41_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c13983 h u37_208 hv u25_119
  have u42_27 : T {0, 5, 6} := by
    by_contra hv
    exact c14078 h u37_208 hv u6_112 u20_113
  have u43_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c495 h hv u38_33
  have u44_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22618 h hv u39_23 u3_105 u23_106
  have u45_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23055 h hv u40_25 a103 u19_108
  have u46_292 : ¬ Q {2, 6, 7, 8} := by
    intro hv
    exact c25756 h hv u41_22 u2_49
  have u47_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23483 h hv u42_27 u24_101 u12_111
  have u48_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c1216 h hv u27_165 u34_221 u36_271 u29_281 u8_287 u46_292
  have u49_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c32710 h h0 u16_265 u45_272 u44_269 u47_275 hv
  have u50_314 : Q {3, 6, 8, 9} := by
    by_contra hv
    exact c31274 h h0 u43_203 u48_294 hv u25_119
  have u51_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5028 h hv u49_70 u21_102
  have u52_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20856 h hv u41_22 u49_70
  have u53_259 : Q {1, 6, 8, 9} := by
    by_contra hv
    exact c31621 h h0 u50_314 hv u43_203 u48_294
  exact c901 h u53_259 u51_144 u34_221 u35_236 u28_246 u9_252 u52_257

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases131
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases131.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32717 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → Q {0, 4, 7, 9} → ¬ T {0, 5, 8} → False := by
  classical
  intro a108 a193 n29
  have u0_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c32642 h h0 hv
  have u4_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c32645 h h0 hv
  have u5_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u6_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32716 h h0 hv n29
  have u7_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31703 h h0 hv u6_103 u5_112
  have u8_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32712 h h0 hv n29
  have u9_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u8_105 hv
  have u10_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u1_24 u9_116
  have u11_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14082 h hv n29 u6_103 u5_112
  have u12_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 u6_103 hv
  have u13_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u5_112
  have u14_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h a193 hv
  have u15_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14257 h hv u14_35 u13_109 u12_118
  have u16_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13827 h hv u14_35 u13_109 u12_118
  have u17_205 : Q {1, 2, 3, 4} := by
    by_contra hv
    exact c31535 h h0 u16_206 u15_209 u0_210 u10_207 u11_208 hv
  have u18_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c13575 h u17_205 hv u7_114
  have u19_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c495 h hv u18_33
  have u20_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv n29
  have u21_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c13571 h u17_205 hv u9_116
  have u22_95 : T {3, 6, 7} := by
    by_contra hv
    exact c32584 h h0 u21_31 hv u8_105 u20_200
  have u23_27 : T {0, 5, 6} := by
    by_contra hv
    exact c13592 h u17_205 hv u21_31 u18_33
  have u24_38 : T {1, 2, 4} := by
    by_contra hv
    exact c560 h u17_205 hv
  have u25_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15519 h hv u14_35 u13_109 u12_118
  have u26_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c31752 h h0 hv u12_118 u13_109
  have u27_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c31330 h hv a193 u26_115
  have u28_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h a193 hv
  have u29_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31756 h h0 hv u12_118 u13_109
  have u30_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31627 h h0 hv u29_120
  have u31_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u29_120
  have u32_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31637 h h0 hv u26_115
  have u33_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c1719 h hv u26_115
  have u34_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31640 h h0 hv u7_114
  have u35_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c1672 h hv u5_112
  have u36_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 a108 hv
  have u37_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c32487 h h0 hv a108
  have u38_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31668 h h0 hv a108 u13_109
  have u39_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c31678 h h0 a108 hv u32_106
  have u40_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c31744 h h0 hv a108 u7_114
  have u41_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31693 h h0 hv u36_113 u5_112
  have u42_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31737 h h0 hv u36_113 u34_107
  have u43_104 : T {4, 5, 9} := by
    by_contra hv
    exact c31711 h h0 u36_113 u26_115 hv
  have u44_223 : ¬ Q {1, 2, 7, 8} := by
    intro hv
    exact c16218 h hv u18_33 u34_107 u36_113
  have u45_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c7968 h hv u2_49 u38_102
  have u46_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c1644 h hv u39_110
  have u47_292 : ¬ Q {2, 6, 7, 8} := by
    intro hv
    exact c1747 h hv u40_117
  have u48_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22642 h hv u21_31 u8_105 u40_117
  have u49_28 : ¬ T {0, 5, 7} := by
    intro hv
    exact c13631 h u17_205 hv u41_111 u7_114
  have u50_214 : ¬ Q {1, 2, 4, 8} := by
    intro hv
    exact c14945 h hv u22_95 u41_111 u12_118
  have u51_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10623 h hv u24_38 u41_111
  have u52_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16483 h hv u23_27 u30_101 u41_111
  have u53_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23483 h hv u23_27 u30_101 u41_111
  have u54_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2623 h hv u22_95 u41_111 u12_118
  have u55_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c15915 h hv u28_26 u43_104 u13_109
  have u56_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24216 h hv u49_28 u2_49
  have u57_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c617 h hv u54_126 u15_209 u50_214 u25_218 u55_221 u44_223 u52_225
  have u58_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c1216 h hv u45_165 u55_221 u27_271 u56_281 u35_287 u47_292
  have u59_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9788 h hv u57_42 u8_105
  have u60_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26736 h hv u21_31 u57_42
  have u61_314 : Q {3, 6, 8, 9} := by
    by_contra hv
    exact c31274 h h0 u19_203 u58_294 hv u42_119
  have u62_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1411 h hv u59_178 u3_234 u48_269 u60_299 u37_308 u33_310
  exact c1499 h u61_314 u51_184 u4_240 u53_275 u46_305 u62_311 u31_315

theorem c32718 (h : TenSystem T Q) :
    ¬ Q {1, 3, 6, 7} → ¬ Q {3, 6, 7, 8} → ¬ Q {2, 3, 6, 7} → T {3, 6, 7} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {0, 3, 6, 7} → False := by
  classical
  intro n235 n312 n270 a95 n306 n300 n179
  have u0_313 : Q {3, 6, 7, 9} := by
    by_contra hv
    exact c1412 h a95 n179 n235 n270 n300 n306 n312 hv
  exact c1426 h u0_313 n179 n235 n270 n300 n306 n312

private theorem c32719 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 9} → ¬ T {0, 5, 8} → False := by
  classical
  intro a193 n29
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u3_112
  have u5_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32716 h h0 hv n29
  have u6_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 u5_103 hv
  have u7_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c31752 h h0 hv u6_118 u4_109
  have u8_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31637 h h0 hv u7_115
  have u9_290 : ¬ Q {2, 5, 7, 9} := by
    intro hv
    exact c1717 h hv u7_115
  have u10_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31756 h h0 hv u6_118 u4_109
  have u11_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14082 h hv n29 u5_103 u3_112
  have u12_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32712 h h0 hv n29
  have u13_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u12_105 hv
  have u14_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u0_24 u13_116
  have u15_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv u12_105
  have u16_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c1672 h hv u3_112
  have u17_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv n29
  have u18_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h a193 hv
  have u19_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h a193 hv
  have u20_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14257 h hv u19_35 u4_109 u6_118
  have u21_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13827 h hv u19_35 u4_109 u6_118
  have u22_205 : Q {1, 2, 3, 4} := by
    by_contra hv
    exact c31535 h h0 u21_206 u20_209 u1_210 u14_207 u11_208 hv
  have u23_38 : T {1, 2, 4} := by
    by_contra hv
    exact c560 h u22_205 hv
  have u24_44 : T {1, 3, 4} := by
    by_contra hv
    exact c650 h u22_205 hv
  have u25_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c13571 h u22_205 hv u13_116
  have u26_32 : T {0, 6, 8} := by
    by_contra hv
    exact c13572 h u22_205 hv u7_115
  have u27_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9923 h hv u23_38 u13_116
  have u28_95 : T {3, 6, 7} := by
    by_contra hv
    exact c32584 h h0 u25_31 hv u12_105 u17_200
  have u29_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c32717 h h0 hv a193 n29
  have u30_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 u29_108 hv
  have u31_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c7268 h hv u2_49 u29_108
  have u32_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31675 h h0 u29_108 hv u5_103
  have u33_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31747 h h0 hv u10_120 u29_108
  have u34_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c31714 h h0 u30_113 hv u13_116
  have u35_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31742 h h0 hv u30_113 u6_118
  have u36_30 : ¬ T {0, 5, 9} := by
    intro hv
    exact c13649 h u22_205 hv u30_113 u13_116
  have u37_34 : ¬ T {0, 7, 8} := by
    intro hv
    exact c13577 h u22_205 hv u30_113
  have u38_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c32467 h h0 hv u32_110
  have u39_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c32267 h h0 hv u32_110
  have u40_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22215 h hv u18_26 u4_109 u32_110
  have u41_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15215 h hv u18_26 u4_109 u32_110
  have u42_279 : ¬ Q {2, 4, 5, 9} := by
    intro hv
    exact c32197 h h0 hv u33_117
  have u43_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7683 h hv u24_44 u33_117
  have u44_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22651 h hv u26_32 u8_106 u33_117
  have u45_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15651 h hv u26_32 u8_106 u33_117
  have u46_36 : T {0, 8, 9} := by
    by_contra hv
    exact c13698 h u22_205 hv u35_119 u10_120
  have u47_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23516 h hv u37_34 u2_49
  have u48_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c1141 h hv u31_160 u41_216 u40_266 u47_276 u39_286 u16_287
  have u49_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c1186 h hv u43_163 u45_219 u44_269 u42_279 u48_288 u9_290
  have u50_79 : ¬ T {2, 5, 9} := by
    intro hv
    exact c31342 h u48_288 u44_269 u49_291 u43_163 u9_290 hv u42_279
  have u51_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22799 h hv u46_36 u32_110 u13_116
  have u52_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17899 h hv u46_36 u32_110 u13_116
  have u53_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c28678 h hv u36_30 u50_79 u34_104
  exact c32718 h u52_235 u53_312 u51_270 u28_95 u38_306 u15_300 u27_179

theorem c32720 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 5, 8} → False := by
  classical
  intro n29
  have u0_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u3_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c32711 h h0 hv n29
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u3_112
  have u5_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c32712 h h0 hv n29
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 u5_105 hv
  have u7_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u1_24 u6_116
  have u8_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32716 h h0 hv n29
  have u9_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31703 h h0 hv u8_103 u3_112
  have u10_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c32719 h h0 hv n29
  have u11_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c31322 h h0 u10_193 u4_109 hv u0_304
  have u12_284 : Q {2, 4, 7, 9} := by
    by_contra hv
    exact c32680 h h0 u10_193 u4_109 hv
  have u13_78 : T {2, 5, 8} := by
    by_contra hv
    exact c19848 h u11_249 n29 hv u3_112
  have u14_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1095 h u12_284 hv
  have u15_46 : T {1, 3, 6} := by
    by_contra hv
    exact c24638 h u12_284 n29 hv
  have u16_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3073 h hv u13_78 u4_109
  have u17_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16749 h hv u13_78 u9_114 u6_116
  have u18_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17297 h hv u1_24 u14_73 u4_109
  have u19_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c18005 h hv u1_24 u14_73 u4_109
  have u20_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c687 h hv u16_130 u7_207 u17_227 u18_231 u19_236 u2_237
  exact c677 h u15_46 u16_130 u7_207 u17_227 u18_231 u20_235 u19_236 u2_237

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases132
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases132.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32721 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 9} → ¬ Q {3, 5, 7, 9} → T {0, 8, 9} → T {4, 7, 8} → ¬ T {6, 7, 8} → Q {3, 6, 7, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro a109 n310 a36 a108 n117 a313 n105
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u3_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u4_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u5_104 : T {4, 5, 9} := by
    by_contra hv
    exact c31633 h h0 hv n117
  have u6_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u7_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13567 h hv u0_29 u6_118
  have u8_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28701 h a313 u0_29 hv
  have u9_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32537 h h0 a313 hv
  have u10_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u11_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u1_24 u10_116
  have u12_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31644 h h0 a109 hv
  have u13_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31756 h h0 hv u6_118 a109
  have u14_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13775 h hv u1_24 a108 a109
  have u15_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31680 h h0 u5_104 hv a109
  have u16_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10482 h hv u8_38 u12_112
  have u17_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31733 h h0 n117 hv u12_112
  have u18_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u13_120
  have u19_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14119 h hv a36 u10_116 u17_119
  have u20_274 : Q {2, 3, 7, 9} := by
    by_contra hv
    exact c1484 h a313 u16_183 u3_239 hv u2_304 n310 u18_315
  have u21_209 : Q {1, 2, 3, 8} := by
    by_contra hv
    exact c31535 h h0 u14_206 hv u4_210 u11_207 u19_208 u7_205
  have u22_57 : T {1, 5, 8} := by
    by_contra hv
    exact c23352 h u20_274 hv u9_103 u12_112
  have u23_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c23233 h u20_274 hv u22_57
  exact c14194 h u21_209 u23_23 n105 u15_107

theorem c32722 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 6, 7, 8} → ¬ Q {1, 3, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro n312 n235 n179 n270 a95 n105
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u3_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u4_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u5_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c14975 h hv u4_29 a95
  have u6_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 n105
  have u7_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u8_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u9_306 : Q {3, 5, 6, 7} := by
    by_contra hv
    exact c32718 h n235 n312 n270 a95 hv u8_300 n179
  have u10_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1361 h u9_306 hv
  have u11_92 : T {3, 5, 7} := by
    by_contra hv
    exact c1376 h u9_306 hv
  have u12_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1659 h u9_306 hv
  have u13_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c32467 h h0 u9_306 hv
  have u14_313 : Q {3, 6, 7, 9} := by
    by_contra hv
    exact c1422 h u9_306 n179 n235 n270 u8_300 n312 hv
  have u15_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16375 h hv u1_24 u10_91
  have u16_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1453 h u14_313 hv
  have u17_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h u14_313 hv
  have u18_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32537 h h0 u14_313 hv
  have u19_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28701 h u14_313 u4_29 hv
  have u20_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c31787 h h0 hv u17_118
  have u21_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c31726 h h0 u12_111 hv u17_118
  have u22_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31673 h h0 u13_110 hv u18_103
  have u23_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31675 h h0 hv u13_110 u18_103
  have u24_36 : T {0, 8, 9} := by
    by_contra hv
    exact c27720 h u9_306 hv u19_38
  have u25_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32507 h h0 hv u22_106
  have u26_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2653 h hv u11_92 u22_106
  have u27_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c32487 h h0 hv u23_108
  have u28_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c32721 h h0 hv u25_310 u24_36 u23_108 u21_117 u14_313 n105
  have u29_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 u28_109 hv
  have u30_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31665 h h0 hv u28_109 n105
  have u31_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31685 h h0 u13_110 u28_109 hv
  have u32_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31710 h h0 u29_112 hv u7_116
  have u33_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c32547 h h0 hv u30_102
  have u34_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c16047 h hv u1_24 u30_102 u23_108
  have u35_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23047 h hv u1_24 u30_102 u23_108
  have u36_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c31897 h h0 hv u31_107
  have u37_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4733 h hv u16_97 u31_107 u17_118
  have u38_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10202 h hv u19_38 u32_114
  have u39_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1454 h u14_313 u38_181 u2_237 u35_272 hv u27_308 u33_314
  have u40_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1305 h u39_302 hv
  have u41_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c27159 h u39_302 u4_29 hv
  have u42_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16239 h hv u4_29 u40_87
  have u43_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c640 h hv u26_127 u3_210 u5_215 u34_222 u42_224 u15_225
  have u44_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c32708 h h0 u42_224 u34_222 u15_225 u43_219 u26_127 hv
  have u45_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9648 h hv u44_43 n105
  have u46_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12328 h hv u19_38 u41_41 u44_43
  exact c32648 h u37_141 u20_187 u46_196 u36_198 u4_29 u45_177 u6_162

private theorem c32723 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 2, 4} → ¬ Q {0, 3, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {3, 4, 6, 8} → T {5, 7, 9} → ¬ Q {1, 2, 3, 5} → ¬ Q {2, 3, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ T {7, 8, 9} → ¬ Q {3, 5, 6, 9} → Q {3, 5, 6, 7} → Q {3, 6, 7, 8} → ¬ T {4, 6, 7} → False := by
  classical
  intro n38 n171 n262 n301 a115 n206 n266 n231 n120 n308 a306 a312 n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u2_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u3_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c32527 h h0 a312 hv
  have u4_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c32467 h h0 a306 hv
  have u5_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31681 h h0 u3_104 u4_110 hv
  have u6_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c13993 h hv u1_29 u5_107
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31683 h h0 u4_110 u3_104 hv
  have u8_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32477 h h0 hv u7_109
  have u9_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u10_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u0_24 u9_116
  have u11_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u12_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv n38
  have u13_30 : T {0, 5, 9} := by
    by_contra hv
    exact c28560 h a312 hv n38
  have u14_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9362 h hv n38 n120
  have u15_209 : Q {1, 2, 3, 8} := by
    by_contra hv
    exact c31535 h h0 n206 hv u2_210 u10_207 u6_208 u12_205
  have u16_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16755 h hv u13_30 a115 u9_116
  have u17_296 : Q {3, 4, 5, 6} := by
    by_contra hv
    exact c1362 h a306 u14_175 n231 n266 hv u8_307 n308
  have u18_42 : T {1, 2, 8} := by
    by_contra hv
    exact c620 h u15_209 hv
  have u19_26 : ¬ T {0, 4, 9} := by
    intro hv
    exact c14211 h u15_209 hv u5_107 u7_109
  have u20_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1300 h u17_296 n171 u16_227 n262 u11_300 n301 hv
  have u21_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c32435 h h0 hv u18_42 u20_302
  exact c28558 h a312 u19_26 u21_39

theorem c32724 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → ¬ Q {0, 2, 4, 9} → Q {3, 5, 6, 7} → Q {3, 6, 7, 8} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 1, 2, 4} → ¬ T {4, 6, 7} → False := by
  classical
  intro a108 n159 a306 a312 n179 n122 n105
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u3_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c32527 h h0 a312 hv
  have u4_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c32467 h h0 a306 hv
  have u5_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31681 h h0 u3_104 u4_110 hv
  have u6_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31640 h h0 u5_107 hv
  have u7_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6708 h hv u0_49 u6_114
  have u8_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31683 h h0 u4_110 u3_104 hv
  have u9_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31644 h h0 u8_109 hv
  have u10_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u0_49 u9_112
  have u11_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32497 h h0 hv u5_107
  have u12_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1749 h a312 hv
  have u13_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1659 h a306 hv
  have u14_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31726 h h0 u13_111 u12_117 hv
  have u15_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv u14_118
  have u16_92 : T {3, 5, 7} := by
    by_contra hv
    exact c1376 h a306 hv
  have u17_96 : T {3, 6, 8} := by
    by_contra hv
    exact c1438 h a312 hv
  have u18_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u19_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u20_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 a108 hv
  have u21_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c32487 h h0 hv a108
  have u22_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31672 h h0 a108 hv u15_103
  have u23_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31748 h h0 a108 hv u12_117
  have u24_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31668 h h0 hv a108 u8_109
  have u25_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17299 h hv u1_24 a108 u8_109
  have u26_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22199 h hv u1_24 a108 u8_109
  have u27_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13775 h hv u1_24 a108 u8_109
  have u28_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31741 h h0 hv u20_113 u14_118
  have u29_115 : T {5, 7, 9} := by
    by_contra hv
    exact c31711 h h0 u20_113 hv u3_104
  have u30_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31691 h h0 u20_113 hv u9_112
  have u31_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1584 h hv u22_106
  have u32_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u23_120
  have u33_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c1524 h hv u24_102
  have u34_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c6669 h hv u17_96 u12_117 u28_119
  have u35_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7089 h hv u16_92 u13_111 u29_115
  have u36_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c31290 h u10_157 u35_158 n159 hv u7_156 n122 u34_155
  have u37_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18182 h hv u36_10 u20_113
  have u38_64 : T {1, 8, 9} := by
    by_contra hv
    exact c27710 h a306 u36_10 hv
  have u39_58 : T {1, 5, 9} := by
    by_contra hv
    exact c28550 h a312 u36_10 hv
  have u40_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9079 h hv u38_64 u18_116 u28_119
  have u41_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21821 h hv u38_64 u18_116 u28_119
  have u42_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6161 h hv u38_64 u30_101
  have u43_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21657 h hv u39_58 u29_115 u18_116
  have u44_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8915 h hv u39_58 u29_115 u18_116
  have u45_38 : T {1, 2, 4} := by
    by_contra hv
    exact c32723 h h0 hv u44_171 u43_262 u31_301 u29_115 u27_206 u26_266 u25_231 u23_120 u21_308 a306 a312 n105
  have u46_36 : ¬ T {0, 8, 9} := by
    intro hv
    exact c27721 h a306 hv u45_38
  have u47_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c32534 h h0 a312 hv u45_38
  have u48_30 : ¬ T {0, 5, 9} := by
    intro hv
    exact c28561 h a312 hv u45_38
  have u49_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9503 h hv u45_38 u28_119
  have u50_85 : T {2, 8, 9} := by
    by_contra hv
    exact c27838 h a306 u46_36 hv u4_110
  have u51_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10484 h hv u47_39 u22_106
  have u52_273 : ¬ Q {2, 3, 7, 8} := by
    intro hv
    exact c23210 h hv u48_30 u3_104 u20_113
  have u53_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16921 h hv u50_85 u18_116 u28_119
  have u54_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3221 h hv u50_85 u30_101
  have u55_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c284 h hv u54_131 u42_152 u40_172 u49_176 n179 u51_183
  have u56_303 : Q {3, 4, 7, 8} := by
    by_contra hv
    exact c1469 h a312 u55_182 u37_238 u52_273 hv u11_309 u32_315
  exact c1319 h u56_303 u40_172 u53_228 u41_263 u33_297 u19_300 u2_304

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases133
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases133.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32725 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 4} → ¬ Q {0, 1, 7, 8} → ¬ Q {2, 3, 6, 9} → ¬ Q {2, 3, 5, 6} → ¬ Q {3, 6, 8, 9} → ¬ T {4, 7, 8} → Q {3, 5, 6, 7} → Q {3, 6, 7, 8} → False := by
  classical
  intro a38 n146 n272 n266 n314 n108 a306 a312
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u3_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1659 h a306 hv
  have u4_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 n108 hv
  have u5_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c31690 h h0 hv u4_113 u3_111
  have u6_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8248 h hv u0_49 u5_101
  have u7_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c32527 h h0 a312 hv
  have u8_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c32467 h h0 a306 hv
  have u9_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31681 h h0 u7_104 u8_110 hv
  have u10_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31640 h h0 u9_107 hv
  have u11_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31745 h h0 n108 hv u10_114
  have u12_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c32367 h h0 hv u11_120
  have u13_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c1608 h hv n108
  have u14_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c31897 h h0 hv u9_107
  have u15_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31683 h h0 u8_110 u7_104 hv
  have u16_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32477 h h0 hv u15_109
  have u17_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1749 h a312 hv
  have u18_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31726 h h0 u3_111 u17_117 hv
  have u19_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c1764 h hv u18_118
  have u20_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1361 h a306 hv
  have u21_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c13425 h hv a38 u20_91
  have u22_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9363 h hv a38 u11_120
  have u23_36 : ¬ T {0, 8, 9} := by
    intro hv
    exact c27721 h a306 hv a38
  have u24_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c32534 h h0 a312 hv a38
  have u25_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10343 h hv a38 u4_113
  have u26_85 : T {2, 8, 9} := by
    by_contra hv
    exact c27838 h a306 u23_36 hv u8_110
  have u27_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10204 h hv u24_39 n108
  have u28_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c509 h hv n146 u6_167 u25_182 u13_192 u14_198 u21_204
  have u29_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17211 h hv u1_24 u26_85
  have u30_34 : ¬ T {0, 7, 8} := by
    intro hv
    exact c31373 h h0 u21_204 u14_198 u13_192 hv u28_201 n146
  have u31_308 : Q {3, 5, 6, 9} := by
    by_contra hv
    exact c1362 h a306 u22_175 u29_231 n266 u12_296 u16_307 hv
  have u32_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27160 h hv u30_34 u24_39
  exact c1452 h u31_308 u27_181 u2_237 n272 u32_302 u19_313 n314

private theorem c32726 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 7} → Q {3, 6, 7, 8} → ¬ Q {0, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro a306 a312 n179 n270 a95 n105
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u3_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u4_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c32527 h h0 a312 hv
  have u5_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1749 h a312 hv
  have u6_98 : T {3, 7, 8} := by
    by_contra hv
    exact c1468 h a312 hv
  have u7_96 : T {3, 6, 8} := by
    by_contra hv
    exact c1438 h a312 hv
  have u8_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u9_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1951 h hv a95 u8_116
  have u10_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u2_24 u8_116
  have u11_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u12_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1361 h a306 hv
  have u13_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1659 h a306 hv
  have u14_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c32467 h h0 a306 hv
  have u15_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7197 h hv u12_91 a95 u7_96
  have u16_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31683 h h0 u14_110 u4_104 hv
  have u17_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31681 h h0 u4_104 u14_110 hv
  have u18_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31644 h h0 u16_109 hv
  have u19_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32477 h h0 hv u16_109
  have u20_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31640 h h0 u17_107 hv
  have u21_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c13993 h hv u0_29 u17_107
  have u22_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u1_49 u18_112
  have u23_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6708 h hv u1_49 u20_114
  have u24_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c32724 h h0 hv u15_159 a306 a312 n179 u9_122 n105
  have u25_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 u24_108 hv
  have u26_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31663 h h0 hv u24_108 n105
  have u27_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31745 h h0 u24_108 hv u20_114
  have u28_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c31718 h h0 u25_113 hv u8_116
  have u29_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14127 h hv u2_24 u25_113
  have u30_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7081 h hv u12_91 u13_111 u25_113
  have u31_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c32547 h h0 hv u26_102
  have u32_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22907 h hv u2_24 u26_102 u16_109
  have u33_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c18007 h hv u2_24 u26_102 u16_109
  have u34_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c32367 h h0 hv u27_120
  have u35_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c6685 h hv u6_98 u5_117 u27_120
  have u36_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c31290 h u22_157 u30_158 u15_159 hv u23_156 u9_122 u35_155
  have u37_64 : T {1, 8, 9} := by
    by_contra hv
    exact c27710 h a306 u36_10 hv
  have u38_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22111 h hv u2_24 u37_64
  have u39_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6021 h hv u37_64 u26_102
  have u40_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21681 h hv u37_64 u8_116 u27_120
  have u41_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8939 h hv u37_64 u8_116 u27_120
  have u42_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c1006 h hv u39_151 u10_207 u40_262 u38_266 n270 u32_271
  have u43_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c992 h hv u39_151 u10_207 u40_262 u38_266 n270 u32_271 u42_272
  have u44_146 : ¬ Q {0, 1, 7, 8} := by
    intro hv
    exact c5306 h hv u43_67 u4_104
  have u45_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c32725 h h0 hv u44_146 u42_272 u38_266 u31_314 u24_108 a306 a312
  have u46_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv u45_38
  have u47_36 : T {0, 8, 9} := by
    by_contra hv
    exact c27720 h a306 hv u45_38
  have u48_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10062 h hv u45_38 u28_115
  have u49_206 : Q {1, 2, 3, 5} := by
    by_contra hv
    exact c31535 h h0 hv u29_209 u3_210 u10_207 u21_208 u46_205
  have u50_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16779 h hv u47_36 u8_116 u27_120
  have u51_301 : Q {3, 4, 6, 8} := by
    by_contra hv
    exact c1439 h a312 u48_180 u33_236 u32_271 hv u19_307 u31_314
  have u52_39 : T {1, 2, 5} := by
    by_contra hv
    exact c575 h u49_206 hv
  have u53_26 : ¬ T {0, 4, 9} := by
    intro hv
    exact c13709 h u49_206 hv u5_117
  have u54_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1304 h u51_301 u41_171 u50_227 u40_262 u34_296 u11_300 hv
  have u55_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c32435 h h0 u52_39 hv u54_302
  exact c27718 h a306 u53_26 u55_42

private theorem c32727 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 8} → T {0, 5, 9} → T {4, 5, 6} → Q {3, 6, 7, 9} → T {5, 8, 9} → False := by
  classical
  intro n108 a30 a101 a313 a116
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u3_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u4_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u5_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c32557 h h0 hv a101
  have u6_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31628 h h0 a101 hv
  have u7_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u8_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13567 h hv u0_29 u7_118
  have u9_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28701 h a313 u0_29 hv
  have u10_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32537 h h0 a313 hv
  have u11_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u1_24 a116
  have u12_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31641 h h0 n108 hv
  have u13_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31671 h h0 hv n108 u10_103
  have u14_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31692 h h0 u12_113 hv a101
  have u15_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14127 h hv u1_24 u12_113
  have u16_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14095 h hv a30 u12_113 a116
  have u17_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32507 h h0 hv u13_106
  have u18_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10482 h hv u9_38 u14_112
  have u19_206 : Q {1, 2, 3, 5} := by
    by_contra hv
    exact c31535 h h0 hv u15_209 u2_210 u11_207 u16_208 u8_205
  have u20_274 : Q {2, 3, 7, 9} := by
    by_contra hv
    exact c1484 h a313 u18_183 u4_239 hv u3_304 u17_310 u5_315
  have u21_23 : T {0, 4, 6} := by
    by_contra hv
    exact c13702 h u19_206 hv u6_120
  have u22_57 : T {1, 5, 8} := by
    by_contra hv
    exact c23352 h u20_274 hv u10_103 u14_112
  exact c23233 h u20_274 u21_23 u22_57

theorem c32728 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro n235 n179 n270 a95 n105
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u3_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u4_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u5_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c14975 h hv u4_29 a95
  have u6_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 n105
  have u7_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u8_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u9_312 : Q {3, 6, 7, 8} := by
    by_contra hv
    exact c32722 h h0 hv n235 n179 n270 a95 n105
  have u10_96 : T {3, 6, 8} := by
    by_contra hv
    exact c1438 h u9_312 hv
  have u11_98 : T {3, 7, 8} := by
    by_contra hv
    exact c1468 h u9_312 hv
  have u12_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1749 h u9_312 hv
  have u13_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c32527 h h0 u9_312 hv
  have u14_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15533 h hv u1_24 u10_96
  have u15_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c32726 h h0 hv u9_312 n179 n270 a95 n105
  have u16_313 : Q {3, 6, 7, 9} := by
    by_contra hv
    exact c1424 h u9_312 n179 n235 n270 u8_300 u15_306 hv
  have u17_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1453 h u16_313 hv
  have u18_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h u16_313 hv
  have u19_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c32537 h h0 u16_313 hv
  have u20_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28701 h u16_313 u4_29 hv
  have u21_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c31787 h h0 hv u18_118
  have u22_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31651 h h0 u13_104 hv u19_103
  have u23_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31653 h h0 hv u13_104 u19_103
  have u24_30 : T {0, 5, 9} := by
    by_contra hv
    exact c28560 h u9_312 hv u20_38
  have u25_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2661 h hv u11_98 u22_101
  have u26_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c31630 h h0 u23_102 hv
  have u27_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c32547 h h0 hv u23_102
  have u28_108 : T {4, 7, 8} := by
    by_contra hv
    exact c32727 h h0 hv u24_30 u22_101 u16_313 u7_116
  have u29_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31642 h h0 u28_108 hv
  have u30_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c32487 h h0 hv u28_108
  have u31_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31744 h h0 u12_117 u28_108 hv
  have u32_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c16047 h hv u1_24 u23_102 u28_108
  have u33_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23047 h hv u1_24 u23_102 u28_108
  have u34_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31737 h h0 u26_119 u29_113 hv
  have u35_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u31_114
  have u36_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10202 h hv u20_38 u31_114
  have u37_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1454 h u16_313 u36_181 u2_237 u33_272 hv u30_308 u27_314
  have u38_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4733 h hv u17_97 u34_107 u18_118
  have u39_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1305 h u37_302 hv
  have u40_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c27159 h u37_302 u4_29 hv
  have u41_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16239 h hv u4_29 u39_87
  have u42_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c646 h hv u25_127 u3_210 u5_215 u14_219 u32_222 u41_224
  have u43_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c31390 h u32_222 hv u42_225 u41_224 u5_215 u3_210 u14_219
  have u44_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9648 h hv u43_43 n105
  have u45_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12328 h hv u20_38 u40_41 u43_43
  exact c32648 h u38_141 u21_187 u45_196 u35_198 u4_29 u44_177 u6_162

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases134
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases134.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32729 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 6, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro a235 n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u4_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u0_24 u3_116
  have u5_46 : T {1, 3, 6} := by
    by_contra hv
    exact c686 h a235 hv
  have u6_47 : T {1, 3, 7} := by
    by_contra hv
    exact c701 h a235 hv
  have u7_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c17763 h a235 hv u3_116
  have u8_75 : ¬ T {2, 4, 9} := by
    intro hv
    exact c17777 h a235 u2_29 hv
  have u9_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c17881 h a235 u2_29 hv u3_116
  have u10_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c17883 h a235 u2_29 hv u3_116
  have u11_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25619 h hv u0_24 u5_46
  have u12_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c31923 h h0 hv u5_46 u6_47
  have u13_71 : T {2, 4, 5} := by
    by_contra hv
    exact c17824 h a235 u7_10 hv u8_75
  have u14_74 : T {2, 4, 8} := by
    by_contra hv
    exact c17826 h a235 u7_10 hv u8_75
  have u15_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c1162 h hv u9_78
  have u16_26 : T {0, 4, 9} := by
    by_contra hv
    exact c17774 h a235 hv u9_78
  have u17_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv u10_103
  have u18_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 u10_103 hv
  have u19_15 : T {0, 2, 9} := by
    by_contra hv
    exact c17768 h a235 hv u10_103
  have u20_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u3_116 u12_200 hv u11_291
  have u21_36 : ¬ T {0, 8, 9} := by
    intro hv
    exact c17781 h a235 hv u13_71
  have u22_30 : ¬ T {0, 5, 9} := by
    intro hv
    exact c17779 h a235 hv u14_74
  have u23_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13567 h hv u2_29 u18_118
  have u24_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c28419 h u20_311 u0_24 hv
  have u25_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13720 h hv u21_36 n105
  have u26_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14134 h hv u22_30 n105
  have u27_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32599 h h0 hv u24_40
  have u28_208 : Q {1, 2, 3, 7} := by
    by_contra hv
    exact c31535 h h0 u25_206 u26_209 u1_210 u4_207 hv u23_205
  have u29_41 : T {1, 2, 7} := by
    by_contra hv
    exact c605 h u28_208 hv
  have u30_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c13985 h u28_208 hv u3_116
  have u31_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c13993 h u28_208 u2_29 hv
  have u32_33 : T {0, 6, 9} := by
    by_contra hv
    exact c13998 h u28_208 hv u10_103
  have u33_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27859 h hv u16_26 u29_41
  have u34_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17578 h hv u30_23 n105 u31_107
  have u35_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28181 h hv u19_15 u16_26 u32_33
  exact c1396 h u20_311 u27_177 u34_233 u15_268 u17_298 u33_307 u35_309

theorem c32730 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 8, 9} → Q {0, 3, 6, 7} → T {5, 8, 9} → False := by
  classical
  intro n200 a179 a116
  have u0_18 : T {0, 3, 6} := by
    by_contra hv
    exact c266 h a179 hv
  have u1_19 : T {0, 3, 7} := by
    by_contra hv
    exact c281 h a179 hv
  have u2_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32123 h h0 u1_19 u0_18 hv
  have u3_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c32323 h h0 u1_19 u0_18 hv
  have u4_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 a116 n200 hv u3_291
  exact c31607 h h0 u3_291 n200 u2_256 u4_311

private theorem c32731 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 7, 9} → ¬ Q {1, 2, 3, 7} → ¬ T {3, 4, 6} → ¬ T {0, 4, 6} → ¬ Q {0, 1, 2, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 4, 7} → False := by
  classical
  intro a224 n208 n87 n23 n125 n220 n213
  have u0_101 : T {4, 5, 6} := by
    by_contra hv
    exact c16322 h a224 n23 n87 hv
  have u1_106 : T {4, 6, 8} := by
    by_contra hv
    exact c16324 h a224 n23 n87 hv
  have u2_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c16225 h a224 hv u1_106
  have u3_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c16229 h a224 hv u0_101
  have u4_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31660 h h0 u0_101 u1_106 hv
  have u5_223 : ¬ Q {1, 2, 7, 8} := by
    intro hv
    exact c16084 h hv u2_17 u4_107
  have u6_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c15246 h hv u3_20 u4_107
  exact c616 h a224 n125 n208 n213 u6_217 n220 u5_223

theorem c32732 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 6, 7} → T {3, 6, 7} → T {5, 8, 9} → False := by
  classical
  intro a179 a95 a116
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u2_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u3_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c14975 h hv u1_29 a95
  have u4_18 : T {0, 3, 6} := by
    by_contra hv
    exact c266 h a179 hv
  have u5_19 : T {0, 3, 7} := by
    by_contra hv
    exact c281 h a179 hv
  have u6_31 : T {0, 6, 7} := by
    by_contra hv
    exact c457 h a179 hv
  have u7_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c9923 h a179 hv a116
  have u8_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14685 h hv u4_18 a116
  have u9_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c32323 h h0 u5_19 u4_18 hv
  have u10_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32123 h h0 u5_19 u4_18 hv
  have u11_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16417 h hv u5_19 u0_24 u6_31
  have u12_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15567 h hv u5_19 u0_24 u6_31
  have u13_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32730 h h0 hv a179 a116
  have u14_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31604 h h0 u13_200 u9_291 u10_256 hv
  have u15_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h u14_311 hv
  have u16_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c28419 h u14_311 u0_24 hv
  have u17_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c28459 h u14_311 hv u0_24 u6_31
  have u18_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c28461 h u14_311 hv u0_24 u6_31
  have u19_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c15953 h hv u0_24 u15_93
  have u20_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15781 h hv u1_29 u15_93 a116
  have u21_41 : T {1, 2, 7} := by
    by_contra hv
    exact c12888 h u13_200 u7_38 u16_40 hv
  have u22_88 : T {3, 4, 7} := by
    by_contra hv
    exact c12866 h u13_200 u16_40 hv
  have u23_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c78 h hv u17_6
  have u24_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c80 h hv u17_6
  have u25_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c185 h hv u18_13
  have u26_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c28417 h u14_311 hv u21_41
  have u27_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c12869 h u13_200 u21_41 hv
  have u28_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c12975 h u13_200 hv u22_88 a95
  have u29_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c695 h hv u28_47
  have u30_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c32731 h h0 hv u29_208 u27_87 u26_23 u23_125 u20_220 u8_213
  have u31_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c31390 h u19_222 hv u11_225 u30_224 u3_215 u2_210 u12_219
  have u32_103 : T {4, 5, 8} := by
    by_contra hv
    exact c9928 h a179 u31_43 hv
  have u33_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9524 h hv u7_38 u16_40 u31_43
  have u34_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10366 h hv u7_38 u16_40 u31_43
  have u35_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31706 h h0 hv u32_103 a116
  have u36_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10482 h hv u7_38 u35_112
  have u37_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8948 h hv u31_43 u35_112
  exact c282 h a179 u24_131 u25_152 u37_172 u33_176 u34_182 u36_183

theorem c32733 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 6, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro a270 n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u4_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13845 h hv u0_24 u3_116
  have u5_67 : T {2, 3, 6} := by
    by_contra hv
    exact c1001 h a270 hv
  have u6_68 : T {2, 3, 7} := by
    by_contra hv
    exact c1016 h a270 hv
  have u7_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c22663 h a270 hv u3_116
  have u8_54 : ¬ T {1, 4, 9} := by
    intro hv
    exact c22677 h a270 u2_29 hv
  have u9_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c22781 h a270 u2_29 hv u3_116
  have u10_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c22783 h a270 u2_29 hv u3_116
  have u11_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20719 h hv u0_24 u5_67
  have u12_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c31926 h h0 hv u5_67 u6_68
  have u13_50 : T {1, 4, 5} := by
    by_contra hv
    exact c22724 h a270 u7_3 hv u8_54
  have u14_53 : T {1, 4, 8} := by
    by_contra hv
    exact c22726 h a270 u7_3 hv u8_54
  have u15_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c847 h hv u9_57
  have u16_26 : T {0, 4, 9} := by
    by_contra hv
    exact c22674 h a270 hv u9_57
  have u17_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv u10_103
  have u18_118 : T {6, 7, 9} := by
    by_contra hv
    exact c31631 h h0 u10_103 hv
  have u19_8 : T {0, 1, 9} := by
    by_contra hv
    exact c22668 h a270 hv u10_103
  have u20_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32697 h h0 hv u11_256 u3_116 u12_200
  have u21_36 : ¬ T {0, 8, 9} := by
    intro hv
    exact c22681 h a270 hv u13_50
  have u22_30 : ¬ T {0, 5, 9} := by
    intro hv
    exact c22679 h a270 hv u14_53
  have u23_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13567 h hv u2_29 u18_118
  have u24_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c28419 h u20_311 u0_24 hv
  have u25_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13720 h hv u21_36 n105
  have u26_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14134 h hv u22_30 n105
  have u27_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32599 h h0 hv u24_40
  have u28_208 : Q {1, 2, 3, 7} := by
    by_contra hv
    exact c31535 h h0 u25_206 u26_209 u1_210 u4_207 hv u23_205
  have u29_41 : T {1, 2, 7} := by
    by_contra hv
    exact c605 h u28_208 hv
  have u30_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c13985 h u28_208 hv u3_116
  have u31_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c13993 h u28_208 u2_29 hv
  have u32_33 : T {0, 6, 9} := by
    by_contra hv
    exact c13998 h u28_208 hv u10_103
  have u33_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27859 h hv u16_26 u29_41
  have u34_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22478 h hv u30_23 n105 u31_107
  have u35_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28179 h hv u19_8 u16_26 u32_33
  exact c1396 h u20_311 u27_177 u15_233 u34_268 u17_298 u33_307 u35_309

theorem c32735 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 8, 9} → Q {3, 5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro a256 a311 n200 n105
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c28419 h a311 u1_24 hv
  have u4_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c32733 h h0 hv n105
  have u5_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c32729 h h0 hv n105
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u7_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c32730 h h0 n200 hv u6_116
  have u8_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32728 h h0 u5_235 u7_179 u4_270 hv n105
  have u9_31 : T {0, 6, 7} := by
    by_contra hv
    exact c32584 h h0 hv u8_95 n105 n200
  have u10_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28421 h a311 u9_31 hv
  have u11_41 : T {1, 2, 7} := by
    by_contra hv
    exact c28468 h a311 u10_38 u3_40 hv
  have u12_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c28417 h a311 hv u11_41
  have u13_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c28461 h a311 hv u1_24 u9_31
  have u14_51 : T {1, 4, 6} := by
    by_contra hv
    exact c28414 h a311 u13_13 hv
  have u15_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c28459 h a311 hv u1_24 u9_31
  have u16_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28408 h a311 u15_6 hv
  have u17_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32599 h h0 hv u3_40
  have u18_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 n105
  have u19_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c20719 h a256 u1_24 hv
  have u20_87 : T {3, 4, 6} := by
    by_contra hv
    exact c20808 h a256 u19_67 hv u8_95
  have u21_10 : T {0, 2, 4} := by
    by_contra hv
    exact c20704 h a256 hv u8_95
  have u22_80 : T {2, 6, 7} := by
    by_contra hv
    exact c20840 h a256 hv u8_95 n105
  have u23_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c20721 h a256 u9_31 hv
  have u24_68 : T {2, 3, 7} := by
    by_contra hv
    exact c20716 h a256 u12_23 hv
  have u25_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12699 h hv u14_51 u16_72 u20_87
  have u26_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c28499 h a311 u21_10 u16_72 hv
  have u27_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11119 h hv u11_41 u24_68 u22_80
  have u28_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12370 h hv u10_38 u23_65 u26_73
  have u29_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c32585 h u25_198 u18_162 hv u2_29 n200 u27_187 u28_196
  exact c424 h u29_141 u18_162 u17_177 u27_187 u28_196 u25_198 n200

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases135
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases135.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32736 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro a311 n200 n105
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c32733 h h0 hv n105
  have u4_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c32729 h h0 hv n105
  have u5_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u6_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c32730 h h0 n200 hv u5_116
  have u7_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32728 h h0 u4_235 u6_179 u3_270 hv n105
  have u8_31 : T {0, 6, 7} := by
    by_contra hv
    exact c32584 h h0 hv u7_95 n105 n200
  have u9_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u0_49 n105
  have u10_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c28419 h a311 u1_24 hv
  have u11_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28421 h a311 u8_31 hv
  have u12_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c28459 h a311 hv u1_24 u8_31
  have u13_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c28461 h a311 hv u1_24 u8_31
  have u14_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32599 h h0 hv u10_40
  have u15_41 : T {1, 2, 7} := by
    by_contra hv
    exact c28468 h a311 u11_38 u10_40 hv
  have u16_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28408 h a311 u12_6 hv
  have u17_51 : T {1, 4, 6} := by
    by_contra hv
    exact c28414 h a311 u13_13 hv
  have u18_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c28417 h a311 hv u15_41
  have u19_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32735 h h0 hv a311 n200 n105
  have u20_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31607 h h0 hv n200 u19_256 a311
  have u21_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c25619 h u20_291 u1_24 hv
  have u22_87 : T {3, 4, 6} := by
    by_contra hv
    exact c25708 h u20_291 u21_46 hv u7_95
  have u23_59 : T {1, 6, 7} := by
    by_contra hv
    exact c25740 h u20_291 hv u7_95 n105
  have u24_18 : T {0, 3, 6} := by
    by_contra hv
    exact c25704 h u20_291 hv u21_46 u7_95
  have u25_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c25621 h u20_291 u8_31 hv
  have u26_47 : T {1, 3, 7} := by
    by_contra hv
    exact c25616 h u20_291 u18_23 hv
  have u27_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c25613 h u20_291 u24_18 hv
  have u28_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12699 h hv u17_51 u16_72 u22_87
  have u29_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11087 h hv u15_41 u26_47 u23_59
  have u30_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12338 h hv u11_38 u25_44 u27_52
  have u31_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c32585 h u28_198 u9_162 hv u2_29 n200 u29_187 u30_196
  exact c424 h u31_141 u9_162 u14_177 u29_187 u30_196 u28_198 n200

theorem c32737 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 8, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro n200 n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c32733 h h0 hv n105
  have u4_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c32729 h h0 hv n105
  have u5_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv u1_49 n105
  have u6_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u7_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c32730 h h0 n200 hv u6_116
  have u8_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32728 h h0 u4_235 u7_179 u3_270 hv n105
  have u9_31 : T {0, 6, 7} := by
    by_contra hv
    exact c32584 h h0 hv u8_95 n105 n200
  have u10_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32736 h h0 hv n200 n105
  have u11_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u6_116 n200 u10_311 hv
  have u12_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c32697 h h0 u10_311 hv u6_116 n200
  have u13_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c25619 h u11_291 u0_24 hv
  have u14_18 : T {0, 3, 6} := by
    by_contra hv
    exact c25704 h u11_291 hv u13_46 u8_95
  have u15_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c25621 h u11_291 u9_31 hv
  have u16_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c25613 h u11_291 u14_18 hv
  have u17_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c20719 h u12_256 u0_24 hv
  have u18_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c20713 h u12_256 u14_18 hv
  have u19_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12616 h hv u15_44 u13_46 u1_49
  have u20_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11134 h hv u13_46 u17_67 u8_95
  have u21_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12314 h hv u1_49 u18_73
  have u22_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9742 h hv u16_52 u18_73 n105
  have u23_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c32585 h u19_198 u5_162 hv u2_29 n200 u20_187 u21_196
  exact c424 h u23_141 u5_162 u22_177 u20_187 u21_196 u19_198 n200

theorem c32738 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 8, 9} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro a256 n95 n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u2_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u3_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u4_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u5_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32737 h h0 hv n105
  have u6_59 : T {1, 6, 7} := by
    by_contra hv
    exact c12998 h u5_200 hv n95 n105
  have u7_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c12881 h u5_200 u6_59 hv
  have u8_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c969 h hv u7_65
  have u9_38 : T {1, 2, 4} := by
    by_contra hv
    exact c12864 h u5_200 hv n95
  have u10_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c31918 h h0 u5_200 hv u9_38
  have u11_88 : T {3, 4, 7} := by
    by_contra hv
    exact c12866 h u5_200 u10_40 hv
  have u12_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c592 h hv u10_40
  have u13_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21975 h hv u1_29 u6_59
  have u14_80 : T {2, 6, 7} := by
    by_contra hv
    exact c13000 h u5_200 hv n95 n105
  have u15_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c1425 h hv n95
  have u16_57 : T {1, 5, 8} := by
    by_contra hv
    exact c855 h a256 hv
  have u17_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c20719 h a256 u0_24 hv
  have u18_10 : T {0, 2, 4} := by
    by_contra hv
    exact c20704 h a256 hv n95
  have u19_18 : T {0, 3, 6} := by
    by_contra hv
    exact c20804 h a256 hv u17_67 n95
  have u20_31 : T {0, 6, 7} := by
    by_contra hv
    exact c20838 h a256 hv n95 n105
  have u21_68 : T {2, 3, 7} := by
    by_contra hv
    exact c20768 h a256 u7_65 u17_67 hv
  have u22_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c20707 h a256 hv u11_88
  have u23_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9235 h hv u16_57 u14_80
  have u24_72 : T {2, 4, 6} := by
    by_contra hv
    exact c12938 h u5_200 u10_40 u17_67 hv
  have u25_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c28355 h hv u18_10 u9_38 u24_72
  have u26_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c29057 h hv u18_10 u9_38 u24_72
  have u27_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c32123 h h0 hv u19_18 a256
  have u28_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27695 h hv u20_31 u6_59 u14_80
  have u29_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26839 h hv u20_31 u6_59 u14_80
  have u30_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c19459 h hv u1_29 u21_68
  have u31_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11619 h hv u16_57 u21_68
  have u32_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c12971 h u5_200 hv u21_68 u11_88
  have u33_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c172 h hv u22_12
  have u34_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c1347 h hv u23_174 u2_230 u13_265 u29_299 u3_304 u28_305
  have u35_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10499 h hv u16_57 u24_72
  have u36_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c1478 h hv u35_183 u4_239 u3_304 u25_310 u15_313 u26_315
  have u37_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c31288 h u25_310 u35_183 u26_315 u36_274 u15_313 hv u4_239
  have u38_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c31565 h h0 hv u30_247 u34_302 u31_191
  have u39_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24304 h hv u27_19 u32_47 u37_99
  have u40_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23596 h hv u27_19 u32_47 u37_99
  exact c31226 h u39_281 u38_282 u33_156 u24_72 u40_276 u12_212 u8_262

theorem c32739 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {3, 6, 7} → ¬ Q {3, 5, 8, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro n95 n311 n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u4_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u5_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32737 h h0 hv n105
  have u6_38 : T {1, 2, 4} := by
    by_contra hv
    exact c12864 h u5_200 hv n95
  have u7_59 : T {1, 6, 7} := by
    by_contra hv
    exact c12998 h u5_200 hv n95 n105
  have u8_80 : T {2, 6, 7} := by
    by_contra hv
    exact c13000 h u5_200 hv n95 n105
  have u9_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c31918 h h0 u5_200 hv u6_38
  have u10_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21975 h hv u2_29 u7_59
  have u11_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c12871 h u5_200 hv u8_80
  have u12_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32738 h h0 hv n95 n105
  have u13_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31604 h h0 u5_200 hv u12_256 n311
  have u14_78 : T {2, 5, 8} := by
    by_contra hv
    exact c1170 h u13_291 hv
  have u15_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c25619 h u13_291 u0_24 hv
  have u16_3 : T {0, 1, 4} := by
    by_contra hv
    exact c25604 h u13_291 hv n95
  have u17_31 : T {0, 6, 7} := by
    by_contra hv
    exact c25738 h u13_291 hv n95 n105
  have u18_47 : T {1, 3, 7} := by
    by_contra hv
    exact c25668 h u13_291 u11_44 u15_46 hv
  have u19_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9237 h hv u7_59 u14_78
  have u20_51 : T {1, 4, 6} := by
    by_contra hv
    exact c12906 h u5_200 u9_40 u15_46 hv
  have u21_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25388 h hv u11_44 u15_46 u1_49
  have u22_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12616 h hv u11_44 u15_46 u1_49
  have u23_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28191 h hv u16_3 u6_38 u20_51
  have u24_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27695 h hv u17_31 u7_59 u8_80
  have u25_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26839 h hv u17_31 u7_59 u8_80
  have u26_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24359 h hv u2_29 u18_47
  have u27_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11613 h hv u18_47 u14_78
  have u28_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c1347 h hv u19_174 u3_230 u10_265 u25_299 u4_304 u24_305
  have u29_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31450 h h0 u23_309 hv u22_198 u21_289
  have u30_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c31564 h h0 u28_302 hv u26_282 u27_191
  have u31_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31459 h h0 u26_282 u27_191 u30_247 hv
  exact c31639 h h0 u31_107 u29_114

theorem c32740 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro a95 n105
  have u0_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c32733 h h0 hv n105
  have u1_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c32729 h h0 hv n105
  have u2_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31635 h h0 n105 hv
  have u3_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c32732 h h0 hv a95 u2_116
  exact c32728 h h0 u1_235 u3_179 u0_270 a95 n105

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases136
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases136.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32741 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 3, 7} → ¬ T {4, 6, 7} → False := by
  classical
  intro a47 n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c32645 h h0 hv
  have u2_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c32642 h h0 hv
  have u3_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32740 h h0 hv n105
  have u4_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32737 h h0 hv n105
  have u5_59 : T {1, 6, 7} := by
    by_contra hv
    exact c12998 h u4_200 hv u3_95 n105
  have u6_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32739 h h0 u3_95 hv n105
  have u7_80 : T {2, 6, 7} := by
    by_contra hv
    exact c13000 h u4_200 hv u3_95 n105
  have u8_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c28535 h u6_311 hv u5_59 u7_80
  have u9_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15638 h hv u8_31 u3_95 n105
  have u10_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16494 h hv u8_31 u3_95 n105
  have u11_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c12871 h u4_200 hv u7_80
  have u12_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c654 h hv u11_44
  have u13_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c28405 h u6_311 hv u7_80
  have u14_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c39 h hv u13_3
  have u15_38 : T {1, 2, 4} := by
    by_contra hv
    exact c12864 h u4_200 hv u3_95
  have u16_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c31918 h h0 u4_200 hv u15_38
  have u17_88 : T {3, 4, 7} := by
    by_contra hv
    exact c12866 h u4_200 u16_40 hv
  have u18_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c592 h hv u16_40
  have u19_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c12881 h u4_200 u5_59 hv
  have u20_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28411 h u6_311 hv u5_59
  have u21_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32738 h h0 hv u3_95 n105
  have u22_36 : T {0, 8, 9} := by
    by_contra hv
    exact c536 h u4_200 hv
  have u23_30 : T {0, 5, 9} := by
    by_contra hv
    exact c450 h u4_200 hv
  have u24_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c1565 h hv n105
  have u25_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c31923 h h0 u4_200 hv a47
  have u26_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c12921 h u4_200 a47 hv u5_59
  have u27_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c12971 h u4_200 a47 hv u17_88
  have u28_72 : ¬ T {2, 4, 6} := by
    intro hv
    exact c12875 h u4_200 a47 hv
  have u29_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24219 h hv u23_30 a47
  have u30_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23521 h hv u22_36 a47
  have u31_51 : T {1, 4, 6} := by
    by_contra hv
    exact c12906 h u4_200 u16_40 u25_46 hv
  have u32_73 : T {2, 4, 7} := by
    by_contra hv
    exact c12872 h u4_200 u25_46 hv
  have u33_67 : T {2, 3, 6} := by
    by_contra hv
    exact c12964 h u4_200 u25_46 hv u3_95
  have u34_12 : T {0, 2, 6} := by
    by_contra hv
    exact c28412 h u6_311 hv u26_52
  have u35_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c20630 h hv u20_10 u19_65 u28_72
  have u36_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c21332 h hv u20_10 u19_65 u28_72
  have u37_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c28415 h u6_311 hv u31_51
  have u38_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20399 h hv u0_24 u32_73 u17_88
  have u39_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21247 h hv u0_24 u32_73 u17_88
  have u40_244 : ¬ Q {1, 4, 5, 9} := by
    intro hv
    exact c19091 h hv u34_12 u33_67 u7_80
  have u41_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19941 h hv u34_12 u33_67 u7_80
  have u42_142 : ¬ Q {0, 1, 5, 9} := by
    intro hv
    exact c859 h hv u9_219 u2_234 u40_244 u38_253 u35_255 u21_256
  have u43_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c949 h hv u10_225 u1_240 u41_250 u21_256 u39_259 u36_260
  have u44_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c947 h hv u43_148 u10_225 u1_240 u41_250 u21_256 u39_259 u36_260
  have u45_58 : ¬ T {1, 5, 9} := by
    intro hv
    exact c857 h hv u42_142 u9_219 u2_234 u40_244 u38_253 u35_255 u21_256
  have u46_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26310 h hv u37_13 u44_64
  have u47_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10780 h hv u44_64 u27_68
  have u48_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27012 h hv u37_13 u45_58
  have u49_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11478 h hv u45_58 u27_68
  have u50_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c31537 h h0 hv u30_276 u46_296 u47_185
  have u51_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c31560 h h0 hv u49_190 u29_281 u48_301
  have u52_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c766 h hv u14_135 u18_212 u12_227 u50_241 u24_245 u51_246
  exact c752 h u31_51 u14_135 u18_212 u12_227 u50_241 u24_245 u51_246 u52_247

theorem c32742 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 7} → False := by
  classical
  intro n105
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c32645 h h0 hv
  have u2_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c32642 h h0 hv
  have u3_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u4_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1569 h hv n105
  have u5_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c32737 h h0 hv n105
  have u6_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c32740 h h0 hv n105
  have u7_38 : T {1, 2, 4} := by
    by_contra hv
    exact c12864 h u5_200 hv u6_95
  have u8_59 : T {1, 6, 7} := by
    by_contra hv
    exact c12998 h u5_200 hv u6_95 n105
  have u9_80 : T {2, 6, 7} := by
    by_contra hv
    exact c13000 h u5_200 hv u6_95 n105
  have u10_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32738 h h0 hv u6_95 n105
  have u11_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c32739 h h0 u6_95 hv n105
  have u12_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c31918 h h0 u5_200 hv u7_38
  have u13_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32525 h h0 hv u7_38 u11_311
  have u14_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28411 h u11_311 hv u8_59
  have u15_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c12881 h u5_200 u8_59 hv
  have u16_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c12871 h u5_200 hv u9_80
  have u17_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c28535 h u11_311 hv u8_59 u9_80
  have u18_88 : T {3, 4, 7} := by
    by_contra hv
    exact c12866 h u5_200 u12_40 hv
  have u19_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28416 h u11_311 hv u13_41
  have u20_87 : T {3, 4, 6} := by
    by_contra hv
    exact c12868 h u5_200 u13_41 hv
  have u21_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c971 h hv u15_65
  have u22_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c656 h hv u16_44
  have u23_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16494 h hv u17_31 u6_95 n105
  have u24_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15638 h hv u17_31 u6_95 n105
  have u25_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c32741 h h0 hv n105
  have u26_52 : T {1, 4, 7} := by
    by_contra hv
    exact c12914 h u5_200 u13_41 u25_47 hv
  have u27_72 : T {2, 4, 6} := by
    by_contra hv
    exact c12874 h u5_200 u25_47 hv
  have u28_68 : T {2, 3, 7} := by
    by_contra hv
    exact c12972 h u5_200 u25_47 hv u6_95
  have u29_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28413 h u11_311 hv u26_52
  have u30_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c28527 h u11_311 u0_24 u26_52 hv
  have u31_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c21387 h hv u19_23 u27_72 u20_87
  have u32_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c20679 h hv u19_23 u27_72 u20_87
  have u33_13 : T {0, 2, 7} := by
    by_contra hv
    exact c28436 h u11_311 u14_10 u29_12 hv
  have u34_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20350 h hv u14_10 u15_65 u30_73
  have u35_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21192 h hv u14_10 u15_65 u30_73
  have u36_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19949 h hv u33_13 u28_68 u9_80
  have u37_244 : ¬ Q {1, 4, 5, 9} := by
    intro hv
    exact c19099 h hv u33_13 u28_68 u9_80
  have u38_142 : ¬ Q {0, 1, 5, 9} := by
    intro hv
    exact c859 h hv u24_219 u2_234 u37_244 u34_253 u32_255 u10_256
  have u39_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c949 h hv u23_225 u1_240 u36_250 u10_256 u35_259 u31_260
  have u40_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c947 h hv u39_148 u23_225 u1_240 u36_250 u10_256 u35_259 u31_260
  have u41_58 : ¬ T {1, 5, 9} := by
    intro hv
    exact c857 h hv u38_142 u24_219 u2_234 u37_244 u34_253 u32_255 u10_256
  have u42_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c26450 h hv u29_12 u40_64
  have u43_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c27292 h hv u29_12 u41_58
  have u44_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c1309 h hv u22_228 u21_263 u42_297 u4_300 u43_303 u3_304
  exact c1307 h u18_88 u44_172 u22_228 u21_263 u42_297 u4_300 u43_303 u3_304

theorem c32743 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 8, 9} → False := by
  classical
  intro a116
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c31636 h h0 u0_105 a116

theorem c32744 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → False := by
  classical
  intro a311
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c32517 h h0 a311 u0_105

theorem c32745 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 8, 9} → False := by
  classical
  intro a291
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c32317 h h0 a291 u0_105

theorem c32746 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 8, 9} → False := by
  classical
  intro a256
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c32117 h h0 a256 u0_105

theorem c32747 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → False := by
  classical
  intro a200
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c31917 h h0 a200 u0_105

theorem c32753 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 1, 5, 8} →
      ¬ Q {0, 3, 5, 8} → ¬ Q {0, 4, 5, 8} → False := by
  classical
  intro n198 n196 n141 n177 n187
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u2_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c426 h hv n141 n177 n187 n196 n198 u1_200
  exact c32585 h n198 u2_162 n141 u0_29 u1_200 n187 n196

theorem c32755 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → False := by
  classical
  intro n280 n245 n300
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 n280 n300 hv u0_105
  exact c31555 h h0 u1_189 n300 n280 n245

theorem c32763 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 4, 6, 7} → T {1, 4, 6} → T {2, 6, 7} → ¬ Q {2, 4, 6, 7} → False := by
  classical
  intro n300 a51 a80 n280
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u2_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u3_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u4_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u5_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c32745 h h0 hv
  have u6_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 n280 n300 hv u0_105
  have u7_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 n280 hv n300
  have u8_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h u6_189 hv
  have u9_31 : T {0, 6, 7} := by
    by_contra hv
    exact c459 h u6_189 hv
  have u10_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u6_189 u4_49 hv
  have u11_59 : T {1, 6, 7} := by
    by_contra hv
    exact c879 h u7_245 hv
  have u12_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c19175 h u7_245 hv u10_78
  have u13_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c19177 h u7_245 u1_29 hv
  have u14_100 : T {3, 8, 9} := by
    by_contra hv
    exact c19272 h u7_245 u12_21 u13_70 hv
  have u15_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22475 h hv u8_23 a51 u0_105
  have u16_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27695 h hv u9_31 u11_59 a80
  have u17_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26839 h hv u9_31 u11_59 a80
  have u18_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9237 h hv u11_59 u10_78
  have u19_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21975 h hv u1_29 u11_59
  have u20_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c11325 h u6_189 hv u14_100
  have u21_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c19165 h u7_245 hv u14_100
  have u22_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c1347 h hv u18_174 u2_230 u19_265 u17_299 u3_304 u16_305
  have u23_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c1337 h hv u18_174 u2_230 u19_265 u17_299 u22_302 u3_304 u16_305
  have u24_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c583 h hv u20_39
  have u25_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c163 h hv u21_11
  have u26_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25430 h hv u12_21 u4_49 u23_90
  have u27_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25150 h hv u12_21 u4_49 u23_90
  have u28_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c1165 h hv u25_162 u24_218 u15_268 u27_287 u26_289 u5_291
  exact c1157 h u10_78 u25_162 u24_218 u15_268 u28_278 u27_287 u26_289 u5_291

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases137
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases137.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32764 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 4, 6} → T {2, 6, 7} → ¬ Q {0, 5, 6, 8} → ¬ T {2, 4, 6} → False := by
  classical
  intro a51 a80 n196 n72
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u2_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u3_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u4_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12594 h hv u0_49 n72
  have u5_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1076 h hv n72
  have u6_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c32763 h h0 hv a51 a80 u5_280
  have u7_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h u6_300 hv
  have u8_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1419 h u6_300 hv
  have u9_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h u6_300 u3_29 hv
  have u10_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7635 h hv a51 u7_87 u1_105
  have u11_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4719 h hv a80 u8_95 u1_105
  have u12_177 : Q {0, 3, 5, 8} := by
    by_contra hv
    exact c31443 h hv u11_141 u3_29 u2_200 u10_162 u4_198 n196
  have u13_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c32585 h u4_198 u10_162 u11_141 u3_29 u2_200 hv n196
  have u14_40 : T {1, 2, 6} := by
    by_contra hv
    exact c32599 h h0 u12_177 hv
  have u15_84 : ¬ T {2, 7, 9} := by
    intro hv
    exact c9651 h u12_177 a51 hv
  have u16_82 : T {2, 6, 9} := by
    by_contra hv
    exact c9730 h u12_177 u9_43 hv u15_84
  exact c11115 h u13_187 u14_40 a80 u16_82

private theorem c32765 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 6, 7} → ¬ Q {0, 5, 6, 8} → ¬ T {2, 4, 6} → False := by
  classical
  intro a80 n196 n72
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u4_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u5_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c32745 h h0 hv
  have u6_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12594 h hv u4_49 n72
  have u7_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1076 h hv n72
  have u8_51 : ¬ T {1, 4, 6} := by
    intro hv
    exact c32764 h h0 hv a80 n196 n72
  have u9_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv u8_51
  have u10_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c765 h hv u8_51
  have u11_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 u7_280 u9_245 hv
  have u12_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u7_280 u9_245 u0_105 hv
  have u13_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h u11_300 hv
  have u14_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1419 h u11_300 hv
  have u15_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h u11_300 u2_29 hv
  have u16_31 : T {0, 6, 7} := by
    by_contra hv
    exact c459 h u12_189 hv
  have u17_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u12_189 u4_49 hv
  have u18_93 : T {3, 5, 8} := by
    by_contra hv
    exact c11328 h u12_189 u15_43 hv
  have u19_64 : T {1, 8, 9} := by
    by_contra hv
    exact c11376 h u12_189 u15_43 u4_49 hv
  have u20_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c11439 h u12_189 hv u17_78 u18_93
  have u21_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15483 h hv u1_24 u13_88 u0_105
  have u22_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c14975 h hv u2_29 u14_95
  have u23_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19995 h hv u16_31 a80 u14_95
  have u24_244 : ¬ Q {1, 4, 5, 9} := by
    intro hv
    exact c19139 h hv u16_31 a80 u14_95
  have u25_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c26869 h u11_300 hv u17_78
  have u26_138 : ¬ Q {0, 1, 4, 9} := by
    intro hv
    exact c4195 h hv u17_78 u14_95
  have u27_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19847 h hv u2_29 u17_78 u18_93
  have u28_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c11341 h u12_189 u19_64 hv
  have u29_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c26871 h u11_300 hv u19_64
  have u30_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c853 h hv u20_57
  have u31_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28128 h hv u25_8 n72
  have u32_54 : ¬ T {1, 4, 9} := by
    intro hv
    exact c797 h hv u26_138 u22_215 u3_230 u24_244 u10_247 u27_249 u23_250
  have u33_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c988 h hv u28_66
  have u34_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c163 h hv u29_11
  have u35_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c31598 h h0 hv u30_254 u6_198 u31_309
  have u36_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25126 h hv u25_8 u4_49 u32_54
  have u37_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c1165 h hv u34_162 u21_218 u33_268 u36_287 u35_289 u5_291
  exact c1157 h u17_78 u34_162 u21_218 u33_268 u37_278 u36_287 u35_289 u5_291

private theorem c32766 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 4, 6, 7} → ¬ Q {0, 5, 6, 8} → ¬ T {2, 4, 6} → False := by
  classical
  intro n245 n196 n72
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u3_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u4_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c32765 h h0 hv n196 n72
  have u5_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11054 h hv u1_49 u4_80
  have u6_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12594 h hv u1_49 n72
  have u7_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1076 h hv n72
  have u8_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 u7_280 n245 hv
  have u9_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u7_280 n245 u0_105 hv
  have u10_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h u8_300 u3_29 hv
  have u11_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u9_189 u1_49 hv
  have u12_93 : T {3, 5, 8} := by
    by_contra hv
    exact c11328 h u9_189 u10_43 hv
  have u13_64 : T {1, 8, 9} := by
    by_contra hv
    exact c11376 h u9_189 u10_43 u1_49 hv
  have u14_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c11439 h u9_189 hv u11_78 u12_93
  have u15_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c26871 h u8_300 hv u13_64
  have u16_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c843 h hv u14_57
  have u17_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c163 h hv u15_11
  exact c32585 h u6_198 u17_162 u16_141 u3_29 u2_200 u5_187 n196

private theorem c32767 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 7} → T {1, 4, 6} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → False := by
  classical
  intro a300 a51 n187 n196 n198
  have u0_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u3_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h a300 hv
  have u4_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h a300 hv
  have u5_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1419 h a300 hv
  have u6_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7635 h hv a51 u3_87 u2_105
  have u7_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c32585 h n198 u6_162 hv u1_29 u0_200 n187 n196
  have u8_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c4725 h u7_141 u5_95 u2_105 hv
  have u9_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c4685 h u7_141 u4_88 u5_95 hv
  have u10_84 : T {2, 7, 9} := by
    by_contra hv
    exact c4736 h u7_141 hv u9_99 u8_118
  exact c4621 h u7_141 u10_84 u3_87

theorem c32768 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 6, 8} → ¬ T {2, 4, 6} → False := by
  classical
  intro n196 n72
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u4_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12594 h hv u1_49 n72
  have u5_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1076 h hv n72
  have u6_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c32765 h h0 hv n196 n72
  have u7_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11054 h hv u1_49 u6_80
  have u8_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c32766 h h0 hv n196 n72
  have u9_51 : T {1, 4, 6} := by
    by_contra hv
    exact c761 h u8_245 hv
  have u10_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c19177 h u8_245 u2_29 hv
  have u11_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32767 h h0 hv u9_51 u7_187 n196 u4_198
  have u12_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 u5_280 u11_300 hv u0_105
  have u13_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u12_189 u1_49 hv
  have u14_94 : T {3, 5, 9} := by
    by_contra hv
    exact c11430 h u12_189 u1_49 u10_70 hv
  have u15_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c19279 h u8_245 u2_29 u13_78 hv
  have u16_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c19167 h u8_245 hv u14_94
  have u17_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c1383 h hv u15_93
  have u18_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c204 h hv u16_14
  have u19_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c31443 h u17_177 hv u2_29 u3_200 u18_162 u4_198 n196
  exact c424 h u19_141 u18_162 u17_177 u7_187 n196 u4_198 u3_200

theorem c32769 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 4, 6, 7} → T {1, 4, 6} → ¬ T {2, 4, 6} → False := by
  classical
  intro n300 a51 n72
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c32745 h h0 hv
  have u4_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32768 h h0 hv n72
  have u5_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12594 h hv u2_49 n72
  have u6_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1076 h hv n72
  have u7_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 u6_280 n300 hv u0_105
  have u8_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 u6_280 hv n300
  have u9_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c32763 h h0 n300 a51 hv u6_280
  have u10_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h u7_189 hv
  have u11_31 : T {0, 6, 7} := by
    by_contra hv
    exact c459 h u7_189 hv
  have u12_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u7_189 u2_49 hv
  have u13_59 : T {1, 6, 7} := by
    by_contra hv
    exact c879 h u8_245 hv
  have u14_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c19177 h u8_245 u1_29 hv
  have u15_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11054 h hv u2_49 u9_80
  have u16_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22475 h hv u10_23 a51 u0_105
  have u17_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c19279 h u8_245 u1_29 u12_78 hv
  have u18_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c19175 h u8_245 hv u12_78
  have u19_90 : T {3, 4, 9} := by
    by_contra hv
    exact c12410 h u4_196 u2_49 u14_70 hv
  have u20_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1389 h hv u17_93
  have u21_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1393 h hv u17_93
  have u22_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20434 h hv u18_21 n72
  have u23_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c18894 h hv u18_21 u9_80
  have u24_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7557 h hv u13_59 u19_90
  have u25_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15397 h hv u11_31 u19_90
  have u26_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c31548 h h0 hv u23_243 u15_187 u20_298
  have u27_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c31598 h h0 hv u22_254 u5_198 u21_309
  have u28_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c1167 h hv u24_162 u25_218 u16_268 u26_278 u27_289 u3_291
  exact c1157 h u12_78 u24_162 u25_218 u16_268 u26_278 u28_287 u27_289 u3_291

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases138
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases138.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32770 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 4, 6} → ¬ T {2, 4, 6} → False := by
  classical
  intro a51 n72
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u3_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u4_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32768 h h0 hv n72
  have u5_73 : T {2, 4, 7} := by
    by_contra hv
    exact c12314 h u4_196 u1_49 hv
  have u6_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1076 h hv n72
  have u7_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c23239 h hv u0_29 a51
  have u8_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c32769 h h0 hv a51 n72
  have u9_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h u8_300 hv
  have u10_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h u8_300 u0_29 hv
  have u11_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c12419 h u4_196 hv u5_73 u9_88
  have u12_63 : T {1, 7, 9} := by
    by_contra hv
    exact c12356 h u4_196 u10_43 u1_49 hv
  have u13_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c776 h hv u11_52
  have u14_70 : T {2, 3, 9} := by
    by_contra hv
    exact c12316 h u4_196 u11_52 hv
  have u15_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c12321 h u4_196 u12_63 hv
  have u16_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u6_280 u13_245 u2_105 hv
  have u17_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c31816 h h0 u16_189 hv u14_70
  have u18_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c31815 h h0 u16_189 hv u14_70
  have u19_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c975 h hv u15_65
  have u20_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c1035 h hv u17_69
  have u21_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c990 h hv u18_66
  exact c32665 h h0 u21_269 u14_70 u3_154 u7_274 u19_265 u20_275

theorem c32771 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 4, 6} → False := by
  classical
  intro n72
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u2_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u3_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1076 h hv n72
  have u4_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32768 h h0 hv n72
  have u5_27 : T {0, 5, 6} := by
    by_contra hv
    exact c403 h u4_196 hv
  have u6_32 : T {0, 6, 8} := by
    by_contra hv
    exact c476 h u4_196 hv
  have u7_73 : T {2, 4, 7} := by
    by_contra hv
    exact c12314 h u4_196 u0_49 hv
  have u8_51 : ¬ T {1, 4, 6} := by
    intro hv
    exact c32770 h h0 hv n72
  have u9_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv u8_51
  have u10_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 u3_280 u9_245 hv
  have u11_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u3_280 u9_245 u1_105 hv
  have u12_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h u10_300 hv
  have u13_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h u11_189 hv
  have u14_31 : T {0, 6, 7} := by
    by_contra hv
    exact c459 h u11_189 hv
  have u15_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c12419 h u4_196 hv u7_73 u12_88
  have u16_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c23273 h hv u13_23 u5_27 u6_32
  have u17_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23413 h hv u13_23 u5_27 u14_31
  have u18_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22005 h hv u5_27 u14_31 u6_32
  have u19_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22565 h hv u13_23 u14_31 u6_32
  have u20_70 : T {2, 3, 9} := by
    by_contra hv
    exact c12316 h u4_196 u15_52 hv
  exact c32665 h h0 u19_269 u20_70 u2_154 u16_274 u18_265 u17_275

theorem c32772 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 7, 8, 9} → T {1, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {0, 1, 8, 9} → False := by
  classical
  intro n260 a64 n259 n225 n148
  have u0_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c32645 h h0 hv
  have u1_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c32746 h h0 hv
  have u2_250 : Q {1, 4, 8, 9} := by
    by_contra hv
    exact c947 h a64 n148 n225 u0_240 hv u1_256 n259 n260
  exact c955 h u2_250 n148 n225 u0_240 u1_256 n259 n260

theorem c32773 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 7} → ¬ Q {1, 6, 8, 9} → Q {3, 4, 6, 7} → False := by
  classical
  intro a189 n259 a300
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u3_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u4_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u5_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h a300 hv
  have u6_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16473 h hv u1_24 u5_88 u2_105
  have u7_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h a300 hv
  have u8_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c5685 h hv u4_72 u7_87 u2_105
  have u9_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h a300 u0_29 hv
  have u10_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h a189 hv
  have u11_64 : T {1, 8, 9} := by
    by_contra hv
    exact c11376 h a189 u9_43 u3_49 hv
  have u12_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c21387 h hv u10_23 u4_72 u7_87
  exact c32772 h h0 u12_260 u11_64 n259 u6_225 u8_148

private theorem c32774 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 8, 9} → Q {0, 5, 6, 8} → Q {3, 4, 6, 7} → ¬ T {1, 4, 6} → False := by
  classical
  intro a64 a196 a300 n51
  have u0_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u4_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u5_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u6_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u7_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u8_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h a300 hv
  have u9_73 : T {2, 4, 7} := by
    by_contra hv
    exact c12314 h a196 u2_49 hv
  have u10_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21247 h hv u3_24 u9_73 u8_88
  have u11_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c32773 h h0 hv u10_259 a300
  have u12_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 hv u7_245 u4_105 u11_189
  have u13_112 : T {5, 6, 8} := by
    by_contra hv
    exact c1668 h a196 hv
  have u14_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h a300 u6_29 hv
  have u15_63 : T {1, 7, 9} := by
    by_contra hv
    exact c12356 h a196 u14_43 u2_49 hv
  have u16_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5739 h hv u15_63 u13_112
  have u17_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c12419 h a196 hv u9_73 u8_88
  have u18_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6004 h hv u17_52 u1_116
  have u19_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16473 h hv u3_24 u8_88 u4_105
  have u20_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h a300 hv
  have u21_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c5685 h hv u0_72 u20_87 u4_105
  have u22_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6144 h hv n51 u1_116
  have u23_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5881 h hv a64 u4_105
  have u24_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c24071 h u12_280 hv a64
  have u25_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c26871 h a300 hv a64
  have u26_260 : Q {1, 7, 8, 9} := by
    by_contra hv
    exact c32772 h h0 hv a64 u10_259 u19_225 u21_148
  have u27_153 : Q {0, 2, 3, 8} := by
    by_contra hv
    exact c31534 h h0 hv u23_150 u16_149 u5_154 u22_152 u18_151
  have u28_295 : ¬ Q {2, 7, 8, 9} := by
    intro hv
    exact c26172 h hv u24_17 n51
  have u29_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c28972 h hv u25_11 n51
  have u30_14 : T {0, 2, 8} := by
    by_contra hv
    exact c200 h u27_153 hv
  have u31_204 : Q {0, 7, 8, 9} := by
    by_contra hv
    exact c31624 h h0 u26_260 u28_295 hv u29_315
  have u32_36 : ¬ T {0, 8, 9} := by
    intro hv
    exact c26913 h a300 u30_14 u6_29 hv
  exact c540 h u31_204 u32_36

theorem c32775 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 6, 8} → Q {3, 4, 6, 7} → ¬ T {1, 4, 6} → False := by
  classical
  intro a196 a300 n51
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u3_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u4_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h a300 u0_29 hv
  have u5_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h a300 hv
  have u6_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u7_73 : T {2, 4, 7} := by
    by_contra hv
    exact c12314 h a196 u3_49 hv
  have u8_54 : T {1, 4, 9} := by
    by_contra hv
    exact c12354 h a196 u4_43 u3_49 hv
  have u9_63 : T {1, 7, 9} := by
    by_contra hv
    exact c12356 h a196 u4_43 u3_49 hv
  have u10_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20259 h hv u1_24 u7_73 u5_88
  have u11_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21247 h hv u1_24 u7_73 u5_88
  have u12_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c32773 h h0 hv u11_259 a300
  have u13_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 hv u6_245 u2_105 u12_189
  have u14_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c32774 h h0 hv a196 a300 n51
  have u15_8 : T {0, 1, 9} := by
    by_contra hv
    exact c24148 h u13_280 hv u3_49 u14_64
  have u16_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25131 h hv u15_8 u8_54 u9_63
  have u17_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27849 h hv u15_8 u7_73
  exact c31586 h h0 a196 u16_287 u10_252 u17_307

theorem c32776 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 8, 9} → Q {3, 4, 6, 7} → ¬ T {1, 4, 6} → False := by
  classical
  intro n64 a300 n51
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u3_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u4_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u5_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u6_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c32775 h h0 hv a300 n51
  have u7_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h a300 hv
  have u8_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4695 h hv u3_72 u7_87 u2_105
  have u9_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h a300 u4_29 hv
  have u10_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u11_11 : T {0, 2, 5} := by
    by_contra hv
    exact c26870 h a300 hv n64
  have u12_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11376 h hv u9_43 u0_49 n64
  have u13_58 : T {1, 5, 9} := by
    by_contra hv
    exact c26952 h a300 u9_43 hv n64
  have u14_36 : T {0, 8, 9} := by
    by_contra hv
    exact c26996 h a300 hv n64 u1_116
  have u15_85 : T {2, 8, 9} := by
    by_contra hv
    exact c27000 h a300 n64 hv u1_116
  have u16_8 : T {0, 1, 9} := by
    by_contra hv
    exact c26948 h a300 hv u9_43 n64
  have u17_30 : ¬ T {0, 5, 9} := by
    intro hv
    exact c26905 h a300 u11_11 u4_29 hv
  have u18_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c32411 h h0 hv u11_11 a300
  have u19_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c26899 h a300 hv u11_11 u4_29
  have u20_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 hv u10_245 u2_105 u12_189
  have u21_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c24073 h u20_280 hv u13_58
  have u22_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c15261 h hv u14_36 u7_87
  have u23_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17361 h hv u14_36 u3_72
  have u24_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c4481 h hv u15_85 u7_87
  have u25_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28129 h hv u16_8 u3_72
  have u26_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25329 h hv u16_8 u7_87
  have u27_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c448 h hv u17_30
  have u28_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c204 h hv u18_14
  have u29_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c28274 h hv u18_14 n51
  have u30_100 : T {3, 8, 9} := by
    by_contra hv
    exact c24064 h u20_280 u19_4 hv
  have u31_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c294 h hv u21_20
  have u32_290 : ¬ Q {2, 5, 7, 9} := by
    intro hv
    exact c25474 h hv u21_20 n51
  have u33_242 : ¬ Q {1, 4, 5, 7} := by
    intro hv
    exact c18875 h hv u14_36 u15_85 u30_100
  have u34_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20135 h hv u14_36 u15_85 u30_100
  have u35_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31443 h u31_177 u8_141 u4_29 u5_200 u28_162 hv u6_196
  have u36_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c31601 h h0 hv u29_310 u32_290 u27_199
  have u37_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c839 h hv u24_140 u22_217 u23_232 u33_242 u34_251 u36_255
  exact c31596 h h0 u35_198 u26_289 u37_254 u25_309

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases139
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases139.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32777 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → Q {3, 4, 6, 7} → ¬ T {1, 4, 6} → False := by
  classical
  intro a280 a300 n51
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u4_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u5_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u6_64 : T {1, 8, 9} := by
    by_contra hv
    exact c32776 h h0 hv a300 n51
  have u7_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c26871 h a300 hv u6_64
  have u8_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c28972 h hv u7_11 n51
  have u9_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c163 h hv u7_11
  have u10_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c32775 h h0 hv a300 n51
  have u11_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h a300 hv
  have u12_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16473 h hv u1_24 u11_88 u0_105
  have u13_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h a300 hv
  have u14_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c5685 h hv u4_72 u13_87 u0_105
  have u15_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4695 h hv u4_72 u13_87 u0_105
  have u16_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h a280 hv
  have u17_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c24071 h a280 hv u6_64
  have u18_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21247 h hv u1_24 u16_73 u11_88
  have u19_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c253 h hv u17_17
  have u20_295 : ¬ Q {2, 7, 8, 9} := by
    intro hv
    exact c26172 h hv u17_17 n51
  have u21_260 : Q {1, 7, 8, 9} := by
    by_contra hv
    exact c32772 h h0 hv u6_64 u18_259 u12_225 u14_148
  have u22_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31443 h u19_177 u15_141 u2_29 u3_200 u9_162 hv u10_196
  have u23_204 : Q {0, 7, 8, 9} := by
    by_contra hv
    exact c31624 h h0 u21_260 u20_295 hv u8_315
  have u24_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1790 h u21_260 hv
  have u25_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c32157 h h0 u21_260 hv
  have u26_27 : T {0, 5, 6} := by
    by_contra hv
    exact c21308 h u21_260 u7_11 u17_17 hv
  have u27_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c21387 h u21_260 hv u4_72 u13_87
  have u28_22 : T {0, 4, 5} := by
    by_contra hv
    exact c21306 h u21_260 u7_11 u17_17 hv
  have u29_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c31897 h h0 u22_198 hv
  have u30_35 : T {0, 7, 9} := by
    by_contra hv
    exact c525 h u23_204 hv
  have u31_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13843 h hv u28_22 u24_120
  have u32_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13563 h hv u26_27 u24_120
  have u33_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31659 h h0 hv u25_101 u29_107
  have u34_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14052 h hv u27_23 u25_101 u29_107
  have u35_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14192 h hv u27_23 u25_101 u29_107
  have u36_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13719 h hv u30_35 u33_106
  exact c31535 h h0 u36_206 u35_209 u5_210 u31_207 u34_208 u32_205

theorem c32778 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 7} → ¬ T {1, 4, 6} → False := by
  classical
  intro a300 n51
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u4_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u5_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u6_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c765 h hv n51
  have u7_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u8_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h a300 hv
  have u9_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26877 h a300 u2_29 hv
  have u10_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c15959 h hv u2_29 u8_88
  have u11_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c32777 h h0 hv a300 n51
  have u12_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u11_280 u7_245 u0_105 hv
  have u13_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u12_189 u1_49 hv
  have u14_93 : T {3, 5, 8} := by
    by_contra hv
    exact c11328 h u12_189 u9_43 hv
  have u15_259 : Q {1, 6, 8, 9} := by
    by_contra hv
    exact c32773 h h0 u12_189 hv a300
  have u16_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19847 h hv u2_29 u13_78 u14_93
  have u17_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5179 h hv u13_78 u8_88
  have u18_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c21115 h hv u2_29 u13_78 u14_93
  have u19_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c32147 h h0 u15_259 hv
  have u20_253 : Q {1, 5, 6, 9} := by
    by_contra hv
    exact c916 h u15_259 u17_145 u10_222 u3_237 u6_247 hv u18_258
  have u21_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c21247 h u15_259 u4_24 hv u8_88
  have u22_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c32087 h h0 u20_253 hv
  have u23_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c1095 h hv u21_73
  have u24_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31667 h h0 u19_102 u22_108 hv
  have u25_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c31573 h h0 hv u23_284 u16_249 u5_304
  exact c32680 h h0 u25_193 u24_109 u23_284

private theorem c32779 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 2, 9} → Q {1, 6, 8, 9} → ¬ T {1, 4, 6} → False := by
  classical
  intro n43 a259 n51
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u4_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u5_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u6_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u7_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u8_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32778 h h0 hv n51
  have u9_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 hv u7_245 u8_300
  have u10_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u9_280 hv
  have u11_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c21247 h a259 u1_24 u10_73 hv
  have u12_11 : T {0, 2, 5} := by
    by_contra hv
    exact c21126 h a259 hv u11_88
  have u13_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c32148 h h0 a259 u12_11 hv
  have u14_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c140 h hv u13_10
  have u15_64 : T {1, 8, 9} := by
    by_contra hv
    exact c958 h a259 hv
  have u16_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c21139 h a259 u1_24 hv
  have u17_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c21133 h a259 hv u10_73
  have u18_86 : T {3, 4, 5} := by
    by_contra hv
    exact c21222 h a259 u17_17 u16_66 hv
  have u19_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7841 h hv u15_64 u18_86
  have u20_92 : T {3, 5, 7} := by
    by_contra hv
    exact c21224 h a259 u17_17 u16_66 hv
  have u21_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6721 h hv u15_64 u20_92
  have u22_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2224 h hv u11_88 u0_116
  have u23_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c32147 h h0 a259 hv
  have u24_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c7968 h hv u6_49 u23_102
  have u25_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5881 h hv u15_64 u3_105
  have u26_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u9_280 u7_245 hv u8_300
  have u27_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u26_189 u6_49 hv
  have u28_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6144 h hv n51 u0_116
  have u29_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c765 h hv n51
  have u30_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c641 h hv n43
  have u31_93 : T {3, 5, 8} := by
    by_contra hv
    exact c11328 h u26_189 n43 hv
  have u32_58 : T {1, 5, 9} := by
    by_contra hv
    exact c11374 h u26_189 n43 u6_49 hv
  have u33_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c21115 h hv u2_29 u27_78 u31_93
  have u34_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5173 h hv u10_73 u31_93
  have u35_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8177 h hv u18_86 u20_92 u31_93
  have u36_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6295 h hv u32_58 u3_105
  have u37_253 : Q {1, 5, 6, 9} := by
    by_contra hv
    exact c916 h a259 u34_145 u30_222 u4_237 u29_247 hv u33_258
  have u38_151 : Q {0, 2, 3, 6} := by
    by_contra hv
    exact c31534 h h0 u36_153 u25_150 u14_149 u5_154 u28_152 hv
  have u39_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c32087 h h0 u37_253 hv
  have u40_160 : Q {0, 2, 5, 6} := by
    by_contra hv
    exact c171 h u38_151 u22_124 u21_156 hv u19_164 u24_165 u35_166
  exact c7268 h u40_160 u6_49 u39_108

theorem c32780 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 6, 8, 9} → ¬ T {1, 4, 6} → False := by
  classical
  intro a259 n51
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u4_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u5_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u6_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32778 h h0 hv n51
  have u7_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 hv u5_245 u6_300
  have u8_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u7_280 u5_245 hv u6_300
  have u9_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u8_189 u0_49 hv
  have u10_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u7_280 hv
  have u11_64 : T {1, 8, 9} := by
    by_contra hv
    exact c958 h a259 hv
  have u12_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1775 h a259 hv
  have u13_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c32147 h h0 a259 hv
  have u14_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c21247 h a259 u3_24 u10_73 hv
  have u15_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c21133 h a259 hv u10_73
  have u16_43 : T {1, 2, 9} := by
    by_contra hv
    exact c32779 h h0 hv a259 n51
  have u17_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c11329 h u8_189 u16_43 hv
  have u18_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c31809 h h0 u8_189 hv u16_43
  have u19_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c31810 h h0 u8_189 hv u16_43
  have u20_58 : ¬ T {1, 5, 9} := by
    intro hv
    exact c11379 h u8_189 u16_43 hv u11_64
  have u21_8 : T {0, 1, 9} := by
    by_contra hv
    exact c24068 h u7_280 hv u17_93
  have u22_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24184 h u7_280 hv u17_93 u1_116
  have u23_45 : T {1, 3, 5} := by
    by_contra hv
    exact c24154 h u7_280 u15_17 hv u17_93
  have u24_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13286 h hv u18_39 u14_88
  have u25_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10208 h hv u19_42 u13_102
  have u26_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12448 h hv u19_42 u14_88
  have u27_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c866 h hv u20_58
  have u28_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c32210 h h0 u7_280 hv u21_8
  have u29_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c22953 h hv u3_24 u22_57
  have u30_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28815 h hv u2_29 u22_57 u9_78
  have u31_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27267 h hv u2_29 u22_57 u9_78
  have u32_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26039 h hv u3_24 u23_45
  have u33_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c25188 h hv u28_7 u14_88
  have u34_314 : Q {3, 6, 8, 9} := by
    by_contra hv
    exact c31274 h h0 u24_203 u32_294 hv u12_119
  have u35_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c31594 h h0 hv u27_253 u26_197 u33_288
  exact c1456 h u34_314 u25_181 u4_237 u29_272 u31_302 u35_308 u30_313

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases140
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases140.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32781 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 5, 9} → T {1, 2, 9} → ¬ T {1, 4, 6} → False := by
  classical
  intro n58 a43 n51
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u4_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u5_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32778 h h0 hv n51
  have u6_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 hv u4_245 u5_300
  have u7_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u6_280 u4_245 hv u5_300
  have u8_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h u7_189 hv
  have u9_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28137 h hv u8_23 a43
  have u10_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c11329 h u7_189 a43 hv
  have u11_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24184 h u6_280 hv u10_93 u1_116
  have u12_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c24075 h u6_280 hv u11_57
  have u13_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25334 h hv u12_21 n51
  have u14_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c11337 h u7_189 u11_57 hv
  have u15_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12596 h hv n51 u14_70
  have u16_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c31597 h h0 hv u9_309 u13_289 u15_198
  have u17_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31595 h h0 u16_254 u13_289 u9_309 u15_198 hv
  have u18_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31709 h h0 u1_116 u17_114 hv
  have u19_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c32047 h h0 hv u18_112
  have u20_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u7_189 u2_49 hv
  have u21_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31707 h h0 u1_116 u17_114 hv
  have u22_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c5571 h hv u20_78 u21_103 u18_112
  have u23_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16351 h hv u0_29 u21_103 u18_112
  have u24_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c32137 h h0 hv u21_103
  have u25_8 : T {0, 1, 9} := by
    by_contra hv
    exact c24068 h u6_280 hv u10_93
  have u26_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c32210 h h0 u6_280 hv u25_8
  have u27_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c105 h hv u26_7
  have u28_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c31810 h h0 u7_189 hv a43
  have u29_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c630 h hv u28_42
  have u30_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c32780 h h0 hv n51
  have u31_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c868 h hv n58
  have u32_64 : T {1, 8, 9} := by
    by_contra hv
    exact c24152 h u6_280 u2_49 n58 hv
  have u33_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c946 h hv u22_147 u23_224 u3_239 u19_249 u31_255 u24_258
  exact c32772 h h0 u33_260 u32_64 u30_259 u29_225 u27_148

private theorem c32782 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 9} → ¬ T {1, 4, 6} → False := by
  classical
  intro a43 n51
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u2_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u3_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u4_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u5_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u6_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u7_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32778 h h0 hv n51
  have u8_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 hv u6_245 u7_300
  have u9_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u8_280 u6_245 hv u7_300
  have u10_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u9_189 u3_49 hv
  have u11_23 : T {0, 4, 6} := by
    by_contra hv
    exact c341 h u9_189 hv
  have u12_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c11329 h u9_189 a43 hv
  have u13_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c31810 h h0 u9_189 hv a43
  have u14_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28137 h hv u11_23 a43
  have u15_57 : T {1, 5, 8} := by
    by_contra hv
    exact c24184 h u8_280 hv u12_93 u0_116
  have u16_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c618 h hv u13_42
  have u17_94 : T {3, 5, 9} := by
    by_contra hv
    exact c11326 h u9_189 u13_42 hv
  have u18_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c24075 h u8_280 hv u15_57
  have u19_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c11337 h u9_189 u15_57 hv
  have u20_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25334 h hv u18_21 n51
  have u21_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12596 h hv n51 u19_70
  have u22_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c31597 h h0 hv u14_309 u20_289 u21_198
  have u23_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31595 h h0 u22_254 u20_289 u14_309 u21_198 hv
  have u24_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u23_114
  have u25_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31707 h h0 u0_116 u23_114 hv
  have u26_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31709 h h0 u0_116 u23_114 hv
  have u27_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31662 h h0 u24_107 hv u5_105
  have u28_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c31658 h h0 hv u24_107 u5_105
  have u29_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c13993 h hv u2_29 u24_107
  have u30_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18285 h hv u11_23 u1_72 u24_107
  have u31_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17437 h hv u11_23 u1_72 u24_107
  have u32_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17879 h hv u2_29 u10_78 u25_103
  have u33_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16883 h hv u2_29 u10_78 u26_112
  have u34_115 : T {5, 7, 9} := by
    by_contra hv
    exact c31637 h h0 u27_106 hv
  have u35_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8248 h hv u3_49 u28_101
  have u36_47 : ¬ T {1, 3, 7} := by
    intro hv
    exact c31315 h u30_238 hv u4_239 u33_228 u31_232 u32_235 u29_208
  have u37_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8528 h hv u36_47 u28_101
  have u38_58 : T {1, 5, 9} := by
    by_contra hv
    exact c32781 h h0 hv a43 n51
  have u39_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c24073 h u8_280 hv u38_58
  have u40_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6295 h hv u38_58 u5_105
  have u41_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c11339 h u9_189 u38_58 hv
  have u42_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7093 h hv u38_58 u17_94 u34_115
  have u43_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c8089 h hv u38_58 u17_94 u34_115
  have u44_290 : ¬ Q {2, 5, 7, 9} := by
    intro hv
    exact c25474 h hv u39_20 n51
  have u45_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c205 h hv u16_126 u40_153 u42_158 u43_165 u35_167 u37_169
  have u46_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c31464 h u42_158 u37_169 hv u35_167 u40_153 u43_165 u45_162
  have u47_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c12736 h hv n51 u41_69
  have u48_310 : Q {3, 5, 7, 9} := by
    by_contra hv
    exact c31335 h h0 u34_115 hv u44_290 u47_199
  exact c28274 h u48_310 u46_14 n51

theorem c32783 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 4, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → T {3, 5, 8} → ¬ Q {3, 5, 7, 8} → False := by
  classical
  intro n298 n268 n177 n233 a93 n309
  have u0_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u1_307 : Q {3, 5, 6, 8} := by
    by_contra hv
    exact c1382 h a93 n177 n233 n268 n298 hv n309 u0_311
  exact c1392 h u1_307 n177 n233 n268 n298 n309 u0_311

theorem c32784 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 4, 6} → False := by
  classical
  intro n51
  have u0_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u4_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u5_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u6_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c765 h hv n51
  have u7_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c32778 h h0 hv n51
  have u8_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32755 h h0 hv u5_245 u7_300
  have u9_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u8_280 hv
  have u10_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u8_280 u5_245 hv u7_300
  have u11_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17583 h hv u1_24 u9_73 u0_105
  have u12_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u10_189 u2_49 hv
  have u13_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c32780 h h0 hv n51
  have u14_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c32782 h h0 hv n51
  have u15_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c641 h hv u14_43
  have u16_93 : T {3, 5, 8} := by
    by_contra hv
    exact c11328 h u10_189 u14_43 hv
  have u17_64 : T {1, 8, 9} := by
    by_contra hv
    exact c11376 h u10_189 u14_43 u2_49 hv
  have u18_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c24069 h u8_280 hv u16_93
  have u19_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c21115 h hv u3_29 u12_78 u16_93
  have u20_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5173 h hv u9_73 u16_93
  have u21_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c24071 h u8_280 hv u17_64
  have u22_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c11341 h u10_189 u17_64 hv
  have u23_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c912 h hv u20_145 u15_222 u4_237 u6_247 u19_258 u13_259
  have u24_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c253 h hv u21_17
  have u25_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c988 h hv u22_66
  have u26_61 : ¬ T {1, 6, 9} := by
    intro hv
    exact c902 h hv u20_145 u15_222 u4_237 u6_247 u23_253 u19_258 u13_259
  have u27_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28208 h hv u18_8 u14_43 u26_61
  have u28_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26666 h hv u18_8 u14_43 u26_61
  exact c32783 h h0 u28_298 u25_268 u24_177 u11_233 u16_93 u27_309

theorem c32785 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 7, 9} → False := by
  classical
  intro a274
  have u0_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  exact c23239 h a274 u1_29 u0_51

theorem c32786 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 5, 8} → False := by
  classical
  intro a177
  have u0_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u1_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c9735 h a177 u0_51 u1_72 u2_105

theorem c32787 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 8, 9} → False := by
  classical
  intro a184
  have u0_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u1_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c10725 h a184 u0_51 u1_72 u2_105

theorem c32788 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 5, 9} → False := by
  classical
  intro a178
  have u0_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u2_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  exact c9875 h a178 u0_51 u2_72 u1_105

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases141
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases141.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32789 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 5, 8} → Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → False := by
  classical
  intro a233 a307 n309
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u2_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u3_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u4_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c27857 h a307 u0_24 hv
  have u5_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c32477 h h0 a307 hv
  have u6_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c17575 h a233 hv u2_72 u1_105
  have u7_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c17581 h a233 u2_72 u1_105 hv
  have u8_26 : T {0, 4, 9} := by
    by_contra hv
    exact c17594 h a233 hv u7_107 u5_109
  have u9_75 : T {2, 4, 9} := by
    by_contra hv
    exact c17596 h a233 hv u7_107 u5_109
  have u10_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25336 h hv u6_23 u3_49
  have u11_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 u7_107 hv
  have u12_54 : ¬ T {1, 4, 9} := by
    intro hv
    exact c27967 h a307 u8_26 hv u9_75
  have u13_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 n309 u11_114 hv u10_289
  exact c12634 h u13_198 u4_43 u3_49 u12_54

private theorem c32790 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 8} → Q {3, 5, 6, 8} → False := by
  classical
  intro a298 a307
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u2_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u4_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u5_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u6_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u7_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u8_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u9_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c27857 h a307 u0_24 hv
  have u10_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c32477 h h0 a307 hv
  have u11_112 : T {5, 6, 8} := by
    by_contra hv
    exact c1674 h a307 hv
  have u12_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1539 h a298 hv
  have u13_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c32387 h h0 a298 hv
  have u14_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31704 h h0 u11_112 u12_103 hv
  have u15_115 : T {5, 7, 9} := by
    by_contra hv
    exact c31751 h h0 u13_118 hv u10_109
  have u16_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31755 h h0 u13_118 u10_109 hv
  have u17_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u14_114
  have u18_107 : T {4, 6, 9} := by
    by_contra hv
    exact c31639 h h0 hv u14_114
  have u19_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6285 h hv u1_51 u15_115
  have u20_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5863 h hv u1_51 u16_120
  have u21_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7639 h hv u1_51 u3_105 u18_107
  have u22_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4699 h hv u2_72 u3_105 u18_107
  have u23_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c31443 h u6_177 u22_141 u4_29 u5_200 u21_162 u17_198 hv
  have u24_54 : T {1, 4, 9} := by
    by_contra hv
    exact c12354 h u23_196 u9_43 u7_49 hv
  have u25_63 : T {1, 7, 9} := by
    by_contra hv
    exact c12356 h u23_196 u9_43 u7_49 hv
  have u26_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6149 h hv u24_54 u11_112
  have u27_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6019 h hv u25_63 u12_103
  have u28_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5739 h hv u25_63 u11_112
  exact c31534 h h0 u19_153 u20_150 u28_149 u8_154 u26_152 u27_151

private theorem c32791 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → T {3, 5, 8} → False := by
  classical
  intro a307 n309 a93
  have u0_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u3_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u4_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u5_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c32477 h h0 a307 hv
  have u6_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c27857 h a307 u1_24 hv
  have u7_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c32789 h h0 hv a307 n309
  have u8_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c32790 h h0 hv a307
  have u9_268 : Q {2, 3, 5, 8} := by
    by_contra hv
    exact c32783 h h0 u8_298 hv u0_177 u7_233 a93 n309
  have u10_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c22389 h u9_268 hv u2_105
  have u11_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c22483 h u9_268 u1_24 hv u2_105
  have u12_61 : ¬ T {1, 6, 9} := by
    intro hv
    exact c22393 h u9_268 u1_24 hv
  have u13_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c22481 h u9_268 u3_51 u2_105 hv
  have u14_33 : T {0, 6, 9} := by
    by_contra hv
    exact c22506 h u9_268 hv u12_61 u13_107
  have u15_15 : T {0, 2, 9} := by
    by_contra hv
    exact c27854 h a307 hv u11_52
  have u16_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25408 h hv u10_8 u4_49 u12_61
  have u17_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12636 h hv u6_43 u4_49 u12_61
  have u18_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 u13_107 hv
  have u19_26 : T {0, 4, 9} := by
    by_contra hv
    exact c22494 h u9_268 hv u13_107 u5_109
  have u20_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20479 h hv u15_15 u19_26 u14_33
  exact c31595 h h0 u20_254 u16_289 n309 u17_198 u18_114

private theorem c32792 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 5, 8} → ¬ Q {3, 5, 7, 8} → False := by
  classical
  intro a268 n309
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u3_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c32641 h h0 hv
  have u4_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u5_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c32785 h h0 hv
  have u6_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u7_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u8_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c22389 h a268 hv u2_105
  have u9_61 : ¬ T {1, 6, 9} := by
    intro hv
    exact c22393 h a268 u0_24 hv
  have u10_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c22487 h a268 u0_24 u2_105 hv
  have u11_5 : T {0, 1, 6} := by
    by_contra hv
    exact c22384 h a268 hv u10_109
  have u12_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c22481 h a268 u1_51 u2_105 hv
  have u13_33 : T {0, 6, 9} := by
    by_contra hv
    exact c22506 h a268 hv u9_61 u12_107
  have u14_118 : T {6, 7, 9} := by
    by_contra hv
    exact c22512 h a268 u9_61 u12_107 hv
  have u15_6 : T {0, 1, 7} := by
    by_contra hv
    exact c22386 h a268 hv u12_107
  have u16_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25408 h hv u8_8 u7_49 u9_61
  have u17_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31643 h h0 u10_109 hv
  have u18_59 : ¬ T {1, 6, 7} := by
    intro hv
    exact c22451 h a268 u11_5 u1_51 hv
  have u19_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c1599 h hv u12_107
  have u20_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 u12_107 hv
  have u21_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c22423 h a268 u11_5 hv u13_33
  have u22_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31722 h h0 hv u2_105 u14_118
  have u23_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c31724 h h0 hv u2_105 u14_118
  have u24_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21967 h hv u15_6 u17_112
  have u25_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c32398 h h0 hv u15_6 u11_5
  have u26_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c32460 h h0 hv u15_6 u11_5
  have u27_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23496 h hv u21_31 u18_59 u22_111
  have u28_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22640 h hv u21_31 u18_59 u23_117
  have u29_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9342 h hv u18_59 u22_111 u23_117
  have u30_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 n309 u20_114 hv u16_289
  have u31_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c1337 h hv u29_174 u3_230 u24_265 u25_299 u19_302 u4_304 u26_305
  have u32_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c32665 h h0 u28_269 hv u6_154 u5_274 u24_265 u27_275
  exact c12690 h u30_198 u7_49 u32_70 u31_90

private theorem c32793 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 5, 8} → ¬ Q {3, 5, 7, 8} → T {3, 5, 8} → False := by
  classical
  intro n233 n309 a93
  have u0_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u1_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u2_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c32792 h h0 hv n309
  have u3_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32791 h h0 hv n309 a93
  have u4_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1390 h hv u1_177 n233 u2_268 u3_307 n309 u0_311
  exact c32783 h h0 u4_298 u2_268 u1_177 n233 a93 n309

private theorem c32794 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 7, 8} → T {3, 5, 8} → False := by
  classical
  intro n309 a93
  have u0_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u1_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u2_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u3_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u4_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u5_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c32791 h h0 hv n309 a93
  have u6_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c32792 h h0 hv n309
  have u7_233 : Q {1, 3, 5, 8} := by
    by_contra hv
    exact c32793 h h0 hv n309 a93
  have u8_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c17581 h u7_233 u3_72 u4_105 hv
  have u9_82 : ¬ T {2, 6, 9} := by
    intro hv
    exact c17493 h u7_233 u2_24 hv
  have u10_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c1386 h u7_233 u0_177 u6_268 hv u5_307 n309 u1_311
  have u11_118 : T {6, 7, 9} := by
    by_contra hv
    exact c17612 h u7_233 u9_82 u8_107 hv
  exact c32387 h h0 u10_298 u11_118

theorem c32795 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {3, 5, 8} → False := by
  classical
  intro a93
  have u0_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u4_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u5_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u6_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u7_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u8_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u9_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c32787 h h0 hv
  have u10_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c32639 h h0 hv
  have u11_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c32788 h h0 hv
  have u12_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u13_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c32794 h h0 hv a93
  have u14_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c32497 h h0 u13_309 hv
  have u15_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c28239 h u13_309 hv u0_51 u4_72
  have u16_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c28129 h u13_309 hv u4_72
  have u17_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c341 h hv u15_23
  have u18_43 : T {1, 2, 9} := by
    by_contra hv
    exact c28136 h u13_309 u15_23 hv
  have u19_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26877 h hv u3_29 u18_43
  have u20_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27857 h hv u6_24 u18_43
  have u21_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c32505 h h0 u13_309 hv u18_43
  have u22_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c32506 h h0 u13_309 u18_43 hv
  have u23_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c32616 h h0 hv u19_300 u17_189 u5_105
  have u24_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9922 h hv u21_38 u1_116
  have u25_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8944 h hv u22_40 u1_116
  have u26_73 : T {2, 4, 7} := by
    by_contra hv
    exact c1091 h u23_280 hv
  have u27_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31557 h h0 u23_280 hv u17_189 u19_300
  have u28_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c24179 h u23_280 u3_29 hv a93
  have u29_58 : T {1, 5, 9} := by
    by_contra hv
    exact c24146 h u23_280 u16_8 u2_49 hv
  have u30_64 : T {1, 8, 9} := by
    by_contra hv
    exact c24148 h u23_280 u16_8 u2_49 hv
  have u31_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17583 h hv u6_24 u26_73 u5_105
  have u32_52 : T {1, 4, 7} := by
    by_contra hv
    exact c776 h u27_245 hv
  have u33_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c19279 h u27_245 u3_29 hv a93
  have u34_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c851 h hv u28_57
  have u35_21 : T {0, 3, 9} := by
    by_contra hv
    exact c24074 h u23_280 hv u28_57
  have u36_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6152 h hv u28_57 u14_107
  have u37_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10359 h hv u29_58 u4_72
  have u38_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9521 h hv u30_64 u4_72
  have u39_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22483 h hv u6_24 u32_52 u5_105
  have u40_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c1166 h hv u33_78
  have u41_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3212 h hv u33_78 u14_107
  have u42_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c1394 h u13_309 u7_177 u31_233 u39_268 hv u20_307 u8_311
  have u43_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c31586 h h0 hv u40_287 u34_252 u20_307
  have u44_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31585 h h0 u43_196 u40_287 u34_252 u20_307 hv
  have u45_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c286 h hv u41_131 u36_152 u25_172 u38_176 u24_179 u37_182
  have u46_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c32396 h h0 hv u42_298 u18_43
  have u47_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9226 h hv u46_41 u44_112
  exact c31485 h u11_178 u35_21 u45_183 u9_184 u10_133 u12_154 u47_174

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases142
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases142.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32800 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 7, 8} → False := by
  classical
  intro a309
  have u0_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32795 h h0 hv
  exact c1393 h a309 u0_93

theorem c32801 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 3, 4, 7} → ¬ Q {0, 4, 7, 9} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 2, 4, 7} → False := by
  classical
  intro n172 n193 n136 n192 n186 n157
  have u0_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u1_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c357 h hv n136 n157 n172 n186 n192 n193
  exact c347 h u0_24 n136 n157 n172 n186 u1_189 n192 n193

private theorem c32802 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → ¬ T {2, 6, 9} → ¬ T {6, 7, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro a198 n82 n118 n107
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u2_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u3_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32795 h h0 hv
  have u4_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u5_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv n118
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31704 h h0 hv u5_103 u4_114
  have u7_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c4008 h hv u3_93 u6_112 u0_116
  have u8_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u2_49 u6_112
  have u9_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31735 h h0 hv n107 n118
  have u10_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c31837 h h0 hv u9_113
  have u11_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31739 h h0 hv n107 n118
  have u12_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c31777 h h0 hv u11_119
  have u13_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c12597 h a198 u1_51 hv
  have u14_90 : T {3, 4, 9} := by
    by_contra hv
    exact c12690 h a198 u2_49 u13_70 hv
  have u15_61 : T {1, 6, 9} := by
    by_contra hv
    exact c12716 h a198 hv n82 n107
  have u16_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c12587 h a198 hv u14_90
  have u17_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9071 h hv u15_61 u9_113 u11_119
  have u18_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c11886 h hv u16_40 u3_93
  exact c32801 h h0 u17_172 u18_193 u7_136 u10_192 u12_186 u8_157

private theorem c32803 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 6, 9} → ¬ T {6, 7, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro n82 n118 n107
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u2_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u3_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32800 h h0 hv
  have u4_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u5_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u6_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u7_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u8_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv n118
  have u9_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31704 h h0 hv u8_103 u7_114
  have u10_109 : T {4, 7, 9} := by
    by_contra hv
    exact c31643 h h0 hv u9_112
  have u11_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c1668 h hv u9_112
  have u12_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4730 h hv n82 n107 n118
  have u13_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c32802 h h0 hv n82 n118 n107
  have u14_289 : Q {2, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 u3_309 u7_114 u13_198 hv
  have u15_162 : Q {0, 2, 5, 8} := by
    by_contra hv
    exact c31443 h u2_177 u12_141 u0_29 u1_200 hv u13_198 u11_196
  have u16_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c32753 h h0 u13_198 u11_196 u12_141 u2_177 hv
  have u17_254 : Q {1, 5, 7, 8} := by
    by_contra hv
    exact c31598 h h0 u14_289 hv u13_198 u3_309
  have u18_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c25335 h u14_289 hv u4_51
  have u19_90 : T {3, 4, 9} := by
    by_contra hv
    exact c25430 h u14_289 u18_21 u5_49 hv
  have u20_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c7647 h u15_162 hv u6_105 u10_109
  have u21_59 : ¬ T {1, 6, 7} := by
    intro hv
    exact c7557 h u15_162 hv u19_90
  have u22_63 : T {1, 7, 9} := by
    by_contra hv
    exact c7592 h u15_162 u20_52 u21_59 hv
  have u23_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c11061 h u16_187 u22_63 hv
  have u24_12 : T {0, 2, 6} := by
    by_contra hv
    exact c20500 h u17_254 hv u23_67 n82
  exact c20427 h u17_254 u24_12 u19_90

theorem c32804 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro n118 n107
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u3_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32795 h h0 hv
  have u4_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u5_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u6_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c32640 h h0 hv
  have u7_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u8_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31631 h h0 hv n118
  have u9_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31739 h h0 hv n107 n118
  have u10_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31735 h h0 hv n107 n118
  have u11_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31704 h h0 hv u8_103 u7_114
  have u12_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c16071 h hv u0_29 u8_103 u7_114
  have u13_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c31777 h h0 hv u9_119
  have u14_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c31837 h h0 hv u10_113
  have u15_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv u1_49 u11_112
  have u16_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c4008 h hv u3_93 u11_112 u2_116
  have u17_82 : T {2, 6, 9} := by
    by_contra hv
    exact c32803 h h0 hv n118 n107
  have u18_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9073 h hv u17_82 u10_113 u9_119
  have u19_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3219 h hv u17_82 u8_103
  have u20_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c2795 h hv u17_82 u7_114
  have u21_193 : Q {0, 4, 7, 9} := by
    by_contra hv
    exact c32801 h h0 u18_172 hv u16_136 u14_192 u13_186 u15_157
  have u22_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c361 h u21_193 u16_136 u15_157 u18_172 u13_186 hv u14_192
  have u23_78 : T {2, 5, 8} := by
    by_contra hv
    exact c12012 h u21_193 hv u3_93 u11_112
  have u24_57 : T {1, 5, 8} := by
    by_contra hv
    exact c12010 h u21_193 hv u3_93 u11_112
  have u25_40 : T {1, 2, 6} := by
    by_contra hv
    exact c11886 h u21_193 hv u3_93
  have u26_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c31848 h h0 hv u21_193 u25_40
  have u27_43 : T {1, 2, 9} := by
    by_contra hv
    exact c11328 h u22_189 hv u3_93
  have u28_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c31810 h h0 u22_189 hv u27_43
  have u29_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10493 h hv u4_51 u23_78
  have u30_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8903 h hv u24_57 u23_78 u7_114
  have u31_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c10039 h hv u24_57 u23_78 u8_103
  have u32_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9333 h hv u24_57 u23_78 u7_114
  have u33_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10421 h hv u25_40 u5_72 u17_82
  have u34_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9573 h hv u25_40 u5_72 u17_82
  have u35_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c585 h hv u26_39
  have u36_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9082 h hv u26_39 n118
  have u37_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c630 h hv u28_42
  have u38_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8666 h hv u28_42 n118
  have u39_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c276 h hv u19_131 u18_172 u34_176 u31_179 u33_182 u29_183
  have u40_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c272 h hv u19_131 u39_152 u18_172 u34_176 u31_179 u33_182 u29_183
  have u41_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c231 h hv u20_128 u38_170 u30_171 u18_172 u36_173 u32_174
  have u42_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c227 h hv u20_128 u41_149 u38_170 u30_171 u18_172 u36_173 u32_174
  have u43_215 : ¬ Q {1, 2, 4, 9} := by
    intro hv
    exact c14966 h hv u40_19 u11_112
  have u44_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16222 h hv u42_16 u11_112
  exact c31390 h u12_222 u27_43 u37_225 u44_224 u43_215 u6_210 u35_219

theorem c32805 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 2, 4, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 1, 4, 7} → T {6, 8, 9} → T {2, 6, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro n157 n172 n136 a119 a82 n107
  have u0_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u3_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c32785 h h0 hv
  have u4_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u5_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u6_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u7_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u8_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u9_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32795 h h0 hv
  have u10_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c32639 h h0 hv
  have u11_118 : T {6, 7, 9} := by
    by_contra hv
    exact c32804 h h0 hv n107
  have u12_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31722 h h0 hv u7_105 u11_118
  have u13_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31632 h h0 hv u11_118
  have u14_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31630 h h0 hv a119
  have u15_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31647 h h0 u14_102 hv u13_103
  have u16_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23469 h hv u6_51 u15_101 u7_105
  have u17_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u18_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31705 h h0 u4_116 u13_103 hv
  have u19_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22075 h hv u5_29 u18_112 u17_114
  have u20_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u18_112
  have u21_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31667 h h0 u14_102 hv u20_109
  have u22_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22627 h hv u1_24 u7_105 u21_108
  have u23_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c32665 h h0 u22_269 hv u2_154 u3_274 u19_265 u16_275
  have u24_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4048 h hv u23_70 u12_111
  have u25_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5028 h hv u23_70 u14_102
  have u26_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3411 h hv u0_72 u15_101 u7_105
  have u27_134 : ¬ Q {0, 1, 4, 5} := by
    intro hv
    exact c3735 h hv a82 u11_118 a119
  have u28_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c3035 h hv a82 u11_118 a119
  have u29_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c31777 h h0 hv a119
  have u30_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c2795 h hv a82 u17_114
  have u31_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c31847 h h0 hv u18_112
  have u32_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31645 h h0 hv u12_111
  have u33_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2324 h hv u9_93 u13_103 u4_116
  have u34_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c5004 h hv u9_93 u13_103 u4_116
  have u35_192 : Q {0, 4, 7, 8} := by
    by_contra hv
    exact c32801 h h0 n172 u31_193 n136 hv u29_186 n157
  have u36_189 : Q {0, 4, 6, 7} := by
    by_contra hv
    exact c359 h u35_192 n136 n157 n172 u29_186 hv u31_193
  have u37_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c11751 h u35_192 hv a82
  have u38_76 : T {2, 5, 6} := by
    by_contra hv
    exact c11754 h u35_192 u8_49 hv
  have u39_97 : T {3, 6, 9} := by
    by_contra hv
    exact c11852 h u35_192 u8_49 u23_70 hv
  have u40_61 : ¬ T {1, 6, 9} := by
    intro hv
    exact c11875 h u35_192 hv a82 u39_97
  have u41_78 : T {2, 5, 8} := by
    by_contra hv
    exact c11334 h u36_189 u8_49 hv
  have u42_100 : T {3, 8, 9} := by
    by_contra hv
    exact c11432 h u36_189 u8_49 u23_70 hv
  have u43_66 : T {2, 3, 5} := by
    by_contra hv
    exact c11414 h u36_189 u37_45 hv u9_93
  have u44_85 : T {2, 8, 9} := by
    by_contra hv
    exact c11330 h u36_189 u37_45 hv
  have u45_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3295 h hv u38_76 u15_101 u18_112
  have u46_138 : ¬ Q {0, 1, 4, 9} := by
    intro hv
    exact c4213 h hv u43_66 u38_76 u41_78
  have u47_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1955 h hv u39_97 u17_114
  have u48_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c903 h hv u40_61
  have u49_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c4455 h hv u44_85 u42_100 u32_110
  have u50_130 : Q {0, 1, 3, 6} := by
    by_contra hv
    exact c31533 h h0 u28_129 u26_132 u30_128 u10_133 u45_131 hv
  have u51_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c40 h hv u47_122 u30_128 u27_134 n136 u24_137 u46_138
  exact c66 h u50_130 u33_124 u51_135 u49_139 u34_143 u25_144 u48_145

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases143
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases143.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32806 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 4, 7} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 7, 8, 9} → T {6, 8, 9} → T {5, 6, 8} → False := by
  classical
  intro a157 n275 n315 a119 a112
  have u0_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32795 h h0 hv
  have u1_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c32787 h h0 hv
  have u2_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u3_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c32645 h h0 hv
  have u4_10 : T {0, 2, 4} := by
    by_contra hv
    exact c146 h a157 hv
  have u5_13 : T {0, 2, 7} := by
    by_contra hv
    exact c187 h a157 hv
  have u6_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c6843 h a157 hv a119
  have u7_91 : T {3, 5, 6} := by
    by_contra hv
    exact c6902 h a157 u6_45 hv u0_93
  have u8_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c6935 h a157 hv u7_91 a112
  have u9_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c32552 h h0 hv u5_13 u4_10
  have u10_100 : T {3, 8, 9} := by
    by_contra hv
    exact c6850 h a157 u8_55 hv
  have u11_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c1495 h hv u1_184 u3_240 n275 u2_311 u9_314 n315
  exact c1487 h u10_100 u1_184 u3_240 n275 u11_305 u2_311 u9_314 n315

private theorem c32807 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 4, 7} → T {2, 6, 9} → T {5, 7, 8} → False := by
  classical
  intro a172 a82 a114
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u2_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32800 h h0 hv
  have u3_16 : T {0, 3, 4} := by
    by_contra hv
    exact c236 h a172 hv
  have u4_40 : T {1, 2, 6} := by
    by_contra hv
    exact c8944 h a172 hv u0_116
  have u5_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20431 h hv u3_16 a82
  have u6_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12663 h hv u4_40 u1_72 a82
  have u7_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c31598 h h0 hv u5_254 u6_198 u2_309
  exact c31595 h h0 u5_254 u7_289 u2_309 u6_198 a114

private theorem c32808 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 8, 9} → T {2, 6, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro a119 a82 n107
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u2_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u3_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32795 h h0 hv
  have u4_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c32787 h h0 hv
  have u5_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u6_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c32645 h h0 hv
  have u7_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u8_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c32807 h h0 hv a82 u7_114
  have u9_118 : T {6, 7, 9} := by
    by_contra hv
    exact c32804 h h0 hv n107
  have u10_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31722 h h0 hv u1_105 u9_118
  have u11_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31645 h h0 hv u10_111
  have u12_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31632 h h0 hv u9_118
  have u13_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31705 h h0 u0_116 u12_103 hv
  have u14_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31630 h h0 hv a119
  have u15_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31764 h h0 hv u11_110 a119
  have u16_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31647 h h0 u14_102 hv u12_103
  have u17_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u15_120
  have u18_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23469 h hv u2_51 u16_101 u1_105
  have u19_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c32806 h h0 hv u18_275 u17_315 a119 u13_112
  have u20_136 : Q {0, 1, 4, 7} := by
    by_contra hv
    exact c32805 h h0 u19_157 u8_172 hv a119 a82 n107
  have u21_3 : T {0, 1, 4} := by
    by_contra hv
    exact c41 h u20_136 hv
  have u22_6 : T {0, 1, 7} := by
    by_contra hv
    exact c82 h u20_136 hv
  have u23_96 : ¬ T {3, 6, 8} := by
    intro hv
    exact c4025 h u20_136 hv u13_112 a119
  have u24_100 : T {3, 8, 9} := by
    by_contra hv
    exact c3984 h u20_136 u3_93 u23_96 hv
  have u25_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c32549 h h0 hv u22_6 u21_3
  have u26_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c1495 h hv u4_184 u6_240 u18_275 u5_311 u25_314 u17_315
  exact c1487 h u24_100 u4_184 u6_240 u18_275 u26_305 u5_311 u25_314 u17_315

private theorem c32809 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 7, 8, 9} → ¬ Q {3, 7, 8, 9} → T {7, 8, 9} → ¬ Q {0, 7, 8, 9} → False := by
  classical
  intro n260 n315 a120 n204
  have u0_295 : Q {2, 7, 8, 9} := by
    by_contra hv
    exact c31622 h h0 n260 a120 n204 n315 hv
  exact c31625 h h0 u0_295 n315 n204 n260

private theorem c32810 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 1, 4, 7} → ¬ Q {0, 3, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ T {6, 8, 9} → False := by
  classical
  intro a136 n183 n310 n119
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c32795 h h0 hv
  have u2_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u3_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u4_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u5_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c32785 h h0 hv
  have u6_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31765 h h0 n119 hv u0_116
  have u7_3 : T {0, 1, 4} := by
    by_contra hv
    exact c41 h a136 hv
  have u8_66 : T {2, 3, 5} := by
    by_contra hv
    exact c3902 h a136 hv n119
  have u9_67 : T {2, 3, 6} := by
    by_contra hv
    exact c3904 h a136 hv u0_116
  have u10_78 : T {2, 5, 8} := by
    by_contra hv
    exact c4004 h a136 hv u1_93 u0_116
  have u11_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28685 h hv u7_3 u10_78
  have u12_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c13439 h hv u2_51 u8_66
  have u13_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c32166 h h0 u8_66 hv u9_67
  have u14_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1486 h hv n183 u4_239 u5_274 u3_304 n310 u11_313
  exact c32809 h h0 u13_260 u14_315 u6_120 u12_204

private theorem c32811 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {3, 8, 9} → ¬ Q {0, 1, 4, 7} → ¬ T {2, 3, 9} → ¬ Q {0, 4, 7, 8} → ¬ T {6, 8, 9} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 4, 7, 9} → False := by
  classical
  intro n100 n136 n70 n192 n119 n172 n193
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u2_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6980 h hv n100 u0_116 n119
  have u3_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c11012 h hv u1_49 n70 n100
  exact c32801 h h0 n172 n193 n136 n192 u3_186 u2_157

private theorem c32812 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 7, 8, 9} → T {3, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 6, 8, 9} → False := by
  classical
  intro n315 a100 n275 n314
  have u0_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c32787 h h0 hv
  have u1_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u2_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c32645 h h0 hv
  have u3_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c1495 h hv u0_184 u2_240 n275 u1_311 n314 n315
  exact c1487 h a100 u0_184 u2_240 n275 u3_305 u1_311 n314 n315

theorem c32813 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 6, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro a82 n107
  have u0_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u1_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u2_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u4_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c32785 h h0 hv
  have u5_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u6_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u7_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u8_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u9_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32800 h h0 hv
  have u10_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u11_118 : T {6, 7, 9} := by
    by_contra hv
    exact c32804 h h0 hv n107
  have u12_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31632 h h0 hv u11_118
  have u13_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31705 h h0 u0_116 u12_103 hv
  have u14_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22075 h hv u1_29 u13_112 u10_114
  have u15_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c31847 h h0 hv u13_112
  have u16_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c31724 h h0 hv u3_105 u11_118
  have u17_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c32807 h h0 hv a82 u10_114
  have u18_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c32808 h h0 hv a82 n107
  have u19_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1779 h hv u18_119
  have u20_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31629 h h0 hv u18_119
  have u21_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31731 h h0 u18_119 hv u16_117
  have u22_113 : T {5, 6, 9} := by
    by_contra hv
    exact c31737 h h0 u18_119 hv n107
  have u23_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23475 h hv u2_24 u20_102 u3_105
  have u24_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32507 h h0 hv u21_106
  have u25_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22621 h hv u6_51 u3_105 u21_106
  have u26_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10585 h hv u6_51 u7_72 u21_106
  have u27_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c31837 h h0 hv u22_113
  have u28_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c32665 h h0 u25_269 hv u5_154 u4_274 u14_265 u23_275
  have u29_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c32810 h h0 hv u26_183 u24_310 u18_119
  have u30_100 : T {3, 8, 9} := by
    by_contra hv
    exact c32811 h h0 hv u29_136 u28_70 u27_192 u18_119 u17_172 u15_193
  have u31_315 : Q {3, 7, 8, 9} := by
    by_contra hv
    exact c32812 h h0 hv u30_100 u23_275 u19_314
  have u32_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c29087 h u31_315 hv u6_51 u7_72
  have u33_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25336 h hv u32_23 u8_49
  have u34_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20436 h hv u32_23 u28_70
  have u35_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 u9_309 u10_114 hv u33_289
  exact c31596 h h0 u35_198 u33_289 u34_254 u9_309

theorem c32814 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 6} → ¬ T {2, 3, 9} → T {5, 7, 8} → False := by
  classical
  intro n23 n70 a114
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c32800 h h0 hv
  have u2_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25336 h hv n23 u0_49
  have u3_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20436 h hv n23 n70
  have u4_198 : Q {0, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 u1_309 a114 hv u2_289
  exact c31596 h h0 u4_198 u2_289 u3_254 u1_309

theorem c32815 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 8, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro n119 n107
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u2_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u3_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u4_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u5_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u6_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u7_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c32785 h h0 hv
  have u8_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u9_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u10_82 : ¬ T {2, 6, 9} := by
    intro hv
    exact c32813 h h0 hv n107
  have u11_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c1222 h hv u10_82
  have u12_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u13_118 : T {6, 7, 9} := by
    by_contra hv
    exact c32804 h h0 hv n107
  have u14_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31632 h h0 hv u13_118
  have u15_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31705 h h0 u1_116 u14_103 hv
  have u16_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22075 h hv u0_29 u15_112 u12_114
  have u17_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c31724 h h0 hv u3_105 u13_118
  have u18_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c1593 h hv n107
  have u19_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1779 h hv n119
  have u20_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31629 h h0 hv n119
  have u21_120 : T {7, 8, 9} := by
    by_contra hv
    exact c31765 h h0 n119 hv u1_116
  have u22_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31731 h h0 n119 hv u17_117
  have u23_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23475 h hv u2_24 u20_102 u3_105
  have u24_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c31767 h h0 hv u21_120
  have u25_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c32507 h h0 hv u22_106
  have u26_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22621 h hv u4_51 u3_105 u22_106
  have u27_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10585 h hv u4_51 u5_72 u22_106
  have u28_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c32710 h h0 u16_265 u11_272 u26_269 u23_275 hv
  have u29_23 : T {0, 4, 6} := by
    by_contra hv
    exact c32814 h h0 hv u28_70 u12_114
  have u30_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c29087 h hv u29_23 u4_51 u5_72
  have u31_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c1484 h hv u27_183 u8_239 u7_274 u6_304 u25_310 u30_315
  have u32_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c31288 h u25_310 u27_183 u30_315 u7_274 u31_313 hv u8_239
  have u33_100 : ¬ T {3, 8, 9} := by
    intro hv
    exact c32812 h h0 u30_315 hv u23_275 u19_314
  have u34_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11572 h hv u9_49 u28_70 u32_99
  have u35_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c3850 h hv u28_70 u32_99 u33_100
  have u36_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6790 h hv u9_49 u32_99 u33_100
  have u37_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11432 h hv u9_49 u28_70 u33_100
  have u38_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c338 h hv u35_135 u36_156 u24_185 u37_189 u34_190 u18_191
  exact c31487 h u38_171 u24_185 u37_189 u35_135 u36_156 u29_23 u18_191

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases144
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases144.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32816 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 9} → False := by
  classical
  intro n107
  have u0_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u3_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  have u4_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u5_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u6_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c32583 h h0 hv
  have u7_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c32744 h h0 hv
  have u8_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c32788 h h0 hv
  have u9_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c32642 h h0 hv
  have u10_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c32785 h h0 hv
  have u11_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c32644 h h0 hv
  have u12_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c32745 h h0 hv
  have u13_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u14_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  have u15_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c1593 h hv n107
  have u16_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31639 h h0 n107 hv
  have u17_118 : T {6, 7, 9} := by
    by_contra hv
    exact c32804 h h0 hv n107
  have u18_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31632 h h0 hv u17_118
  have u19_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31722 h h0 hv u5_105 u17_118
  have u20_112 : T {5, 6, 8} := by
    by_contra hv
    exact c31705 h h0 u14_116 u18_103 hv
  have u21_110 : T {4, 8, 9} := by
    by_contra hv
    exact c31645 h h0 hv u19_111
  have u22_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c31644 h h0 hv u20_112
  have u23_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22075 h hv u0_29 u20_112 u16_114
  have u24_82 : ¬ T {2, 6, 9} := by
    intro hv
    exact c32813 h h0 hv n107
  have u25_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c1230 h hv u24_82
  have u26_119 : T {6, 8, 9} := by
    by_contra hv
    exact c32815 h h0 hv n107
  have u27_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31630 h h0 hv u26_119
  have u28_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31742 h h0 u26_119 hv u17_118
  have u29_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31764 h h0 hv u21_110 u26_119
  have u30_108 : T {4, 7, 8} := by
    by_contra hv
    exact c31667 h h0 u27_102 hv u22_109
  have u31_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31647 h h0 u27_102 hv u18_103
  have u32_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c1689 h hv u28_113
  have u33_295 : ¬ Q {2, 7, 8, 9} := by
    intro hv
    exact c1792 h hv u29_120
  have u34_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u29_120
  have u35_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22627 h hv u1_24 u5_105 u30_108
  have u36_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10583 h hv u4_51 u3_72 u31_101
  have u37_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23469 h hv u4_51 u31_101 u5_105
  have u38_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8627 h hv u4_51 u31_101 u5_105
  have u39_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c32665 h h0 u35_269 hv u2_154 u10_274 u23_265 u37_275
  have u40_23 : T {0, 4, 6} := by
    by_contra hv
    exact c32814 h h0 hv u39_70 u16_114
  have u41_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c28379 h hv u40_23 u4_51 u3_72
  have u42_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16467 h hv u40_23 u31_101 u5_105
  have u43_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c1405 h hv u8_178 u9_234 u35_269 u32_308 u41_310 u7_311
  have u44_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c1484 h hv u36_183 u11_239 u10_274 u6_304 u41_310 u34_315
  have u45_285 : ¬ Q {2, 4, 8, 9} := by
    intro hv
    exact c1270 h hv u38_169 u42_225 u37_275 u12_291 u25_294 u33_295
  have u46_94 : ¬ T {3, 5, 9} := by
    intro hv
    exact c1397 h hv u8_178 u9_234 u35_269 u43_299 u32_308 u41_310 u7_311
  have u47_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c31288 h u41_310 u36_183 u34_315 u10_274 u44_313 hv u11_239
  have u48_85 : ¬ T {2, 8, 9} := by
    intro hv
    exact c1262 h hv u38_169 u42_225 u37_275 u45_285 u12_291 u25_294 u33_295
  have u49_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6786 h hv u13_49 u46_94 u47_99
  have u50_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11430 h hv u13_49 u39_70 u46_94
  have u51_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c3846 h hv u39_70 u46_94 u47_99
  have u52_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10870 h hv u13_49 u39_70 u47_99
  have u53_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8940 h hv u48_85 u14_116 u29_120
  exact c31487 h u53_171 u52_185 u50_189 u51_135 u49_156 u40_23 u15_191

private theorem c32817 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 7, 8} → False := by
  classical
  intro a114
  have u0_107 : T {4, 6, 9} := by
    by_contra hv
    exact c32816 h h0 hv
  exact c31640 h h0 u0_107 a114

private theorem c32820 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → False := by
  classical
  intro a198
  have u0_107 : T {4, 6, 9} := by
    by_contra hv
    exact c32816 h h0 hv
  exact c31897 h h0 a198 u0_107

private theorem c32824 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 5, 8} → False := by
  classical
  intro a162
  have u0_107 : T {4, 6, 9} := by
    by_contra hv
    exact c32816 h h0 hv
  have u1_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c7639 h a162 u1_51 u2_105 u0_107

private theorem c32829 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 1, 5, 8} → False := by
  classical
  intro a141
  have u0_107 : T {4, 6, 9} := by
    by_contra hv
    exact c32816 h h0 hv
  have u1_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  have u2_72 : T {2, 4, 6} := by
    by_contra hv
    exact c32771 h h0 hv
  exact c4699 h a141 u2_72 u1_105 u0_107

theorem c32830 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 3, 8} → False := by
  classical
  intro a153
  have u0_107 : T {4, 6, 9} := by
    by_contra hv
    exact c32816 h h0 hv
  have u1_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c6355 h a153 u1_51 u2_105 u0_107

theorem c32831 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 3, 5} → False := by
  classical
  intro a150
  have u0_107 : T {4, 6, 9} := by
    by_contra hv
    exact c32816 h h0 hv
  have u1_51 : T {1, 4, 6} := by
    by_contra hv
    exact c32784 h h0 hv
  have u2_105 : T {4, 6, 7} := by
    by_contra hv
    exact c32742 h h0 hv
  exact c5925 h a150 u1_51 u2_105 u0_107

private theorem c32833 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → False := by
  classical
  intro n103
  have u0_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c32817 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  exact c31707 h h0 u1_116 u0_114 n103

theorem c32851 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 6, 8} → False := by
  classical
  intro n196
  have u0_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c32824 h h0 hv
  have u1_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c32829 h h0 hv
  have u2_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u3_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c32820 h h0 hv
  have u4_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u5_29 : T {0, 5, 8} := by
    by_contra hv
    exact c32720 h h0 hv
  exact c31443 h u2_177 u1_141 u5_29 u4_200 u0_162 u3_198 n196

private theorem c32853 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 7, 9} → False := by
  classical
  intro a313
  have u0_103 : T {4, 5, 8} := by
    by_contra hv
    exact c32833 h h0 hv
  exact c32537 h h0 a313 u0_103

private theorem c32864 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 4, 7} → False := by
  classical
  intro n73
  have u0_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32851 h h0 hv
  have u1_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  exact c12314 h u0_196 u1_49 n73

private theorem c32865 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 4, 5, 8} → False := by
  classical
  intro n187
  have u0_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32851 h h0 hv
  have u1_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c32820 h h0 hv
  have u2_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c32829 h h0 hv
  have u3_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c32747 h h0 hv
  have u4_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c32786 h h0 hv
  have u5_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c32824 h h0 hv
  exact c432 h u0_196 u2_141 u5_162 u4_177 n187 u1_198 u3_200

private theorem c32867 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 5} → False := by
  classical
  intro n22
  have u0_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c32865 h h0 hv
  exact c328 h u0_187 n22

private theorem c32868 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 8} → False := by
  classical
  intro n25
  have u0_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c32865 h h0 hv
  exact c369 h u0_187 n25

private theorem c32871 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 6, 9} → False := by
  classical
  intro a272
  have u0_25 : T {0, 4, 8} := by
    by_contra hv
    exact c32868 h h0 hv
  have u1_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u2_22 : T {0, 4, 5} := by
    by_contra hv
    exact c32867 h h0 hv
  exact c22977 h a272 u2_22 u1_24 u0_25

theorem c32873 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 3, 9} → False := by
  classical
  intro n70
  have u0_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c32638 h h0 hv
  have u1_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c32865 h h0 hv
  have u2_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32851 h h0 hv
  have u3_73 : T {2, 4, 7} := by
    by_contra hv
    exact c32864 h h0 hv
  have u4_24 : T {0, 4, 7} := by
    by_contra hv
    exact c32671 h h0 hv
  have u5_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c32817 h h0 hv
  have u6_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c32871 h h0 hv
  have u7_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c32643 h h0 hv
  have u8_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c32853 h h0 hv
  have u9_99 : T {3, 7, 9} := by
    by_contra hv
    exact c11152 h u1_187 u0_49 n70 hv
  have u10_52 : T {1, 4, 7} := by
    by_contra hv
    exact c12316 h u2_196 hv n70
  have u11_97 : T {3, 6, 9} := by
    by_contra hv
    exact c11150 h u1_187 u0_49 n70 hv
  have u12_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c12305 h u2_196 hv u9_99
  have u13_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c28099 h hv u4_24 u10_52 u3_73
  have u14_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28947 h hv u4_24 u10_52 u3_73
  have u15_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10202 h hv u12_38 u5_114
  have u16_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c1450 h hv u15_181 u7_237 u6_272 u13_308 u8_313 u14_314
  exact c1442 h u11_97 u15_181 u7_237 u6_272 u16_302 u13_308 u8_313 u14_314

theorem c32878 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 7} → False := by
  classical
  intro a68
  have u0_70 : T {2, 3, 9} := by
    by_contra hv
    exact c32873 h h0 hv
  have u1_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32851 h h0 hv
  exact c31886 h h0 a68 u0_70 u1_196

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases145
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases145.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c32879 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 4} → False := by
  classical
  intro a65
  have u0_70 : T {2, 3, 9} := by
    by_contra hv
    exact c32873 h h0 hv
  have u1_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32851 h h0 hv
  exact c31885 h h0 a65 u0_70 u1_196

private theorem c32880 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 4, 7} → False := by
  classical
  intro a52
  have u0_70 : T {2, 3, 9} := by
    by_contra hv
    exact c32873 h h0 hv
  have u1_196 : Q {0, 5, 6, 8} := by
    by_contra hv
    exact c32851 h h0 hv
  exact c12317 h u1_196 a52 u0_70

private theorem c32888 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 3, 7} → False := by
  classical
  intro a152
  have u0_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c32878 h h0 hv
  exact c1008 h a152 u0_68

private theorem c32897 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 3, 4} → False := by
  classical
  intro a149
  have u0_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c32879 h h0 hv
  exact c963 h a149 u0_65

private theorem c32906 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 3, 6} → False := by
  classical
  intro a151
  have u0_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c32880 h h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c32743 h h0 hv
  exact c6004 h a151 u0_52 u1_116

private theorem c32921 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    False := by
  classical
  have u0_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c32897 h h0 hv
  have u1_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c32888 h h0 hv
  have u2_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c32830 h h0 hv
  have u3_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c32906 h h0 hv
  have u4_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c32696 h h0 hv
  have u5_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c32831 h h0 hv
  exact c31534 h h0 u2_153 u5_150 u0_149 u4_154 u1_152 u3_151

theorem no_fixed_ten_system (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) : False :=
  c32921 h h0

theorem no_ten_system (h : TenSystem T Q) (hQ : ∃ S, Q S) : False := by
  obtain ⟨S, hS⟩ := hQ
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq ( {0, 1, 2, 3} : Finset Labels) S (by rw [h.tetra_card S hS]; decide)
  exact no_fixed_ten_system (h.relabel e) (by simpa only [he] using hS)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.Simplicial.F2
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/Simplicial/F2.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine.SimplicialChains
open Finset

variable {V : Type*} [DecidableEq V]
abbrev F₂ := ZMod 2
abbrev Chain (K : PreAbstractSimplicialComplex V) := {s : Finset V // s ∈ K} →₀ F₂

noncomputable def simplex (K : PreAbstractSimplicialComplex V) (s : Finset V) : Chain K := by
  classical
  exact if h : s ∈ K then Finsupp.single ⟨s, h⟩ 1 else 0

omit [DecidableEq V] in
lemma simplex_of_mem (K : PreAbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K) :
    simplex K s = Finsupp.single ⟨s, hs⟩ 1 := by simp [simplex, hs]

omit [DecidableEq V] in
@[simp] lemma simplex_empty (K : PreAbstractSimplicialComplex V) : simplex K ∅ = 0 := by
  have h : (∅ : Finset V) ∉ K := fun h => (K.isRelLowerSet_faces h).1.ne_empty rfl
  simp [simplex, h]

noncomputable def boundary (K : PreAbstractSimplicialComplex V) : Chain K →ₗ[F₂] Chain K := by
  classical
  exact Finsupp.linearCombination F₂ (fun s => ∑ a ∈ s.val, simplex K (s.val.erase a))

lemma boundary_simplex (K : PreAbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K) :
    boundary K (simplex K s) = ∑ a ∈ s, simplex K (s.erase a) := by
  classical
  simp [simplex_of_mem K hs, boundary, Finsupp.linearCombination_single]

lemma boundary_simplex_subset (K : PreAbstractSimplicialComplex V)
    {s t : Finset V} (ht : t ∈ K) (hs : s ⊆ t) :
    boundary K (simplex K s) = ∑ a ∈ s, simplex K (s.erase a) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact boundary_simplex K ((K.isRelLowerSet_faces ht).2 hs hn)

omit [DecidableEq V] in
lemma chain_add_self (K : PreAbstractSimplicialComplex V) (c : Chain K) : c + c = 0 := by
  ext s
  exact CharTwo.add_self_eq_zero _

lemma double_erase_sum (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    (∑ a ∈ s, ∑ b ∈ s.erase a, simplex K ((s.erase a).erase b)) = 0 := by
  classical
  let g (p : V × V) : Chain K := if p.1 = p.2 then 0 else simplex K ((s.erase p.1).erase p.2)
  have hg : (∑ a ∈ s, ∑ b ∈ s.erase a, simplex K ((s.erase a).erase b)) =
      ∑ p ∈ s ×ˢ s, g p := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _ha
    rw [← Finset.filter_ne, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hab : a = b <;> simp [g, hab, Finset.filter_ne]
  rw [hg]
  apply Finset.sum_involution (fun p _ => p.swap)
  · intro p hp
    dsimp [g]
    by_cases he : p.1 = p.2
    · simp [he]
    · simp only [he, ite_false, Ne.symm he, Finset.erase_right_comm]
      exact chain_add_self K _
  · intro p hp hg he
    have h : p.1 = p.2 := congrArg Prod.snd he
    exact hg (by simp [g, h])
  · intro p hp
    exact Prod.swap_swap p
  · intro p hp
    exact Finset.mem_product.mpr (And.symm (Finset.mem_product.mp hp))

lemma boundary_twice_simplex (K : PreAbstractSimplicialComplex V)
    {s : Finset V} (hs : s ∈ K) : boundary K (boundary K (simplex K s)) = 0 := by
  classical
  rw [boundary_simplex K hs, map_sum]
  have h (a : V) : boundary K (simplex K (s.erase a)) =
      ∑ b ∈ s.erase a, simplex K ((s.erase a).erase b) :=
    boundary_simplex_subset K hs (Finset.erase_subset a s)
  simp_rw [h]
  exact double_erase_sum K s

lemma boundary_sq (K : PreAbstractSimplicialComplex V) :
    (boundary K).comp (boundary K) = 0 := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := boundary_twice_simplex K s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs, smul_zero, LinearMap.zero_apply]

noncomputable def augmentation (K : PreAbstractSimplicialComplex V) : Chain K →ₗ[F₂] F₂ :=
  Finsupp.linearCombination F₂ (fun s => if s.val.card = 1 then 1 else 0)

omit [DecidableEq V] in
lemma augmentation_simplex (K : PreAbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K) :
    augmentation K (simplex K s) = if s.card = 1 then 1 else 0 := by
  simp [simplex_of_mem K hs, augmentation, Finsupp.linearCombination_single]

omit [DecidableEq V] in
lemma augmentation_simplex_subset (K : PreAbstractSimplicialComplex V)
    {s t : Finset V} (ht : t ∈ K) (hs : s ⊆ t) :
    augmentation K (simplex K s) = if s.card = 1 then 1 else 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact augmentation_simplex K ((K.isRelLowerSet_faces ht).2 hs hn)

lemma augmentation_boundary_simplex (K : PreAbstractSimplicialComplex V)
    {s : Finset V} (hs : s ∈ K) : augmentation K (boundary K (simplex K s)) = 0 := by
  classical
  rw [boundary_simplex K hs, map_sum]
  have hh (a : V) (ha : a ∈ s) : augmentation K (simplex K (s.erase a)) =
      if s.card = 2 then 1 else 0 := by
    rw [augmentation_simplex_subset K hs (Finset.erase_subset a s), Finset.card_erase_of_mem ha]
    have hc : s.card - 1 = 1 ↔ s.card = 2 := by omega
    simp only [hc]
  rw [Finset.sum_congr rfl hh]
  by_cases hc : s.card = 2
  · simpa [hc] using (show (2 : F₂) = 0 by decide)
  · simp [hc]

lemma augmentation_boundary (K : PreAbstractSimplicialComplex V) :
    (augmentation K).comp (boundary K) = 0 := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := augmentation_boundary_simplex K s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs, smul_zero, LinearMap.zero_apply]

end BorsukNine.SimplicialChains

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.Simplicial.Maps
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/Simplicial/Maps.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine.SimplicialChains
open Finset
variable {V : Type*} [DecidableEq V]
section Maps
variable {W : Type*} [DecidableEq W]

noncomputable def mapSimplex (L : PreAbstractSimplicialComplex W) (f : V → W)
    (s : Finset V) : Chain L :=
  if (s.image f).card = s.card then simplex L (s.image f) else 0

omit [DecidableEq V] in
@[simp] lemma mapSimplex_empty (L : PreAbstractSimplicialComplex W) (f : V → W) :
    mapSimplex L f ∅ = 0 := by simp [mapSimplex]

noncomputable def mapChains (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) : Chain K →ₗ[F₂] Chain L :=
  Finsupp.linearCombination F₂ (fun s => mapSimplex L f s.val)

omit [DecidableEq V] in
lemma mapChains_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    {s : Finset V} (hs : s ∈ K) : mapChains K L f (simplex K s) = mapSimplex L f s := by
  simp [simplex_of_mem K hs, mapChains, Finsupp.linearCombination_single]

omit [DecidableEq V] in
lemma mapChains_simplex_subset (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    {s t : Finset V} (ht : t ∈ K) (hs : s ⊆ t) :
    mapChains K L f (simplex K s) = mapSimplex L f s := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact mapChains_simplex K L f ((K.isRelLowerSet_faces ht).2 hs hn)

lemma image_erase_of_injOn (f : V → W) (s : Finset V) (h : Set.InjOn f s)
    {a : V} (ha : a ∈ s) : (s.erase a).image f = (s.image f).erase (f a) := by
  ext b
  constructor
  · intro hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_erase.mpr
    constructor
    · intro he
      exact (Finset.mem_erase.mp hx).1 (h (Finset.mem_of_mem_erase hx) ha he)
    · exact Finset.mem_image_of_mem f (Finset.mem_of_mem_erase hx)
  · intro hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨fun he => hne (congrArg f he), hx⟩, rfl⟩

lemma image_erase_collision (f : V → W) (s : Finset V) {a b : V}
    (hb : b ∈ s) (hne : a ≠ b) (he : f a = f b) : (s.erase a).image f = s.image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem f (Finset.mem_of_mem_erase hx)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases ha : x = a
    · subst x
      exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩, he.symm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨ha, hx⟩, rfl⟩

lemma mapSimplex_boundary_degenerate (L : PreAbstractSimplicialComplex W)
    (f : V → W) (s : Finset V) (h : ¬ Set.InjOn f s) :
    (∑ a ∈ s, mapSimplex L f (s.erase a)) = 0 := by
  classical
  change ¬ ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b at h
  push Not at h
  obtain ⟨a, ha, b, hb, he, hne⟩ := h
  rw [Finset.sum_eq_add a b hne]
  · have hima := image_erase_collision f s hb hne he
    have himb := image_erase_collision f s ha hne.symm he.symm
    have hc : mapSimplex L f (s.erase a) = mapSimplex L f (s.erase b) := by
      simp only [mapSimplex, hima, himb, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]
    rw [hc]
    exact chain_add_self L _
  · intro c hc hca
    have hn : ¬ Set.InjOn f (s.erase c) := by
      intro hinj
      exact hne (hinj (Finset.mem_erase.mpr ⟨Ne.symm hca.1, ha⟩)
        (Finset.mem_erase.mpr ⟨Ne.symm hca.2, hb⟩) he)
    simp only [mapSimplex, Finset.card_image_iff, if_neg hn]
  · exact fun hn => (hn ha).elim
  · exact fun hn => (hn hb).elim

lemma mapChains_boundary_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) {s : Finset V} (hs : s ∈ K) :
    boundary L (mapChains K L f (simplex K s)) =
      mapChains K L f (boundary K (simplex K s)) := by
  rw [mapChains_simplex K L f hs, boundary_simplex K hs, map_sum]
  have h (a : V) : mapChains K L f (simplex K (s.erase a)) = mapSimplex L f (s.erase a) :=
    mapChains_simplex_subset K L f hs (Finset.erase_subset a s)
  simp_rw [h]
  by_cases hinj : Set.InjOn f s
  · rw [mapSimplex, if_pos (Finset.card_image_iff.mpr hinj), boundary_simplex L (hf s hs)]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a ha
      have hj : Set.InjOn f (s.erase a) := hinj.mono (Finset.erase_subset a s)
      rw [mapSimplex, if_pos (Finset.card_image_iff.mpr hj), image_erase_of_injOn f s hinj ha]
    · exact hinj
  · rw [mapSimplex, if_neg (mt Finset.card_image_iff.mp hinj), map_zero,
      mapSimplex_boundary_degenerate L f s hinj]

lemma mapChains_boundary (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) :
    (boundary L).comp (mapChains K L f) = (mapChains K L f).comp (boundary K) := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := mapChains_boundary_simplex K L f hf s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs]

omit [DecidableEq V] in
lemma mapChains_augmentation_simplex (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) {s : Finset V} (hs : s ∈ K) :
    augmentation L (mapChains K L f (simplex K s)) = augmentation K (simplex K s) := by
  rw [mapChains_simplex K L f hs, augmentation_simplex K hs]
  by_cases hcard : (s.image f).card = s.card
  · rw [mapSimplex, if_pos hcard, augmentation_simplex L (hf s hs), hcard]
  · have hne : s.card ≠ 1 := by
      intro hc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      simp at hcard
    simp [mapSimplex, hcard, hne]

omit [DecidableEq V] in
lemma mapChains_augmentation (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W)
    (hf : ∀ s ∈ K, s.image f ∈ L) :
    (augmentation L).comp (mapChains K L f) = augmentation K := by
  apply Finsupp.lhom_ext
  intro s r
  have hs := mapChains_augmentation_simplex K L f hf s.property
  rw [simplex_of_mem K s.property] at hs
  have he : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
  simp only [LinearMap.comp_apply, he, map_smul, hs]

end Maps

end BorsukNine.SimplicialChains

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.Simplicial.Equivariance
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/Simplicial/Equivariance.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
explicit sequencing for three module tactics, and conditional lemma names.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine.SimplicialChains
open Finset
variable {V : Type*} [DecidableEq V]
section Equivariance
variable (K : PreAbstractSimplicialComplex V) (e : V ≃ V)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K)

noncomputable def faceEquiv : {s : Finset V // s ∈ K} ≃ {s : Finset V // s ∈ K} where
  toFun s := ⟨s.val.image e, (he s.val).mp s.property⟩
  invFun s := ⟨s.val.image e.symm, (he _).mpr (by simp [Finset.image_image, s.property])⟩
  left_inv s := Subtype.ext (by simp [Finset.image_image])
  right_inv s := Subtype.ext (by simp [Finset.image_image])

lemma faceEquiv_involutive (hi : Function.Involutive e) :
    Function.Involutive (faceEquiv K e he) := by
  intro s
  apply Subtype.ext
  change (s.val.image e).image e = s.val
  rw [Finset.image_image]
  have h : e ∘ e = id := funext hi
  rw [h, Finset.image_id]

lemma faceEquiv_free (hf : ∀ s ∈ K, s.image e ≠ s) :
    ∀ s, faceEquiv K e he s ≠ s := by
  intro s hh
  exact hf s.val s.property (congrArg Subtype.val hh)

lemma mapChains_equiv :
    mapChains K K e = (Finsupp.domLCongr (faceEquiv K e he)).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s r
  have hc : (s.val.image e).card = s.val.card := Finset.card_image_iff.mpr e.injective.injOn
  simp only [mapChains, Finsupp.linearCombination_single, mapSimplex, if_pos hc,
    simplex_of_mem K ((he s.val).mp s.property), LinearEquiv.coe_toLinearMap,
    Finsupp.domLCongr_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

end Equivariance

section Cone

noncomputable def cone (K : PreAbstractSimplicialComplex V) (a : V) : Chain K →ₗ[F₂] Chain K :=
  Finsupp.linearCombination F₂ (fun s => if a ∈ s.val then 0 else simplex K (insert a s.val))

lemma cone_simplex (K : PreAbstractSimplicialComplex V) (a : V) {s : Finset V} (hs : s ∈ K) :
    cone K a (simplex K s) = if a ∈ s then 0 else simplex K (insert a s) := by
  simp [simplex_of_mem K hs, cone, Finsupp.linearCombination_single]

lemma cone_boundary_simplex (K : PreAbstractSimplicialComplex V) (a : V)
    {s : Finset V} (hs : s ∈ K) (hinsert : insert a s ∈ K) (ha : a ∉ s) :
    boundary K (cone K a (simplex K s)) = simplex K s + cone K a (boundary K (simplex K s)) +
      augmentation K (simplex K s) • simplex K {a} := by
  classical
  by_cases hc : s.card = 1
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
    have hab : a ≠ b := by simpa using ha
    have hs' : ({a} : Finset V) ∈ K :=
      (K.isRelLowerSet_faces hinsert).2 (by simp) (Finset.singleton_nonempty a)
    rw [cone_simplex K a hs, if_neg ha, boundary_simplex K hinsert,
      boundary_simplex K hs, augmentation_simplex K hs]
    simp [ha, Finset.erase_insert_of_ne hab]
  · have hn : s.Nonempty := (K.isRelLowerSet_faces hs).1
    have hc' : 2 ≤ s.card := by have := hn.card_pos; omega
    have he (b : V) (hb : b ∈ s) : (s.erase b).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
      omega
    have heK (b : V) (hb : b ∈ s) : s.erase b ∈ K :=
      (K.isRelLowerSet_faces hs).2 (Finset.erase_subset b s) (he b hb)
    rw [cone_simplex K a hs, if_neg ha, boundary_simplex K hinsert,
      augmentation_simplex K hs, if_neg hc, zero_smul, add_zero,
      boundary_simplex K hs, map_sum, Finset.sum_insert ha, Finset.erase_insert ha]
    apply congrArg (fun z => simplex K s + z)
    apply Finset.sum_congr rfl
    intro b hb
    have hab : a ≠ b := by intro hh; subst b; exact ha hb
    have hn : a ∉ s.erase b := fun hh => ha (Finset.mem_of_mem_erase hh)
    rw [cone_simplex K a (heK b hb), if_neg hn, Finset.erase_insert_of_ne hab]

lemma cone_boundary_simplex_all (K : PreAbstractSimplicialComplex V) (a : V)
    {s : Finset V} (hs : s ∈ K) (hinsert : insert a s ∈ K) :
    boundary K (cone K a (simplex K s)) = simplex K s + cone K a (boundary K (simplex K s)) +
      augmentation K (simplex K s) • simplex K {a} := by
  classical
  by_cases ha : a ∈ s
  · by_cases hc : s.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
      have hab : a = b := Finset.mem_singleton.mp ha
      subst b
      rw [cone_simplex K a hs, if_pos ha, map_zero, boundary_simplex K hs,
        augmentation_simplex K hs]
      simp [chain_add_self]
    · have hcn (b : V) (hb : b ∈ s) : (s.erase b).Nonempty := by
        have hn := (K.isRelLowerSet_faces hs).1.card_pos
        rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
        omega
      have hcon : cone K a (boundary K (simplex K s)) = simplex K s := by
        rw [boundary_simplex K hs, map_sum]
        rw [Finset.sum_eq_single a]
        · rw [cone_simplex K a ((K.isRelLowerSet_faces hs).2 (Finset.erase_subset a s) (hcn a ha))]
          simp [Finset.insert_erase ha]
        · intro b hb hba
          rw [cone_simplex K a ((K.isRelLowerSet_faces hs).2 (Finset.erase_subset b s) (hcn b hb))]
          simp [Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩]
        · exact fun hn => False.elim (hn ha)
      rw [cone_simplex K a hs, if_pos ha, map_zero, hcon,
        augmentation_simplex K hs, if_neg hc, zero_smul, add_zero, chain_add_self]
  · exact cone_boundary_simplex K a hs hinsert ha

omit [DecidableEq V] in
lemma chain_eq_sum (K : PreAbstractSimplicialComplex V) (c : Chain K) :
    c = ∑ s ∈ c.support, c s • simplex K s.val := by
  conv_lhs => rw [← c.sum_single]
  simp [Finsupp.sum, simplex_of_mem K, Finsupp.smul_single]

lemma cone_boundary (K : PreAbstractSimplicialComplex V) (a : V) (c : Chain K)
    (hc : ∀ s ∈ c.support, insert a s.val ∈ K) :
    boundary K (cone K a c) = c + cone K a (boundary K c) +
      augmentation K c • simplex K {a} := by
  classical
  conv_lhs => rw [chain_eq_sum K c]
  rw [map_sum, map_sum]
  have he (s : { s : Finset V // s ∈ K }) (hs : s ∈ c.support) :
      boundary K (cone K a (c s • simplex K s.val)) =
        c s • simplex K s.val + cone K a (boundary K (c s • simplex K s.val)) +
        augmentation K (c s • simplex K s.val) • simplex K {a} := by
    rw [map_smul, map_smul, cone_boundary_simplex_all K a s.property (hc s hs)]
    simp only [smul_add, map_smul, smul_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← map_sum, ← map_sum, ← Finset.sum_smul, ← map_sum, ← chain_eq_sum K c]

end Cone

end BorsukNine.SimplicialChains

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.SmithTheory.Involution
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/SmithTheory/Involution.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine.SmithTheory
variable {K P Q : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup Q] [Module K Q]
section Involution
variable {ι : Type*}

noncomputable def involutionNorm (τ : ι ≃ ι) :
    (ι →₀ ZMod 2) →ₗ[ZMod 2] (ι →₀ ZMod 2) :=
  LinearMap.id + (Finsupp.domLCongr τ).toLinearMap

lemma involutionNorm_apply (τ : ι ≃ ι) (c : ι →₀ ZMod 2) (a : ι) :
    involutionNorm τ c a = c a + c (τ.symm a) := by
  simp [involutionNorm, Finsupp.domCongr, Finsupp.equivMapDomain_apply]

lemma involutionNorm_exact (τ : ι ≃ ι) (hτ : Function.Involutive τ)
    (hfree : ∀ a, τ a ≠ a) :
    LinearMap.ker (involutionNorm τ) ≤ LinearMap.range (involutionNorm τ) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  intro c hc
  have ht (a : ι) : τ (τ a) = a := hτ a
  have hsymm (a : ι) : τ.symm a = τ a := by
    apply τ.injective
    rw [τ.apply_symm_apply, ht]
  have heq (a : ι) : c (τ a) = c a := by
    have h := congrArg (fun b : ι →₀ ZMod 2 => b a) hc
    simp only [involutionNorm_apply, Finsupp.zero_apply, hsymm] at h
    have hh := eq_neg_of_add_eq_zero_right h
    rwa [CharTwo.neg_eq] at hh
  refine ⟨c.filter (fun a => a < τ a), ?_⟩
  ext a
  rw [involutionNorm_apply, hsymm]
  simp only [Finsupp.filter_apply, ht]
  by_cases ha : a < τ a
  · simp [ha, not_lt_of_gt ha]
  · have hb : τ a < a := lt_of_le_of_ne (le_of_not_gt ha) (hfree a)
    simp [ha, hb, heq]

lemma involutionNorm_sq (τ : ι ≃ ι) (hτ : Function.Involutive τ) :
    (involutionNorm τ).comp (involutionNorm τ) = 0 := by
  apply LinearMap.ext
  intro c
  apply Finsupp.ext
  intro a
  have ht (a : ι) : τ (τ a) = a := hτ a
  have hsymm (a : ι) : τ.symm a = τ a := by
    apply τ.injective
    rw [τ.apply_symm_apply, ht]
  simp only [LinearMap.comp_apply, involutionNorm_apply, hsymm, ht,
    LinearMap.zero_apply, Finsupp.zero_apply]
  simp [add_comm, CharTwo.add_self_eq_zero]

end Involution

end BorsukNine.SmithTheory

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.MatrixGeometry.SymmetricCoordinates
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/MatrixGeometry/SymmetricCoordinates.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
explicit sequencing for three module tactics, and conditional lemma names.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine
open scoped RealInnerProductSpace ContDiff
open scoped Manifold
open MeasureTheory Set Metric
open scoped ENNReal Pointwise Matrix
section SymmetricCoordinates
variable {ν : Type*} [Fintype ν] [LinearOrder ν]

abbrev UpperTriangle (ν : Type*) [LE ν] := {p : ν × ν // p.1 ≤ p.2}

noncomputable def symmetricCoordinates :
    EuclideanSpace ℝ (UpperTriangle ν) →ₗ[ℝ] Matrix ν ν ℝ where
  toFun x i j := if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),le_of_not_ge h⟩
  map_add' x y := by
    ext i j
    change (if h : i ≤ j then (x+y) ⟨(i,j),h⟩ else (x+y) ⟨(j,i),le_of_not_ge h⟩) =
      (if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),le_of_not_ge h⟩) +
      (if h : i ≤ j then y ⟨(i,j),h⟩ else y ⟨(j,i),le_of_not_ge h⟩)
    split_ifs <;> rfl
  map_smul' t x := by
    ext i j
    change (if h : i ≤ j then (t • x) ⟨(i,j),h⟩ else (t • x) ⟨(j,i),le_of_not_ge h⟩) =
      t * (if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),le_of_not_ge h⟩)
    split_ifs <;> rfl

omit [Fintype ν] in
lemma symmetricCoordinates_upper (x : EuclideanSpace ℝ (UpperTriangle ν))
    (i j : ν) (hij : i ≤ j) : symmetricCoordinates x i j = x ⟨(i,j), hij⟩ := by
  change (if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),le_of_not_ge h⟩) = _
  exact dif_pos hij

omit [Fintype ν] in
lemma symmetricCoordinates_selfAdjoint (x : EuclideanSpace ℝ (UpperTriangle ν)) :
    IsSelfAdjoint (symmetricCoordinates x) := by
  change (symmetricCoordinates x)ᴴ = symmetricCoordinates x
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  change (if h : j ≤ i then x ⟨(j,i),h⟩ else x ⟨(i,j),le_of_not_ge h⟩) =
    (if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),le_of_not_ge h⟩)
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · have he := le_antisymm hij hji
      subst j
      rfl
    · simp [hij, hji]
  · have hji : j ≤ i := le_of_not_ge hij
    simp [hij, hji]

omit [Fintype ν] in
lemma symmetricCoordinates_injective : Function.Injective (symmetricCoordinates (ν := ν)) := by
  intro x y hxy
  apply PiLp.ext
  intro p
  have h := congrArg (fun A : Matrix ν ν ℝ => A p.val.1 p.val.2) hxy
  simpa only [symmetricCoordinates_upper _ _ _ p.property] using h

lemma upperTriangle_four_card : Fintype.card (UpperTriangle (Fin 4)) = 10 := by decide

end SymmetricCoordinates

end BorsukNine

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.MatrixGeometry.MatrixNorm
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/MatrixGeometry/MatrixNorm.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine
open scoped RealInnerProductSpace ContDiff
open scoped Manifold
open MeasureTheory Set Metric
open scoped ENNReal Pointwise Matrix
section MatrixNorm
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ν : Type*} [Fintype ν] [DecidableEq ν]


lemma matrix_action_norm_sq (A : Matrix ν ν ℝ) (x : (EuclideanSpace ℝ ν)) :
    ‖(Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) A x‖ ^ 2 =
      ⟪x, (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (star A * A) x⟫ := by
  rw [map_mul, map_star]
  change ‖(Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) A x‖ ^ 2 =
    ⟪x, (star ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) A)) ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) A x)⟫
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

lemma sqrt_action_norm_sq (Q : Matrix ν ν ℝ) (hQ : 0 ≤ Q) (x : (EuclideanSpace ℝ ν)) :
    ‖(Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q) x‖ ^ 2 = ⟪x, (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) Q x⟫ := by
  rw [matrix_action_norm_sq, (CFC.sqrt_nonneg Q).star_eq, CFC.sqrt_mul_sqrt_self Q hQ]

lemma matrix_sqrt_smul {Q : Matrix ν ν ℝ} (hQ : 0 ≤ Q) {t : ℝ} (ht : 0 ≤ t) :
    CFC.sqrt (t • Q) = Real.sqrt t • CFC.sqrt Q := by
  apply (CFC.sqrt_eq_iff _ _ (smul_nonneg ht hQ)
    (smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _))).mpr
  rw [smul_mul_smul, CFC.sqrt_mul_sqrt_self Q hQ, Real.mul_self_sqrt ht]

end MatrixNorm

section MatrixRange
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ν : Type*} [Fintype ν] [DecidableEq ν]


lemma matrix_sqrt_range (Q : Matrix ν ν ℝ) (hQ : 0 ≤ Q) :
    LinearMap.range ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)).toLinearMap = LinearMap.range ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) Q).toLinearMap := by
  have hs : star ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)) = (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q) := by
    rw [← map_star, (CFC.sqrt_nonneg Q).star_eq]
  have hh := LinearMap.range_adjoint_comp_self ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)).toLinearMap
  have ha : ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)).toLinearMap.adjoint = ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)).toLinearMap := by
    change (ContinuousLinearMap.adjoint ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q))).toLinearMap = _
    rw [← ContinuousLinearMap.star_eq_adjoint, hs]
  rw [ha] at hh
  have hm : ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)).toLinearMap.comp ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)).toLinearMap = ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) Q).toLinearMap := by
    change ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q) * (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) (CFC.sqrt Q)).toLinearMap = _
    rw [← map_mul, CFC.sqrt_mul_sqrt_self Q hQ]
  rw [hm] at hh
  exact hh.symm

end MatrixRange

end BorsukNine

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.Model
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/Model.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine

abbrev Vector4 := EuclideanSpace ℝ (Fin 4)
abbrev Matrix4 := EuclideanSpace ℝ (Fin 4 × Fin 4)

def projector (u : Vector4) : Matrix4 :=
  WithLp.toLp 2 (fun ij => u ij.1 * u ij.2)

def projectorSet : Set Matrix4 :=
  projector '' {u : Vector4 | ‖u‖ = 1}

def traceOneSymmetric : Set Matrix4 :=
  {A | (∀ i j : Fin 4, A (i, j) = A (j, i)) ∧ ∑ i : Fin 4, A (i, i) = 1}

def HasTenSmallCover : Prop :=
  ∃ C : Fin 10 → Set Matrix4,
    (∀ i, C i ⊆ projectorSet) ∧
    projectorSet ⊆ ⋃ i, C i ∧
    ∀ i, Metric.diam (C i) < Real.sqrt 2

end BorsukNine

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.Projectors.Basic
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/Projectors/Basic.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine

open scoped RealInnerProductSpace ContDiff

@[simp] theorem projector_apply (u : Vector4) (i j : Fin 4) :
    projector u (i, j) = u i * u j := rfl

@[simp] theorem projector_neg (u : Vector4) : projector (-u) = projector u := by
  ext ⟨i, j⟩
  simp [projector]

theorem continuous_projector : Continuous projector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro ij
  exact (PiLp.continuous_apply 2 _ ij.1).mul (PiLp.continuous_apply 2 _ ij.2)

theorem isCompact_projectorSet : IsCompact projectorSet := by
  have h : {u : Vector4 | ‖u‖ = 1} = Metric.sphere 0 1 := by
    ext u
    simp
  rw [projectorSet, h]
  exact (isCompact_sphere (0 : Vector4) 1).image continuous_projector

theorem projector_inner (u v : Vector4) :
    ⟪projector u, projector v⟫ = ⟪u, v⟫ ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, projector]
  change (∑ ij : Fin 4 × Fin 4, (v ij.1 * v ij.2) * (u ij.1 * u ij.2)) =
    (∑ i : Fin 4, v i * u i) ^ 2
  rw [Fintype.sum_prod_type]
  simp only [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem projector_norm_sq (u : Vector4) : ‖projector u‖ ^ 2 = ‖u‖ ^ 4 := by
  rw [← real_inner_self_eq_norm_sq, projector_inner, real_inner_self_eq_norm_sq]
  ring

theorem projectorSet_subset_traceOneSymmetric : projectorSet ⊆ traceOneSymmetric := by
  rintro _ ⟨u, hu, rfl⟩
  constructor
  · intro i j
    simp [mul_comm]
  · have he : (∑ i : Fin 4, u i * u i) = ‖u‖ ^ 2 := by
      exact (EuclideanSpace.inner_eq_star_dotProduct u u).symm.trans
        (real_inner_self_eq_norm_sq u)
    change ‖u‖ = 1 at hu
    simp only [projector_apply, he, hu, one_pow]

theorem projector_dist_sq (u v : Vector4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (projector u) (projector v) ^ 2 = 2 - 2 * ⟪u, v⟫ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, projector_norm_sq, projector_norm_sq,
    projector_inner, hu, hv]
  ring

theorem projector_dist_le (u v : Vector4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (projector u) (projector v) ≤ Real.sqrt 2 := by
  have hd := projector_dist_sq u v hu hv
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith [sq_nonneg ⟪u, v⟫, dist_nonneg (x := projector u) (y := projector v)]

theorem projector_dist_eq_sqrt_two_iff (u v : Vector4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (projector u) (projector v) = Real.sqrt 2 ↔ ⟪u, v⟫ = 0 := by
  have hd := projector_dist_sq u v hu hv
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · intro h
    rw [h] at hd
    nlinarith [sq_nonneg ⟪u, v⟫]
  · intro h
    rw [h] at hd
    have hn := dist_nonneg (x := projector u) (y := projector v)
    have hp := Real.sqrt_nonneg (2 : ℝ)
    nlinarith

theorem diam_projectorSet : Metric.diam projectorSet = Real.sqrt 2 := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact projector_dist_le u v hu hv
  · let u : Vector4 := EuclideanSpace.single 0 1
    let v : Vector4 := EuclideanSpace.single 1 1
    have hu : ‖u‖ = 1 := by simp [u]
    have hv : ‖v‖ = 1 := by simp [v]
    have huv : ⟪u, v⟫ = 0 := by simp [u, v, EuclideanSpace.inner_single_left]
    have hd := (projector_dist_eq_sqrt_two_iff u v hu hv).mpr huv
    rw [← hd]
    exact Metric.dist_le_diam_of_mem isCompact_projectorSet.isBounded
      ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩

structure Admissible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (f : V → ι → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (fun u => f u i)
  antipodal : ∀ u i, f (-u) i = f u i
  nonneg : ∀ u, ‖u‖ = 1 → ∀ i, 0 ≤ f u i
  sum_one : ∀ u, ‖u‖ = 1 → ∑ i, f u i = 1
  orthogonal : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
    ∀ i, ¬ (0 < f u i ∧ 0 < f v i)

theorem contDiff_projector : ContDiff ℝ ∞ projector := by
  apply (contDiff_piLp 2).mpr
  intro ij
  exact (contDiff_piLp_apply (p := 2) (i := ij.1)).mul (contDiff_piLp_apply (p := 2) (i := ij.2))

theorem dist_lt_of_mem_thickening_small {C : Set Matrix4}
    (hC : C ⊆ projectorSet) (hd : Metric.diam C < Real.sqrt 2)
    {P Q : Matrix4}
    (hP : P ∈ Metric.thickening ((Real.sqrt 2 - Metric.diam C) / 4) C)
    (hQ : Q ∈ Metric.thickening ((Real.sqrt 2 - Metric.diam C) / 4) C) :
    dist P Q < Real.sqrt 2 := by
  rcases Metric.mem_thickening_iff.mp hP with ⟨p, hp, hPp⟩
  rcases Metric.mem_thickening_iff.mp hQ with ⟨q, hq, hQq⟩
  have hb := isCompact_projectorSet.isBounded.subset hC
  have hpq := Metric.dist_le_diam_of_mem hb hp hq
  have ht : dist P Q ≤ dist P p + dist p q + dist Q q := by
    calc
      dist P Q ≤ dist P p + dist p Q := dist_triangle P p Q
      _ ≤ dist P p + (dist p q + dist q Q) :=
        add_le_add le_rfl (dist_triangle p q Q)
      _ = dist P p + dist p q + dist Q q := by rw [dist_comm q Q]; ring
  linarith

open scoped Manifold

theorem cover_to_admissible (h : HasTenSmallCover) :
    ∃ f : Vector4 → Fin 10 → ℝ, Admissible f := by
  classical
  rcases h with ⟨C, hCX, hcov, hdiam⟩
  let U : Fin 10 → Set Matrix4 := fun i =>
    Metric.thickening ((Real.sqrt 2 - Metric.diam (C i)) / 4) (C i)
  have hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_thickening
  have hCU : ∀ i, C i ⊆ U i := by
    intro i
    apply Metric.self_subset_thickening
    linarith [hdiam i]
  have hXU : projectorSet ⊆ ⋃ i, U i := by
    intro P hP
    rcases Set.mem_iUnion.mp (hcov hP) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hCU i hi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Matrix4)) isCompact_projectorSet.isClosed U hU hXU
  refine ⟨fun u i => ρ i (projector u), ?_⟩
  constructor
  · intro i
    exact (contMDiff_iff_contDiff.mp (ρ i).contMDiff).comp contDiff_projector
  · intro u i
    simp
  · intro u _ i
    exact ρ.nonneg i (projector u)
  · intro u hu
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (show projector u ∈ projectorSet
      from ⟨u, hu, rfl⟩)
  · intro u v hu hv huv i ⟨hui, hvi⟩
    have huU : projector u ∈ U i := hρ i (subset_tsupport _ (ne_of_gt hui))
    have hvU : projector v ∈ U i := hρ i (subset_tsupport _ (ne_of_gt hvi))
    have hd := dist_lt_of_mem_thickening_small (hCX i) (hdiam i) huU hvU
    rw [(projector_dist_eq_sqrt_two_iff u v hu hv).mpr huv] at hd
    exact lt_irrefl _ hd

theorem compact_diam_lt {C : Set Matrix4} (hC : IsCompact C) {d : ℝ}
    (hd : 0 < d) (hpair : ∀ x ∈ C, ∀ y ∈ C, dist x y < d) :
    Metric.diam C < d := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simpa using hd
  · obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (hC.prod hC).exists_isMaxOn (hne.prod hne)
      (continuous_fst.dist continuous_snd).continuousOn
    have hbound : Metric.diam C ≤ dist x y := by
      apply Metric.diam_le_of_forall_dist_le dist_nonneg
      intro a ha b hb
      exact (isMaxOn_iff.mp hmax) (a, b) ⟨ha, hb⟩
    exact hbound.trans_lt (hpair x hxy.1 y hxy.2)

theorem admissible_to_cover {f : Vector4 → Fin 10 → ℝ} (hf : Admissible f) :
    HasTenSmallCover := by
  classical
  let L : Fin 10 → Set Vector4 := fun i =>
    {u | ‖u‖ = 1} ∩ {u | (1 : ℝ) / 10 ≤ f u i}
  let C : Fin 10 → Set Matrix4 := fun i => projector '' L i
  have hLcompact : ∀ i, IsCompact (L i) := by
    intro i
    have hsphere : IsCompact {u : Vector4 | ‖u‖ = 1} := by
      have he : {u : Vector4 | ‖u‖ = 1} = Metric.sphere 0 1 := by
        ext u
        simp
      rw [he]
      exact isCompact_sphere (0 : Vector4) 1
    exact hsphere.inter_right (isClosed_le continuous_const (hf.smooth i).continuous)
  have hCcompact : ∀ i, IsCompact (C i) := fun i =>
    (hLcompact i).image continuous_projector
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i P hP
    rcases hP with ⟨u, hu, rfl⟩
    exact ⟨u, hu.1, rfl⟩
  · rintro P ⟨u, hu, rfl⟩
    have hsum : (∑ _i : Fin 10, (1 : ℝ) / 10) ≤ ∑ i, f u i := by
      rw [hf.sum_one u hu]
      norm_num
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    exact Set.mem_iUnion.mpr ⟨i, u, ⟨hu, hi⟩, rfl⟩
  · intro i
    apply compact_diam_lt (hCcompact i) (Real.sqrt_pos.mpr (by norm_num))
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    by_contra h
    have heq : dist (projector u) (projector v) = Real.sqrt 2 :=
      le_antisymm (projector_dist_le u v hu.1 hv.1) (le_of_not_gt h)
    have huv := (projector_dist_eq_sqrt_two_iff u v hu.1 hv.1).mp heq
    exact hf.orthogonal u v hu.1 hv.1 huv i
      ⟨lt_of_lt_of_le (by norm_num) hu.2, lt_of_lt_of_le (by norm_num) hv.2⟩

theorem cover_iff_admissible : HasTenSmallCover ↔
    ∃ f : Vector4 → Fin 10 → ℝ, Admissible f :=
  ⟨cover_to_admissible, fun ⟨_, hf⟩ => admissible_to_cover hf⟩

theorem exists_unit_orthogonal {n : ℕ} (hn : n < 4) (v : Fin n → Vector4) :
    ∃ w : Vector4, ‖w‖ = 1 ∧ ∀ i, ⟪v i, w⟫ = 0 := by
  classical
  let W : Submodule ℝ Vector4 := Submodule.span ℝ (Set.range v)
  have hW : W ≠ ⊤ := by
    intro he
    have hh := finrank_le_of_span_eq_top he
    have hd : Module.finrank ℝ Vector4 = 4 := by simp
    rw [hd, Fintype.card_fin] at hh
    omega
  have hO : Wᗮ ≠ ⊥ := by
    intro he
    exact hW (Submodule.orthogonal_eq_bot_iff.mp he)
  obtain ⟨w, hw, hwne⟩ := (Submodule.ne_bot_iff Wᗮ).mp hO
  refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm hwne, ?_⟩
  intro i
  rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal
    (show v i ∈ W from Submodule.subset_span (Set.mem_range_self i)) hw, mul_zero]

noncomputable def positiveSupport {ι : Type*} [Fintype ι]
    {V : Type*} (f : V → ι → ℝ) (u : V) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => 0 < f u i)

@[simp] theorem mem_positiveSupport {ι : Type*} [Fintype ι]
    {V : Type*} (f : V → ι → ℝ) (u : V) (i : ι) :
    i ∈ positiveSupport f u ↔ 0 < f u i := by
  classical
  simp [positiveSupport]

lemma Admissible.support_nonempty {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ι → ℝ} (hf : Admissible f) {u : V} (hu : ‖u‖ = 1) :
    (positiveSupport f u).Nonempty := by
  classical
  have hs : 0 < ∑ i, f u i := by rw [hf.sum_one u hu]; norm_num
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hf.nonneg u hu i)).mp hs
  exact ⟨i, (mem_positiveSupport f u i).mpr hi⟩

lemma Admissible.disjoint_supports {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ι → ℝ} (hf : Admissible f) {u v : V}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : ⟪u, v⟫ = 0) :
    Disjoint (positiveSupport f u) (positiveSupport f v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hf.orthogonal u v hu hv horth i
    ⟨(mem_positiveSupport f u i).mp hi, (mem_positiveSupport f v i).mp hj⟩

theorem Admissible.exists_label_absent {ι : Type*} [Fintype ι]
    {f : Vector4 → ι → ℝ} (hf : Admissible f) {n : ℕ} (hn : n < 4)
    (v : Fin n → Vector4) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ i, ∀ j, i ∉ positiveSupport f (v j) := by
  obtain ⟨w, hw, hvw⟩ := exists_unit_orthogonal hn v
  obtain ⟨i, hi⟩ := hf.support_nonempty hw
  refine ⟨i, ?_⟩
  intro j hj
  exact Finset.disjoint_left.mp (hf.disjoint_supports (hv j) hw (hvw j)) hj hi

end BorsukNine

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.SphereGeometry.HomogeneousLift
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/SphereGeometry/HomogeneousLift.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine
open scoped RealInnerProductSpace ContDiff
open scoped Manifold
section HomogeneousLift
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*}

noncomputable def homogeneousLift (f : V → ι → ℝ) (v : V) : ι → ℝ :=
  fun i => ‖v‖ ^ 2 * f ((‖v‖⁻¹ : ℝ) • v) i

@[simp] lemma homogeneousLift_zero (f : V → ι → ℝ) : homogeneousLift f 0 = 0 := by
  ext i
  simp [homogeneousLift]

lemma homogeneousLift_unit (f : V → ι → ℝ) {v : V} (hv : ‖v‖ = 1) :
    homogeneousLift f v = f v := by
  ext i
  simp [homogeneousLift, hv]

variable [Fintype ι]

lemma Admissible.lift_nonneg {f : V → ι → ℝ} (hf : Admissible f) (v : V) (i : ι) :
    0 ≤ homogeneousLift f v i := by
  by_cases hv : v = 0
  · simp [hv]
  · exact mul_nonneg (sq_nonneg _) (hf.nonneg _ (norm_smul_inv_norm (𝕜 := ℝ) hv) i)

lemma Admissible.lift_sum {f : V → ι → ℝ} (hf : Admissible f) (v : V) :
    ∑ i, homogeneousLift f v i = ‖v‖ ^ 2 := by
  classical
  by_cases hv : v = 0
  · simp [hv]
  · simp only [homogeneousLift, ← Finset.mul_sum]
    have hn : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [hf.sum_one _ hn, mul_one]

lemma Admissible.lift_abs_sum {f : V → ι → ℝ} (hf : Admissible f) (v : V) :
    ∑ i, |homogeneousLift f v i| = ‖v‖ ^ 2 := by
  simp only [abs_of_nonneg (hf.lift_nonneg v _), hf.lift_sum]

lemma Admissible.lift_le {f : V → ι → ℝ} (hf : Admissible f) (v : V) (i : ι) :
    homogeneousLift f v i ≤ ‖v‖ ^ 2 := by
  classical
  rw [← hf.lift_sum v]
  exact Finset.single_le_sum (fun j _ => hf.lift_nonneg v j) (Finset.mem_univ i)

lemma Admissible.lift_norm_le {f : V → ι → ℝ} (hf : Admissible f) (v : V) :
    ‖homogeneousLift f v‖ ≤ ‖v‖ ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
  intro i
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf.lift_nonneg v i)] using hf.lift_le v i

lemma Admissible.lift_even {f : V → ι → ℝ} (hf : Admissible f) (v : V) :
    homogeneousLift f (-v) = homogeneousLift f v := by
  ext i
  simp [homogeneousLift, smul_neg, hf.antipodal]

omit [Fintype ι] in
lemma homogeneousLift_smul_pos (f : V → ι → ℝ) (v : V) {t : ℝ} (ht : 0 < t) :
    homogeneousLift f (t • v) = t ^ 2 • homogeneousLift f v := by
  ext i
  have he : (‖t • v‖⁻¹ : ℝ) • (t • v) = (‖v‖⁻¹ : ℝ) • v := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul]
    congr 1
    field_simp
  change ‖t • v‖ ^ 2 * f ((‖t • v‖⁻¹ : ℝ) • (t • v)) i = t ^ 2 * (‖v‖ ^ 2 * f ((‖v‖⁻¹ : ℝ) • v) i)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  ring

omit [Fintype ι] in
lemma homogeneousLift_smul_nonneg (f : V → ι → ℝ) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    homogeneousLift f (t • v) = t ^ 2 • homogeneousLift f v := by
  rcases ht.eq_or_lt with rfl | hp
  · simp
  · exact homogeneousLift_smul_pos f v hp

lemma Admissible.lift_continuous {f : V → ι → ℝ} (hf : Admissible f) :
    Continuous (homogeneousLift f) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    rw [ContinuousAt, homogeneousLift_zero]
    apply squeeze_zero_norm (fun x => hf.lift_norm_le x)
    have hc : Continuous (fun x : V => ‖x‖ ^ 2) := continuous_norm.pow 2
    simpa using hc.tendsto (0 : V)
  · have hn : ContinuousAt (fun x : V => (‖x‖⁻¹ : ℝ) • x) v :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id
    apply continuousAt_pi.mpr
    intro i
    exact (continuous_norm.continuousAt.pow 2).mul ((hf.smooth i).continuous.continuousAt.comp hn)

lemma Admissible.lift_orthogonal {f : V → ι → ℝ} (hf : Admissible f)
    {u v : V} (huv : ⟪u, v⟫ = 0) (i : ι) :
    homogeneousLift f u i * homogeneousLift f v i = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hn : ⟪(‖u‖⁻¹ : ℝ) • u, (‖v‖⁻¹ : ℝ) • v⟫ = 0 := by
    simp [inner_smul_left, inner_smul_right, huv]
  have h := hf.orthogonal _ _ (norm_smul_inv_norm (𝕜 := ℝ) hu) (norm_smul_inv_norm (𝕜 := ℝ) hv) hn i
  have hnu := hf.nonneg _ (norm_smul_inv_norm (𝕜 := ℝ) hu) i
  have hnv := hf.nonneg _ (norm_smul_inv_norm (𝕜 := ℝ) hv) i
  have hz : f ((‖u‖⁻¹ : ℝ) • u) i = 0 ∨ f ((‖v‖⁻¹ : ℝ) • v) i = 0 := by
    by_contra hh
    push Not at hh
    exact h ⟨lt_of_le_of_ne hnu (Ne.symm hh.1), lt_of_le_of_ne hnv (Ne.symm hh.2)⟩
  rcases hz with hz | hz <;> simp [homogeneousLift, hz]
end HomogeneousLift

open MeasureTheory Set Metric
open scoped ENNReal Pointwise Matrix

end BorsukNine

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.SphereGeometry.SphereMeasure
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/SphereGeometry/SphereMeasure.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine
open scoped RealInnerProductSpace ContDiff
open scoped Manifold
open MeasureTheory Set Metric
open scoped ENNReal Pointwise Matrix
section SphereMeasure
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

abbrev UnitSphere := Metric.sphere (0 : V) 1

noncomputable def sphereProbability : Measure (UnitSphere V) :=
  ((volume : Measure V).toSphere Set.univ)⁻¹ • volume.toSphere

instance sphereMeasure_neZero : NeZero ((volume : Measure V).toSphere) := by
  constructor
  exact (Measure.toSphere_eq_zero_iff_finrank volume).not.mpr
    (ne_of_gt (Module.finrank_pos (R := ℝ) (M := V)))

instance sphereProbability_isProbability : IsProbabilityMeasure (sphereProbability V) := by
  unfold sphereProbability
  infer_instance

instance sphereProbability_openPos : (sphereProbability V).IsOpenPosMeasure := by
  unfold sphereProbability
  exact Measure.isOpenPosMeasure_smul volume.toSphere (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

variable {V}

noncomputable def sphereRotation (e : V ≃ₗᵢ[ℝ] V) : UnitSphere V ≃ₜ UnitSphere V where
  toFun x := ⟨e x, by simpa only [mem_sphere_zero_iff_norm, e.norm_map] using x.property⟩
  invFun x := ⟨e.symm x, by simpa only [mem_sphere_zero_iff_norm, e.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [Nontrivial V] in
lemma sphereRotation_preserves_toSphere (e : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving (sphereRotation e) volume.toSphere volume.toSphere := by
  refine ⟨(sphereRotation e).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereRotation e).measurable hs,
    Measure.toSphere_apply' _ ((sphereRotation e).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereRotation e ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, e u, ⟨sphereRotation e u, hu, rfl⟩, by simp⟩
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, he⟩
      refine ⟨r, hr, e.symm u, ⟨(sphereRotation e).symm u, ?_, rfl⟩, ?_⟩
      · simpa using hu
      · apply e.injective
        simpa using he
  rw [hset]
  have he := e.measurePreserving.map_eq
  have hm := e.toMeasurableEquiv.measurableEmbedding.map_apply volume
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))
  simp only [LinearIsometryEquiv.coe_toMeasurableEquiv] at hm
  rw [he] at hm
  exact hm.symm

omit [Nontrivial V] in
lemma sphereRotation_preserves_probability (e : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving (sphereRotation e) (sphereProbability V) (sphereProbability V) := by
  exact (sphereRotation_preserves_toSphere e).smul_measure _

omit [Nontrivial V] in
lemma integral_sphere_rotation (e : V ≃ₗᵢ[ℝ] V) (g : UnitSphere V → ℝ) :
    (∫ x, g (sphereRotation e x) ∂sphereProbability V) =
      ∫ x, g x ∂sphereProbability V :=
  (sphereRotation_preserves_probability e).integral_comp
    (sphereRotation e).measurableEmbedding g

end SphereMeasure

end BorsukNine

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.SphereGeometry.IntegralLift
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/SphereGeometry/IntegralLift.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine
open scoped RealInnerProductSpace ContDiff
open scoped Manifold
open MeasureTheory Set Metric
open scoped ENNReal Pointwise Matrix
section IntegralLift
variable {ν ι : Type*} [Fintype ν] [Nonempty ν] [Fintype ι]


noncomputable def integralLift (f : (EuclideanSpace ℝ ν) → ι → ℝ) (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) : ι → ℝ :=
  fun i => (Fintype.card ν : ℝ) *
    ∫ x : UnitSphere (EuclideanSpace ℝ ν), homogeneousLift f (T x) i ∂sphereProbability (EuclideanSpace ℝ ν)

omit [Nonempty ν] in
lemma Admissible.integrand_continuous {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (i : ι) :
    Continuous (fun x : UnitSphere (EuclideanSpace ℝ ν) => homogeneousLift f (T x) i) :=
  (continuous_apply i).comp (hf.lift_continuous.comp (T.continuous.comp continuous_subtype_val))

lemma Admissible.integrand_integrable {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (i : ι) :
    Integrable (fun x : UnitSphere (EuclideanSpace ℝ ν) => homogeneousLift f (T x) i) (sphereProbability (EuclideanSpace ℝ ν)) :=
  (hf.integrand_continuous T i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Nonempty ν] in
lemma Admissible.integralLift_nonneg {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (i : ι) : 0 ≤ integralLift f T i :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun _ => hf.lift_nonneg _ i))

lemma Admissible.integralLift_sum {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) : ∑ i, integralLift f T i =
      (Fintype.card ν : ℝ) * ∫ x : UnitSphere (EuclideanSpace ℝ ν), ‖T x‖ ^ 2 ∂sphereProbability (EuclideanSpace ℝ ν) := by
  classical
  simp only [integralLift, ← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => hf.integrand_integrable T i)]
  simp only [hf.lift_sum]

lemma Admissible.integralLift_pos_iff_sphere {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (i : ι) :
    0 < integralLift f T i ↔ ∃ x : UnitSphere (EuclideanSpace ℝ ν), 0 < homogeneousLift f (T x) i := by
  have hc : (0 : ℝ) < Fintype.card ν := Nat.cast_pos.mpr Fintype.card_pos
  rw [integralLift, mul_pos_iff_of_pos_left hc]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have he : (fun x : UnitSphere (EuclideanSpace ℝ ν) => homogeneousLift f (T x) i) = 0 := by
      funext x
      exact le_antisymm (hn x) (hf.lift_nonneg _ i)
    rw [he] at h
    change 0 < ∫ _ : UnitSphere (EuclideanSpace ℝ ν), (0 : ℝ) ∂sphereProbability (EuclideanSpace ℝ ν) at h
    simp only [integral_zero, lt_self_iff_false] at h
  · rintro ⟨x, hx⟩
    exact integral_pos_of_integrable_nonneg_nonzero (hf.integrand_continuous T i)
      (hf.integrand_integrable T i) (fun _ => hf.lift_nonneg _ i) hx.ne'

lemma Admissible.integralLift_continuous {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f) :
    Continuous (integralLift f) := by
  apply continuous_pi
  intro i
  apply continuous_const.mul
  have hc : Continuous (fun p : ((EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) × UnitSphere (EuclideanSpace ℝ ν) =>
      homogeneousLift f (p.1 p.2) i) :=
    (continuous_apply i).comp (hf.lift_continuous.comp
      (continuous_fst.clm_apply (continuous_subtype_val.comp continuous_snd)))
  have hi := continuous_parametric_integral_of_continuous
    (μ := sphereProbability (EuclideanSpace ℝ ν))
    (f := fun (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (x : UnitSphere (EuclideanSpace ℝ ν)) => homogeneousLift f (T x) i)
    hc isCompact_univ
  simpa only [setIntegral_univ] using hi

lemma Admissible.integralLift_pos_iff {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (i : ι) :
    0 < integralLift f T i ↔ ∃ x : (EuclideanSpace ℝ ν), 0 < homogeneousLift f (T x) i := by
  rw [hf.integralLift_pos_iff_sphere]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hn : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx0)
    refine ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx0)⟩, ?_⟩
    simp only [map_smul, homogeneousLift_smul_pos f _ hn, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (sq_pos_of_pos hn) hx

lemma Admissible.integralLift_support {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (i : ι) :
    0 < integralLift f T i ↔ ∃ v : (EuclideanSpace ℝ ν),
      v ∈ LinearMap.range T.toLinearMap ∧ ‖v‖ = 1 ∧ 0 < f v i := by
  rw [hf.integralLift_pos_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : T x ≠ 0 := by
      intro hz
      simp only [hz, homogeneousLift_zero, Pi.zero_apply, lt_self_iff_false] at hx
    refine ⟨‖T x‖⁻¹ • T x, ⟨‖T x‖⁻¹ • x, by simp⟩,
      norm_smul_inv_norm (𝕜 := ℝ) hx0, ?_⟩
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.mpr hx0))).mp hx
  · rintro ⟨v, ⟨x, rfl⟩, hv, hx⟩
    refine ⟨x, ?_⟩
    rw [homogeneousLift_unit f (show ‖T x‖ = 1 from hv)]
    exact hx

lemma Admissible.integralLift_orthogonal {f : (EuclideanSpace ℝ ν) → ι → ℝ} (hf : Admissible f)
    (T S : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν)) (hTS : ∀ x y, ⟪T x, S y⟫ = 0) (i : ι) :
    integralLift f T i * integralLift f S i = 0 := by
  apply mul_eq_zero.mpr
  by_contra hn
  push Not at hn
  have ht := lt_of_le_of_ne (hf.integralLift_nonneg T i) (Ne.symm hn.1)
  have hs := lt_of_le_of_ne (hf.integralLift_nonneg S i) (Ne.symm hn.2)
  obtain ⟨x, hx⟩ := (hf.integralLift_pos_iff T i).mp ht
  obtain ⟨y, hy⟩ := (hf.integralLift_pos_iff S i).mp hs
  have hp := hf.lift_orthogonal (hTS x y) i
  exact (ne_of_gt (mul_pos hx hy)) hp

omit [Nonempty ν] [Fintype ι] in
lemma integralLift_smul_nonneg (f : (EuclideanSpace ℝ ν) → ι → ℝ) (T : (EuclideanSpace ℝ ν) →L[ℝ] (EuclideanSpace ℝ ν))
    {t : ℝ} (ht : 0 ≤ t) : integralLift f (t • T) = t ^ 2 • integralLift f T := by
  ext i
  simp only [integralLift, smul_apply, homogeneousLift_smul_nonneg f _ ht,
    Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

end IntegralLift

end BorsukNine

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.SphereGeometry.SphereMoments
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/SphereGeometry/SphereMoments.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

namespace BorsukNine
open scoped RealInnerProductSpace ContDiff
open scoped Manifold
open MeasureTheory Set Metric
open scoped ENNReal Pointwise Matrix
section SphereMoments
variable {ι : Type*} [Fintype ι] [Nonempty ι]


lemma sphere_coord_integrable (i j : ι) :
    Integrable (fun x : UnitSphere (EuclideanSpace ℝ ι) => (x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) j) (sphereProbability (EuclideanSpace ℝ ι)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
  · exact HasCompactSupport.of_compactSpace _

omit [Nonempty ι] in
lemma sphere_coord_cross {i j : ι} (hij : i ≠ j) :
    (∫ x : UnitSphere (EuclideanSpace ℝ ι), (x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) j ∂sphereProbability (EuclideanSpace ℝ ι)) = 0 := by
  classical
  let e : (EuclideanSpace ℝ ι) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ ι) := LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
  have hi := integral_sphere_rotation e (fun x : UnitSphere (EuclideanSpace ℝ ι) => (x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) j)
  have he : (fun x : UnitSphere (EuclideanSpace ℝ ι) => (sphereRotation e x : (EuclideanSpace ℝ ι)) i * (sphereRotation e x : (EuclideanSpace ℝ ι)) j) =
      fun x : UnitSphere (EuclideanSpace ℝ ι) => -((x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) j) := by
    funext x
    simp [sphereRotation, e, hij.symm]
  rw [he, integral_neg] at hi
  linarith

omit [Nonempty ι] in
lemma sphere_coord_diag_eq (i j : ι) :
    (∫ x : UnitSphere (EuclideanSpace ℝ ι), (x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) i ∂sphereProbability (EuclideanSpace ℝ ι)) =
      ∫ x : UnitSphere (EuclideanSpace ℝ ι), (x : (EuclideanSpace ℝ ι)) j * (x : (EuclideanSpace ℝ ι)) j ∂sphereProbability (EuclideanSpace ℝ ι) := by
  classical
  let e : (EuclideanSpace ℝ ι) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ ι) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hi := integral_sphere_rotation e (fun x : UnitSphere (EuclideanSpace ℝ ι) => (x : (EuclideanSpace ℝ ι)) j * (x : (EuclideanSpace ℝ ι)) j)
  convert hi using 1
  congr 1
  ext x
  simp [sphereRotation, e, Equiv.piCongrLeft']

lemma sphere_coord_diag (i : ι) :
    (∫ x : UnitSphere (EuclideanSpace ℝ ι), (x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) i ∂sphereProbability (EuclideanSpace ℝ ι)) =
      (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hs : (∑ j, ∫ x : UnitSphere (EuclideanSpace ℝ ι), (x : (EuclideanSpace ℝ ι)) j * (x : (EuclideanSpace ℝ ι)) j ∂sphereProbability (EuclideanSpace ℝ ι)) = 1 := by
    rw [← integral_finsetSum _ (fun j _ => sphere_coord_integrable j j)]
    have he : (fun x : UnitSphere (EuclideanSpace ℝ ι) => ∑ j, (x : (EuclideanSpace ℝ ι)) j * (x : (EuclideanSpace ℝ ι)) j) = fun _ => (1 : ℝ) := by
      funext x
      have hn : ‖(x : (EuclideanSpace ℝ ι))‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      have hh := EuclideanSpace.real_norm_sq_eq (x : (EuclideanSpace ℝ ι))
      rw [hn] at hh
      simpa only [one_pow, pow_two, one_mul] using hh.symm
    rw [he]
    simp
  have hval : (Fintype.card ι : ℝ) *
      (∫ x : UnitSphere (EuclideanSpace ℝ ι), (x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) i ∂sphereProbability (EuclideanSpace ℝ ι)) = 1 := by
    rw [← hs]
    rw [Finset.sum_congr rfl (fun j _ => sphere_coord_diag_eq j i)]
    simp
  exact eq_inv_of_mul_eq_one_right hval

lemma sphere_quadratic_integral (A : Matrix ι ι ℝ) :
    (∫ x : UnitSphere (EuclideanSpace ℝ ι), (x : (EuclideanSpace ℝ ι)).ofLp ⬝ᵥ A *ᵥ (x : (EuclideanSpace ℝ ι)).ofLp ∂sphereProbability (EuclideanSpace ℝ ι)) =
      Matrix.trace A * (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hc (i j : ι) : Integrable (fun x : UnitSphere (EuclideanSpace ℝ ι) =>
      A i j * ((x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) j)) (sphereProbability (EuclideanSpace ℝ ι)) :=
    (sphere_coord_integrable i j).const_mul _
  have he : (fun x : UnitSphere (EuclideanSpace ℝ ι) => (x : (EuclideanSpace ℝ ι)).ofLp ⬝ᵥ A *ᵥ (x : (EuclideanSpace ℝ ι)).ofLp) =
      fun x : UnitSphere (EuclideanSpace ℝ ι) => ∑ i, ∑ j, A i j * ((x : (EuclideanSpace ℝ ι)) i * (x : (EuclideanSpace ℝ ι)) j) := by
    funext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hc i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hc _ j), integral_const_mul]
  calc
    _ = ∑ i, A i i * (Fintype.card ι : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [sphere_coord_diag]
      · intro j _ hji
        rw [sphere_coord_cross hji.symm, mul_zero]
      · simp
    _ = _ := by rw [← Finset.sum_mul]; rfl

end SphereMoments

end BorsukNine

end OpenProofs.Lib.OAI
end

