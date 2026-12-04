import OpenProofs.Lib.HadamardSequenceCheck

/-! Goethals--Seidel quadruples for 22 orders and the bordered quadruple for 668.
The binary digit at position j is one exactly when entry j of the sequence is +1.
The source quadruple file has SHA-256 aee46045dbbff5436967d8eb5269d9e980b9b0fa313e7fee88d64f7ce324d102. -/

namespace OpenProofs.Lib.Hadamard

theorem sequence_order92 : OrthogonalSigns 92 :=
  checkGS_sound (m := 23) (by decide)
    (widenWord 0x4e720)
    (widenWord 0x465a62)
    (widenWord 0x583c1a)
    (widenWord 0x657ea6)
    (by decide +kernel)

theorem sequence_order116 : OrthogonalSigns 116 :=
  checkGS_sound (m := 29) (by decide)
    (widenWord 0x74cb80)
    (widenWord 0x38b3470)
    (widenWord 0x8ed2dc4)
    (widenWord 0x14ed2dca)
    (by decide +kernel)

theorem sequence_order156 : OrthogonalSigns 156 :=
  checkGS_sound (m := 39) (by decide)
    (widenWord 0x1afb3cdf58)
    (widenWord 0x1975bdae98)
    (widenWord 0xecf5af370)
    (widenWord 0x72be247d4e)
    (by decide +kernel)

theorem sequence_order172 : OrthogonalSigns 172 :=
  checkGS_sound (m := 43) (by decide)
    (widenWord 0x4f4c932f20)
    (widenWord 0x1cd53fcab38)
    (widenWord 0x285b198da14)
    (widenWord 0x4f85108a1f2)
    (by decide +kernel)

theorem sequence_order188 : OrthogonalSigns 188 :=
  checkGS_sound (m := 47) (by decide)
    (widenWord 0x5900273068fa)
    (widenWord 0x50748672a756)
    (widenWord 0x2f8b798da756)
    (widenWord 0x5074f98d004d)
    (by decide +kernel)

theorem sequence_order236 : OrthogonalSigns 236 :=
  checkGS_sound (m := 59) (by decide)
    (widenWord 0x474005b3b852cf8)
    (widenWord 0x7065a8ee6dac4ba)
    (widenWord 0xf9a571192ac4ba)
    (widenWord 0x7065af119200171)
    (by decide +kernel)

theorem sequence_order260 : OrthogonalSigns 260 :=
  checkGS_sound (m := 65) (by decide)
    (widenWord 0x13f84c2f3921f753e)
    (widenWord 0x106a208939ea55a36)
    (widenWord 0xf95df76c61655a36)
    (widenWord 0x106a20f6c614643f9)
    (by decide +kernel)

theorem sequence_order268 : OrthogonalSigns 268 :=
  checkGS_sound (m := 67) (by decide)
    (widenWord 0x742980860c979ea50)
    (widenWord 0x71133e8b51d35917e)
    (widenWord 0xeecc174b1d35917e)
    (widenWord 0x7ad430b663080ca17)
    (by decide +kernel)

theorem sequence_order292 : OrthogonalSigns 292 :=
  checkGS_sound (m := 73) (by decide)
    (widenWord 0x8e0881fa8f8f066512)
    (widenWord 0x1c41994b6afb9d496e9)
    (widenWord 0x3be66b495fb9d496e9)
    (widenWord 0x16eb33e1c12bf0220e2)
    (by decide +kernel)

theorem sequence_order324 : OrthogonalSigns 324 :=
  checkGS_sound (m := 81) (by decide)
    (widenWord 0x19d4bf9d340315a0ce9a0)
    (widenWord 0x1f4d19f4ae6fa68c05a8c)
    (widenWord 0xb2e60b519fa68c05a8c)
    (widenWord 0x1f4d19f4ae705973fa573)
    (by decide +kernel)

theorem sequence_order356 : OrthogonalSigns 356 :=
  checkGS_sound (m := 89) (by decide)
    (widenWord 0x170e16f25952c4613c37400)
    (widenWord 0x1ffa27868c469536cc574ca)
    (widenWord 0x5d87973b96acacc574ca)
    (widenWord 0x1ffa2786f3b96ac89ed0e1d)
    (by decide +kernel)

theorem sequence_order372 : OrthogonalSigns 372 :=
  checkGS_sound (m := 93) (by decide)
    (widenWord 0x835a131706bd1901f28a320)
    (widenWord 0xf6757ca5ece906b51901f28)
    (widenWord 0x1098a8359ece906b2e6f9f28)
    (widenWord 0x1f675d60c1317ac1ae6f3582)
    (by decide +kernel)

theorem sequence_order404 : OrthogonalSigns 404 :=
  checkGS_sound (m := 101) (by decide)
    (widenWord 0x16772f514127aec721b52c1ee8)
    (widenWord 0x1d10f96a489c6ebc93affc77cc)
    (widenWord 0x2ef0695b76391436faffc77cc)
    (widenWord 0x1d10f96a4f6391436c515e9dcd)
    (by decide +kernel)

theorem sequence_order412 : OrthogonalSigns 412 :=
  checkGS_sound (m := 103) (by decide)
    (widenWord 0x1d9fa5aadd710f7144aa5a0647)
    (widenWord 0x6e0c11416b31abf136bd670b2f)
    (widenWord 0x4744d14bc724030d4ff0b6c09c)
    (widenWord 0x43d2c1cf6462449901f68a2238)
    (by decide +kernel)

theorem sequence_order428 : OrthogonalSigns 428 :=
  checkGS_sound (m := 107) (by decide)
    (widenWord 0x42d444790692eddce037c5851a8)
    (widenWord 0x753af2e09839ddba4bc524241dc)
    (widenWord 0xac50d1f67c62245b4c524241dc)
    (widenWord 0x753af2e09fc62245b404f1115a1)
    (by decide +kernel)

theorem sequence_order452 : OrthogonalSigns 452 :=
  checkGS_sound (m := 113) (by decide)
    (widenWord 0x153d4ee24a3370f194018722b6c02)
    (widenWord 0x17f925763c80531e1d9aea1d68da2)
    (widenWord 0x806da89c37face1e266ea1d68da2)
    (widenWord 0x17f925763cfface1e264a48ee5795)
    (by decide +kernel)

theorem sequence_order476 : OrthogonalSigns 476 :=
  checkGS_sound (m := 119) (by decide)
    (widenWord 0x4fd33d54182902c45e687440cc725a)
    (widenWord 0x52d8e67ee88b3d11a04ab40f37c21a)
    (widenWord 0x2d2719811774c2ee5fb5b40f37c21a)
    (widenWord 0x52d8e67ee8f4c2ee5fb50c155e65f9)
    (by decide +kernel)

theorem sequence_order508 : OrthogonalSigns 508 :=
  checkGS_sound (m := 127) (by decide)
    (widenWord 0x68d5f663be69680e8fe96982399054e9)
    (widenWord 0x4b3436c236fbc23234595f9542381610)
    (widenWord 0x498f09f6098f76702b2d2b5476705400)
    (widenWord 0x7d66f053dc8a461565c1ab1048f02c64)
    (by decide +kernel)

theorem sequence_order532 : OrthogonalSigns 532 :=
  checkGS_sound (m := 133) (by decide)
    (widenWord 0x15ee6b404c680982facf0a260be4c68367)
    (widenWord 0x32d7b9a50f340be6d43cd57b9aaf6ce5f)
    (widenWord 0x1cd2879a508cbf4e6d4232a879aaf1305f)
    (widenWord 0x327d064fa7375ee6be9cdfd06405d30f5)
    (by decide +kernel)

theorem sequence_order604 : OrthogonalSigns 604 :=
  checkGS_sound (m := 151) (by decide)
    (widenWord 0x4cb0750bdd8505348e698ed35f5e442f51f2cd)
    (widenWord 0x6bf73f7886e1e4ec7adb5895e8c1dc8a867afd)
    (widenWord 0x401fa326949eb99184b2e55b74514c66997f04)
    (widenWord 0x76c1fa88f959094ff88c0a02a130e9e173c65a)
    (by decide +kernel)

theorem sequence_order612 : OrthogonalSigns 612 :=
  checkGS_sound (m := 153) (by decide)
    (widenWord 0xaf3341074c254a1997e5219706bccd00a432e0)
    (widenWord 0x1f167b554332fbe2cf6a5799a094865c1af3340)
    (widenWord 0xe984aabccd07e2cf6a5799a0eb79a3faf3340)
    (widenWord 0x1f167b5fe998501d3094fd330a2b79a3f0599ea)
    (by decide +kernel)

theorem sequence_order652 : OrthogonalSigns 652 :=
  checkGS_sound (m := 163) (by decide)
    (widenWord 0x6565b8b5f7c49fa33ab9ecd5dfadcd699659c9401)
    (widenWord 0x41009fe344818caefd4bbce2a627c91f4de8f52d3)
    (widenWord 0x4657a01c8ebdf1a74ad029ba5b0a8911f573c9776)
    (widenWord 0x46038ccb8289ecac0bc13cf2af27811ec920e4647)
    (by decide +kernel)

theorem sequence_order668 : OrthogonalSigns 668 :=
  checkBGS_sound (m := 166) (by decide)
    (widenWord 0x125953fe2c4fbd9e46d5424b2a5fc58e084c372557)
    (widenWord 0x3c44a12dbf34aed56707c0776b5a481495daace0f8)
    (widenWord 0x3d4e9ee0dd9016ef23ce38562c23e44402dde479c7)
    (widenWord 0x759ed167e302cd3b3b9af14c25d3038059a367735)
    (by decide +kernel)

end OpenProofs.Lib.Hadamard
