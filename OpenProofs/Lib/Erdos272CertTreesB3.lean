import OpenProofs.Lib.Erdos272CertDefs
import OpenProofs.Lib.Erdos272CertTreesB1
import OpenProofs.Lib.Erdos272CertTreesB2

/-! Hard branch 5 certificate tiles (part 3) and branch 5 root assembly for Erdős 272. -/

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_228 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,1053389178421721915837637781094852334813974773943500800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_228 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_228 : Covered272 5 box272_5_228 :=
  .byTree272 _ tree272_5_228 (by decide +kernel)

def box272_5_229 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,526694589210860957918818890547426167406987386971750400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_229 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_229 : Covered272 5 box272_5_229 :=
  .byTree272 _ tree272_5_229 (by decide +kernel)

def box272_5_230 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨872618537350833388397746642233875080915208902803456000000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_230 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 0
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                    (.endLeaf272 (.allKilled272 1))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 2))
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 2))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 2)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_230 : Covered272 5 box272_5_230 :=
  .byTree272 _ tree272_5_230 (by decide +kernel)

def box272_5_231 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,872618537350833388397746642233875080915208902803456000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_231 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 2))))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_231 : Covered272 5 box272_5_231 :=
  .byTree272 _ tree272_5_231 (by decide +kernel)

def box272_5_232 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1209562518439768159846183041449908277707077038427340800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_232 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_232 : Covered272 5 box272_5_232 :=
  .byTree272 _ tree272_5_232 (by decide +kernel)

def box272_5_233 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_233 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_233 : Covered272 5 box272_5_233 :=
  .byTree272 _ tree272_5_233 (by decide +kernel)

def box272_5_234 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,617665559771372895053796504704246254142219456033587200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_234 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_234 : Covered272 5 box272_5_234 :=
  .byTree272 _ tree272_5_234 (by decide +kernel)

def box272_5_235 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_235 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_235 : Covered272 5 box272_5_235 :=
  .byTree272 _ tree272_5_235 (by decide +kernel)

def box272_5_236 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_236 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 2
                                                (.splitNode272 3
                                                    (.splitNode272 3
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                                    (.splitNode272 3
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                                (.splitNode272 3
                                                    (.splitNode272 3
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                                    (.splitNode272 3
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_236 : Covered272 5 box272_5_236 :=
  .byTree272 _ tree272_5_236 (by decide +kernel)

def box272_5_237 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,948362607259585816741891093506077213218363501078118400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_237 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 1
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.splitNode272 2
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_237 : Covered272 5 box272_5_237 :=
  .byTree272 _ tree272_5_237 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_198 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨649095444450004701660516238350701262649456286760960000000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_198 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 4
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                (.endLeaf272 (.allKilled272 1)))))
    (.splitNode272 1
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.endLeaf272 (.combined272 2 0 1))
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.allKilled272 1)))))))

theorem tile272_5_198 : Covered272 5 box272_5_198 :=
  .byTree272 _ tree272_5_198 (by decide +kernel)

def box272_5_199 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨649095444450004701660516238350701262649456286760960000000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_199 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 3))))
            (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 4
            (.splitNode272 4
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 4
                            (.endLeaf272 (.combined272 2 0 1))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
    (.splitNode272 1
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 (.combined272 2 0 1))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 3))))
                (.endLeaf272 (.allKilled272 3))))))

theorem tile272_5_199 : Covered272 5 box272_5_199 :=
  .byTree272 _ tree272_5_199 (by decide +kernel)

def box272_5_200 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,649095444450004701660516238350701262649456286760960000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_200 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 (.combined272 2 0 1))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 3)))))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_200 : Covered272 5 box272_5_200 :=
  .byTree272 _ tree272_5_200 (by decide +kernel)

def box272_5_201 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_201 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 2
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_201 : Covered272 5 box272_5_201 :=
  .byTree272 _ tree272_5_201 (by decide +kernel)

def box272_5_202 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_202 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                        (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 (.allKilled272 3))))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_202 : Covered272 5 box272_5_202 :=
  .byTree272 _ tree272_5_202 (by decide +kernel)

def box272_5_203 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_203 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.liftNode272
                                            (.splitNode272 4
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_203 : Covered272 5 box272_5_203 :=
  .byTree272 _ tree272_5_203 (by decide +kernel)

def box272_5_204 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨825961752020442073000193745702802117975894601288908800000000000,893897154928292189143910933957251453134394086339379200000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_204 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))))))))
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))

theorem tile272_5_204 : Covered272 5 box272_5_204 :=
  .byTree272 _ tree272_5_204 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_205 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨523083080722943638526121281401715498727584397105561600000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,825961752020442073000193745702802117975894601288908800000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_205 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 1
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))))

theorem tile272_5_205 : Covered272 5 box272_5_205 :=
  .byTree272 _ tree272_5_205 (by decide +kernel)

def box272_5_206 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,523083080722943638526121281401715498727584397105561600000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,825961752020442073000193745702802117975894601288908800000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_206 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 4
        (.splitNode272 1
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_206 : Covered272 5 box272_5_206 :=
  .byTree272 _ tree272_5_206 (by decide +kernel)

def box272_5_207 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,825961752020442073000193745702802117975894601288908800000000000⟩,⟨0,174230882457632840972033306083609286290117213814784000000000000⟩,true⟩

def tree272_5_207 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
        (.endLeaf272 (.allKilled272 4)))
    (.splitNode272 4
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 .shortestDirect272))))
        (.endLeaf272 (.allKilled272 4))))

theorem tile272_5_207 : Covered272 5 box272_5_207 :=
  .byTree272 _ tree272_5_207 (by decide +kernel)

def box272_5_208 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨848704494660570057283938149242007139659702618554368000000000000,939382640208548157711399741035661496502010120870297600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_208 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 2
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))

theorem tile272_5_208 : Covered272 5 box272_5_208 :=
  .byTree272 _ tree272_5_208 (by decide +kernel)

def box272_5_209 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨803365421886581007070207353345179961238548867396403200000000000,848704494660570057283938149242007139659702618554368000000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_209 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 2
        (.splitNode272 4
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))))))
        (.splitNode272 4
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 4
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.endLeaf272 (.allKilled272 1))))

theorem tile272_5_209 : Covered272 5 box272_5_209 :=
  .byTree272 _ tree272_5_209 (by decide +kernel)

def box272_5_210 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,803365421886581007070207353345179961238548867396403200000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_210 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 4
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 .shortestDirect272))))
        (.endLeaf272 (.allKilled272 4))))

theorem tile272_5_210 : Covered272 5 box272_5_210 :=
  .byTree272 _ tree272_5_210 (by decide +kernel)

def box272_5_211 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_211 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.liftNode272
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4))))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                    (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_211 : Covered272 5 box272_5_211 :=
  .byTree272 _ tree272_5_211 (by decide +kernel)

def box272_5_212 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_212 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_212 : Covered272 5 box272_5_212 :=
  .byTree272 _ tree272_5_212 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_182 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_182 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_182 : Covered272 5 box272_5_182 :=
  .byTree272 _ tree272_5_182 (by decide +kernel)

def box272_5_183 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_183 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.endLeaf272 (.allKilled272 4)))))
    (.splitNode272 1
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 1))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.endLeaf272 (.allKilled272 4))))))

theorem tile272_5_183 : Covered272 5 box272_5_183 :=
  .byTree272 _ tree272_5_183 (by decide +kernel)

def box272_5_184 : CertBox272 := ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨92239878948158562867547044397204916271238524960768000000000000,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_184 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 3
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_184 : Covered272 5 box272_5_184 :=
  .byTree272 _ tree272_5_184 (by decide +kernel)

def box272_5_185 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨92239878948158562867547044397204916271238524960768000000000000,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_185 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 4
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 2
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 4
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_185 : Covered272 5 box272_5_185 :=
  .byTree272 _ tree272_5_185 (by decide +kernel)

def box272_5_186 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨0,92239878948158562867547044397204916271238524960768000000000000⟩,true⟩

def tree272_5_186 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_186 : Covered272 5 box272_5_186 :=
  .byTree272 _ tree272_5_186 (by decide +kernel)

def box272_5_187 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,717030847357854817804233426605150597807955771811430400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_187 : CertTree272 :=
  (.liftNode272
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_187 : Covered272 5 box272_5_187 :=
  .byTree272 _ tree272_5_187 (by decide +kernel)

def box272_5_188 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,717030847357854817804233426605150597807955771811430400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_188 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 4 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 2
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4
                                        (.splitNode272 2
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4))))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_188 : Covered272 5 box272_5_188 :=
  .byTree272 _ tree272_5_188 (by decide +kernel)

def box272_5_189 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,717030847357854817804233426605150597807955771811430400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_189 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 2
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_189 : Covered272 5 box272_5_189 :=
  .byTree272 _ tree272_5_189 (by decide +kernel)

def box272_5_190 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_190 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.liftNode272
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))))))
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 3))
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3)))
            (.liftNode272
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                        (.endLeaf272 (.allKilled272 3))))))))

theorem tile272_5_190 : Covered272 5 box272_5_190 :=
  .byTree272 _ tree272_5_190 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_213 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_213 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))))))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_213 : Covered272 5 box272_5_213 :=
  .byTree272 _ tree272_5_213 (by decide +kernel)

def box272_5_214 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_214 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_214 : Covered272 5 box272_5_214 :=
  .byTree272 _ tree272_5_214 (by decide +kernel)

def box272_5_215 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,758026349112591956856476557448352782817395116238438400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_215 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.splitNode272 4
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 1))))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_215 : Covered272 5 box272_5_215 :=
  .byTree272 _ tree272_5_215 (by decide +kernel)

def box272_5_216 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨803511834392847925423965364526762826185011150769356800000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_216 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 2
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                (.endLeaf272 (.allKilled272 3))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 2))))
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 2)))))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 1))))
                                (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_216 : Covered272 5 box272_5_216 :=
  .byTree272 _ tree272_5_216 (by decide +kernel)

def box272_5_217 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,803511834392847925423965364526762826185011150769356800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_217 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 1)))))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_217 : Covered272 5 box272_5_217 :=
  .byTree272 _ tree272_5_217 (by decide +kernel)

def box272_5_218 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,535674556261898616949310243017841884123340767179571200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_218 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.allKilled272 1))))))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_218 : Covered272 5 box272_5_218 :=
  .byTree272 _ tree272_5_218 (by decide +kernel)

def box272_5_219 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨682282279203839528512332106176150650514240517963776000000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,880427204351735700598173905251627878059864016027648000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_219 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_219 : Covered272 5 box272_5_219 :=
  .byTree272 _ tree272_5_219 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_238 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,948362607259585816741891093506077213218363501078118400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_238 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                        (.endLeaf272 (.allKilled272 1))))))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                                (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_238 : Covered272 5 box272_5_238 :=
  .byTree272 _ tree272_5_238 (by decide +kernel)

def box272_5_239 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_239 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_239 : Covered272 5 box272_5_239 :=
  .byTree272 _ tree272_5_239 (by decide +kernel)

def box272_5_240 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_240 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_240 : Covered272 5 box272_5_240 :=
  .byTree272 _ tree272_5_240 (by decide +kernel)

def box272_5_241 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_241 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.splitNode272 2
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_241 : Covered272 5 box272_5_241 :=
  .byTree272 _ tree272_5_241 (by decide +kernel)

def box272_5_242 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_242 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_242 : Covered272 5 box272_5_242 :=
  .byTree272 _ tree272_5_242 (by decide +kernel)

def box272_5_243 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_243 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_243 : Covered272 5 box272_5_243 :=
  .byTree272 _ tree272_5_243 (by decide +kernel)

def box272_5_244 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,535674556261898616949310243017841884123340767179571200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_244 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_244 : Covered272 5 box272_5_244 :=
  .byTree272 _ tree272_5_244 (by decide +kernel)

def box272_5_245 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_245 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_245 : Covered272 5 box272_5_245 :=
  .byTree272 _ tree272_5_245 (by decide +kernel)

def box272_5_246 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨1009660643216668967515245108195436670803906139888025600000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_246 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.endLeaf272 (.combined272 2 1 2))
        (.splitNode272 1
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.combined272 2 1 2)))
                    (.endLeaf272 (.allKilled272 2))))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 (.combined272 2 1 2)))))
    (.endLeaf272 (.allKilled272 2)))

theorem tile272_5_246 : Covered272 5 box272_5_246 :=
  .byTree272 _ tree272_5_246 (by decide +kernel)

def box272_5_247 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨868714203850382232297533010724998682342881346191360000000000000,1009660643216668967515245108195436670803906139888025600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_247 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.liftNode272
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 3
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2
                                            (.splitNode272 4
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                            (.endLeaf272 (.allKilled272 1)))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 (.allKilled272 2)))
                                        (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 4 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.allKilled272 2)))))))
        (.endLeaf272 (.allKilled272 2)))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 2)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 (.allKilled272 2))))

theorem tile272_5_247 : Covered272 5 box272_5_247 :=
  .byTree272 _ tree272_5_247 (by decide +kernel)

def box272_5_248 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,868714203850382232297533010724998682342881346191360000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_248 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.liftNode272
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2
                                            (.splitNode272 4
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 3
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 1
                                                        (.endLeaf272 (.allKilled272 1))
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                                            (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 2
                                                    (.splitNode272 0
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                    (.endLeaf272 .shortestDirect272))))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.splitNode272 1
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 0
                                                    (.endLeaf272 (.allKilled272 3))
                                                    (.splitNode272 1
                                                        (.splitNode272 3
                                                            (.endLeaf272 (.allKilled272 3))
                                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                        (.endLeaf272 .shortestDirect272))))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 0
                                                        (.splitNode272 3
                                                            (.endLeaf272 (.allKilled272 3))
                                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                                        (.splitNode272 1
                                                            (.splitNode272 0
                                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                                (.endLeaf272 .shortestDirect272))
                                                            (.endLeaf272 .shortestDirect272)))))
                                            (.splitNode272 0
                                                (.splitNode272 3
                                                    (.endLeaf272 (.allKilled272 3))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                                (.splitNode272 0
                                                    (.splitNode272 1
                                                        (.splitNode272 2
                                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                            (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 4
                                                (.splitNode272 3
                                                    (.splitNode272 2
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                        (.endLeaf272 (.allKilled272 3)))
                                                    (.splitNode272 0
                                                        (.endLeaf272 (.allKilled272 3))
                                                        (.splitNode272 1
                                                            (.splitNode272 2
                                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                                (.endLeaf272 (.allKilled272 3)))
                                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                                (.endLeaf272 (.allKilled272 3))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 4
                                                    (.splitNode272 0
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.splitNode272 1
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 (.allKilled272 3)))))))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 2)))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 (.allKilled272 2)))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_248 : Covered272 5 box272_5_248 :=
  .byTree272 _ tree272_5_248 (by decide +kernel)

def box272_5_249 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1209562518439768159846183041449908277707077038427340800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_249 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                            (.endLeaf272 (.allKilled272 1))))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.liftNode272
                                                (.splitNode272 4
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 3))))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 3
        (.splitNode272 3
            (.endLeaf272 (.combined272 5 1 2))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 2)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_249 : Covered272 5 box272_5_249 :=
  .byTree272 _ tree272_5_249 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_220 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,682282279203839528512332106176150650514240517963776000000000000⟩,⟨703560896781298329258496397899527022733425701499699200000000000,880427204351735700598173905251627878059864016027648000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_220 : CertTree272 :=
  (.splitNode272 0
    (.liftNode272
        (.splitNode272 1
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 4))))))))
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_220 : Covered272 5 box272_5_220 :=
  .byTree272 _ tree272_5_220 (by decide +kernel)

def box272_5_221 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,682282279203839528512332106176150650514240517963776000000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,703560896781298329258496397899527022733425701499699200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_221 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_221 : Covered272 5 box272_5_221 :=
  .byTree272 _ tree272_5_221 (by decide +kernel)

def box272_5_222 : CertBox272 := ⟨⟨430647985099762517853563555429066762527729494314188800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨749046382061554297825985204977937066101041736030617600000000000,971398174912247637733151519408447964795096085089484800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_222 : CertTree272 :=
  (.splitNode272 1
    (.liftNode272
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))))))
    (.splitNode272 3
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 2
                (.liftNode272
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_222 : Covered272 5 box272_5_222 :=
  .byTree272 _ tree272_5_222 (by decide +kernel)

def box272_5_223 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨122986505264211417156729392529606555028318033281024000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨839724527609532398253446796771591422943349238346547200000000000,930402673157510498680908388565245779785656740662476800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_223 : CertTree272 :=
  (.liftNode272
    (.splitNode272 2
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 3
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.combined272 2 0 1))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 1)))))))

theorem tile272_5_223 : Covered272 5 box272_5_223 :=
  .byTree272 _ tree272_5_223 (by decide +kernel)

def box272_5_224 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨122986505264211417156729392529606555028318033281024000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨749046382061554297825985204977937066101041736030617600000000000,839724527609532398253446796771591422943349238346547200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_224 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 2
            (.liftNode272
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_224 : Covered272 5 box272_5_224 :=
  .byTree272 _ tree272_5_224 (by decide +kernel)

def box272_5_225 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,122986505264211417156729392529606555028318033281024000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨749046382061554297825985204977937066101041736030617600000000000,971398174912247637733151519408447964795096085089484800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_225 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_225 : Covered272 5 box272_5_225 :=
  .byTree272 _ tree272_5_225 (by decide +kernel)

def box272_5_226 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,749046382061554297825985204977937066101041736030617600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_226 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_226 : Covered272 5 box272_5_226 :=
  .byTree272 _ tree272_5_226 (by decide +kernel)

def box272_5_227 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,1053389178421721915837637781094852334813974773943500800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_227 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_227 : Covered272 5 box272_5_227 :=
  .byTree272 _ tree272_5_227 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_191 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨832696727308720317273062260055613905513159636444774400000000000,902877121979329848174402286427667169850747466547200000000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_191 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 4
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))

theorem tile272_5_191 : Covered272 5 box272_5_191 :=
  .byTree272 _ tree272_5_191 (by decide +kernel)

def box272_5_192 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,832696727308720317273062260055613905513159636444774400000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_192 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 4
        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))))))
    (.splitNode272 4
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 1
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))))))

theorem tile272_5_192 : Covered272 5 box272_5_192 :=
  .byTree272 _ tree272_5_192 (by decide +kernel)

def box272_5_193 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,832696727308720317273062260055613905513159636444774400000000000⟩,⟨0,174230882457632840972033306083609286290117213814784000000000000⟩,true⟩

def tree272_5_193 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 4
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4))))))
        (.endLeaf272 (.allKilled272 4)))
    (.splitNode272 4
        (.splitNode272 3
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4))))))
        (.endLeaf272 (.allKilled272 4))))

theorem tile272_5_193 : Covered272 5 box272_5_193 :=
  .byTree272 _ tree272_5_193 (by decide +kernel)

def box272_5_194 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,948362607259585816741891093506077213218363501078118400000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_194 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 3))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 3))))
            (.endLeaf272 (.allKilled272 3))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
            (.splitNode272 2
                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 3))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                (.endLeaf272 (.allKilled272 3))))))

theorem tile272_5_194 : Covered272 5 box272_5_194 :=
  .byTree272 _ tree272_5_194 (by decide +kernel)

def box272_5_195 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨875937220826216871082928229016420019701687325923737600000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_195 : CertTree272 :=
  (.liftNode272
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
            (.endLeaf272 (.allKilled272 1)))
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.endLeaf272 (.allKilled272 3))))))

theorem tile272_5_195 : Covered272 5 box272_5_195 :=
  .byTree272 _ tree272_5_195 (by decide +kernel)

def box272_5_196 : CertBox272 := ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,875937220826216871082928229016420019701687325923737600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_196 : CertTree272 :=
  (.liftNode272
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 4
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 2
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 2
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 (.allKilled272 1))))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 4
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 3)))))))

theorem tile272_5_196 : Covered272 5 box272_5_196 :=
  .byTree272 _ tree272_5_196 (by decide +kernel)

def box272_5_197 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,875937220826216871082928229016420019701687325923737600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_197 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_197 : Covered272 5 box272_5_197 :=
  .byTree272 _ tree272_5_197 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_250 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1209562518439768159846183041449908277707077038427340800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_250 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_250 : Covered272 5 box272_5_250 :=
  .byTree272 _ tree272_5_250 (by decide +kernel)

def box272_5_251 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1209562518439768159846183041449908277707077038427340800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_251 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.endLeaf272 (.combined272 2 1 2))
            (.splitNode272 0
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 2))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_251 : Covered272 5 box272_5_251 :=
  .byTree272 _ tree272_5_251 (by decide +kernel)

def box272_5_252 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_252 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_252 : Covered272 5 box272_5_252 :=
  .byTree272 _ tree272_5_252 (by decide +kernel)

def box272_5_253 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_253 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_253 : Covered272 5 box272_5_253 :=
  .byTree272 _ tree272_5_253 (by decide +kernel)

def box272_5_254 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_254 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.liftNode272
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.endLeaf272 (.combined272 2 0 1))
                                            (.splitNode272 3 (.endLeaf272 (.combined272 5 0 2)) (.endLeaf272 (.combined272 2 0 1))))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.splitNode272 2
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 3
                                                        (.endLeaf272 (.allKilled272 3))
                                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.splitNode272 2
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 1
                                                (.splitNode272 2
                                                    (.splitNode272 3
                                                        (.splitNode272 4
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272))
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 (.allKilled272 2)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))))))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2))))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 2))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 2))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 2))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_254 : Covered272 5 box272_5_254 :=
  .byTree272 _ tree272_5_254 (by decide +kernel)

def box272_5_255 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_255 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                        (.endLeaf272 (.combined272 5 0 2)))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 2)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 (.allKilled272 3))))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 2))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_255 : Covered272 5 box272_5_255 :=
  .byTree272 _ tree272_5_255 (by decide +kernel)

def box272_5_256 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_256 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 2))
        (.splitNode272 1
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272)))
    (.endLeaf272 (.allKilled272 2)))

theorem tile272_5_256 : Covered272 5 box272_5_256 :=
  .byTree272 _ tree272_5_256 (by decide +kernel)

def box272_5_257 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_257 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_257 : Covered272 5 box272_5_257 :=
  .byTree272 _ tree272_5_257 (by decide +kernel)

def box272_5_258 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_258 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 2)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 2))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_258 : Covered272 5 box272_5_258 :=
  .byTree272 _ tree272_5_258 (by decide +kernel)

def box272_5_259 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_259 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 2))
                (.splitNode272 2
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 3 (.endLeaf272 (.combined272 2 0 2)) (.endLeaf272 .shortestSurplus272)))))
            (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_259 : Covered272 5 box272_5_259 :=
  .byTree272 _ tree272_5_259 (by decide +kernel)

def box272_5_260 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_260 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_260 : Covered272 5 box272_5_260 :=
  .byTree272 _ tree272_5_260 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

theorem junction272_5_0 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,553634490363973935010292947958673317556047527595212800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,822643068545058590315012158920257179189416178168627200000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_6 tile272_5_7

theorem junction272_5_1 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,553634490363973935010292947958673317556047527595212800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_5 junction272_5_0

theorem junction272_5_2 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,635625493873448213114779209645077687574926216449228800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_4 junction272_5_1

theorem junction272_5_3 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_3 junction272_5_2

theorem junction272_5_4 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_2 junction272_5_3

theorem junction272_5_5 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_4 tile272_5_8

theorem junction272_5_6 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_9 tile272_5_10

theorem junction272_5_7 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_5 junction272_5_6

theorem junction272_5_8 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_1 junction272_5_7

theorem junction272_5_9 : Covered272 5 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_0 junction272_5_8

theorem junction272_5_10 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨399803750446198384661875866508943213806341797078630400000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_16 tile272_5_17

theorem junction272_5_11 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_10 tile272_5_18

theorem junction272_5_12 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,983892042113691337253835140236852440226544266248192000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_15 junction272_5_11

theorem junction272_5_13 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_14 junction272_5_12

theorem junction272_5_14 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨0,99950937611549596165468966627235803451585449269657600000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_21 tile272_5_22

theorem junction272_5_15 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,983892042113691337253835140236852440226544266248192000000000000⟩,⟨0,99950937611549596165468966627235803451585449269657600000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_20 junction272_5_14

theorem junction272_5_16 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,99950937611549596165468966627235803451585449269657600000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_19 junction272_5_15

theorem junction272_5_17 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,199901875223099192330937933254471606903170898539315200000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_13 junction272_5_16

theorem junction272_5_18 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,399803750446198384661875866508943213806341797078630400000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_13 junction272_5_17

theorem junction272_5_19 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_12 junction272_5_18

theorem junction272_5_20 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_11 junction272_5_19

theorem junction272_5_21 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,281892878732573470435424194940875976922049587393331200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_24 tile272_5_25

theorem junction272_5_22 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,655928028075794224835890093491234960151029510832128000000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_23 junction272_5_21

theorem junction272_5_23 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,655928028075794224835890093491234960151029510832128000000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_22 tile272_5_26

theorem junction272_5_24 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_33 tile272_5_34

theorem junction272_5_25 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_32 junction272_5_24

theorem junction272_5_26 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_25

theorem junction272_5_27 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_31 junction272_5_26

theorem junction272_5_28 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_30 junction272_5_27

theorem junction272_5_29 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_28 tile272_5_35

theorem junction272_5_30 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_37 tile272_5_38

theorem junction272_5_31 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_36 junction272_5_30

theorem junction272_5_32 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨567104440940530423556029976664296892630577597906944000000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_41 tile272_5_42

theorem junction272_5_33 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨567104440940530423556029976664296892630577597906944000000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_40 junction272_5_32

theorem junction272_5_34 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨567104440940530423556029976664296892630577597906944000000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_39 junction272_5_33

theorem junction272_5_35 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨567104440940530423556029976664296892630577597906944000000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_34

theorem junction272_5_36 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_35 tile272_5_43

theorem junction272_5_37 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_31 junction272_5_36

theorem junction272_5_38 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_29 junction272_5_37

theorem junction272_5_39 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_29 junction272_5_38

theorem junction272_5_40 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_28 junction272_5_39

theorem junction272_5_41 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_40 tile272_5_44

theorem junction272_5_42 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_27 junction272_5_41

theorem junction272_5_43 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨602243442444590828457952660244184479781525607415808000000000000,722692130933508994149543192293021375737830728898969600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_47 tile272_5_48

theorem junction272_5_44 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨602243442444590828457952660244184479781525607415808000000000000,722692130933508994149543192293021375737830728898969600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_43 tile272_5_49

theorem junction272_5_45 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨481794753955672662766362128195347583825220485932646400000000000,722692130933508994149543192293021375737830728898969600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_44 tile272_5_50

theorem junction272_5_46 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨481794753955672662766362128195347583825220485932646400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_46 junction272_5_45

theorem junction272_5_47 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨481794753955672662766362128195347583825220485932646400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_45 junction272_5_46

theorem junction272_5_48 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨481794753955672662766362128195347583825220485932646400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_47 tile272_5_51

theorem junction272_5_49 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_48 tile272_5_52

theorem junction272_5_50 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_42 junction272_5_49

theorem junction272_5_51 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_57 tile272_5_58

theorem junction272_5_52 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_51 tile272_5_59

theorem junction272_5_53 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_52 tile272_5_60

theorem junction272_5_54 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_56 junction272_5_53

theorem junction272_5_55 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_55 junction272_5_54

theorem junction272_5_56 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_54 junction272_5_55

theorem junction272_5_57 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨639529827373899369214992841153954086147253773061324800000000000,732452964684636884400077271065212372168649620429209600000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_64 tile272_5_65

theorem junction272_5_58 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨639529827373899369214992841153954086147253773061324800000000000,732452964684636884400077271065212372168649620429209600000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_63 junction272_5_57

theorem junction272_5_59 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨639529827373899369214992841153954086147253773061324800000000000,825376101995374399585161700976470658190045467797094400000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_62 junction272_5_58

theorem junction272_5_60 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨639529827373899369214992841153954086147253773061324800000000000,825376101995374399585161700976470658190045467797094400000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_59

theorem junction272_5_61 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_60 tile272_5_66

theorem junction272_5_62 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,771203474676614608694697563790810627999000619804262400000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_69 tile272_5_70

theorem junction272_5_63 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,771203474676614608694697563790810627999000619804262400000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_68 junction272_5_62

theorem junction272_5_64 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,771203474676614608694697563790810627999000619804262400000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) junction272_5_63 tile272_5_71

theorem junction272_5_65 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,861881620224592709122159155584464984841308122120192000000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_67 junction272_5_64

theorem junction272_5_66 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_65

theorem junction272_5_67 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,773448466439374023452320401908414557178088964856217600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_73 tile272_5_74

theorem junction272_5_68 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,866371603750111538637404831819672843199484812224102400000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_72 junction272_5_67

theorem junction272_5_69 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_68

theorem junction272_5_70 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_75 tile272_5_76

theorem junction272_5_71 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_69 junction272_5_70

theorem junction272_5_72 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_66 junction272_5_71

theorem junction272_5_73 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_72 tile272_5_77

theorem junction272_5_74 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_73 tile272_5_78

theorem junction272_5_75 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_61 junction272_5_74

theorem junction272_5_76 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_61 junction272_5_75

theorem junction272_5_77 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_56 junction272_5_76

theorem junction272_5_78 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_53 junction272_5_77

theorem junction272_5_79 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_78 tile272_5_79

theorem junction272_5_80 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_79 tile272_5_80

theorem junction272_5_81 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,648509794424937028245484193624369802863607153269145600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_83 tile272_5_84

theorem junction272_5_82 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,648509794424937028245484193624369802863607153269145600000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_81

theorem junction272_5_83 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,834356069046412058615653053446886374906398848004915200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_82 junction272_5_82

theorem junction272_5_84 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,881598504401871047428237994704290797631562283011276800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_81 junction272_5_83

theorem junction272_5_85 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,672131012102666522651776664253072014226188870772326400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_88 tile272_5_89

theorem junction272_5_86 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,672131012102666522651776664253072014226188870772326400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_87 junction272_5_85

theorem junction272_5_87 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,672131012102666522651776664253072014226188870772326400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_86 junction272_5_86

theorem junction272_5_88 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,881598504401871047428237994704290797631562283011276800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_85 junction272_5_87

theorem junction272_5_89 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_84 junction272_5_88

theorem junction272_5_90 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_92 tile272_5_93

theorem junction272_5_91 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_91 junction272_5_90

theorem junction272_5_92 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_90 junction272_5_91

theorem junction272_5_93 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_89 junction272_5_92

theorem junction272_5_94 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1089309046625872551959603190976515201679388294774784000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_93 tile272_5_94

theorem junction272_5_95 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,318398396961791779972421649548870303573312241716428800000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_98 tile272_5_99

theorem junction272_5_96 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_97 junction272_5_95

theorem junction272_5_97 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_96 junction272_5_96

theorem junction272_5_98 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_97

theorem junction272_5_99 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_95 junction272_5_98

theorem junction272_5_100 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨637577660623673791164886025399515886861089994755276800000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_100 tile272_5_101

theorem junction272_5_101 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,637577660623673791164886025399515886861089994755276800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_102 tile272_5_103

theorem junction272_5_102 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_100 junction272_5_101

theorem junction272_5_103 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_102

theorem junction272_5_104 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_104 tile272_5_105

theorem junction272_5_105 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_103 junction272_5_104

theorem junction272_5_106 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,998338076065360614824625576819695114944156225712947200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_99 junction272_5_105

theorem junction272_5_107 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨771496299689148445402213586153976357891925186550169600000000000,998338076065360614824625576819695114944156225712947200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_106 tile272_5_107

theorem junction272_5_108 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨771496299689148445402213586153976357891925186550169600000000000,998338076065360614824625576819695114944156225712947200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_107 tile272_5_108

theorem junction272_5_109 : Covered272 5 ⟨⟨287163728958182531170712597477859114994691788819660800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_109 tile272_5_110

theorem junction272_5_110 : Covered272 5 ⟨⟨287163728958182531170712597477859114994691788819660800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_109

theorem junction272_5_111 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,287163728958182531170712597477859114994691788819660800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_111 tile272_5_112

theorem junction272_5_112 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_110 junction272_5_111

theorem junction272_5_113 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_112 tile272_5_113

theorem junction272_5_114 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_113 tile272_5_114

theorem junction272_5_115 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,998338076065360614824625576819695114944156225712947200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_108 junction272_5_114

theorem junction272_5_116 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,1045580511420819603637210518077099537669319660719308800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_106 junction272_5_115

theorem junction272_5_117 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,754122015612140800756262925939476384245067559626342400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_117 tile272_5_118

theorem junction272_5_118 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,754122015612140800756262925939476384245067559626342400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_116 junction272_5_117

theorem junction272_5_119 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,1045580511420819603637210518077099537669319660719308800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_115 junction272_5_118

theorem junction272_5_120 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,1045580511420819603637210518077099537669319660719308800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_119 tile272_5_119

theorem junction272_5_121 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,1089309046625872551959603190976515201679388294774784000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_116 junction272_5_120

theorem junction272_5_122 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,1089309046625872551959603190976515201679388294774784000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_121 tile272_5_120

theorem junction272_5_123 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1089309046625872551959603190976515201679388294774784000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_122 tile272_5_121

theorem junction272_5_124 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_94 junction272_5_123

theorem junction272_5_125 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_122 tile272_5_123

theorem junction272_5_126 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_124 tile272_5_125

theorem junction272_5_127 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_126 tile272_5_126

theorem junction272_5_128 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_127 tile272_5_128

theorem junction272_5_129 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_127 junction272_5_128

theorem junction272_5_130 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_125 junction272_5_129

theorem junction272_5_131 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨281892878732573470435424194940875976922049587393331200000000000,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_129 tile272_5_130

theorem junction272_5_132 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_131 tile272_5_131

theorem junction272_5_133 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_132 tile272_5_132

theorem junction272_5_134 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_134 tile272_5_135

theorem junction272_5_135 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_133 junction272_5_134

theorem junction272_5_136 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_135 tile272_5_136

theorem junction272_5_137 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_133 junction272_5_136

theorem junction272_5_138 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_130 junction272_5_137

theorem junction272_5_139 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_124 junction272_5_138

theorem junction272_5_140 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_80 junction272_5_139

theorem junction272_5_141 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_50 junction272_5_140

theorem junction272_5_142 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_140 tile272_5_141

theorem junction272_5_143 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_139 junction272_5_142

theorem junction272_5_144 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_138 junction272_5_143

theorem junction272_5_145 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_144 tile272_5_142

theorem junction272_5_146 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_137 junction272_5_145

theorem junction272_5_147 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨626059876797342880669255812448330511072723702749593600000000000,716738022345320981096717404241984867915031205065523200000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_146 tile272_5_147

theorem junction272_5_148 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨626059876797342880669255812448330511072723702749593600000000000,807416167893299081524178996035639224757338707381452800000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_145 junction272_5_147

theorem junction272_5_149 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨626059876797342880669255812448330511072723702749593600000000000,807416167893299081524178996035639224757338707381452800000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_148

theorem junction272_5_150 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,807416167893299081524178996035639224757338707381452800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_149 tile272_5_148

theorem junction272_5_151 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,807416167893299081524178996035639224757338707381452800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_144 junction272_5_150

theorem junction272_5_152 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_143 junction272_5_151

theorem junction272_5_153 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,757733524100058120148960535085187052924470549492531200000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_152 tile272_5_153

theorem junction272_5_154 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,848411669648036220576422126878841409766778051808460800000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_151 junction272_5_153

theorem junction272_5_155 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,848411669648036220576422126878841409766778051808460800000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_150 junction272_5_154

theorem junction272_5_156 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,848411669648036220576422126878841409766778051808460800000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) junction272_5_155 tile272_5_154

theorem junction272_5_157 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_156

theorem junction272_5_158 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨778231274977426689675082100506788145429190221706035200000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_156 tile272_5_157

theorem junction272_5_159 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_158 tile272_5_158

theorem junction272_5_160 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_155 junction272_5_159

theorem junction272_5_161 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_157 junction272_5_160

theorem junction272_5_162 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_161 tile272_5_159

theorem junction272_5_163 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_162 tile272_5_160

theorem junction272_5_164 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_149 junction272_5_163

theorem junction272_5_165 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_152 junction272_5_164

theorem junction272_5_166 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_146 junction272_5_165

theorem junction272_5_167 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_166 tile272_5_161

theorem junction272_5_168 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_164 tile272_5_165

theorem junction272_5_169 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_168

theorem junction272_5_170 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_163 junction272_5_169

theorem junction272_5_171 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_170 tile272_5_166

theorem junction272_5_172 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,663151045051628863621285311782656297509835490564505600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_167 tile272_5_168

theorem junction272_5_173 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,663151045051628863621285311782656297509835490564505600000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_172

theorem junction272_5_174 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_171 junction272_5_173

theorem junction272_5_175 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_162 junction272_5_174

theorem junction272_5_176 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_172 tile272_5_173

theorem junction272_5_177 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_171 junction272_5_176

theorem junction272_5_178 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_170 junction272_5_177

theorem junction272_5_179 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_169 junction272_5_178

theorem junction272_5_180 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) junction272_5_179 tile272_5_174

theorem junction272_5_181 : Covered272 5 ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_178 tile272_5_179

theorem junction272_5_182 : Covered272 5 ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_177 junction272_5_181

theorem junction272_5_183 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_181 tile272_5_182

theorem junction272_5_184 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_180 junction272_5_183

theorem junction272_5_185 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_182 junction272_5_184

theorem junction272_5_186 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_176 junction272_5_185

theorem junction272_5_187 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_175 junction272_5_186

theorem junction272_5_188 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨92239878948158562867547044397204916271238524960768000000000000,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_184 tile272_5_185

theorem junction272_5_189 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) junction272_5_188 tile272_5_186

theorem junction272_5_190 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_183 junction272_5_189

theorem junction272_5_191 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) junction272_5_187 junction272_5_190

theorem junction272_5_192 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_180 junction272_5_191

theorem junction272_5_193 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_192

theorem junction272_5_194 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,717030847357854817804233426605150597807955771811430400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_187 tile272_5_188

theorem junction272_5_195 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,717030847357854817804233426605150597807955771811430400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_194 tile272_5_189

theorem junction272_5_196 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_193 junction272_5_195

theorem junction272_5_197 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,832696727308720317273062260055613905513159636444774400000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) tile272_5_192 tile272_5_193

theorem junction272_5_198 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,948362607259585816741891093506077213218363501078118400000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_191 junction272_5_197

theorem junction272_5_199 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,948362607259585816741891093506077213218363501078118400000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_198 tile272_5_194

theorem junction272_5_200 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_199

theorem junction272_5_201 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,875937220826216871082928229016420019701687325923737600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_196 tile272_5_197

theorem junction272_5_202 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_195 junction272_5_201

theorem junction272_5_203 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_200 junction272_5_202

theorem junction272_5_204 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_190 junction272_5_203

theorem junction272_5_205 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨649095444450004701660516238350701262649456286760960000000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_198 tile272_5_199

theorem junction272_5_206 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨649095444450004701660516238350701262649456286760960000000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_205

theorem junction272_5_207 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_206 tile272_5_200

theorem junction272_5_208 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_201 tile272_5_202

theorem junction272_5_209 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_208 tile272_5_203

theorem junction272_5_210 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_207 junction272_5_209

theorem junction272_5_211 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_204 junction272_5_210

theorem junction272_5_212 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_196 junction272_5_211

theorem junction272_5_213 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,825961752020442073000193745702802117975894601288908800000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_205 tile272_5_206

theorem junction272_5_214 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,825961752020442073000193745702802117975894601288908800000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 4 (by decide) junction272_5_213 tile272_5_207

theorem junction272_5_215 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,939382640208548157711399741035661496502010120870297600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_204 junction272_5_214

theorem junction272_5_216 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,848704494660570057283938149242007139659702618554368000000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_209 tile272_5_210

theorem junction272_5_217 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,939382640208548157711399741035661496502010120870297600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_208 junction272_5_216

theorem junction272_5_218 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,939382640208548157711399741035661496502010120870297600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_215 junction272_5_217

theorem junction272_5_219 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩ :=
  .byLift272 _ (by decide) junction272_5_218

theorem junction272_5_220 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_211 tile272_5_212

theorem junction272_5_221 : Covered272 5 ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_219 junction272_5_220

theorem junction272_5_222 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_213 tile272_5_214

theorem junction272_5_223 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨758026349112591956856476557448352782817395116238438400000000000,980378141963285296763642871878863681511449465297305600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_221 junction272_5_222

theorem junction272_5_224 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_223 tile272_5_215

theorem junction272_5_225 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_216 tile272_5_217

theorem junction272_5_226 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_224 junction272_5_225

theorem junction272_5_227 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_212 junction272_5_226

theorem junction272_5_228 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_175 junction272_5_227

theorem junction272_5_229 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_228 tile272_5_218

theorem junction272_5_230 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_167 junction272_5_229

theorem junction272_5_231 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,682282279203839528512332106176150650514240517963776000000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,880427204351735700598173905251627878059864016027648000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_220 tile272_5_221

theorem junction272_5_232 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,971398174912247637733151519408447964795096085089484800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_219 junction272_5_231

theorem junction272_5_233 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨122986505264211417156729392529606555028318033281024000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨749046382061554297825985204977937066101041736030617600000000000,971398174912247637733151519408447964795096085089484800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_223 tile272_5_224

theorem junction272_5_234 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨749046382061554297825985204977937066101041736030617600000000000,971398174912247637733151519408447964795096085089484800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_233 tile272_5_225

theorem junction272_5_235 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨749046382061554297825985204977937066101041736030617600000000000,971398174912247637733151519408447964795096085089484800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_5_222 junction272_5_234

theorem junction272_5_236 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,971398174912247637733151519408447964795096085089484800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_235 tile272_5_226

theorem junction272_5_237 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,1053389178421721915837637781094852334813974773943500800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_232 junction272_5_236

theorem junction272_5_238 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,1053389178421721915837637781094852334813974773943500800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_237 tile272_5_227

theorem junction272_5_239 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨526694589210860957918818890547426167406987386971750400000000000,1053389178421721915837637781094852334813974773943500800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_238 tile272_5_228

theorem junction272_5_240 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_239 tile272_5_229

theorem junction272_5_241 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1209562518439768159846183041449908277707077038427340800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_230 tile272_5_231

theorem junction272_5_242 : Covered272 5 ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_241 tile272_5_232

theorem junction272_5_243 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_242 tile272_5_233

theorem junction272_5_244 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_243 tile272_5_234

theorem junction272_5_245 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_240 junction272_5_244

theorem junction272_5_246 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_230 junction272_5_245

theorem junction272_5_247 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_237 tile272_5_238

theorem junction272_5_248 : Covered272 5 ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_247 tile272_5_239

theorem junction272_5_249 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_248 tile272_5_240

theorem junction272_5_250 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,989358109014322955794134224349279398227802845505126400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_249 tile272_5_241

theorem junction272_5_251 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_236 junction272_5_250

theorem junction272_5_252 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_251 tile272_5_242

theorem junction272_5_253 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_252 tile272_5_243

theorem junction272_5_254 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1071349112523797233898620486035683768246681534359142400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_253 tile272_5_244

theorem junction272_5_255 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_5_235 junction272_5_254

theorem junction272_5_256 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_255 tile272_5_245

theorem junction272_5_257 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_246 junction272_5_256

theorem junction272_5_258 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1009660643216668967515245108195436670803906139888025600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_247 tile272_5_248

theorem junction272_5_259 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_246 junction272_5_258

theorem junction272_5_260 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1209562518439768159846183041449908277707077038427340800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_5_249 tile272_5_250

theorem junction272_5_261 : Covered272 5 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_260 tile272_5_251

theorem junction272_5_262 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_261 tile272_5_252

theorem junction272_5_263 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_262 tile272_5_253

theorem junction272_5_264 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_259 junction272_5_263

theorem junction272_5_265 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_5_254 tile272_5_255

theorem junction272_5_266 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_265 tile272_5_256

theorem junction272_5_267 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_266 tile272_5_257

theorem junction272_5_268 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_267 tile272_5_258

theorem junction272_5_269 : Covered272 5 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_268 tile272_5_259

theorem junction272_5_270 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_269 tile272_5_260

theorem junction272_5_271 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_5_264 junction272_5_270

theorem junction272_5_272 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_257 junction272_5_271

theorem junction272_5_273 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_141 junction272_5_272

theorem junction272_5_274 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_5_23 junction272_5_273

theorem junction272_5_275 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_5_20 junction272_5_274

theorem junction272_5_276 : Covered272 5 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_5_9 junction272_5_275

theorem rootChecked272_5 : Covered272 5 (rootBox272 5) := junction272_5_276

end OpenProofs.Lib.Erdos272CertData

end
