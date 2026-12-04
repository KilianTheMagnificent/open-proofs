import OpenProofs.Lib.Erdos272CertDefs

/-! Certificate trees for branches 0 through 4 of Erdős 272. -/

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_31 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,770422607976524377474654837489035348284535108481843200000000000⟩,⟨431233635124830191268595600155398222313578627806003200000000000,646850452687245286902893400233097333470367941709004800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_31 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_31 : Covered272 1 box272_1_31 :=
  .byTree272 _ tree272_1_31 (by decide +kernel)

def box272_1_32 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,431233635124830191268595600155398222313578627806003200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_32 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_32 : Covered272 1 box272_1_32 :=
  .byTree272 _ tree272_1_32 (by decide +kernel)

def box272_1_33 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨277402895207054640920178518705668118563872897289420800000000000,554805790414109281840357037411336237127745794578841600000000000⟩,⟨832208685621163922760535556117004355691618691868262400000000000,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_33 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 3
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))
    (.splitNode272 1
        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))))

theorem tile272_1_33 : Covered272 1 box272_1_33 :=
  .byTree272 _ tree272_1_33 (by decide +kernel)

def box272_1_34 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨416104342810581961380267778058502177845809345934131200000000000,554805790414109281840357037411336237127745794578841600000000000⟩,⟨693507238017636602300446296764170296409682243223552000000000000,832208685621163922760535556117004355691618691868262400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_34 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_34 : Covered272 1 box272_1_34 :=
  .byTree272 _ tree272_1_34 (by decide +kernel)

def box272_1_35 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨416104342810581961380267778058502177845809345934131200000000000,554805790414109281840357037411336237127745794578841600000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,693507238017636602300446296764170296409682243223552000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_35 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_35 : Covered272 1 box272_1_35 :=
  .byTree272 _ tree272_1_35 (by decide +kernel)

def box272_1_36 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨277402895207054640920178518705668118563872897289420800000000000,416104342810581961380267778058502177845809345934131200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,832208685621163922760535556117004355691618691868262400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_36 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_36 : Covered272 1 box272_1_36 :=
  .byTree272 _ tree272_1_36 (by decide +kernel)

def box272_1_37 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,277402895207054640920178518705668118563872897289420800000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_37 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4))))
        (.endLeaf272 (.allKilled272 4)))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 (.allKilled272 4)))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))

theorem tile272_1_37 : Covered272 1 box272_1_37 :=
  .byTree272 _ tree272_1_37 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_4_0 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,false⟩

def tree272_4_0 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
    (.splitNode272 0
        (.splitNode272 1
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 0
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.endLeaf272 .shortestSurplus272)
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1
                                            (.splitNode272 1
                                                (.liftNode272
                                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 1
                                        (.splitNode272 1
                                            (.splitNode272 1
                                                (.splitNode272 1
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 1
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_4_0 : Covered272 4 box272_4_0 :=
  .byTree272 _ tree272_4_0 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_2_0 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,false⟩

def tree272_2_0 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))

theorem tile272_2_0 : Covered272 2 box272_2_0 :=
  .byTree272 _ tree272_2_0 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_17 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_17 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 0))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_17 : Covered272 1 box272_1_17 :=
  .byTree272 _ tree272_1_17 (by decide +kernel)

def box272_1_18 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨721813655895907484026995125203524186059057028661248000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_18 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))

theorem tile272_1_18 : Covered272 1 box272_1_18 :=
  .byTree272 _ tree272_1_18 (by decide +kernel)

def box272_1_19 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,721813655895907484026995125203524186059057028661248000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_19 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_19 : Covered272 1 box272_1_19 :=
  .byTree272 _ tree272_1_19 (by decide +kernel)

def box272_1_20 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_20 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_20 : Covered272 1 box272_1_20 :=
  .byTree272 _ tree272_1_20 (by decide +kernel)

def box272_1_21 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_21 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_21 : Covered272 1 box272_1_21 :=
  .byTree272 _ tree272_1_21 (by decide +kernel)

def box272_1_22 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,481209103930604989351330083469016124039371352440832000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_22 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestSurplus272)))
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_22 : Covered272 1 box272_1_22 :=
  .byTree272 _ tree272_1_22 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_9 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_9 : CertTree272 :=
  (.splitNode272 1
    (.endLeaf272 (.combined272 1 0 0))
    (.splitNode272 0
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 0))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                                    (.splitNode272 0
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestSurplus272))
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 2
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestSurplus272))))))))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                            (.endLeaf272 .shortestSurplus272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.combined272 3 0 0))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                    (.splitNode272 1
                        (.endLeaf272 (.combined272 3 0 0))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))))))

theorem tile272_1_9 : Covered272 1 box272_1_9 :=
  .byTree272 _ tree272_1_9 (by decide +kernel)

def box272_1_10 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨463834819853597344705379423254516150392513725517004800000000000,927669639707194689410758846509032300785027451034009600000000000⟩,⟨0,927669639707194689410758846509032300785027451034009600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_10 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 0))
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 1
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))))))
    (.splitNode272 1
        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_10 : Covered272 1 box272_1_10 :=
  .byTree272 _ tree272_1_10 (by decide +kernel)

def box272_1_11 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,463834819853597344705379423254516150392513725517004800000000000⟩,⟨0,927669639707194689410758846509032300785027451034009600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_11 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                            (.endLeaf272 .shortestSurplus272)))
                    (.endLeaf272 .shortestSurplus272)))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestSurplus272))))
                (.endLeaf272 .shortestSurplus272))
            (.endLeaf272 .shortestSurplus272))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestSurplus272))
                                (.splitNode272 2
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 0))
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                        (.endLeaf272 .shortestSurplus272))
                                    (.endLeaf272 .shortestSurplus272))))
                        (.endLeaf272 .shortestSurplus272)))
                (.endLeaf272 .shortestSurplus272))
            (.endLeaf272 .shortestSurplus272))))

theorem tile272_1_11 : Covered272 1 box272_1_11 :=
  .byTree272 _ tree272_1_11 (by decide +kernel)

def box272_1_12 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_12 : CertTree272 :=
  (.splitNode272 2
    (.endLeaf272 .shortestDirect272)
    (.splitNode272 0
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 0))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_12 : Covered272 1 box272_1_12 :=
  .byTree272 _ tree272_1_12 (by decide +kernel)

def box272_1_13 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨227427426401279842837444035392050216838080172654592000000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨412980876010221036500096872851401058987947300644454400000000000,825961752020442073000193745702802117975894601288908800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_13 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))))))
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))

theorem tile272_1_13 : Covered272 1 box272_1_13 :=
  .byTree272 _ tree272_1_13 (by decide +kernel)

def box272_1_14 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨227427426401279842837444035392050216838080172654592000000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨0,412980876010221036500096872851401058987947300644454400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_14 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
                    (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestSurplus272))
                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
        (.endLeaf272 .shortestSurplus272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestSurplus272)))
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestSurplus272))))
        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))

theorem tile272_1_14 : Covered272 1 box272_1_14 :=
  .byTree272 _ tree272_1_14 (by decide +kernel)

def box272_1_15 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,227427426401279842837444035392050216838080172654592000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_15 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestSurplus272)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 2
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4))))))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 0))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 0))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                    (.endLeaf272 .shortestSurplus272)))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 0))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                                (.endLeaf272 .shortestSurplus272)))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestSurplus272))))
                            (.endLeaf272 .shortestSurplus272)))
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 .shortestSurplus272))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 0))
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                        (.endLeaf272 .shortestSurplus272)))
                                (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestSurplus272))))))
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                (.endLeaf272 .shortestSurplus272))))
    (.splitNode272 3
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272)))
                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                (.endLeaf272 .shortestSurplus272)))
        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))

theorem tile272_1_15 : Covered272 1 box272_1_15 :=
  .byTree272 _ tree272_1_15 (by decide +kernel)

def box272_1_16 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_16 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_16 : Covered272 1 box272_1_16 :=
  .byTree272 _ tree272_1_16 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_0_0 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,false⟩

def tree272_0_0 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 .shortestSurplus272)
    (.splitNode272 1
        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))

theorem tile272_0_0 : Covered272 0 box272_0_0 :=
  .byTree272 _ tree272_0_0 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_23 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨136456455840767905702466421235230130102848103592755200000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_23 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4)))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272))))))

theorem tile272_1_23 : Covered272 1 box272_1_23 :=
  .byTree272 _ tree272_1_23 (by decide +kernel)

def box272_1_24 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨136456455840767905702466421235230130102848103592755200000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_24 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestSurplus272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_24 : Covered272 1 box272_1_24 :=
  .byTree272 _ tree272_1_24 (by decide +kernel)

def box272_1_25 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨136456455840767905702466421235230130102848103592755200000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨0,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_25 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                            (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272)))
        (.endLeaf272 .shortestSurplus272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestSurplus272)))

theorem tile272_1_25 : Covered272 1 box272_1_25 :=
  .byTree272 _ tree272_1_25 (by decide +kernel)

def box272_1_26 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,136456455840767905702466421235230130102848103592755200000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_26 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
            (.endLeaf272 .shortestSurplus272))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 0))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestSurplus272))))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272))))
    (.splitNode272 0
        (.endLeaf272 .shortestSurplus272)
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272))
            (.endLeaf272 .shortestSurplus272))))

theorem tile272_1_26 : Covered272 1 box272_1_26 :=
  .byTree272 _ tree272_1_26 (by decide +kernel)

def box272_1_27 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,770422607976524377474654837489035348284535108481843200000000000⟩,⟨646850452687245286902893400233097333470367941709004800000000000,862467270249660382537191200310796444627157255612006400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_27 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 4))
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))))

theorem tile272_1_27 : Covered272 1 box272_1_27 :=
  .byTree272 _ tree272_1_27 (by decide +kernel)

def box272_1_28 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨662614199195316829657505937450185792706140451530342400000000000,770422607976524377474654837489035348284535108481843200000000000⟩,⟨646850452687245286902893400233097333470367941709004800000000000,862467270249660382537191200310796444627157255612006400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_28 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 0
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_28 : Covered272 1 box272_1_28 :=
  .byTree272 _ tree272_1_28 (by decide +kernel)

def box272_1_29 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,662614199195316829657505937450185792706140451530342400000000000⟩,⟨646850452687245286902893400233097333470367941709004800000000000,862467270249660382537191200310796444627157255612006400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_29 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 2
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 2
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_29 : Covered272 1 box272_1_29 :=
  .byTree272 _ tree272_1_29 (by decide +kernel)

def box272_1_30 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨770422607976524377474654837489035348284535108481843200000000000,986039425538939473108952637566734459441324422384844800000000000⟩,⟨431233635124830191268595600155398222313578627806003200000000000,646850452687245286902893400233097333470367941709004800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_30 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_30 : Covered272 1 box272_1_30 :=
  .byTree272 _ tree272_1_30 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_58 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,772081949714216118817245630880307817677774320041984000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_58 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_58 : Covered272 1 box272_1_58 :=
  .byTree272 _ tree272_1_58 (by decide +kernel)

def box272_1_59 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,772081949714216118817245630880307817677774320041984000000000000⟩,⟨0,0⟩,false⟩

def tree272_1_59 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_59 : Covered272 1 box272_1_59 :=
  .byTree272 _ tree272_1_59 (by decide +kernel)

def box272_1_60 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_60 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_60 : Covered272 1 box272_1_60 :=
  .byTree272 _ tree272_1_60 (by decide +kernel)

def box272_1_61 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_61 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))))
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
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_61 : Covered272 1 box272_1_61 :=
  .byTree272 _ tree272_1_61 (by decide +kernel)

def box272_1_62 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_62 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_1_62 : Covered272 1 box272_1_62 :=
  .byTree272 _ tree272_1_62 (by decide +kernel)

def box272_1_63 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,617665559771372895053796504704246254142219456033587200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_63 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_1_63 : Covered272 1 box272_1_63 :=
  .byTree272 _ tree272_1_63 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_3_7 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨113713713200639921418722017696025108419040086327296000000000000,227427426401279842837444035392050216838080172654592000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_7 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 3))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))))
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))))))
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestSurplus272))))))))))

theorem tile272_3_7 : Covered272 3 box272_3_7 :=
  .byTree272 _ tree272_3_7 (by decide +kernel)

def box272_3_8 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨113713713200639921418722017696025108419040086327296000000000000,227427426401279842837444035392050216838080172654592000000000000⟩,⟨0,454854852802559685674888070784100433676160345309184000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_8 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestSurplus272)))
                    (.endLeaf272 .shortestSurplus272)))
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestSurplus272)))
                    (.endLeaf272 .shortestSurplus272))))
        (.endLeaf272 .shortestSurplus272)))

theorem tile272_3_8 : Covered272 3 box272_3_8 :=
  .byTree272 _ tree272_3_8 (by decide +kernel)

def box272_3_9 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,113713713200639921418722017696025108419040086327296000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_9 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 3
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 3)))
                (.endLeaf272 (.allKilled272 3))))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 3))))))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestSurplus272))))
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))))
    (.splitNode272 0
        (.endLeaf272 .shortestSurplus272)
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272)))))

theorem tile272_3_9 : Covered272 3 box272_3_9 :=
  .byTree272 _ tree272_3_9 (by decide +kernel)

def box272_3_10 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩

def tree272_3_10 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
    (.splitNode272 2
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_3_10 : Covered272 3 box272_3_10 :=
  .byTree272 _ tree272_3_10 (by decide +kernel)

def box272_3_11 : CertBox272 := ⟨⟨242068677027971678213245153550336711484308509949952000000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_11 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 3))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 3)))))))

theorem tile272_3_11 : Covered272 3 box272_3_11 :=
  .byTree272 _ tree272_3_11 (by decide +kernel)

def box272_3_12 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,242068677027971678213245153550336711484308509949952000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_12 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 2
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_3_12 : Covered272 3 box272_3_12 :=
  .byTree272 _ tree272_3_12 (by decide +kernel)

def box272_3_13 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,242068677027971678213245153550336711484308509949952000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_13 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_3_13 : Covered272 3 box272_3_13 :=
  .byTree272 _ tree272_3_13 (by decide +kernel)

def box272_3_14 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,481209103930604989351330083469016124039371352440832000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_14 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))

theorem tile272_3_14 : Covered272 3 box272_3_14 :=
  .byTree272 _ tree272_3_14 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_38 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,554805790414109281840357037411336237127745794578841600000000000⟩,⟨0,554805790414109281840357037411336237127745794578841600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_38 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestSurplus272))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestSurplus272)))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestSurplus272)))
            (.endLeaf272 .shortestSurplus272))
        (.endLeaf272 .shortestSurplus272)))

theorem tile272_1_38 : Covered272 1 box272_1_38 :=
  .byTree272 _ tree272_1_38 (by decide +kernel)

def box272_1_39 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_39 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_39 : Covered272 1 box272_1_39 :=
  .byTree272 _ tree272_1_39 (by decide +kernel)

def box272_1_40 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨469837732610540997209457881699413613197467343808102400000000000,939675465221081994418915763398827226394934687616204800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_40 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_40 : Covered272 1 box272_1_40 :=
  .byTree272 _ tree272_1_40 (by decide +kernel)

def box272_1_41 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨469837732610540997209457881699413613197467343808102400000000000,939675465221081994418915763398827226394934687616204800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_41 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_41 : Covered272 1 box272_1_41 :=
  .byTree272 _ tree272_1_41 (by decide +kernel)

def box272_1_42 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨469837732610540997209457881699413613197467343808102400000000000,939675465221081994418915763398827226394934687616204800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_42 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_42 : Covered272 1 box272_1_42 :=
  .byTree272 _ tree272_1_42 (by decide +kernel)

def box272_1_43 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,469837732610540997209457881699413613197467343808102400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_43 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.endLeaf272 .shortestDirect272))

theorem tile272_1_43 : Covered272 1 box272_1_43 :=
  .byTree272 _ tree272_1_43 (by decide +kernel)

def box272_1_44 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_44 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 0
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_44 : Covered272 1 box272_1_44 :=
  .byTree272 _ tree272_1_44 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_64 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_64 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_64 : Covered272 1 box272_1_64 :=
  .byTree272 _ tree272_1_64 (by decide +kernel)

def box272_1_65 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_65 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_65 : Covered272 1 box272_1_65 :=
  .byTree272 _ tree272_1_65 (by decide +kernel)

def box272_1_66 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,617665559771372895053796504704246254142219456033587200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_66 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 2
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.endLeaf272 .shortestDirect272))

theorem tile272_1_66 : Covered272 1 box272_1_66 :=
  .byTree272 _ tree272_1_66 (by decide +kernel)

def box272_1_67 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_67 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 2
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_67 : Covered272 1 box272_1_67 :=
  .byTree272 _ tree272_1_67 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_52 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1163491383134444517863662189645166774553611870404608000000000000⟩,⟨435723618650349020783841276390606080671755317909913600000000000,653585427975523531175761914585909121007632976864870400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_52 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_52 : Covered272 1 box272_1_52 :=
  .byTree272 _ tree272_1_52 (by decide +kernel)

def box272_1_53 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,435723618650349020783841276390606080671755317909913600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_53 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.endLeaf272 .shortestDirect272))

theorem tile272_1_53 : Covered272 1 box272_1_53 :=
  .byTree272 _ tree272_1_53 (by decide +kernel)

def box272_1_54 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_54 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 1
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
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
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_54 : Covered272 1 box272_1_54 :=
  .byTree272 _ tree272_1_54 (by decide +kernel)

def box272_1_55 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨926498339657059342580694757056369381213329184050380800000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_55 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_55 : Covered272 1 box272_1_55 :=
  .byTree272 _ tree272_1_55 (by decide +kernel)

def box272_1_56 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨772081949714216118817245630880307817677774320041984000000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_56 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_56 : Covered272 1 box272_1_56 :=
  .byTree272 _ tree272_1_56 (by decide +kernel)

def box272_1_57 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨772081949714216118817245630880307817677774320041984000000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_57 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_57 : Covered272 1 box272_1_57 :=
  .byTree272 _ tree272_1_57 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_3_0 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩

def tree272_3_0 : CertTree272 :=
  (.splitNode272 1
    (.endLeaf272 (.allKilled272 1))
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 0)))))
                                (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 0))
                                            (.splitNode272 3
                                                (.splitNode272 2
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                                                (.splitNode272 3
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                                                    (.endLeaf272 .shortestSurplus272))))))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 2
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 0))
                                            (.splitNode272 3
                                                (.splitNode272 2
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 3
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                                                        (.endLeaf272 (.allKilled272 1))))))
                                        (.splitNode272 0
                                            (.endLeaf272 .shortestSurplus272)
                                            (.splitNode272 3
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                                (.splitNode272 2
                                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                                    (.endLeaf272 .shortestSurplus272))))))
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 3
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))))))

theorem tile272_3_0 : Covered272 3 box272_3_0 :=
  .byTree272 _ tree272_3_0 (by decide +kernel)

def box272_3_1 : CertBox272 := ⟨⟨340457881239340811938628667574021955506962936574771200000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1258757120545452726708874798461750899718404251739750400000000000⟩,⟨0,1258757120545452726708874798461750899718404251739750400000000000⟩,⟨0,0⟩,false⟩

def tree272_3_1 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                (.endLeaf272 (.allKilled272 1))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                        (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2))))))

theorem tile272_3_1 : Covered272 3 box272_3_1 :=
  .byTree272 _ tree272_3_1 (by decide +kernel)

def box272_3_2 : CertBox272 := ⟨⟨340457881239340811938628667574021955506962936574771200000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨629378560272726363354437399230875449859202125869875200000000000,1258757120545452726708874798461750899718404251739750400000000000⟩,⟨0,1258757120545452726708874798461750899718404251739750400000000000⟩,⟨0,0⟩,false⟩

def tree272_3_2 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
            (.splitNode272 1
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
    (.splitNode272 3
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 1))))
            (.endLeaf272 (.allKilled272 1)))))

theorem tile272_3_2 : Covered272 3 box272_3_2 :=
  .byTree272 _ tree272_3_2 (by decide +kernel)

def box272_3_3 : CertBox272 := ⟨⟨340457881239340811938628667574021955506962936574771200000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,629378560272726363354437399230875449859202125869875200000000000⟩,⟨0,1258757120545452726708874798461750899718404251739750400000000000⟩,⟨0,0⟩,false⟩

def tree272_3_3 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 (.allKilled272 2))))))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 (.allKilled272 2)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 (.allKilled272 1))))
                            (.endLeaf272 (.allKilled272 2)))))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 2
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                        (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 (.allKilled272 1)))))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 (.allKilled272 1))))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))))
            (.endLeaf272 (.allKilled272 2))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 3
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 (.allKilled272 2)))
                        (.endLeaf272 (.allKilled272 2)))
                    (.endLeaf272 (.allKilled272 2))))
            (.endLeaf272 (.allKilled272 2)))
        (.endLeaf272 (.allKilled272 2))))

theorem tile272_3_3 : Covered272 3 box272_3_3 :=
  .byTree272 _ tree272_3_3 (by decide +kernel)

def box272_3_4 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩

def tree272_3_4 : CertTree272 :=
  (.splitNode272 2
    (.endLeaf272 .shortestDirect272)
    (.splitNode272 3
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272)))))

theorem tile272_3_4 : Covered272 3 box272_3_4 :=
  .byTree272 _ tree272_3_4 (by decide +kernel)

def box272_3_5 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨341141139601919764256166053088075325257120258981888000000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨0,825961752020442073000193745702802117975894601288908800000000000⟩,⟨0,0⟩,false⟩

def tree272_3_5 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 0))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestSurplus272))))

theorem tile272_3_5 : Covered272 3 box272_3_5 :=
  .byTree272 _ tree272_3_5 (by decide +kernel)

def box272_3_6 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨227427426401279842837444035392050216838080172654592000000000000,341141139601919764256166053088075325257120258981888000000000000⟩,⟨0,825961752020442073000193745702802117975894601288908800000000000⟩,⟨0,0⟩,false⟩

def tree272_3_6 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 0))
                (.splitNode272 2
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 0
        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestSurplus272)))
                        (.endLeaf272 .shortestSurplus272))))
            (.endLeaf272 .shortestSurplus272))))

theorem tile272_3_6 : Covered272 3 box272_3_6 :=
  .byTree272 _ tree272_3_6 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_45 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_45 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_45 : Covered272 1 box272_1_45 :=
  .byTree272 _ tree272_1_45 (by decide +kernel)

def box272_1_46 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_46 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_46 : Covered272 1 box272_1_46 :=
  .byTree272 _ tree272_1_46 (by decide +kernel)

def box272_1_47 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨0,549437331850988942202563294086631189090795404237209600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_47 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 1
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_1_47 : Covered272 1 box272_1_47 :=
  .byTree272 _ tree272_1_47 (by decide +kernel)

def box272_1_48 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,318398396961791779972421649548870303573312241716428800000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_48 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 2
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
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
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_1_48 : Covered272 1 box272_1_48 :=
  .byTree272 _ tree272_1_48 (by decide +kernel)

def box272_1_49 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,945629573809270007471741551449863734217734211449651200000000000⟩,⟨762516332638110786371722233683560641175571806342348800000000000,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_49 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_49 : Covered272 1 box272_1_49 :=
  .byTree272 _ tree272_1_49 (by decide +kernel)

def box272_1_50 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,945629573809270007471741551449863734217734211449651200000000000⟩,⟨653585427975523531175761914585909121007632976864870400000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_50 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 0
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_50 : Covered272 1 box272_1_50 :=
  .byTree272 _ tree272_1_50 (by decide +kernel)

def box272_1_51 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,945629573809270007471741551449863734217734211449651200000000000⟩,⟨653585427975523531175761914585909121007632976864870400000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_51 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_51 : Covered272 1 box272_1_51 :=
  .byTree272 _ tree272_1_51 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_1_0 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_0 : CertTree272 :=
  (.splitNode272 1
    (.endLeaf272 .shortestSurplus272)
    (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))

theorem tile272_1_0 : Covered272 1 box272_1_0 :=
  .byTree272 _ tree272_1_0 (by decide +kernel)

def box272_1_1 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨281892878732573470435424194940875976922049587393331200000000000,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_1 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 3
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 0))))))
    (.splitNode272 3
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))

theorem tile272_1_1 : Covered272 1 box272_1_1 :=
  .byTree272 _ tree272_1_1 (by decide +kernel)

def box272_1_2 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨140946439366286735217712097470437988461024793696665600000000000,281892878732573470435424194940875976922049587393331200000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_2 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 4))
    (.splitNode272 3
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 2
            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))))

theorem tile272_1_2 : Covered272 1 box272_1_2 :=
  .byTree272 _ tree272_1_2 (by decide +kernel)

def box272_1_3 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨776571933239734948332491307115515676035951010145894400000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩

def tree272_1_3 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 1))
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 1
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))))))
        (.splitNode272 1
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))))))

theorem tile272_1_3 : Covered272 1 box272_1_3 :=
  .byTree272 _ tree272_1_3 (by decide +kernel)

def box272_1_4 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨822643068545058590315012158920257179189416178168627200000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,776571933239734948332491307115515676035951010145894400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_4 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 1))
    (.splitNode272 3
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 2
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))))
        (.splitNode272 1
            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))

theorem tile272_1_4 : Covered272 1 box272_1_4 :=
  .byTree272 _ tree272_1_4 (by decide +kernel)

def box272_1_5 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨693214413005102765592930274401004566516757676477644800000000000,822643068545058590315012158920257179189416178168627200000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,776571933239734948332491307115515676035951010145894400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_5 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 0
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_1_5 : Covered272 1 box272_1_5 :=
  .byTree272 _ tree272_1_5 (by decide +kernel)

def box272_1_6 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,693214413005102765592930274401004566516757676477644800000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,776571933239734948332491307115515676035951010145894400000000000⟩,⟨0,0⟩,false⟩

def tree272_1_6 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_1_6 : Covered272 1 box272_1_6 :=
  .byTree272 _ tree272_1_6 (by decide +kernel)

def box272_1_7 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,281892878732573470435424194940875976922049587393331200000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,517714622159823298888327538077010450690634006763929600000000000⟩,⟨0,0⟩,false⟩

def tree272_1_7 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 (.allKilled272 1)))))))
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))

theorem tile272_1_7 : Covered272 1 box272_1_7 :=
  .byTree272 _ tree272_1_7 (by decide +kernel)

def box272_1_8 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,281892878732573470435424194940875976922049587393331200000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_1_8 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                (.endLeaf272 (.allKilled272 1)))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 (.allKilled272 1))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))

theorem tile272_1_8 : Covered272 1 box272_1_8 :=
  .byTree272 _ tree272_1_8 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_3_15 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,272912911681535811404932842470460260205696207185510400000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩

def tree272_3_15 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 2
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
        (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0
                                        (.splitNode272 2
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0
                                        (.splitNode272 2
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 2
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0
                                        (.splitNode272 2
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 2))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3))))))
            (.endLeaf272 (.allKilled272 2)))))

theorem tile272_3_15 : Covered272 3 box272_3_15 :=
  .byTree272 _ tree272_3_15 (by decide +kernel)

def box272_3_16 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,272912911681535811404932842470460260205696207185510400000000000⟩,⟨0,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,0⟩,false⟩

def tree272_3_16 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 2))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestSurplus272)))))))
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 2))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 (.allKilled272 3)))))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                (.endLeaf272 .shortestSurplus272)))))

theorem tile272_3_16 : Covered272 3 box272_3_16 :=
  .byTree272 _ tree272_3_16 (by decide +kernel)

def box272_3_17 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩

def tree272_3_17 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
    (.splitNode272 0
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_3_17 : Covered272 3 box272_3_17 :=
  .byTree272 _ tree272_3_17 (by decide +kernel)

def box272_3_18 : CertBox272 := ⟨⟨242068677027971678213245153550336711484308509949952000000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩

def tree272_3_18 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_3_18 : Covered272 3 box272_3_18 :=
  .byTree272 _ tree272_3_18 (by decide +kernel)

def box272_3_19 : CertBox272 := ⟨⟨242068677027971678213245153550336711484308509949952000000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩

def tree272_3_19 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 (.allKilled272 3)))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_3_19 : Covered272 3 box272_3_19 :=
  .byTree272 _ tree272_3_19 (by decide +kernel)

def box272_3_20 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,242068677027971678213245153550336711484308509949952000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩

def tree272_3_20 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_3_20 : Covered272 3 box272_3_20 :=
  .byTree272 _ tree272_3_20 (by decide +kernel)

def box272_3_21 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,549437331850988942202563294086631189090795404237209600000000000⟩,⟨0,0⟩,false⟩

def tree272_3_21 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
        (.endLeaf272 (.allKilled272 3)))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_3_21 : Covered272 3 box272_3_21 :=
  .byTree272 _ tree272_3_21 (by decide +kernel)

def box272_3_22 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,318398396961791779972421649548870303573312241716428800000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩

def tree272_3_22 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.combined272 2 0 2))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.combined272 5 0 2))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.combined272 5 0 2))))
            (.endLeaf272 (.allKilled272 2)))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 (.allKilled272 2)))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 2))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 2))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 (.allKilled272 2)))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 2)))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 (.allKilled272 2)))))

theorem tile272_3_22 : Covered272 3 box272_3_22 :=
  .byTree272 _ tree272_3_22 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_3_23 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩

def tree272_3_23 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 2))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 2)))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 (.allKilled272 2))))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_3_23 : Covered272 3 box272_3_23 :=
  .byTree272 _ tree272_3_23 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

theorem rootChecked272_4 : Covered272 4 (rootBox272 4) := tile272_4_0

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

theorem rootChecked272_2 : Covered272 2 (rootBox272 2) := tile272_2_0

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

theorem rootChecked272_0 : Covered272 0 (rootBox272 0) := tile272_0_0

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

theorem junction272_1_0 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,822643068545058590315012158920257179189416178168627200000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,776571933239734948332491307115515676035951010145894400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_5 tile272_1_6

theorem junction272_1_1 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,776571933239734948332491307115515676035951010145894400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_4 junction272_1_0

theorem junction272_1_2 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_1_3 junction272_1_1

theorem junction272_1_3 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,281892878732573470435424194940875976922049587393331200000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_2 junction272_1_2

theorem junction272_1_4 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,281892878732573470435424194940875976922049587393331200000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_3 tile272_1_7

theorem junction272_1_5 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,281892878732573470435424194940875976922049587393331200000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_4 tile272_1_8

theorem junction272_1_6 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_1 junction272_1_5

theorem junction272_1_7 : Covered272 1 ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_0 junction272_1_6

theorem junction272_1_8 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_10 tile272_1_11

theorem junction272_1_9 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨227427426401279842837444035392050216838080172654592000000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_1_13 tile272_1_14

theorem junction272_1_10 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,454854852802559685674888070784100433676160345309184000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_9 tile272_1_15

theorem junction272_1_11 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_12 junction272_1_10

theorem junction272_1_12 : Covered272 1 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_1_18 tile272_1_19

theorem junction272_1_13 : Covered272 1 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_17 junction272_1_12

theorem junction272_1_14 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_20 tile272_1_21

theorem junction272_1_15 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_13 junction272_1_14

theorem junction272_1_16 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_15 tile272_1_22

theorem junction272_1_17 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨136456455840767905702466421235230130102848103592755200000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_1_23 tile272_1_24

theorem junction272_1_18 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨136456455840767905702466421235230130102848103592755200000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_17 tile272_1_25

theorem junction272_1_19 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,272912911681535811404932842470460260205696207185510400000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_18 tile272_1_26

theorem junction272_1_20 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_16 junction272_1_19

theorem junction272_1_21 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_16 junction272_1_20

theorem junction272_1_22 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_1_11 junction272_1_21

theorem junction272_1_23 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_8 junction272_1_22

theorem junction272_1_24 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,770422607976524377474654837489035348284535108481843200000000000⟩,⟨646850452687245286902893400233097333470367941709004800000000000,862467270249660382537191200310796444627157255612006400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_28 tile272_1_29

theorem junction272_1_25 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,986039425538939473108952637566734459441324422384844800000000000⟩,⟨646850452687245286902893400233097333470367941709004800000000000,862467270249660382537191200310796444627157255612006400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_27 junction272_1_24

theorem junction272_1_26 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,986039425538939473108952637566734459441324422384844800000000000⟩,⟨431233635124830191268595600155398222313578627806003200000000000,646850452687245286902893400233097333470367941709004800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_30 tile272_1_31

theorem junction272_1_27 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨431233635124830191268595600155398222313578627806003200000000000,862467270249660382537191200310796444627157255612006400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_25 junction272_1_26

theorem junction272_1_28 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_27 tile272_1_32

theorem junction272_1_29 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨416104342810581961380267778058502177845809345934131200000000000,554805790414109281840357037411336237127745794578841600000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,832208685621163922760535556117004355691618691868262400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_1_34 tile272_1_35

theorem junction272_1_30 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨277402895207054640920178518705668118563872897289420800000000000,554805790414109281840357037411336237127745794578841600000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,832208685621163922760535556117004355691618691868262400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_29 tile272_1_36

theorem junction272_1_31 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨277402895207054640920178518705668118563872897289420800000000000,554805790414109281840357037411336237127745794578841600000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_1_33 junction272_1_30

theorem junction272_1_32 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,554805790414109281840357037411336237127745794578841600000000000⟩,⟨554805790414109281840357037411336237127745794578841600000000000,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_31 tile272_1_37

theorem junction272_1_33 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,554805790414109281840357037411336237127745794578841600000000000⟩,⟨0,1109611580828218563680714074822672474255491589157683200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_32 tile272_1_38

theorem junction272_1_34 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_28 junction272_1_33

theorem junction272_1_35 : Covered272 1 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨469837732610540997209457881699413613197467343808102400000000000,939675465221081994418915763398827226394934687616204800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_40 tile272_1_41

theorem junction272_1_36 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨469837732610540997209457881699413613197467343808102400000000000,939675465221081994418915763398827226394934687616204800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_35 tile272_1_42

theorem junction272_1_37 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨477597595442687669958632474323305455359968362574643200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_36 tile272_1_43

theorem junction272_1_38 : Covered272 1 ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_44 tile272_1_45

theorem junction272_1_39 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_38 tile272_1_46

theorem junction272_1_40 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,477597595442687669958632474323305455359968362574643200000000000⟩,⟨0,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_39 tile272_1_47

theorem junction272_1_41 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_37 junction272_1_40

theorem junction272_1_42 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_41 tile272_1_48

theorem junction272_1_43 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_39 junction272_1_42

theorem junction272_1_44 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_34 junction272_1_43

theorem junction272_1_45 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,945629573809270007471741551449863734217734211449651200000000000⟩,⟨653585427975523531175761914585909121007632976864870400000000000,762516332638110786371722233683560641175571806342348800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_50 tile272_1_51

theorem junction272_1_46 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1163491383134444517863662189645166774553611870404608000000000000⟩,⟨653585427975523531175761914585909121007632976864870400000000000,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_1_49 junction272_1_45

theorem junction272_1_47 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨435723618650349020783841276390606080671755317909913600000000000,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_46 tile272_1_52

theorem junction272_1_48 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_47 tile272_1_53

theorem junction272_1_49 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_48 tile272_1_54

theorem junction272_1_50 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨772081949714216118817245630880307817677774320041984000000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_1_56 tile272_1_57

theorem junction272_1_51 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,772081949714216118817245630880307817677774320041984000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_1_58 tile272_1_59

theorem junction272_1_52 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_50 junction272_1_51

theorem junction272_1_53 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_52 tile272_1_60

theorem junction272_1_54 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_1_61 tile272_1_62

theorem junction272_1_55 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,926498339657059342580694757056369381213329184050380800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_1_53 junction272_1_54

theorem junction272_1_56 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_1_55 junction272_1_55

theorem junction272_1_57 : Covered272 1 ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_56 tile272_1_63

theorem junction272_1_58 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨617665559771372895053796504704246254142219456033587200000000000,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_1_64 tile272_1_65

theorem junction272_1_59 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1235331119542745790107593009408492508284438912067174400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_1_58 tile272_1_66

theorem junction272_1_60 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_57 junction272_1_59

theorem junction272_1_61 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_60 tile272_1_67

theorem junction272_1_62 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_1_49 junction272_1_61

theorem junction272_1_63 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_1_44 junction272_1_62

theorem junction272_1_64 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_1_23 junction272_1_63

theorem junction272_1_65 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_1_9 junction272_1_64

theorem junction272_1_66 : Covered272 1 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_1_7 junction272_1_65

theorem rootChecked272_1 : Covered272 1 (rootBox272 1) := junction272_1_66

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

theorem junction272_3_0 : Covered272 3 ⟨⟨340457881239340811938628667574021955506962936574771200000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1258757120545452726708874798461750899718404251739750400000000000⟩,⟨0,1258757120545452726708874798461750899718404251739750400000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_3_2 tile272_3_3

theorem junction272_3_1 : Covered272 3 ⟨⟨340457881239340811938628667574021955506962936574771200000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_3_1 junction272_3_0

theorem junction272_3_2 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨227427426401279842837444035392050216838080172654592000000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_3_5 tile272_3_6

theorem junction272_3_3 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨113713713200639921418722017696025108419040086327296000000000000,227427426401279842837444035392050216838080172654592000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_3_7 tile272_3_8

theorem junction272_3_4 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,227427426401279842837444035392050216838080172654592000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_3_3 tile272_3_9

theorem junction272_3_5 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,454854852802559685674888070784100433676160345309184000000000000⟩,⟨0,909709705605119371349776141568200867352320690618368000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_3_2 junction272_3_4

theorem junction272_3_6 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_3_4 junction272_3_5

theorem junction272_3_7 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,242068677027971678213245153550336711484308509949952000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_3_12 tile272_3_13

theorem junction272_3_8 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨481209103930604989351330083469016124039371352440832000000000000,962418207861209978702660166938032248078742704881664000000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) tile272_3_11 junction272_3_7

theorem junction272_3_9 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_3_8 tile272_3_14

theorem junction272_3_10 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,272912911681535811404932842470460260205696207185510400000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) tile272_3_15 tile272_3_16

theorem junction272_3_11 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_3_9 junction272_3_10

theorem junction272_3_12 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,1091651646726143245619731369881841040822784828742041600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_3_10 junction272_3_11

theorem junction272_3_13 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_3_6 junction272_3_12

theorem junction272_3_14 : Covered272 3 ⟨⟨242068677027971678213245153550336711484308509949952000000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_3_18 tile272_3_19

theorem junction272_3_15 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨549437331850988942202563294086631189090795404237209600000000000,1098874663701977884405126588173262378181590808474419200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_3_14 tile272_3_20

theorem junction272_3_16 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 3 (by decide) junction272_3_15 tile272_3_21

theorem junction272_3_17 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,636796793923583559944843299097740607146624483432857600000000000⟩,⟨0,1273593587847167119889686598195481214293248966865715200000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) junction272_3_16 tile272_3_22

theorem junction272_3_18 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 2 (by decide) tile272_3_17 junction272_3_17

theorem junction272_3_19 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_3_18 tile272_3_23

theorem junction272_3_20 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,340457881239340811938628667574021955506962936574771200000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) junction272_3_13 junction272_3_19

theorem junction272_3_21 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨0,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 0 (by decide) junction272_3_1 junction272_3_20

theorem junction272_3_22 : Covered272 3 ⟨⟨143679472816602544487861639526651467461654083325132800000000000,537236289662079079389395695621392443552271789824409600000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,1599215001784793538647503466035772855225367188314521600000000000⟩,⟨0,0⟩,false⟩ :=
  .bySplit272 _ 1 (by decide) tile272_3_0 junction272_3_21

theorem rootChecked272_3 : Covered272 3 (rootBox272 3) := junction272_3_22

end OpenProofs.Lib.Erdos272CertData

end
