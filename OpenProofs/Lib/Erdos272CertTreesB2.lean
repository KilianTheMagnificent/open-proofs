import OpenProofs.Lib.Erdos272CertDefs

/-! Hard branch 5 certificate tiles (part 2) for Erdős 272. -/

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_156 : CertBox272 := ⟨⟨369154732467656809275198859164263485013570477673676800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨778231274977426689675082100506788145429190221706035200000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_156 : CertTree272 :=
  (.liftNode272
    (.splitNode272 4
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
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
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 3
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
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
                                        (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))))
        (.splitNode272 4
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_156 : Covered272 5 box272_5_156 :=
  .byTree272 _ tree272_5_156 (by decide +kernel)

def box272_5_157 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,369154732467656809275198859164263485013570477673676800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨778231274977426689675082100506788145429190221706035200000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_157 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 2
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_157 : Covered272 5 box272_5_157 :=
  .byTree272 _ tree272_5_157 (by decide +kernel)

def box272_5_158 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,778231274977426689675082100506788145429190221706035200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_158 : CertTree272 :=
  (.splitNode272 0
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
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_158 : Covered272 5 box272_5_158 :=
  .byTree272 _ tree272_5_158 (by decide +kernel)

def box272_5_159 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_159 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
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

theorem tile272_5_159 : Covered272 5 box272_5_159 :=
  .byTree272 _ tree272_5_159 (by decide +kernel)

def box272_5_160 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,667055378552080019721498943291532696082163047176601600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_160 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 1
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_160 : Covered272 5 box272_5_160 :=
  .byTree272 _ tree272_5_160 (by decide +kernel)

def box272_5_161 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,444703585701386679814332628861021797388108698117734400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_161 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_161 : Covered272 5 box272_5_161 :=
  .byTree272 _ tree272_5_161 (by decide +kernel)

def box272_5_162 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨790627533841359110293260380547470710896330213949440000000000000,1045580511420819603637210518077099537669319660719308800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_162 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 3))
        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3))))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
            (.liftNode272
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 4
                                                    (.splitNode272 3
                                                        (.endLeaf272 (.allKilled272 4))
                                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))))))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.liftNode272
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 (.combined272 2 0 1))
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 (.allKilled272 1))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 2))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 2)))))))))))

theorem tile272_5_162 : Covered272 5 box272_5_162 :=
  .byTree272 _ tree272_5_162 (by decide +kernel)

def box272_5_163 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_163 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))

theorem tile272_5_163 : Covered272 5 box272_5_163 :=
  .byTree272 _ tree272_5_163 (by decide +kernel)

def box272_5_164 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_164 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 4
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 0
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.endLeaf272 (.allKilled272 4))))))
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 0
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_164 : Covered272 5 box272_5_164 :=
  .byTree272 _ tree272_5_164 (by decide +kernel)

def box272_5_165 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_165 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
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
                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 0
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.combined272 2 0 1)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.combined272 2 0 1)))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                    (.endLeaf272 (.allKilled272 1))))))
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
        (.splitNode272 0
            (.splitNode272 4
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 4
                            (.endLeaf272 (.combined272 2 0 1))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_165 : Covered272 5 box272_5_165 :=
  .byTree272 _ tree272_5_165 (by decide +kernel)

def box272_5_166 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨663151045051628863621285311782656297509835490564505600000000000,790627533841359110293260380547470710896330213949440000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_166 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
    (.splitNode272 3
        (.liftNode272
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                            (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 1))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 3)))))))
        (.splitNode272 2
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_166 : Covered272 5 box272_5_166 :=
  .byTree272 _ tree272_5_166 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_176 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨276719636844475688602641133191614748813715574882304000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_176 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 4
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 4
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_176 : Covered272 5 box272_5_176 :=
  .byTree272 _ tree272_5_176 (by decide +kernel)

def box272_5_177 : CertBox272 := ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_177 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 3
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
        (.splitNode272 3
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
                        (.endLeaf272 (.allKilled272 4)))))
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
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))))))

theorem tile272_5_177 : Covered272 5 box272_5_177 :=
  .byTree272 _ tree272_5_177 (by decide +kernel)

def box272_5_178 : CertBox272 := ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨266470761405791403839580350480814202561355738775552000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_178 : CertTree272 :=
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
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_178 : Covered272 5 box272_5_178 :=
  .byTree272 _ tree272_5_178 (by decide +kernel)

def box272_5_179 : CertBox272 := ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,266470761405791403839580350480814202561355738775552000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_179 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 2
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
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
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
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
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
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
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_179 : Covered272 5 box272_5_179 :=
  .byTree272 _ tree272_5_179 (by decide +kernel)

def box272_5_180 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_180 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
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
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 4
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272))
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
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_180 : Covered272 5 box272_5_180 :=
  .byTree272 _ tree272_5_180 (by decide +kernel)

def box272_5_181 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_181 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_181 : Covered272 5 box272_5_181 :=
  .byTree272 _ tree272_5_181 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_116 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,754122015612140800756262925939476384245067559626342400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_116 : CertTree272 :=
  (.splitNode272 3
    (.liftNode272
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
    (.liftNode272
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                    (.endLeaf272 (.allKilled272 3)))))))

theorem tile272_5_116 : Covered272 5 box272_5_116 :=
  .byTree272 _ tree272_5_116 (by decide +kernel)

def box272_5_117 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨227427426401279842837444035392050216838080172654592000000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,754122015612140800756262925939476384245067559626342400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_117 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.liftNode272
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_117 : Covered272 5 box272_5_117 :=
  .byTree272 _ tree272_5_117 (by decide +kernel)

def box272_5_118 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,227427426401279842837444035392050216838080172654592000000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,754122015612140800756262925939476384245067559626342400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_118 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.endLeaf272 (.allKilled272 3))))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_118 : Covered272 5 box272_5_118 :=
  .byTree272 _ tree272_5_118 (by decide +kernel)

def box272_5_119 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,1045580511420819603637210518077099537669319660719308800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_119 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                        (.endLeaf272 (.allKilled272 3))))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.combined272 5 1 2)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.endLeaf272 (.combined272 5 1 2))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 0
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 1
                                    (.liftNode272
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_119 : Covered272 5 box272_5_119 :=
  .byTree272 _ tree272_5_119 (by decide +kernel)

def box272_5_120 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,1089309046625872551959603190976515201679388294774784000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_120 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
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
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0
                                            (.liftNode272
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0
                                                (.liftNode272
                                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 2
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
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_120 : Covered272 5 box272_5_120 :=
  .byTree272 _ tree272_5_120 (by decide +kernel)

def box272_5_121 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,544654523312936275979801595488257600839694147387392000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_121 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.liftNode272
                                                (.splitNode272 4
                                                    (.splitNode272 4
                                                        (.endLeaf272 .shortestDirect272)
                                                        (.splitNode272 2
                                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                                            (.endLeaf272 (.allKilled272 3))))
                                                    (.endLeaf272 (.allKilled272 3))))
                                            (.splitNode272 1
                                                (.splitNode272 2
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.liftNode272
                                            (.splitNode272 4
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 2
                                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                        (.endLeaf272 (.allKilled272 3))))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                        (.splitNode272 1
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.splitNode272 3
                                                    (.liftNode272
                                                        (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.liftNode272
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                            (.splitNode272 2
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 2
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 1
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272)))))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.liftNode272
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.liftNode272
                                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))
                                    (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_121 : Covered272 5 box272_5_121 :=
  .byTree272 _ tree272_5_121 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_97 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_97 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 1))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 1))))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 1)))))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 4
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 1))))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 1))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 3
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_97 : Covered272 5 box272_5_97 :=
  .byTree272 _ tree272_5_97 (by decide +kernel)

def box272_5_98 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨450950519302108529574674439275224035103832788697088000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,318398396961791779972421649548870303573312241716428800000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_98 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 3))
        (.splitNode272 4
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.endLeaf272 (.allKilled272 3))))
            (.endLeaf272 (.allKilled272 3))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 3))))))
            (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 (.allKilled272 3))))))

theorem tile272_5_98 : Covered272 5 box272_5_98 :=
  .byTree272 _ tree272_5_98 (by decide +kernel)

def box272_5_99 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,450950519302108529574674439275224035103832788697088000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,318398396961791779972421649548870303573312241716428800000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_99 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 3
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3))))))))
        (.endLeaf272 (.allKilled272 3)))
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 3
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 3
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_99 : Covered272 5 box272_5_99 :=
  .byTree272 _ tree272_5_99 (by decide +kernel)

def box272_5_100 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨637577660623673791164886025399515886861089994755276800000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_100 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 1))))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3)))))))
                (.endLeaf272 (.allKilled272 3))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 4
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.allKilled272 3)))))))

theorem tile272_5_100 : Covered272 5 box272_5_100 :=
  .byTree272 _ tree272_5_100 (by decide +kernel)

def box272_5_101 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,318398396961791779972421649548870303573312241716428800000000000⟩,⟨637577660623673791164886025399515886861089994755276800000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_101 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 1))))
            (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3)))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                (.endLeaf272 (.allKilled272 3))))))

theorem tile272_5_101 : Covered272 5 box272_5_101 :=
  .byTree272 _ tree272_5_101 (by decide +kernel)

def box272_5_102 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨450950519302108529574674439275224035103832788697088000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,637577660623673791164886025399515886861089994755276800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_102 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                (.endLeaf272 (.allKilled272 3))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))
                    (.splitNode272 0
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3)))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3)))))))

theorem tile272_5_102 : Covered272 5 box272_5_102 :=
  .byTree272 _ tree272_5_102 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_151 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨757733524100058120148960535085187052924470549492531200000000000,848411669648036220576422126878841409766778051808460800000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_151 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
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
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 3
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))))

theorem tile272_5_151 : Covered272 5 box272_5_151 :=
  .byTree272 _ tree272_5_151 (by decide +kernel)

def box272_5_152 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨568568566003199607093610088480125542095200431636480000000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,757733524100058120148960535085187052924470549492531200000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_152 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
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
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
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
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_152 : Covered272 5 box272_5_152 :=
  .byTree272 _ tree272_5_152 (by decide +kernel)

def box272_5_153 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,568568566003199607093610088480125542095200431636480000000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,757733524100058120148960535085187052924470549492531200000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_153 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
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
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_153 : Covered272 5 box272_5_153 :=
  .byTree272 _ tree272_5_153 (by decide +kernel)

def box272_5_154 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,848411669648036220576422126878841409766778051808460800000000000⟩,⟨0,174230882457632840972033306083609286290117213814784000000000000⟩,true⟩

def tree272_5_154 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 4
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 4
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_154 : Covered272 5 box272_5_154 :=
  .byTree272 _ tree272_5_154 (by decide +kernel)

def box272_5_155 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨591311308643327591377354492019330563779008448901939200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_155 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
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
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 0
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_155 : Covered272 5 box272_5_155 :=
  .byTree272 _ tree272_5_155 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_167 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,663151045051628863621285311782656297509835490564505600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_167 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 0
                    (.splitNode272 4
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 0
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 (.combined272 2 0 1))
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_167 : Covered272 5 box272_5_167 :=
  .byTree272 _ tree272_5_167 (by decide +kernel)

def box272_5_168 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨535674556261898616949310243017841884123340767179571200000000000,663151045051628863621285311782656297509835490564505600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_168 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 (.combined272 2 0 1))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 4
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))))
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 (.combined272 2 0 1))
                            (.splitNode272 4
                                (.endLeaf272 (.combined272 2 0 1))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.combined272 5 0 2)))
                    (.endLeaf272 (.allKilled272 3))))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 (.combined272 2 0 1))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.combined272 5 0 2)))
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 1)))))
                (.splitNode272 0
                    (.splitNode272 4
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 1)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.combined272 5 0 2))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 4 (.endLeaf272 (.combined272 5 0 2)) (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 4 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_168 : Covered272 5 box272_5_168 :=
  .byTree272 _ tree272_5_168 (by decide +kernel)

def box272_5_169 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_169 : CertTree272 :=
  (.splitNode272 1
    (.endLeaf272 (.allKilled272 4))
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 2
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))

theorem tile272_5_169 : Covered272 5 box272_5_169 :=
  .byTree272 _ tree272_5_169 (by decide +kernel)

def box272_5_170 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨286968512283159973365701915902415295066075410989056000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_170 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
    (.splitNode272 0
        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
        (.splitNode272 4
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_170 : Covered272 5 box272_5_170 :=
  .byTree272 _ tree272_5_170 (by decide +kernel)

def box272_5_171 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨276719636844475688602641133191614748813715574882304000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_171 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_171 : Covered272 5 box272_5_171 :=
  .byTree272 _ tree272_5_171 (by decide +kernel)

def box272_5_172 : CertBox272 := ⟨⟨328159230712919670222955728321061300004131133246668800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_172 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 2
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 2
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
    (.splitNode272 3
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 2
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))))))

theorem tile272_5_172 : Covered272 5 box272_5_172 :=
  .byTree272 _ tree272_5_172 (by decide +kernel)

def box272_5_173 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,328159230712919670222955728321061300004131133246668800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,286968512283159973365701915902415295066075410989056000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_173 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 2
            (.splitNode272 4
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 2
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 4
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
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
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))))

theorem tile272_5_173 : Covered272 5 box272_5_173 :=
  .byTree272 _ tree272_5_173 (by decide +kernel)

def box272_5_174 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545532998350537786102349662577754790518467847625113600000000000⟩,⟨807708992905832918231695018398804954650263274127360000000000000,898387138453811018659156610192459311492570776443289600000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_174 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 1))))))
    (.splitNode272 2
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_174 : Covered272 5 box272_5_174 :=
  .byTree272 _ tree272_5_174 (by decide +kernel)

def box272_5_175 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨717030847357854817804233426605150597807955771811430400000000000,807708992905832918231695018398804954650263274127360000000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_175 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))))
    (.splitNode272 1
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 1
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))))))

theorem tile272_5_175 : Covered272 5 box272_5_175 :=
  .byTree272 _ tree272_5_175 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_145 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨716738022345320981096717404241984867915031205065523200000000000,807416167893299081524178996035639224757338707381452800000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_145 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 0
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 4
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272)))))))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 1
            (.splitNode272 4
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_145 : Covered272 5 box272_5_145 :=
  .byTree272 _ tree272_5_145 (by decide +kernel)

def box272_5_146 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨626059876797342880669255812448330511072723702749593600000000000,716738022345320981096717404241984867915031205065523200000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_146 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
        (.splitNode272 1
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 4
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_146 : Covered272 5 box272_5_146 :=
  .byTree272 _ tree272_5_146 (by decide +kernel)

def box272_5_147 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨626059876797342880669255812448330511072723702749593600000000000,716738022345320981096717404241984867915031205065523200000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_147 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 (.allKilled272 4)))))
    (.splitNode272 1
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_147 : Covered272 5 box272_5_147 :=
  .byTree272 _ tree272_5_147 (by decide +kernel)

def box272_5_148 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,591311308643327591377354492019330563779008448901939200000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,626059876797342880669255812448330511072723702749593600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_148 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_148 : Covered272 5 box272_5_148 :=
  .byTree272 _ tree272_5_148 (by decide +kernel)

def box272_5_149 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_149 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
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
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_149 : Covered272 5 box272_5_149 :=
  .byTree272 _ tree272_5_149 (by decide +kernel)

def box272_5_150 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨591311308643327591377354492019330563779008448901939200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,848411669648036220576422126878841409766778051808460800000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_150 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_150 : Covered272 5 box272_5_150 :=
  .byTree272 _ tree272_5_150 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_128 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_128 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 (.allKilled272 2)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_128 : Covered272 5 box272_5_128 :=
  .byTree272 _ tree272_5_128 (by decide +kernel)

def box272_5_129 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨281892878732573470435424194940875976922049587393331200000000000,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_129 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.liftNode272
                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
        (.splitNode272 1
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 4
                                (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 .shortestSurplus272)))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272))))
                (.endLeaf272 .shortestSurplus272))
            (.endLeaf272 .shortestSurplus272))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_129 : Covered272 5 box272_5_129 :=
  .byTree272 _ tree272_5_129 (by decide +kernel)

def box272_5_130 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨281892878732573470435424194940875976922049587393331200000000000,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_130 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 4
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272))))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 3))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                            (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestSurplus272)))))
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 .shortestSurplus272)))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272)))))))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestSurplus272))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                (.endLeaf272 .shortestSurplus272)))))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))))
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestSurplus272)))))
    (.splitNode272 1
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.liftNode272
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_130 : Covered272 5 box272_5_130 :=
  .byTree272 _ tree272_5_130 (by decide +kernel)

def box272_5_131 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,281892878732573470435424194940875976922049587393331200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_131 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.endLeaf272 .shortestSurplus272)
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1
        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
        (.splitNode272 1
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestSurplus272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_131 : Covered272 5 box272_5_131 :=
  .byTree272 _ tree272_5_131 (by decide +kernel)

def box272_5_132 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_132 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 3
                                    (.liftNode272
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3
                                            (.liftNode272
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                            (.endLeaf272 .shortestSurplus272)))))))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestSurplus272)))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestSurplus272))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestSurplus272)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestSurplus272)))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_132 : Covered272 5 box272_5_132 :=
  .byTree272 _ tree272_5_132 (by decide +kernel)

def box272_5_133 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_133 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                                (.endLeaf272 (.allKilled272 0)))
                                            (.splitNode272 3
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 0))
                                                    (.splitNode272 4
                                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestSurplus272)))
                                                (.endLeaf272 .shortestSurplus272)))
                                        (.splitNode272 3
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0
                                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                        (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 4
                                                    (.splitNode272 0
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 3))))
                                            (.splitNode272 1
                                                (.splitNode272 3
                                                    (.splitNode272 4
                                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestSurplus272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 1
                                                    (.endLeaf272 .shortestSurplus272)
                                                    (.splitNode272 1
                                                        (.endLeaf272 .shortestSurplus272)
                                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272))))))
                                        (.splitNode272 1
                                            (.endLeaf272 .shortestSurplus272)
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                                (.endLeaf272 .shortestSurplus272)))))))
                        (.splitNode272 1
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.liftNode272
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.endLeaf272 .shortestSurplus272)
                                                (.splitNode272 3
                                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestSurplus272)))
                                            (.endLeaf272 .shortestSurplus272))))))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestSurplus272))))))
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.splitNode272 3
                                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestSurplus272))))))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestSurplus272)))
                                (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestDirect272)))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestSurplus272))))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.liftNode272
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestSurplus272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_133 : Covered272 5 box272_5_133 :=
  .byTree272 _ tree272_5_133 (by decide +kernel)

def box272_5_134 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨573937024566319946731403831804830590132150821978112000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_134 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestSurplus272)))
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                (.endLeaf272 .shortestSurplus272))))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 .shortestSurplus272)
                        (.liftNode272
                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                    (.splitNode272 0
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))))
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                        (.endLeaf272 .shortestSurplus272)))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))))
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272)))
            (.splitNode272 3
                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272)))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.liftNode272
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_134 : Covered272 5 box272_5_134 :=
  .byTree272 _ tree272_5_134 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_108 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨771496299689148445402213586153976357891925186550169600000000000,998338076065360614824625576819695114944156225712947200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_108 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 0
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0
                                                (.splitNode272 1
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3))))))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.splitNode272 2
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3))))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.splitNode272 2
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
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
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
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
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_108 : Covered272 5 box272_5_108 :=
  .byTree272 _ tree272_5_108 (by decide +kernel)

def box272_5_109 : CertBox272 := ⟨⟨287163728958182531170712597477859114994691788819660800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_109 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 4
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 0
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 1))))
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 1
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                    (.endLeaf272 (.allKilled272 3)))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3))))
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 4
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_109 : Covered272 5 box272_5_109 :=
  .byTree272 _ tree272_5_109 (by decide +kernel)

def box272_5_110 : CertBox272 := ⟨⟨287163728958182531170712597477859114994691788819660800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,318398396961791779972421649548870303573312241716428800000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_110 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 1
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 3))))
            (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 1
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 4
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_110 : Covered272 5 box272_5_110 :=
  .byTree272 _ tree272_5_110 (by decide +kernel)

def box272_5_111 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,287163728958182531170712597477859114994691788819660800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_111 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.liftNode272
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 1)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 2
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 (.allKilled272 3))))
                        (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.liftNode272
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 1))))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 4
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 (.allKilled272 3))))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_111 : Covered272 5 box272_5_111 :=
  .byTree272 _ tree272_5_111 (by decide +kernel)

def box272_5_112 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,287163728958182531170712597477859114994691788819660800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨658075411501042360691007590821116979365809666968780800000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_112 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_112 : Covered272 5 box272_5_112 :=
  .byTree272 _ tree272_5_112 (by decide +kernel)

def box272_5_113 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,658075411501042360691007590821116979365809666968780800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_113 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_113 : Covered272 5 box272_5_113 :=
  .byTree272 _ tree272_5_113 (by decide +kernel)

def box272_5_114 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,771496299689148445402213586153976357891925186550169600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_114 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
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
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_114 : Covered272 5 box272_5_114 :=
  .byTree272 _ tree272_5_114 (by decide +kernel)

def box272_5_115 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨754122015612140800756262925939476384245067559626342400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_115 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 3))
            (.liftNode272
                (.splitNode272 4 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 2
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                    (.endLeaf272 (.allKilled272 3))))))
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 (.allKilled272 3)))))
                            (.endLeaf272 (.allKilled272 3))))))
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))))
    (.splitNode272 3
        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 3))
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3)))))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.endLeaf272 (.allKilled272 3)))))))))

theorem tile272_5_115 : Covered272 5 box272_5_115 :=
  .byTree272 _ tree272_5_115 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_103 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,450950519302108529574674439275224035103832788697088000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,637577660623673791164886025399515886861089994755276800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_103 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.allKilled272 3)))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 4
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))
                (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_103 : Covered272 5 box272_5_103 :=
  .byTree272 _ tree272_5_103 (by decide +kernel)

def box272_5_104 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨318398396961791779972421649548870303573312241716428800000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_104 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.liftNode272
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 2
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4))))
                                                (.splitNode272 3
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 1)))
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 (.allKilled272 1)))))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 2
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1
                                                (.splitNode272 2
                                                    (.splitNode272 4
                                                        (.endLeaf272 .shortestDirect272)
                                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_104 : Covered272 5 box272_5_104 :=
  .byTree272 _ tree272_5_104 (by decide +kernel)

def box272_5_105 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,318398396961791779972421649548870303573312241716428800000000000⟩,⟨544654523312936275979801595488257600839694147387392000000000000,730500797934411306349970455310774172882485842123161600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_105 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 3
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3))))
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272)))))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 2
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3)))))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 1
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_105 : Covered272 5 box272_5_105 :=
  .byTree272 _ tree272_5_105 (by decide +kernel)

def box272_5_106 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨771496299689148445402213586153976357891925186550169600000000000,998338076065360614824625576819695114944156225712947200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_106 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 0
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 1))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
        (.liftNode272
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 2
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 1))))))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 1
                                            (.splitNode272 2
                                                (.splitNode272 3
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                                (.endLeaf272 (.allKilled272 1)))
                                            (.splitNode272 2
                                                (.splitNode272 3
                                                    (.endLeaf272 (.allKilled272 3))
                                                    (.splitNode272 0
                                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272)))
                                                (.endLeaf272 .shortestDirect272)))))))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                        (.endLeaf272 (.allKilled272 3)))))))
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 3))
        (.liftNode272
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3)))))))

theorem tile272_5_106 : Covered272 5 box272_5_106 :=
  .byTree272 _ tree272_5_106 (by decide +kernel)

def box272_5_107 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨771496299689148445402213586153976357891925186550169600000000000,998338076065360614824625576819695114944156225712947200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_107 : CertTree272 :=
  (.splitNode272 2
    (.liftNode272
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 1)))))
                        (.splitNode272 0
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))))))
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.splitNode272 2
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 1))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 3))))))))
    (.splitNode272 3
        (.liftNode272
            (.splitNode272 4 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
        (.splitNode272 0
            (.liftNode272
                (.splitNode272 3
                    (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 (.allKilled272 3)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_107 : Covered272 5 box272_5_107 :=
  .byTree272 _ tree272_5_107 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_135 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_135 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 3
                                    (.liftNode272
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                    (.endLeaf272 .shortestSurplus272)))
                            (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))))
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestSurplus272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_135 : Covered272 5 box272_5_135 :=
  .byTree272 _ tree272_5_135 (by decide +kernel)

def box272_5_136 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_136 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_136 : Covered272 5 box272_5_136 :=
  .byTree272 _ tree272_5_136 (by decide +kernel)

def box272_5_137 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_137 : CertTree272 :=
  (.splitNode272 3
    (.liftNode272
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))))))
            (.splitNode272 2
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))

theorem tile272_5_137 : Covered272 5 box272_5_137 :=
  .byTree272 _ tree272_5_137 (by decide +kernel)

def box272_5_138 : CertBox272 := ⟨⟨430647985099762517853563555429066762527729494314188800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_138 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 4))
        (.liftNode272
            (.splitNode272 2
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))))))))

theorem tile272_5_138 : Covered272 5 box272_5_138 :=
  .byTree272 _ tree272_5_138 (by decide +kernel)

def box272_5_139 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨204977508773685695261215654216010925047196722135040000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_139 : CertTree272 :=
  (.liftNode272
    (.splitNode272 2
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 3
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 (.allKilled272 4))))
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
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))

theorem tile272_5_139 : Covered272 5 box272_5_139 :=
  .byTree272 _ tree272_5_139 (by decide +kernel)

def box272_5_140 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨778231274977426689675082100506788145429190221706035200000000000,889407171402773359628665257722043594776217396235468800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_140 : CertTree272 :=
  (.liftNode272
    (.splitNode272 2
        (.splitNode272 4
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
            (.endLeaf272 (.allKilled272 4)))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.endLeaf272 (.allKilled272 4)))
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
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))

theorem tile272_5_140 : Covered272 5 box272_5_140 :=
  .byTree272 _ tree272_5_140 (by decide +kernel)

def box272_5_141 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,430647985099762517853563555429066762527729494314188800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,204977508773685695261215654216010925047196722135040000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨667055378552080019721498943291532696082163047176601600000000000,778231274977426689675082100506788145429190221706035200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_141 : CertTree272 :=
  (.splitNode272 2
    (.liftNode272
        (.splitNode272 2
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 0
        (.splitNode272 1
            (.liftNode272
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_141 : Covered272 5 box272_5_141 :=
  .byTree272 _ tree272_5_141 (by decide +kernel)

def box272_5_142 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,245973010528422834313458785059213110056636066562048000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,667055378552080019721498943291532696082163047176601600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_142 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_142 : Covered272 5 box272_5_142 :=
  .byTree272 _ tree272_5_142 (by decide +kernel)

def box272_5_143 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨636796793923583559944843299097740607146624483432857600000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,807416167893299081524178996035639224757338707381452800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_143 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_143 : Covered272 5 box272_5_143 :=
  .byTree272 _ tree272_5_143 (by decide +kernel)

def box272_5_144 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨245973010528422834313458785059213110056636066562048000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨591311308643327591377354492019330563779008448901939200000000000,636796793923583559944843299097740607146624483432857600000000000⟩,⟨444703585701386679814332628861021797388108698117734400000000000,807416167893299081524178996035639224757338707381452800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_144 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.liftNode272
                    (.splitNode272 3
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 1
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_144 : Covered272 5 box272_5_144 :=
  .byTree272 _ tree272_5_144 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_122 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨804683134442983272254029453979425745756709417752985600000000000,1045580511420819603637210518077099537669319660719308800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_122 : CertTree272 :=
  (.splitNode272 1
    (.liftNode272
        (.splitNode272 2
            (.splitNode272 4
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
            (.endLeaf272 (.allKilled272 2))))
    (.splitNode272 2
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 2))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.allKilled272 3)))))
        (.endLeaf272 (.allKilled272 2))))

theorem tile272_5_122 : Covered272 5 box272_5_122 :=
  .byTree272 _ tree272_5_122 (by decide +kernel)

def box272_5_123 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,804683134442983272254029453979425745756709417752985600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_123 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 0))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 (.allKilled272 3))))))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                        (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 (.allKilled272 3))))))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 3))))))))
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272)))
                        (.endLeaf272 .shortestSurplus272))))))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3))))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 1
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 1
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 0
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_123 : Covered272 5 box272_5_123 :=
  .byTree272 _ tree272_5_123 (by decide +kernel)

def box272_5_124 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨573937024566319946731403831804830590132150821978112000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_124 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.liftNode272
                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.liftNode272
                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))))
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestSurplus272)
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                        (.endLeaf272 .shortestSurplus272))))))))))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_124 : Covered272 5 box272_5_124 :=
  .byTree272 _ tree272_5_124 (by decide +kernel)

def box272_5_125 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_125 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                        (.endLeaf272 (.allKilled272 3))))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3))))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 3
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_125 : Covered272 5 box272_5_125 :=
  .byTree272 _ tree272_5_125 (by decide +kernel)

def box272_5_126 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨90970970560511937134977614156820086735232069061836800000000000,181941941121023874269955228313640173470464138123673600000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_126 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.liftNode272
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_126 : Covered272 5 box272_5_126 :=
  .byTree272 _ tree272_5_126 (by decide +kernel)

def box272_5_127 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,90970970560511937134977614156820086735232069061836800000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_127 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                    (.endLeaf272 .shortestSurplus272)))))))
            (.splitNode272 3
                (.splitNode272 2
                    (.liftNode272
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                    (.splitNode272 0
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272)))
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272))
                                            (.endLeaf272 .shortestSurplus272))))))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestSurplus272)))))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 2)))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.splitNode272 0
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 2)))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestSurplus272)))
                                (.endLeaf272 .shortestSurplus272))))))
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_127 : Covered272 5 box272_5_127 :=
  .byTree272 _ tree272_5_127 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end
