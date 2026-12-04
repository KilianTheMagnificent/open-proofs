import OpenProofs.Lib.Erdos272CertDefs

/-! Hard branch 5 certificate tiles (part 1) for Erdős 272. -/

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_48 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨602243442444590828457952660244184479781525607415808000000000000,722692130933508994149543192293021375737830728898969600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_48 : CertTree272 :=
  (.liftNode272
    (.splitNode272 0
        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 2
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 3))
                                                    (.splitNode272 3
                                                        (.endLeaf272 (.allKilled272 3))
                                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                        (.splitNode272 2
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                        (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 (.allKilled272 3))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2
                                            (.splitNode272 4
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 0
                        (.splitNode272 4
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 2
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 3)))))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 0
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 3
                                                        (.endLeaf272 (.allKilled272 3))
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 4
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 2
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                (.endLeaf272 (.allKilled272 3))))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))))))

theorem tile272_5_48 : Covered272 5 box272_5_48 :=
  .byTree272 _ tree272_5_48 (by decide +kernel)

def box272_5_49 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨602243442444590828457952660244184479781525607415808000000000000,722692130933508994149543192293021375737830728898969600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_49 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 3))
    (.liftNode272
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))))))))

theorem tile272_5_49 : Covered272 5 box272_5_49 :=
  .byTree272 _ tree272_5_49 (by decide +kernel)

def box272_5_50 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨481794753955672662766362128195347583825220485932646400000000000,602243442444590828457952660244184479781525607415808000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_50 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.liftNode272
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 3
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3))))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.liftNode272
                            (.splitNode272 1
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 3
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3))))))))
        (.liftNode272
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.splitNode272 2
                                                (.splitNode272 0
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 4
                                                        (.endLeaf272 .shortestDirect272)
                                                        (.splitNode272 1
                                                            (.endLeaf272 (.allKilled272 1))
                                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                                                (.splitNode272 4
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                            (.splitNode272 2
                                                (.splitNode272 0
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 1
                                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272)))
                                                (.splitNode272 4
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                        (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 0
                                (.splitNode272 4
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 1
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0
                                            (.splitNode272 3
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.combined272 5 0 2)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 (.combined272 2 0 1))
                                    (.splitNode272 4
                                        (.endLeaf272 (.combined272 2 0 1))
                                        (.splitNode272 1 (.endLeaf272 (.combined272 5 0 2)) (.endLeaf272 (.combined272 2 0 1))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 3))))))))))
    (.liftNode272
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.combined272 2 0 1))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))))))))

theorem tile272_5_50 : Covered272 5 box272_5_50 :=
  .byTree272 _ tree272_5_50 (by decide +kernel)

def box272_5_51 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,181941941121023874269955228313640173470464138123673600000000000⟩,⟨481794753955672662766362128195347583825220485932646400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_51 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 2))
        (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3))))
            (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))))

theorem tile272_5_51 : Covered272 5 box272_5_51 :=
  .byTree272 _ tree272_5_51 (by decide +kernel)

def box272_5_52 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,481794753955672662766362128195347583825220485932646400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_52 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.liftNode272
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1))))))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                (.endLeaf272 .shortestSurplus272)))
        (.splitNode272 3
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 4
                                                    (.splitNode272 0
                                                        (.endLeaf272 (.allKilled272 3))
                                                        (.splitNode272 2
                                                            (.endLeaf272 .shortestDirect272)
                                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                                    (.endLeaf272 (.allKilled272 3)))))
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 1))))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 3
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 4
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                    (.endLeaf272 (.allKilled272 3))))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.endLeaf272 (.combined272 2 0 1))
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.combined272 2 0 1)))
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                        (.splitNode272 4
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.combined272 2 0 1)))
                                (.endLeaf272 (.combined272 2 0 1)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3)))))))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                    (.endLeaf272 .shortestSurplus272))
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                    (.endLeaf272 .shortestSurplus272)))))
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
            (.endLeaf272 .shortestSurplus272))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestSurplus272)))
                        (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestSurplus272))))))
                (.endLeaf272 .shortestSurplus272))
            (.splitNode272 1
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272))))))

theorem tile272_5_52 : Covered272 5 box272_5_52 :=
  .byTree272 _ tree272_5_52 (by decide +kernel)

def box272_5_53 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_53 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_53 : Covered272 5 box272_5_53 :=
  .byTree272 _ tree272_5_53 (by decide +kernel)

def box272_5_54 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_54 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_54 : Covered272 5 box272_5_54 :=
  .byTree272 _ tree272_5_54 (by decide +kernel)

def box272_5_55 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_55 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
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
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_55 : Covered272 5 box272_5_55 :=
  .byTree272 _ tree272_5_55 (by decide +kernel)

def box272_5_56 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_56 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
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

theorem tile272_5_56 : Covered272 5 box272_5_56 :=
  .byTree272 _ tree272_5_56 (by decide +kernel)

def box272_5_57 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_57 : CertTree272 :=
  (.splitNode272 0
    (.liftNode272
        (.splitNode272 4
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 4
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_57 : Covered272 5 box272_5_57 :=
  .byTree272 _ tree272_5_57 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_9 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_9 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 2))
            (.splitNode272 2
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 2))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 1
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 2))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.liftNode272
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 4
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                                    (.endLeaf272 (.allKilled272 1)))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                                (.splitNode272 4
                                                    (.splitNode272 2
                                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 2)))
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 1)))))))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 0
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 2))
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 2))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 2))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 2))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 0
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 0
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 (.allKilled272 2)))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 2))
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 2)))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))
                                (.endLeaf272 (.allKilled272 2)))
                            (.endLeaf272 (.allKilled272 2))))))))
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 2))
        (.splitNode272 3 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))))

theorem tile272_5_9 : Covered272 5 box272_5_9 :=
  .byTree272 _ tree272_5_9 (by decide +kernel)

def box272_5_10 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,563785757465146940870848389881751953844099174786662400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_10 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 2))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))
                            (.endLeaf272 (.allKilled272 2)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))))
        (.splitNode272 1 (.endLeaf272 (.combined272 2 0 1)) (.endLeaf272 (.allKilled272 2))))
    (.splitNode272 3
        (.splitNode272 3 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))
        (.endLeaf272 (.allKilled272 2))))

theorem tile272_5_10 : Covered272 5 box272_5_10 :=
  .byTree272 _ tree272_5_10 (by decide +kernel)

def box272_5_11 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_11 : CertTree272 :=
  (.splitNode272 2
    (.endLeaf272 (.allKilled272 4))
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 2
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 1))))
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272)))))

theorem tile272_5_11 : Covered272 5 box272_5_11 :=
  .byTree272 _ tree272_5_11 (by decide +kernel)

def box272_5_12 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨399803750446198384661875866508943213806341797078630400000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_12 : CertTree272 :=
  (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))

theorem tile272_5_12 : Covered272 5 box272_5_12 :=
  .byTree272 _ tree272_5_12 (by decide +kernel)

def box272_5_13 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨199901875223099192330937933254471606903170898539315200000000000,399803750446198384661875866508943213806341797078630400000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_13 : CertTree272 :=
  (.splitNode272 1
    (.endLeaf272 .shortestDirect272)
    (.splitNode272 1
        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 0))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 0))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 0))))))))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 0
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.liftNode272
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3))))))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 3
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                    (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_13 : Covered272 5 box272_5_13 :=
  .byTree272 _ tree272_5_13 (by decide +kernel)

def box272_5_14 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨983892042113691337253835140236852440226544266248192000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_14 : CertTree272 :=
  (.endLeaf272 (.allKilled272 1))

theorem tile272_5_14 : Covered272 5 box272_5_14 :=
  .byTree272 _ tree272_5_14 (by decide +kernel)

def box272_5_15 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨819910035094742781044862616864043700188786888540160000000000000,983892042113691337253835140236852440226544266248192000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_15 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 1))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 1
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))

theorem tile272_5_15 : Covered272 5 box272_5_15 :=
  .byTree272 _ tree272_5_15 (by decide +kernel)

def box272_5_16 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨399803750446198384661875866508943213806341797078630400000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_16 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 0))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 0))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
                    (.endLeaf272 (.allKilled272 0))))))
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 0))
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                    (.endLeaf272 .shortestSurplus272))))))

theorem tile272_5_16 : Covered272 5 box272_5_16 :=
  .byTree272 _ tree272_5_16 (by decide +kernel)

def box272_5_17 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨399803750446198384661875866508943213806341797078630400000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_17 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 0
            (.liftNode272
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))))))
            (.splitNode272 1
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 0))
                    (.splitNode272 3
                        (.liftNode272
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 0))
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                                        (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 0)))
                                            (.splitNode272 1
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272))
                                    (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestDirect272))))))
            (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestSurplus272)))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 1))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0
                                (.liftNode272
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 0)))))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.splitNode272 1
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))
                                                    (.endLeaf272 .shortestDirect272))))
                                        (.endLeaf272 .shortestDirect272))))))))
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestSurplus272)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                                    (.endLeaf272 .shortestSurplus272))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                    (.endLeaf272 .shortestSurplus272))))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.splitNode272 1
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestSurplus272))))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))))))

theorem tile272_5_17 : Covered272 5 box272_5_17 :=
  .byTree272 _ tree272_5_17 (by decide +kernel)

def box272_5_18 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨99950937611549596165468966627235803451585449269657600000000000,199901875223099192330937933254471606903170898539315200000000000⟩,⟨0,399803750446198384661875866508943213806341797078630400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_18 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.endLeaf272 .shortestSurplus272)))
        (.endLeaf272 .shortestSurplus272))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestSurplus272)))))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                        (.endLeaf272 .shortestSurplus272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_18 : Covered272 5 box272_5_18 :=
  .byTree272 _ tree272_5_18 (by decide +kernel)

def box272_5_19 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨983892042113691337253835140236852440226544266248192000000000000,1311856056151588449671780186982469920302059021664256000000000000⟩,⟨0,99950937611549596165468966627235803451585449269657600000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_19 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
    (.endLeaf272 (.allKilled272 1)))

theorem tile272_5_19 : Covered272 5 box272_5_19 :=
  .byTree272 _ tree272_5_19 (by decide +kernel)

def box272_5_20 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨819910035094742781044862616864043700188786888540160000000000000,983892042113691337253835140236852440226544266248192000000000000⟩,⟨0,99950937611549596165468966627235803451585449269657600000000000⟩,⟨0,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_20 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 1))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 0)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 1
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                    (.splitNode272 3
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))))
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestSurplus272))))
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                        (.endLeaf272 .shortestSurplus272)))))))

theorem tile272_5_20 : Covered272 5 box272_5_20 :=
  .byTree272 _ tree272_5_20 (by decide +kernel)

def box272_5_21 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨0,99950937611549596165468966627235803451585449269657600000000000⟩,⟨399803750446198384661875866508943213806341797078630400000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_21 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 0
            (.endLeaf272 .shortestSurplus272)
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 (.allKilled272 0)))
                (.endLeaf272 .shortestSurplus272)))
        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
    (.splitNode272 2
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 4
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0)))))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 0))
                                                (.splitNode272 3
                                                    (.endLeaf272 (.allKilled272 3))
                                                    (.splitNode272 2
                                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 (.allKilled272 0)))))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 4
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 0))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0
                                                (.endLeaf272 .shortestSurplus272)
                                                (.splitNode272 2
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestSurplus272)))))))))))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.liftNode272
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                                    (.endLeaf272 .shortestSurplus272)))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestSurplus272))))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestSurplus272)))))))))
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 .shortestSurplus272)
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 0))
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2
                                    (.splitNode272 4 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                    (.endLeaf272 .shortestSurplus272)))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestSurplus272))))
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                        (.splitNode272 0
                            (.endLeaf272 .shortestSurplus272)
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))))))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 0))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 0))
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                        (.endLeaf272 .shortestSurplus272)))))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestSurplus272)))
                        (.endLeaf272 .shortestSurplus272))
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))))))))))

theorem tile272_5_21 : Covered272 5 box272_5_21 :=
  .byTree272 _ tree272_5_21 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_73 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,773448466439374023452320401908414557178088964856217600000000000⟩,⟨174230882457632840972033306083609286290117213814784000000000000,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_73 : CertTree272 :=
  (.splitNode272 4
    (.endLeaf272 .shortestDirect272)
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 4
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 4
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))

theorem tile272_5_73 : Covered272 5 box272_5_73 :=
  .byTree272 _ tree272_5_73 (by decide +kernel)

def box272_5_74 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,773448466439374023452320401908414557178088964856217600000000000⟩,⟨0,174230882457632840972033306083609286290117213814784000000000000⟩,true⟩

def tree272_5_74 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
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
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 1)))))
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
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_74 : Covered272 5 box272_5_74 :=
  .byTree272 _ tree272_5_74 (by decide +kernel)

def box272_5_75 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨793946217316742592978441967330015649682808637069721600000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_75 : CertTree272 :=
  (.liftNode272
    (.splitNode272 3
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 1))))))
                    (.endLeaf272 (.allKilled272 1)))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 4
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 4
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 1
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))))))
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 1
                                        (.splitNode272 1
                                            (.splitNode272 2
                                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.splitNode272 2
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 1))))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.endLeaf272 (.allKilled272 1)))))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_75 : Covered272 5 box272_5_75 :=
  .byTree272 _ tree272_5_75 (by decide +kernel)

def box272_5_76 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,793946217316742592978441967330015649682808637069721600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_76 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.liftNode272
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 1
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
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
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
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
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_76 : Covered272 5 box272_5_76 :=
  .byTree272 _ tree272_5_76 (by decide +kernel)

def box272_5_77 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_77 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 2
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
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
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_77 : Covered272 5 box272_5_77 :=
  .byTree272 _ tree272_5_77 (by decide +kernel)

def box272_5_78 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_78 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.liftNode272
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1
                                                (.splitNode272 3
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 2
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0
                                            (.splitNode272 2
                                                (.splitNode272 3
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 3
                                                        (.endLeaf272 (.allKilled272 4))
                                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 2
                                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                        (.splitNode272 0
                                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.endLeaf272 .shortestDirect272))))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 4
                                        (.splitNode272 2
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                        (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 2
                                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                        (.splitNode272 1
                                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                            (.endLeaf272 .shortestDirect272)))))
                                            (.splitNode272 2
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 4
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
    (.splitNode272 1
        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_78 : Covered272 5 box272_5_78 :=
  .byTree272 _ tree272_5_78 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_39 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨567104440940530423556029976664296892630577597906944000000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_39 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
            (.splitNode272 0
                (.splitNode272 4
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 (.allKilled272 4)))))))
        (.splitNode272 1
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 0
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.splitNode272 4
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))

theorem tile272_5_39 : Covered272 5 box272_5_39 :=
  .byTree272 _ tree272_5_39 (by decide +kernel)

def box272_5_40 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨567104440940530423556029976664296892630577597906944000000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_40 : CertTree272 :=
  (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))

theorem tile272_5_40 : Covered272 5 box272_5_40 :=
  .byTree272 _ tree272_5_40 (by decide +kernel)

def box272_5_41 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨623814885034583465911632974330726581893635357697638400000000000,680525329128636508267235971997156271156693117488332800000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_41 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.endLeaf272 (.allKilled272 1))))))
    (.splitNode272 0
        (.splitNode272 4
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
            (.endLeaf272 (.allKilled272 1)))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 4
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 (.allKilled272 1)))))))

theorem tile272_5_41 : Covered272 5 box272_5_41 :=
  .byTree272 _ tree272_5_41 (by decide +kernel)

def box272_5_42 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨567104440940530423556029976664296892630577597906944000000000000,623814885034583465911632974330726581893635357697638400000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_42 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 4
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.endLeaf272 (.allKilled272 4)))))
    (.splitNode272 0
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
        (.splitNode272 4
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_42 : Covered272 5 box272_5_42 :=
  .byTree272 _ tree272_5_42 (by decide +kernel)

def box272_5_43 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,567104440940530423556029976664296892630577597906944000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_43 : CertTree272 :=
  (.liftNode272
    (.splitNode272 2
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 0
            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.combined272 5 0 2)))
                            (.endLeaf272 (.allKilled272 1)))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                                    (.splitNode272 0
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_43 : Covered272 5 box272_5_43 :=
  .byTree272 _ tree272_5_43 (by decide +kernel)

def box272_5_44 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,453683552752424338844823981331437514104462078325555200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_44 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 4)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))))
            (.endLeaf272 (.allKilled272 1))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_44 : Covered272 5 box272_5_44 :=
  .byTree272 _ tree272_5_44 (by decide +kernel)

def box272_5_45 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨481794753955672662766362128195347583825220485932646400000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_45 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 0))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.liftNode272
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 (.allKilled272 3)))))))
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.liftNode272
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 3)))))))

theorem tile272_5_45 : Covered272 5 box272_5_45 :=
  .byTree272 _ tree272_5_45 (by decide +kernel)

def box272_5_46 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨722692130933508994149543192293021375737830728898969600000000000,963589507911345325532724256390695167650440971865292800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_46 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
        (.endLeaf272 (.allKilled272 3)))
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 3))
        (.splitNode272 2
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 2
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.liftNode272
                                            (.splitNode272 4
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 4
                                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                        (.splitNode272 3
                                                            (.endLeaf272 (.allKilled272 3))
                                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 3))
                                        (.liftNode272
                                            (.splitNode272 4
                                                (.splitNode272 4
                                                    (.endLeaf272 .shortestDirect272)
                                                    (.splitNode272 4
                                                        (.endLeaf272 .shortestDirect272)
                                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                                (.endLeaf272 (.allKilled272 3)))))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.liftNode272
                                            (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                    (.endLeaf272 (.allKilled272 3))))))))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 2))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                (.endLeaf272 (.allKilled272 3))))))

theorem tile272_5_46 : Covered272 5 box272_5_46 :=
  .byTree272 _ tree272_5_46 (by decide +kernel)

def box272_5_47 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨602243442444590828457952660244184479781525607415808000000000000,722692130933508994149543192293021375737830728898969600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_47 : CertTree272 :=
  (.splitNode272 0
    (.endLeaf272 (.allKilled272 1))
    (.splitNode272 2
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.liftNode272
                (.splitNode272 1
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 4
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3)))))))
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 3))
            (.liftNode272
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 4
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))))))

theorem tile272_5_47 : Covered272 5 box272_5_47 :=
  .byTree272 _ tree272_5_47 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_58 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_58 : CertTree272 :=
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
            (.liftNode272
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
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
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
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
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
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
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_58 : Covered272 5 box272_5_58 :=
  .byTree272 _ tree272_5_58 (by decide +kernel)

def box272_5_59 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_59 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_59 : Covered272 5 box272_5_59 :=
  .byTree272 _ tree272_5_59 (by decide +kernel)

def box272_5_60 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,635039843848380539699747164918746227789077082957414400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_60 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_60 : Covered272 5 box272_5_60 :=
  .byTree272 _ tree272_5_60 (by decide +kernel)

def box272_5_61 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_61 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 3
            (.liftNode272
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))))))
            (.splitNode272 0
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 1
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0
                                (.liftNode272
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_61 : Covered272 5 box272_5_61 :=
  .byTree272 _ tree272_5_61 (by decide +kernel)

def box272_5_62 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨732452964684636884400077271065212372168649620429209600000000000,825376101995374399585161700976470658190045467797094400000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_62 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 4
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))))
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 4
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                        (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_62 : Covered272 5 box272_5_62 :=
  .byTree272 _ tree272_5_62 (by decide +kernel)

def box272_5_63 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨639529827373899369214992841153954086147253773061324800000000000,732452964684636884400077271065212372168649620429209600000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_63 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))))
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 4
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 2
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))))
    (.splitNode272 4
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 0
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_63 : Covered272 5 box272_5_63 :=
  .byTree272 _ tree272_5_63 (by decide +kernel)

def box272_5_64 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨639529827373899369214992841153954086147253773061324800000000000,732452964684636884400077271065212372168649620429209600000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_64 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4))))))
                (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 1))))
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 3
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 4))))))))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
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
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_64 : Covered272 5 box272_5_64 :=
  .byTree272 _ tree272_5_64 (by decide +kernel)

def box272_5_65 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨639529827373899369214992841153954086147253773061324800000000000,732452964684636884400077271065212372168649620429209600000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_65 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 0
        (.splitNode272 2
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.splitNode272 4
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_65 : Covered272 5 box272_5_65 :=
  .byTree272 _ tree272_5_65 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_34 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,500340338082815654242376877862510477043776379840102400000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_34 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 4
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 2
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))))
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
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
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 4
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.endLeaf272 (.allKilled272 4))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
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
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_34 : Covered272 5 box272_5_34 :=
  .byTree272 _ tree272_5_34 (by decide +kernel)

def box272_5_35 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,635039843848380539699747164918746227789077082957414400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_35 : CertTree272 :=
  (.liftNode272
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 3
                                                (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))))
        (.splitNode272 2
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_35 : Covered272 5 box272_5_35 :=
  .byTree272 _ tree272_5_35 (by decide +kernel)

def box272_5_36 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_36 : CertTree272 :=
  (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))

theorem tile272_5_36 : Covered272 5 box272_5_36 :=
  .byTree272 _ tree272_5_36 (by decide +kernel)

def box272_5_37 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_37 : CertTree272 :=
  (.splitNode272 1
    (.liftNode272
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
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
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
    (.splitNode272 3
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.liftNode272
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                            (.endLeaf272 (.allKilled272 1)))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))))
        (.splitNode272 0
            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.liftNode272
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))))
                            (.splitNode272 4
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 2
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 4
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 3
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
                                (.splitNode272 4
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 1
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))))))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                            (.endLeaf272 (.allKilled272 4)))))))))

theorem tile272_5_37 : Covered272 5 box272_5_37 :=
  .byTree272 _ tree272_5_37 (by decide +kernel)

def box272_5_38 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_38 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))))
    (.splitNode272 1
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 3
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
        (.splitNode272 3
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 4
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.liftNode272
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))))
            (.splitNode272 2
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 0
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.splitNode272 1
                                                    (.splitNode272 4
                                                        (.endLeaf272 .shortestDirect272)
                                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                                    (.endLeaf272 .shortestDirect272)))))
                                    (.splitNode272 1
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0
                                                (.splitNode272 1
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 (.allKilled272 1)))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 1))
                                                (.splitNode272 0
                                                    (.endLeaf272 (.allKilled272 1))
                                                    (.splitNode272 1
                                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                        (.endLeaf272 .shortestDirect272)))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272)))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 4
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 (.allKilled272 1)))))))))))

theorem tile272_5_38 : Covered272 5 box272_5_38 :=
  .byTree272 _ tree272_5_38 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_22 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨655928028075794224835890093491234960151029510832128000000000000,819910035094742781044862616864043700188786888540160000000000000⟩,⟨0,99950937611549596165468966627235803451585449269657600000000000⟩,⟨0,399803750446198384661875866508943213806341797078630400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_22 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.liftNode272
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))))))
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.endLeaf272 .shortestSurplus272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestSurplus272))))))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                            (.splitNode272 0
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.liftNode272
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.liftNode272
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))))))
            (.splitNode272 0
                (.endLeaf272 .shortestSurplus272)
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 1
                            (.endLeaf272 .shortestSurplus272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestSurplus272)))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                (.endLeaf272 .shortestSurplus272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
                        (.liftNode272
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))))))))

theorem tile272_5_22 : Covered272 5 box272_5_22 :=
  .byTree272 _ tree272_5_22 (by decide +kernel)

def box272_5_23 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨281892878732573470435424194940875976922049587393331200000000000,563785757465146940870848389881751953844099174786662400000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_23 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 0
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_23 : Covered272 5 box272_5_23 :=
  .byTree272 _ tree272_5_23 (by decide +kernel)

def box272_5_24 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨140946439366286735217712097470437988461024793696665600000000000,281892878732573470435424194940875976922049587393331200000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_24 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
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
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))

theorem tile272_5_24 : Covered272 5 box272_5_24 :=
  .byTree272 _ tree272_5_24 (by decide +kernel)

def box272_5_25 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨0,140946439366286735217712097470437988461024793696665600000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1291553521949242437950669303136312647725955727281356800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_25 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 0
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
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
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_25 : Covered272 5 box272_5_25 :=
  .byTree272 _ tree272_5_25 (by decide +kernel)

def box272_5_26 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨0,655928028075794224835890093491234960151029510832128000000000000⟩,⟨727767764484095497079820913254560693881856552494694400000000000,1455535528968190994159641826509121387763713104989388800000000000⟩,⟨0,871447237300698041567682552781212161343510635819827200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_26 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
    (.splitNode272 2
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 1
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_26 : Covered272 5 box272_5_26 :=
  .byTree272 _ tree272_5_26 (by decide +kernel)

def box272_5_27 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_27 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 0))
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 0))
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.liftNode272
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))))
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 .shortestSurplus272))))))

theorem tile272_5_27 : Covered272 5 box272_5_27 :=
  .byTree272 _ tree272_5_27 (by decide +kernel)

def box272_5_28 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_28 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 4)))
    (.splitNode272 2
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 0
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))))))
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.liftNode272
                                (.splitNode272 2
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 4
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 1))))))))))
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.liftNode272
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 (.allKilled272 4)))))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.liftNode272
                                (.splitNode272 1
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 2
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 2
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))))))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.liftNode272
                        (.splitNode272 2
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 2
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                            (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 1
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 4
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 2
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 4)))))))))))))

theorem tile272_5_28 : Covered272 5 box272_5_28 :=
  .byTree272 _ tree272_5_28 (by decide +kernel)

def box272_5_29 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨545825823363071622809865684940920520411392414371020800000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_29 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
    (.splitNode272 0
        (.splitNode272 1
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
        (.splitNode272 2
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 1
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_29 : Covered272 5 box272_5_29 :=
  .byTree272 _ tree272_5_29 (by decide +kernel)

def box272_5_30 : CertBox272 := ⟨⟨389652483345025378801320424585864577518290149887180800000000000,471643486854499656905806686272268947537168838741196800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_30 : CertTree272 :=
  (.endLeaf272 (.allKilled272 4))

theorem tile272_5_30 : Covered272 5 box272_5_30 :=
  .byTree272 _ tree272_5_30 (by decide +kernel)

def box272_5_31 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_31 : CertTree272 :=
  (.liftNode272
    (.splitNode272 0
        (.endLeaf272 (.allKilled272 4))
        (.splitNode272 2
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.endLeaf272 (.allKilled272 4))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4))))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))

theorem tile272_5_31 : Covered272 5 box272_5_31 :=
  .byTree272 _ tree272_5_31 (by decide +kernel)

def box272_5_32 : CertBox272 := ⟨⟨348656981590288239749077293742662392508850805460172800000000000,389652483345025378801320424585864577518290149887180800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨454854852802559685674888070784100433676160345309184000000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_32 : CertTree272 :=
  (.splitNode272 3
    (.endLeaf272 (.allKilled272 4))
    (.splitNode272 2
        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.endLeaf272 (.allKilled272 4))))))

theorem tile272_5_32 : Covered272 5 box272_5_32 :=
  .byTree272 _ tree272_5_32 (by decide +kernel)

def box272_5_33 : CertBox272 := ⟨⟨307661479835551100696834162899460207499411461033164800000000000,348656981590288239749077293742662392508850805460172800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,⟨500340338082815654242376877862510477043776379840102400000000000,545825823363071622809865684940920520411392414371020800000000000⟩,⟨635039843848380539699747164918746227789077082957414400000000000,816396134944336740554670348506054941473692087589273600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_33 : CertTree272 :=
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
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
    (.splitNode272 4
        (.splitNode272 0
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 2
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 (.allKilled272 4)))))

theorem tile272_5_33 : Covered272 5 box272_5_33 :=
  .byTree272 _ tree272_5_33 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_79 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,907367105504848677689647962662875028208924156651110400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_79 : CertTree272 :=
  (.splitNode272 2
    (.endLeaf272 .shortestDirect272)
    (.splitNode272 2
        (.splitNode272 1
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_79 : Covered272 5 box272_5_79 :=
  .byTree272 _ tree272_5_79 (by decide +kernel)

def box272_5_80 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,727767764484095497079820913254560693881856552494694400000000000⟩,⟨0,453683552752424338844823981331437514104462078325555200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_80 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_80 : Covered272 5 box272_5_80 :=
  .byTree272 _ tree272_5_80 (by decide +kernel)

def box272_5_81 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨573937024566319946731403831804830590132150821978112000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,834356069046412058615653053446886374906398848004915200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_81 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))))
    (.splitNode272 3
        (.liftNode272
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))))
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.liftNode272
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 3
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_81 : Covered272 5 box272_5_81 :=
  .byTree272 _ tree272_5_81 (by decide +kernel)

def box272_5_82 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨648509794424937028245484193624369802863607153269145600000000000,834356069046412058615653053446886374906398848004915200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_82 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 3))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 2
                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
    (.liftNode272
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                                (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 0
                                    (.splitNode272 0
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                                (.splitNode272 3
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                                    (.endLeaf272 .shortestDirect272)))))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))
                                (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 0
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 0
                                            (.splitNode272 2
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 0
                                            (.splitNode272 1
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 .shortestDirect272))))))))))

theorem tile272_5_82 : Covered272 5 box272_5_82 :=
  .byTree272 _ tree272_5_82 (by decide +kernel)

def box272_5_83 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,648509794424937028245484193624369802863607153269145600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_83 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                    (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))
        (.splitNode272 1
            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 4
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))))))

theorem tile272_5_83 : Covered272 5 box272_5_83 :=
  .byTree272 _ tree272_5_83 (by decide +kernel)

def box272_5_84 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,648509794424937028245484193624369802863607153269145600000000000⟩,⟨0,327964014037897112417945046745617480075514755416064000000000000⟩,true⟩

def tree272_5_84 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 0
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 1))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 3
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 0
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 1)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 4
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_84 : Covered272 5 box272_5_84 :=
  .byTree272 _ tree272_5_84 (by decide +kernel)

def box272_5_85 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨672131012102666522651776664253072014226188870772326400000000000,881598504401871047428237994704290797631562283011276800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_85 : CertTree272 :=
  (.splitNode272 1
    (.liftNode272
        (.splitNode272 4
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 3
                    (.liftNode272
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                    (.liftNode272
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.splitNode272 2
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.splitNode272 0
                                                    (.endLeaf272 (.allKilled272 3))
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                                        (.splitNode272 4
                                            (.splitNode272 4
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                            (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 (.allKilled272 3)))))))))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 (.allKilled272 3)))))))))))

theorem tile272_5_85 : Covered272 5 box272_5_85 :=
  .byTree272 _ tree272_5_85 (by decide +kernel)

def box272_5_86 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,672131012102666522651776664253072014226188870772326400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_86 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 2
        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.liftNode272
                    (.splitNode272 4
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
        (.liftNode272
            (.splitNode272 2
                (.splitNode272 4
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))))

theorem tile272_5_86 : Covered272 5 box272_5_86 :=
  .byTree272 _ tree272_5_86 (by decide +kernel)

def box272_5_87 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨573937024566319946731403831804830590132150821978112000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,672131012102666522651776664253072014226188870772326400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_87 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 2
                (.liftNode272
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
        (.liftNode272
            (.splitNode272 4
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 0)))
                                (.endLeaf272 .shortestDirect272))))))))
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 3))
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3)))))))
        (.liftNode272
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 (.allKilled272 3))))))))))

theorem tile272_5_87 : Covered272 5 box272_5_87 :=
  .byTree272 _ tree272_5_87 (by decide +kernel)

def box272_5_88 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨567397265953064260263545999027462622523502164652851200000000000,672131012102666522651776664253072014226188870772326400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_88 : CertTree272 :=
  (.liftNode272
    (.splitNode272 4
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 2
            (.splitNode272 0
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 2
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 4
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 2
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 3
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3))))
                        (.endLeaf272 (.allKilled272 3))))
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 2
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 3))))))))))

theorem tile272_5_88 : Covered272 5 box272_5_88 :=
  .byTree272 _ tree272_5_88 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_0 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_0 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 0))
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 3
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 1)))))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 3))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3)))))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 2))))
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 3))
                (.splitNode272 2
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.endLeaf272 (.allKilled272 3))))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 2))))))

theorem tile272_5_0 : Covered272 5 box272_5_0 :=
  .byTree272 _ tree272_5_0 (by decide +kernel)

def box272_5_1 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨163982007018948556208972523372808740037757377708032000000000000,327964014037897112417945046745617480075514755416064000000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_1 : CertTree272 :=
  (.splitNode272 2
    (.splitNode272 3
        (.splitNode272 1
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.liftNode272
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3
                                        (.splitNode272 2
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 3
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4))))))))))
        (.splitNode272 2
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 0))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                        (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 3
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                (.endLeaf272 (.allKilled272 1)))))
    (.splitNode272 3
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 2))))
                    (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 3
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 2))
                            (.splitNode272 1
                                (.liftNode272
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 1
                                (.liftNode272
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3))))
                                (.liftNode272
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                            (.endLeaf272 (.allKilled272 1)))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
            (.splitNode272 3 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.liftNode272
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                                        (.endLeaf272 (.allKilled272 2))))))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2)))
                        (.endLeaf272 (.allKilled272 2))))
                (.endLeaf272 (.allKilled272 2)))
            (.splitNode272 1 (.endLeaf272 (.allKilled272 2)) (.endLeaf272 (.allKilled272 2))))))

theorem tile272_5_1 : Covered272 5 box272_5_1 :=
  .byTree272 _ tree272_5_1 (by decide +kernel)

def box272_5_2 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨81991003509474278104486261686404370018878688854016000000000000,163982007018948556208972523372808740037757377708032000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_2 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
    (.splitNode272 2
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 4))
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
        (.splitNode272 3
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.liftNode272
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))))))))))
            (.splitNode272 3
                (.splitNode272 2
                    (.liftNode272
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 3
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4)))))))))
                    (.liftNode272
                        (.splitNode272 2
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4
                                                (.splitNode272 1
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.splitNode272 1
                                                    (.endLeaf272 (.allKilled272 4))
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                                (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 1
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 4
                                                (.splitNode272 1
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))))))
                (.splitNode272 2
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))))

theorem tile272_5_2 : Covered272 5 box272_5_2 :=
  .byTree272 _ tree272_5_2 (by decide +kernel)

def box272_5_3 : CertBox272 := ⟨⟨635625493873448213114779209645077687574926216449228800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_3 : CertTree272 :=
  (.splitNode272 3
    (.endLeaf272 (.allKilled272 1))
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))))

theorem tile272_5_3 : Covered272 5 box272_5_3 :=
  .byTree272 _ tree272_5_3 (by decide +kernel)

def box272_5_4 : CertBox272 := ⟨⟨553634490363973935010292947958673317556047527595212800000000000,635625493873448213114779209645077687574926216449228800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_4 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 1
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
    (.splitNode272 3
        (.splitNode272 2
            (.liftNode272
                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
                (.splitNode272 3
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 (.allKilled272 1))))))
        (.splitNode272 2
            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))))))

theorem tile272_5_4 : Covered272 5 box272_5_4 :=
  .byTree272 _ tree272_5_4 (by decide +kernel)

def box272_5_5 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,553634490363973935010292947958673317556047527595212800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨822643068545058590315012158920257179189416178168627200000000000,1081500379624970239759175927958762404534733181550592000000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_5 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 1
            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 3
                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 3
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                    (.endLeaf272 .shortestDirect272)))))
    (.splitNode272 1
        (.splitNode272 2
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_5 : Covered272 5 box272_5_5 :=
  .byTree272 _ tree272_5_5 (by decide +kernel)

def box272_5_6 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,553634490363973935010292947958673317556047527595212800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,822643068545058590315012158920257179189416178168627200000000000⟩,⟨776571933239734948332491307115515676035951010145894400000000000,1035429244319646597776655076154020901381268013527859200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_6 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1))))
            (.splitNode272 2
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 2
            (.liftNode272
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))))
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 2
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
        (.splitNode272 3
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_6 : Covered272 5 box272_5_6 :=
  .byTree272 _ tree272_5_6 (by decide +kernel)

def box272_5_7 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,553634490363973935010292947958673317556047527595212800000000000⟩,⟨0,81991003509474278104486261686404370018878688854016000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,822643068545058590315012158920257179189416178168627200000000000⟩,⟨517714622159823298888327538077010450690634006763929600000000000,776571933239734948332491307115515676035951010145894400000000000⟩,⟨0,0⟩,false⟩

def tree272_5_7 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 3
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 3
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 3
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 2
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 2
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_7 : Covered272 5 box272_5_7 :=
  .byTree272 _ tree272_5_7 (by decide +kernel)

def box272_5_8 : CertBox272 := ⟨⟨471643486854499656905806686272268947537168838741196800000000000,799607500892396769323751733017886427612683594157260800000000000⟩,⟨0,163982007018948556208972523372808740037757377708032000000000000⟩,⟨563785757465146940870848389881751953844099174786662400000000000,1127571514930293881741696779763503907688198349573324800000000000⟩,⟨0,517714622159823298888327538077010450690634006763929600000000000⟩,⟨0,0⟩,false⟩

def tree272_5_8 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 2
        (.splitNode272 0
            (.endLeaf272 (.allKilled272 1))
            (.splitNode272 1
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 1)))))
        (.splitNode272 2
            (.splitNode272 3
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                            (.splitNode272 0
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))
            (.splitNode272 3
                (.splitNode272 1
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 (.allKilled272 1))))))
    (.splitNode272 2
        (.endLeaf272 (.allKilled272 1))
        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))))

theorem tile272_5_8 : Covered272 5 box272_5_8 :=
  .byTree272 _ tree272_5_8 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_66 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨453683552752424338844823981331437514104462078325555200000000000,639529827373899369214992841153954086147253773061324800000000000⟩,⟨0,0⟩,false⟩

def tree272_5_66 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 1
        (.splitNode272 3
            (.splitNode272 0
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
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 2
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.endLeaf272 (.allKilled272 4))))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0
                                (.liftNode272
                                    (.splitNode272 4
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))
                                        (.endLeaf272 (.allKilled272 4))))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.liftNode272
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0
                                            (.splitNode272 2
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 4
                                        (.splitNode272 0
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_66 : Covered272 5 box272_5_66 :=
  .byTree272 _ tree272_5_66 (by decide +kernel)

def box272_5_67 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨771203474676614608694697563790810627999000619804262400000000000,861881620224592709122159155584464984841308122120192000000000000⟩,⟨0,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_67 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 4
        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 4
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 4
                                (.splitNode272 2
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))))
                        (.splitNode272 3
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4)))))))
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                    (.splitNode272 2
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 4))
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))))))
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 1
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))))))
    (.splitNode272 1
        (.splitNode272 4
            (.splitNode272 0
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))))
            (.endLeaf272 (.allKilled272 4)))
        (.splitNode272 4
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                    (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_67 : Covered272 5 box272_5_67 :=
  .byTree272 _ tree272_5_67 (by decide +kernel)

def box272_5_68 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,771203474676614608694697563790810627999000619804262400000000000⟩,⟨276719636844475688602641133191614748813715574882304000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_68 : CertTree272 :=
  (.endLeaf272 .shortestDirect272)

theorem tile272_5_68 : Covered272 5 box272_5_68 :=
  .byTree272 _ tree272_5_68 (by decide +kernel)

def box272_5_69 : CertBox272 := ⟨⟨287163728958182531170712597477859114994691788819660800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,771203474676614608694697563790810627999000619804262400000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_69 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 4
        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
        (.splitNode272 1
            (.splitNode272 1
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 4
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 2
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
    (.splitNode272 1
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 2
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 3
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                    (.splitNode272 2
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 3
                                (.splitNode272 2
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_69 : Covered272 5 box272_5_69 :=
  .byTree272 _ tree272_5_69 (by decide +kernel)

def box272_5_70 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,287163728958182531170712597477859114994691788819660800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,771203474676614608694697563790810627999000619804262400000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,276719636844475688602641133191614748813715574882304000000000000⟩,true⟩

def tree272_5_70 : CertTree272 :=
  (.splitNode272 4
    (.endLeaf272 .shortestDirect272)
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 1
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))))

theorem tile272_5_70 : Covered272 5 box272_5_70 :=
  .byTree272 _ tree272_5_70 (by decide +kernel)

def box272_5_71 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨327964014037897112417945046745617480075514755416064000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨409369367522303717107399263705690390308544310778265600000000000,454854852802559685674888070784100433676160345309184000000000000⟩,⟨680525329128636508267235971997156271156693117488332800000000000,771203474676614608694697563790810627999000619804262400000000000⟩,⟨0,184479757896317125735094088794409832542477049921536000000000000⟩,true⟩

def tree272_5_71 : CertTree272 :=
  (.splitNode272 4
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 3
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                    (.splitNode272 1
                        (.splitNode272 3 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))))
            (.splitNode272 4
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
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
                            (.splitNode272 0
                                (.splitNode272 1
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))))
        (.splitNode272 1
            (.splitNode272 4
                (.splitNode272 1
                    (.splitNode272 2
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 4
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
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 3
                            (.splitNode272 4
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))))
    (.splitNode272 0
        (.splitNode272 1
            (.splitNode272 2
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
            (.endLeaf272 .shortestDirect272))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_71 : Covered272 5 box272_5_71 :=
  .byTree272 _ tree272_5_71 (by decide +kernel)

def box272_5_72 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨368959515792634251470188177588819665084954099843072000000000000,409955017547371390522431308432021850094393444270080000000000000⟩,⟨363883882242047748539910456627280346940928276247347200000000000,409369367522303717107399263705690390308544310778265600000000000⟩,⟨773448466439374023452320401908414557178088964856217600000000000,866371603750111538637404831819672843199484812224102400000000000⟩,⟨0,348461764915265681944066612167218572580234427629568000000000000⟩,true⟩

def tree272_5_72 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 4
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 1
                (.endLeaf272 (.allKilled272 4))
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 1))
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 1))
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 4))))))))))
        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
    (.splitNode272 4
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 0
                (.splitNode272 4
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                (.splitNode272 4
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))))
                                (.splitNode272 2
                                    (.splitNode272 4
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4))))
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))))))
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 4))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 1
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))))))))
        (.splitNode272 2
            (.splitNode272 4
                (.splitNode272 1
                    (.endLeaf272 (.allKilled272 4))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 (.allKilled272 4)))))
                (.endLeaf272 (.allKilled272 1)))
            (.splitNode272 4
                (.splitNode272 0
                    (.endLeaf272 (.allKilled272 1))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                        (.splitNode272 2
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 1)))))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 4))
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 (.allKilled272 1))))))))
                (.endLeaf272 (.allKilled272 1))))))

theorem tile272_5_72 : Covered272 5 box272_5_72 :=
  .byTree272 _ tree272_5_72 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

def box272_5_89 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,567397265953064260263545999027462622523502164652851200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_89 : CertTree272 :=
  (.splitNode272 0
    (.liftNode272
        (.splitNode272 4
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                    (.splitNode272 3
                        (.splitNode272 4
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 1
                            (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                            (.endLeaf272 .shortestDirect272))))
                (.splitNode272 3
                    (.splitNode272 4
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 1
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                        (.endLeaf272 (.allKilled272 3)))
                    (.splitNode272 1
                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.splitNode272 4
                            (.splitNode272 4
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3))))))))
    (.splitNode272 1
        (.splitNode272 2
            (.splitNode272 1
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272)))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 (.allKilled272 3))))))
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272))))))

theorem tile272_5_89 : Covered272 5 box272_5_89 :=
  .byTree272 _ tree272_5_89 (by decide +kernel)

def box272_5_90 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_90 : CertTree272 :=
  (.splitNode272 1
    (.splitNode272 0
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 0
                    (.splitNode272 1
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.splitNode272 1
                    (.splitNode272 0
                        (.splitNode272 1
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 3
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272))))

theorem tile272_5_90 : Covered272 5 box272_5_90 :=
  .byTree272 _ tree272_5_90 (by decide +kernel)

def box272_5_91 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨573937024566319946731403831804830590132150821978112000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_91 : CertTree272 :=
  (.splitNode272 3
    (.splitNode272 0
        (.liftNode272
            (.splitNode272 4
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 2
                    (.splitNode272 0
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3)))))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 0
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                        (.splitNode272 3
                            (.splitNode272 2
                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 0
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                        (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))))))))
        (.endLeaf272 .shortestDirect272))
    (.splitNode272 0
        (.splitNode272 3
            (.splitNode272 0
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 2
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 3
                                    (.splitNode272 1
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                            (.splitNode272 2
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 (.allKilled272 3))))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 2
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))))))))
                (.splitNode272 1
                    (.splitNode272 1
                        (.splitNode272 2
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.endLeaf272 .shortestDirect272)
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))))
                        (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.splitNode272 0
                (.splitNode272 2
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 1
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.splitNode272 3
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 0)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))
                            (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_91 : Covered272 5 box272_5_91 :=
  .byTree272 _ tree272_5_91 (by decide +kernel)

def box272_5_92 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨693995279705192996812973000702779846231223187800064000000000000,925327039606923995750630667603706461641630917066752000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_92 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 0
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 3
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 4
                                    (.splitNode272 0
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 (.allKilled272 3)))))))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 3
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                    (.endLeaf272 (.allKilled272 3))))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 0
                    (.splitNode272 2
                        (.splitNode272 1
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 4
                                                (.splitNode272 4
                                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272)))))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 1
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 4
                                        (.splitNode272 3
                                            (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                        (.endLeaf272 (.allKilled272 3)))))
                            (.splitNode272 3
                                (.splitNode272 0
                                    (.liftNode272
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))
                    (.endLeaf272 .shortestDirect272))))
        (.splitNode272 1
            (.liftNode272
                (.splitNode272 4
                    (.endLeaf272 .shortestDirect272)
                    (.splitNode272 3
                        (.splitNode272 3
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 4
                                (.splitNode272 4
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 (.allKilled272 3))))
                        (.splitNode272 2
                            (.splitNode272 4
                                (.splitNode272 0
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 .shortestDirect272))
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 3
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 (.allKilled272 3)))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 0
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))))))))
            (.splitNode272 3
                (.liftNode272
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 0
                                (.endLeaf272 (.allKilled272 3))
                                (.splitNode272 1
                                    (.splitNode272 2
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 (.allKilled272 3)))))
                (.splitNode272 0
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 3
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                            (.endLeaf272 (.allKilled272 3))))
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 (.allKilled272 3))))
                                (.splitNode272 4
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 3))
                                            (.splitNode272 4
                                                (.endLeaf272 .shortestDirect272)
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3))))))
                                    (.endLeaf272 (.allKilled272 3))))))
                    (.splitNode272 2
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_92 : Covered272 5 box272_5_92 :=
  .byTree272 _ tree272_5_92 (by decide +kernel)

def box272_5_93 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,225670476326076822592347901213055837480532772179148800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,573937024566319946731403831804830590132150821978112000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,272912911681535811404932842470460260205696207185510400000000000⟩,⟨462663519803461997875315333801853230820815458533376000000000000,693995279705192996812973000702779846231223187800064000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_93 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 3
        (.splitNode272 0
            (.splitNode272 2
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 0
                            (.liftNode272
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 4
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))))))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 2 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                (.splitNode272 1
                    (.liftNode272
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0
                                                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))
                                    (.splitNode272 3
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 (.allKilled272 3)))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.splitNode272 4
                                        (.splitNode272 4
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.endLeaf272 (.allKilled272 3))
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))))
                                        (.endLeaf272 (.allKilled272 3)))
                                    (.splitNode272 1
                                        (.splitNode272 4
                                            (.splitNode272 0
                                                (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))
                                        (.splitNode272 3
                                            (.splitNode272 4
                                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272)))))))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.liftNode272
                                    (.splitNode272 4
                                        (.endLeaf272 .shortestDirect272)
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272)))))
                                (.endLeaf272 .shortestDirect272))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))))
            (.splitNode272 2
                (.endLeaf272 .shortestDirect272)
                (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
        (.splitNode272 0
            (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
            (.endLeaf272 .shortestDirect272)))
    (.endLeaf272 .shortestDirect272))

theorem tile272_5_93 : Covered272 5 box272_5_93 :=
  .byTree272 _ tree272_5_93 (by decide +kernel)

def box272_5_94 : CertBox272 := ⟨⟨143679472816602544487861639526651467461654083325132800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨491946021056845668626917570118426220113272133124096000000000000,655928028075794224835890093491234960151029510832128000000000000⟩,⟨181941941121023874269955228313640173470464138123673600000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨0,462663519803461997875315333801853230820815458533376000000000000⟩,⟨0,0⟩,false⟩

def tree272_5_94 : CertTree272 :=
  (.splitNode272 0
    (.splitNode272 2
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 1
                    (.splitNode272 3
                        (.splitNode272 2
                            (.endLeaf272 (.allKilled272 4))
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 0))))
                        (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 3
                                    (.liftNode272
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3))))
                                    (.endLeaf272 (.allKilled272 3))))
                            (.splitNode272 1
                                (.splitNode272 2
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272)))
                        (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))))
                (.splitNode272 1
                    (.splitNode272 1 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.endLeaf272 .shortestDirect272)))
            (.endLeaf272 .shortestDirect272))
        (.splitNode272 3
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 1
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 (.allKilled272 3)))
                            (.splitNode272 3
                                (.liftNode272
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 3))
                                        (.splitNode272 4
                                            (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 (.allKilled272 3)))))
                                (.splitNode272 0
                                    (.endLeaf272 .shortestSurplus272)
                                    (.splitNode272 1 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272)))))
                        (.endLeaf272 .shortestSurplus272))
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 2 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                            (.splitNode272 1
                                (.endLeaf272 .shortestSurplus272)
                                (.splitNode272 2
                                    (.splitNode272 3
                                        (.splitNode272 1
                                            (.endLeaf272 (.allKilled272 0))
                                            (.liftNode272
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272))))
                                        (.endLeaf272 .shortestSurplus272))
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3
                                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))
                                            (.endLeaf272 .shortestSurplus272))))))
                        (.endLeaf272 .shortestSurplus272)))
                (.splitNode272 2
                    (.splitNode272 3
                        (.splitNode272 0
                            (.splitNode272 1
                                (.splitNode272 1
                                    (.endLeaf272 (.allKilled272 0))
                                    (.splitNode272 3
                                        (.splitNode272 0 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 .shortestDirect272))
                                        (.endLeaf272 .shortestDirect272)))
                                (.splitNode272 1
                                    (.splitNode272 1
                                        (.splitNode272 2
                                            (.endLeaf272 .shortestDirect272)
                                            (.splitNode272 3
                                                (.splitNode272 0 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272)))
                                        (.endLeaf272 .shortestDirect272))
                                    (.endLeaf272 .shortestDirect272)))
                            (.endLeaf272 .shortestDirect272))
                        (.endLeaf272 .shortestDirect272))
                    (.splitNode272 1
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272)))
                                    (.endLeaf272 .shortestSurplus272))
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3 (.endLeaf272 (.allKilled272 0)) (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.endLeaf272 .shortestSurplus272)
                                        (.splitNode272 3
                                            (.liftNode272
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                            (.endLeaf272 .shortestSurplus272)))))
                            (.endLeaf272 .shortestSurplus272))
                        (.splitNode272 3
                            (.splitNode272 0
                                (.splitNode272 2
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.liftNode272
                                                (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                            (.endLeaf272 .shortestSurplus272))
                                        (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 1
                                        (.splitNode272 3
                                            (.splitNode272 2
                                                (.liftNode272
                                                    (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                                (.endLeaf272 .shortestSurplus272))
                                            (.endLeaf272 .shortestSurplus272))
                                        (.splitNode272 1
                                            (.splitNode272 3
                                                (.splitNode272 0
                                                    (.liftNode272
                                                        (.splitNode272 4 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestSurplus272)))
                                                    (.endLeaf272 .shortestDirect272))
                                                (.endLeaf272 .shortestDirect272))
                                            (.endLeaf272 .shortestDirect272))))
                                (.endLeaf272 .shortestDirect272))
                            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestDirect272))))))
            (.splitNode272 0 (.endLeaf272 .shortestSurplus272) (.endLeaf272 .shortestSurplus272))))
    (.splitNode272 1
        (.splitNode272 2
            (.endLeaf272 .shortestDirect272)
            (.splitNode272 3
                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272)))
        (.endLeaf272 .shortestDirect272)))

theorem tile272_5_94 : Covered272 5 box272_5_94 :=
  .byTree272 _ tree272_5_94 (by decide +kernel)

def box272_5_95 : CertBox272 := ⟨⟨266665978080813961644591032056258022489972116606156800000000000,307661479835551100696834162899460207499411461033164800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨0,0⟩,false⟩

def tree272_5_95 : CertTree272 :=
  (.liftNode272
    (.splitNode272 2
        (.splitNode272 1
            (.splitNode272 3
                (.endLeaf272 (.allKilled272 1))
                (.splitNode272 4
                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 1))))
            (.splitNode272 3
                (.splitNode272 4
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 1)))
                        (.endLeaf272 (.allKilled272 3)))
                    (.endLeaf272 (.allKilled272 1)))
                (.splitNode272 4
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 4
                            (.splitNode272 1 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 4)))
                            (.splitNode272 2
                                (.splitNode272 0
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 1
                                        (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 4)))
                                        (.splitNode272 3
                                            (.endLeaf272 (.allKilled272 1))
                                            (.splitNode272 4
                                                (.endLeaf272 (.allKilled272 4))
                                                (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1)))))))
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 3))
                                    (.splitNode272 1
                                        (.endLeaf272 (.allKilled272 1))
                                        (.splitNode272 4 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 3))))))))
                    (.splitNode272 0
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 4
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.endLeaf272 (.allKilled272 1))
                                    (.splitNode272 2 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 (.allKilled272 1))))
                                (.splitNode272 3 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                            (.endLeaf272 (.allKilled272 3)))))))
        (.splitNode272 3
            (.endLeaf272 (.allKilled272 3))
            (.splitNode272 1
                (.splitNode272 4 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                (.splitNode272 4
                    (.splitNode272 3
                        (.endLeaf272 (.allKilled272 3))
                        (.splitNode272 1
                            (.endLeaf272 (.allKilled272 3))
                            (.splitNode272 2
                                (.splitNode272 4
                                    (.endLeaf272 .shortestDirect272)
                                    (.splitNode272 1 (.endLeaf272 (.allKilled272 1)) (.endLeaf272 (.allKilled272 3))))
                                (.endLeaf272 (.allKilled272 3)))))
                    (.splitNode272 2
                        (.splitNode272 1 (.endLeaf272 (.allKilled272 3)) (.endLeaf272 (.allKilled272 3)))
                        (.endLeaf272 (.allKilled272 3))))))))

theorem tile272_5_95 : Covered272 5 box272_5_95 :=
  .byTree272 _ tree272_5_95 (by decide +kernel)

def box272_5_96 : CertBox272 := ⟨⟨225670476326076822592347901213055837480532772179148800000000000,266665978080813961644591032056258022489972116606156800000000000⟩,⟨409955017547371390522431308432021850094393444270080000000000000,491946021056845668626917570118426220113272133124096000000000000⟩,⟨272912911681535811404932842470460260205696207185510400000000000,363883882242047748539910456627280346940928276247347200000000000⟩,⟨730500797934411306349970455310774172882485842123161600000000000,916347072555886336720139315133290744925277536858931200000000000⟩,⟨184479757896317125735094088794409832542477049921536000000000000,368959515792634251470188177588819665084954099843072000000000000⟩,true⟩

def tree272_5_96 : CertTree272 :=
  (.splitNode272 4
    (.endLeaf272 .shortestDirect272)
    (.splitNode272 4
        (.endLeaf272 .shortestDirect272)
        (.splitNode272 1
            (.splitNode272 0
                (.splitNode272 2
                    (.splitNode272 1
                        (.endLeaf272 (.allKilled272 4))
                        (.splitNode272 4
                            (.endLeaf272 .shortestDirect272)
                            (.splitNode272 2
                                (.splitNode272 0 (.endLeaf272 (.allKilled272 4)) (.endLeaf272 .shortestDirect272))
                                (.endLeaf272 (.allKilled272 4)))))
                    (.endLeaf272 .shortestDirect272))
                (.endLeaf272 .shortestDirect272))
            (.splitNode272 2
                (.splitNode272 0
                    (.splitNode272 4
                        (.endLeaf272 .shortestDirect272)
                        (.splitNode272 1
                            (.splitNode272 3
                                (.endLeaf272 (.allKilled272 4))
                                (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                            (.splitNode272 2
                                (.splitNode272 3
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))
                                (.endLeaf272 .shortestDirect272))))
                    (.endLeaf272 .shortestDirect272))
                (.splitNode272 3
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272))
                    (.splitNode272 0 (.endLeaf272 .shortestDirect272) (.endLeaf272 .shortestDirect272)))))))

theorem tile272_5_96 : Covered272 5 box272_5_96 :=
  .byTree272 _ tree272_5_96 (by decide +kernel)

end OpenProofs.Lib.Erdos272CertData

end
