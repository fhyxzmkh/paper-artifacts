import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows04608_04640 : List CellEndpoint := [
  ⟨4007202,4259688⟩,
  ⟨4007099,4259591⟩,
  ⟨4006997,4259494⟩,
  ⟨4006894,4259397⟩,
  ⟨4006792,4259300⟩,
  ⟨4006689,4259203⟩,
  ⟨4006587,4259106⟩,
  ⟨4006484,4259009⟩,
  ⟨4006382,4258912⟩,
  ⟨4006280,4258815⟩,
  ⟨4006177,4258718⟩,
  ⟨4006075,4258622⟩,
  ⟨4005973,4258525⟩,
  ⟨4005870,4258428⟩,
  ⟨4005768,4258331⟩,
  ⟨4005666,4258234⟩,
  ⟨4005564,4258138⟩,
  ⟨4005461,4258041⟩,
  ⟨4005359,4257944⟩,
  ⟨4005257,4257848⟩,
  ⟨4005155,4257751⟩,
  ⟨4005053,4257654⟩,
  ⟨4004951,4257558⟩,
  ⟨4004849,4257461⟩,
  ⟨4004747,4257365⟩,
  ⟨4004645,4257268⟩,
  ⟨4004543,4257172⟩,
  ⟨4004440,4257075⟩,
  ⟨4004339,4256979⟩,
  ⟨4004237,4256882⟩,
  ⟨4004135,4256786⟩,
  ⟨4004033,4256689⟩
]

theorem screenA353500Block04608_04640 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04608 screenA353500Boundary04640 screenA353500Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4608 screenA353500Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04640_04672 : List CellEndpoint := [
  ⟨4003931,4256593⟩,
  ⟨4003829,4256496⟩,
  ⟨4003727,4256400⟩,
  ⟨4003625,4256304⟩,
  ⟨4003523,4256207⟩,
  ⟨4003421,4256111⟩,
  ⟨4003320,4256015⟩,
  ⟨4003218,4255918⟩,
  ⟨4003116,4255822⟩,
  ⟨4003014,4255726⟩,
  ⟨4002913,4255630⟩,
  ⟨4002811,4255533⟩,
  ⟨4002709,4255437⟩,
  ⟨4002608,4255341⟩,
  ⟨4002506,4255245⟩,
  ⟨4002404,4255149⟩,
  ⟨4002303,4255053⟩,
  ⟨4002201,4254956⟩,
  ⟨4002100,4254860⟩,
  ⟨4001998,4254764⟩,
  ⟨4001897,4254668⟩,
  ⟨4001795,4254572⟩,
  ⟨4001694,4254476⟩,
  ⟨4001592,4254380⟩,
  ⟨4001491,4254284⟩,
  ⟨4001389,4254188⟩,
  ⟨4001288,4254092⟩,
  ⟨4001187,4253996⟩,
  ⟨4001085,4253901⟩,
  ⟨4000984,4253805⟩,
  ⟨4000883,4253709⟩,
  ⟨4000781,4253613⟩
]

theorem screenA353500Block04640_04672 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04640 screenA353500Boundary04672 screenA353500Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4640 screenA353500Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04672_04704 : List CellEndpoint := [
  ⟨4000680,4253517⟩,
  ⟨4000579,4253421⟩,
  ⟨4000477,4253326⟩,
  ⟨4000376,4253230⟩,
  ⟨4000275,4253134⟩,
  ⟨4000174,4253038⟩,
  ⟨4000073,4252943⟩,
  ⟨3999971,4252847⟩,
  ⟨3999870,4252751⟩,
  ⟨3999769,4252656⟩,
  ⟨3999668,4252560⟩,
  ⟨3999567,4252464⟩,
  ⟨3999466,4252369⟩,
  ⟨3999365,4252273⟩,
  ⟨3999264,4252178⟩,
  ⟨3999163,4252082⟩,
  ⟨3999062,4251987⟩,
  ⟨3998961,4251891⟩,
  ⟨3998860,4251796⟩,
  ⟨3998759,4251700⟩,
  ⟨3998658,4251605⟩,
  ⟨3998557,4251509⟩,
  ⟨3998456,4251414⟩,
  ⟨3998356,4251318⟩,
  ⟨3998255,4251223⟩,
  ⟨3998154,4251128⟩,
  ⟨3998053,4251032⟩,
  ⟨3997952,4250937⟩,
  ⟨3997852,4250842⟩,
  ⟨3997751,4250746⟩,
  ⟨3997650,4250651⟩,
  ⟨3997550,4250556⟩
]

theorem screenA353500Block04672_04704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04672 screenA353500Boundary04704 screenA353500Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4672 screenA353500Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04704_04736 : List CellEndpoint := [
  ⟨3997449,4250461⟩,
  ⟨3997348,4250365⟩,
  ⟨3997248,4250270⟩,
  ⟨3997147,4250175⟩,
  ⟨3997046,4250080⟩,
  ⟨3996946,4249985⟩,
  ⟨3996845,4249890⟩,
  ⟨3996745,4249794⟩,
  ⟨3996644,4249699⟩,
  ⟨3996544,4249604⟩,
  ⟨3996443,4249509⟩,
  ⟨3996343,4249414⟩,
  ⟨3996242,4249319⟩,
  ⟨3996142,4249224⟩,
  ⟨3996042,4249129⟩,
  ⟨3995941,4249034⟩,
  ⟨3995841,4248939⟩,
  ⟨3995740,4248844⟩,
  ⟨3995640,4248750⟩,
  ⟨3995540,4248655⟩,
  ⟨3995439,4248560⟩,
  ⟨3995339,4248465⟩,
  ⟨3995239,4248370⟩,
  ⟨3995139,4248275⟩,
  ⟨3995039,4248180⟩,
  ⟨3994938,4248086⟩,
  ⟨3994838,4247991⟩,
  ⟨3994738,4247896⟩,
  ⟨3994638,4247801⟩,
  ⟨3994538,4247707⟩,
  ⟨3994438,4247612⟩,
  ⟨3994338,4247517⟩
]

theorem screenA353500Block04704_04736 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04704 screenA353500Boundary04736 screenA353500Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4704 screenA353500Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04736_04768 : List CellEndpoint := [
  ⟨3994237,4247423⟩,
  ⟨3994137,4247328⟩,
  ⟨3994037,4247233⟩,
  ⟨3993937,4247139⟩,
  ⟨3993837,4247044⟩,
  ⟨3993737,4246950⟩,
  ⟨3993637,4246855⟩,
  ⟨3993538,4246761⟩,
  ⟨3993438,4246666⟩,
  ⟨3993338,4246572⟩,
  ⟨3993238,4246477⟩,
  ⟨3993138,4246383⟩,
  ⟨3993038,4246288⟩,
  ⟨3992938,4246194⟩,
  ⟨3992839,4246099⟩,
  ⟨3992739,4246005⟩,
  ⟨3992639,4245911⟩,
  ⟨3992539,4245816⟩,
  ⟨3992440,4245722⟩,
  ⟨3992340,4245628⟩,
  ⟨3992240,4245533⟩,
  ⟨3992140,4245439⟩,
  ⟨3992041,4245345⟩,
  ⟨3991941,4245251⟩,
  ⟨3991842,4245156⟩,
  ⟨3991742,4245062⟩,
  ⟨3991642,4244968⟩,
  ⟨3991543,4244874⟩,
  ⟨3991443,4244780⟩,
  ⟨3991344,4244686⟩,
  ⟨3991244,4244592⟩,
  ⟨3991145,4244497⟩
]

theorem screenA353500Block04736_04768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04736 screenA353500Boundary04768 screenA353500Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4736 screenA353500Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04768_04800 : List CellEndpoint := [
  ⟨3991045,4244403⟩,
  ⟨3990946,4244309⟩,
  ⟨3990846,4244215⟩,
  ⟨3990747,4244121⟩,
  ⟨3990648,4244027⟩,
  ⟨3990548,4243933⟩,
  ⟨3990449,4243839⟩,
  ⟨3990350,4243745⟩,
  ⟨3990250,4243651⟩,
  ⟨3990151,4243557⟩,
  ⟨3990052,4243464⟩,
  ⟨3989952,4243370⟩,
  ⟨3989853,4243276⟩,
  ⟨3989754,4243182⟩,
  ⟨3989655,4243088⟩,
  ⟨3989556,4242994⟩,
  ⟨3989456,4242901⟩,
  ⟨3989357,4242807⟩,
  ⟨3989258,4242713⟩,
  ⟨3989159,4242619⟩,
  ⟨3989060,4242526⟩,
  ⟨3988961,4242432⟩,
  ⟨3988862,4242338⟩,
  ⟨3988763,4242244⟩,
  ⟨3988664,4242151⟩,
  ⟨3988565,4242057⟩,
  ⟨3988466,4241964⟩,
  ⟨3988367,4241870⟩,
  ⟨3988268,4241776⟩,
  ⟨3988169,4241683⟩,
  ⟨3988070,4241589⟩,
  ⟨3987971,4241496⟩
]

theorem screenA353500Block04768_04800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04768 screenA353500Boundary04800 screenA353500Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4768 screenA353500Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04800_04832 : List CellEndpoint := [
  ⟨3987872,4241402⟩,
  ⟨3987773,4241309⟩,
  ⟨3987674,4241215⟩,
  ⟨3987576,4241122⟩,
  ⟨3987477,4241028⟩,
  ⟨3987378,4240935⟩,
  ⟨3987279,4240842⟩,
  ⟨3987181,4240748⟩,
  ⟨3987082,4240655⟩,
  ⟨3986983,4240561⟩,
  ⟨3986884,4240468⟩,
  ⟨3986786,4240375⟩,
  ⟨3986687,4240281⟩,
  ⟨3986588,4240188⟩,
  ⟨3986490,4240095⟩,
  ⟨3986391,4240002⟩,
  ⟨3986293,4239908⟩,
  ⟨3986194,4239815⟩,
  ⟨3986096,4239722⟩,
  ⟨3985997,4239629⟩,
  ⟨3985899,4239536⟩,
  ⟨3985800,4239443⟩,
  ⟨3985702,4239349⟩,
  ⟨3985603,4239256⟩,
  ⟨3985505,4239163⟩,
  ⟨3985406,4239070⟩,
  ⟨3985308,4238977⟩,
  ⟨3985210,4238884⟩,
  ⟨3985111,4238791⟩,
  ⟨3985013,4238698⟩,
  ⟨3984914,4238605⟩,
  ⟨3984816,4238512⟩
]

theorem screenA353500Block04800_04832 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04800 screenA353500Boundary04832 screenA353500Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4800 screenA353500Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04832_04864 : List CellEndpoint := [
  ⟨3984718,4238419⟩,
  ⟨3984620,4238326⟩,
  ⟨3984521,4238233⟩,
  ⟨3984423,4238140⟩,
  ⟨3984325,4238048⟩,
  ⟨3984227,4237955⟩,
  ⟨3984129,4237862⟩,
  ⟨3984030,4237769⟩,
  ⟨3983932,4237676⟩,
  ⟨3983834,4237583⟩,
  ⟨3983736,4237491⟩,
  ⟨3983638,4237398⟩,
  ⟨3983540,4237305⟩,
  ⟨3983442,4237212⟩,
  ⟨3983344,4237120⟩,
  ⟨3983246,4237027⟩,
  ⟨3983148,4236934⟩,
  ⟨3983050,4236842⟩,
  ⟨3982952,4236749⟩,
  ⟨3982854,4236656⟩,
  ⟨3982756,4236564⟩,
  ⟨3982658,4236471⟩,
  ⟨3982560,4236379⟩,
  ⟨3982462,4236286⟩,
  ⟨3982364,4236194⟩,
  ⟨3982267,4236101⟩,
  ⟨3982169,4236009⟩,
  ⟨3982071,4235916⟩,
  ⟨3981973,4235824⟩,
  ⟨3981875,4235731⟩,
  ⟨3981778,4235639⟩,
  ⟨3981680,4235546⟩
]

theorem screenA353500Block04832_04864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04832 screenA353500Boundary04864 screenA353500Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4832 screenA353500Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04864_04896 : List CellEndpoint := [
  ⟨3981582,4235454⟩,
  ⟨3981484,4235361⟩,
  ⟨3981387,4235269⟩,
  ⟨3981289,4235177⟩,
  ⟨3981191,4235084⟩,
  ⟨3981094,4234992⟩,
  ⟨3980996,4234900⟩,
  ⟨3980899,4234808⟩,
  ⟨3980801,4234715⟩,
  ⟨3980704,4234623⟩,
  ⟨3980606,4234531⟩,
  ⟨3980508,4234439⟩,
  ⟨3980411,4234346⟩,
  ⟨3980313,4234254⟩,
  ⟨3980216,4234162⟩,
  ⟨3980119,4234070⟩,
  ⟨3980021,4233978⟩,
  ⟨3979924,4233886⟩,
  ⟨3979826,4233794⟩,
  ⟨3979729,4233702⟩,
  ⟨3979632,4233610⟩,
  ⟨3979534,4233517⟩,
  ⟨3979437,4233425⟩,
  ⟨3979340,4233333⟩,
  ⟨3979242,4233241⟩,
  ⟨3979145,4233149⟩,
  ⟨3979048,4233058⟩,
  ⟨3978951,4232966⟩,
  ⟨3978853,4232874⟩,
  ⟨3978756,4232782⟩,
  ⟨3978659,4232690⟩,
  ⟨3978562,4232598⟩
]

theorem screenA353500Block04864_04896 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04864 screenA353500Boundary04896 screenA353500Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4864 screenA353500Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04896_04928 : List CellEndpoint := [
  ⟨3978465,4232506⟩,
  ⟨3978368,4232414⟩,
  ⟨3978270,4232323⟩,
  ⟨3978173,4232231⟩,
  ⟨3978076,4232139⟩,
  ⟨3977979,4232047⟩,
  ⟨3977882,4231955⟩,
  ⟨3977785,4231864⟩,
  ⟨3977688,4231772⟩,
  ⟨3977591,4231680⟩,
  ⟨3977494,4231589⟩,
  ⟨3977397,4231497⟩,
  ⟨3977300,4231405⟩,
  ⟨3977203,4231314⟩,
  ⟨3977107,4231222⟩,
  ⟨3977010,4231130⟩,
  ⟨3976913,4231039⟩,
  ⟨3976816,4230947⟩,
  ⟨3976719,4230856⟩,
  ⟨3976622,4230764⟩,
  ⟨3976526,4230673⟩,
  ⟨3976429,4230581⟩,
  ⟨3976332,4230490⟩,
  ⟨3976235,4230398⟩,
  ⟨3976139,4230307⟩,
  ⟨3976042,4230215⟩,
  ⟨3975945,4230124⟩,
  ⟨3975849,4230033⟩,
  ⟨3975752,4229941⟩,
  ⟨3975655,4229850⟩,
  ⟨3975559,4229758⟩,
  ⟨3975462,4229667⟩
]

theorem screenA353500Block04896_04928 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04896 screenA353500Boundary04928 screenA353500Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4896 screenA353500Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04928_04960 : List CellEndpoint := [
  ⟨3975365,4229576⟩,
  ⟨3975269,4229484⟩,
  ⟨3975172,4229393⟩,
  ⟨3975076,4229302⟩,
  ⟨3974979,4229211⟩,
  ⟨3974883,4229119⟩,
  ⟨3974786,4229028⟩,
  ⟨3974690,4228937⟩,
  ⟨3974593,4228846⟩,
  ⟨3974497,4228755⟩,
  ⟨3974401,4228664⟩,
  ⟨3974304,4228572⟩,
  ⟨3974208,4228481⟩,
  ⟨3974111,4228390⟩,
  ⟨3974015,4228299⟩,
  ⟨3973919,4228208⟩,
  ⟨3973822,4228117⟩,
  ⟨3973726,4228026⟩,
  ⟨3973630,4227935⟩,
  ⟨3973534,4227844⟩,
  ⟨3973437,4227753⟩,
  ⟨3973341,4227662⟩,
  ⟨3973245,4227571⟩,
  ⟨3973149,4227480⟩,
  ⟨3973053,4227389⟩,
  ⟨3972957,4227298⟩,
  ⟨3972860,4227207⟩,
  ⟨3972764,4227117⟩,
  ⟨3972668,4227026⟩,
  ⟨3972572,4226935⟩,
  ⟨3972476,4226844⟩,
  ⟨3972380,4226753⟩
]

theorem screenA353500Block04928_04960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04928 screenA353500Boundary04960 screenA353500Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4928 screenA353500Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04960_04992 : List CellEndpoint := [
  ⟨3972284,4226663⟩,
  ⟨3972188,4226572⟩,
  ⟨3972092,4226481⟩,
  ⟨3971996,4226390⟩,
  ⟨3971900,4226300⟩,
  ⟨3971804,4226209⟩,
  ⟨3971708,4226118⟩,
  ⟨3971612,4226028⟩,
  ⟨3971516,4225937⟩,
  ⟨3971421,4225846⟩,
  ⟨3971325,4225756⟩,
  ⟨3971229,4225665⟩,
  ⟨3971133,4225574⟩,
  ⟨3971037,4225484⟩,
  ⟨3970941,4225393⟩,
  ⟨3970846,4225303⟩,
  ⟨3970750,4225212⟩,
  ⟨3970654,4225122⟩,
  ⟨3970558,4225031⟩,
  ⟨3970463,4224941⟩,
  ⟨3970367,4224850⟩,
  ⟨3970271,4224760⟩,
  ⟨3970176,4224670⟩,
  ⟨3970080,4224579⟩,
  ⟨3969984,4224489⟩,
  ⟨3969889,4224398⟩,
  ⟨3969793,4224308⟩,
  ⟨3969698,4224218⟩,
  ⟨3969602,4224127⟩,
  ⟨3969507,4224037⟩,
  ⟨3969411,4223947⟩,
  ⟨3969316,4223856⟩
]

theorem screenA353500Block04960_04992 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04960 screenA353500Boundary04992 screenA353500Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4960 screenA353500Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04992_05024 : List CellEndpoint := [
  ⟨3969220,4223766⟩,
  ⟨3969125,4223676⟩,
  ⟨3969029,4223586⟩,
  ⟨3968934,4223496⟩,
  ⟨3968838,4223405⟩,
  ⟨3968743,4223315⟩,
  ⟨3968648,4223225⟩,
  ⟨3968552,4223135⟩,
  ⟨3968457,4223045⟩,
  ⟨3968362,4222955⟩,
  ⟨3968266,4222865⟩,
  ⟨3968171,4222775⟩,
  ⟨3968076,4222684⟩,
  ⟨3967981,4222594⟩,
  ⟨3967885,4222504⟩,
  ⟨3967790,4222414⟩,
  ⟨3967695,4222324⟩,
  ⟨3967600,4222234⟩,
  ⟨3967504,4222144⟩,
  ⟨3967409,4222054⟩,
  ⟨3967314,4221965⟩,
  ⟨3967219,4221875⟩,
  ⟨3967124,4221785⟩,
  ⟨3967029,4221695⟩,
  ⟨3966934,4221605⟩,
  ⟨3966839,4221515⟩,
  ⟨3966744,4221425⟩,
  ⟨3966649,4221335⟩,
  ⟨3966554,4221246⟩,
  ⟨3966459,4221156⟩,
  ⟨3966364,4221066⟩,
  ⟨3966269,4220976⟩
]

theorem screenA353500Block04992_05024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04992 screenA353500Boundary05024 screenA353500Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 4992 screenA353500Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05024_05056 : List CellEndpoint := [
  ⟨3966174,4220887⟩,
  ⟨3966079,4220797⟩,
  ⟨3965984,4220707⟩,
  ⟨3965889,4220618⟩,
  ⟨3965794,4220528⟩,
  ⟨3965699,4220438⟩,
  ⟨3965605,4220349⟩,
  ⟨3965510,4220259⟩,
  ⟨3965415,4220169⟩,
  ⟨3965320,4220080⟩,
  ⟨3965225,4219990⟩,
  ⟨3965131,4219901⟩,
  ⟨3965036,4219811⟩,
  ⟨3964941,4219722⟩,
  ⟨3964847,4219632⟩,
  ⟨3964752,4219543⟩,
  ⟨3964657,4219453⟩,
  ⟨3964563,4219364⟩,
  ⟨3964468,4219274⟩,
  ⟨3964373,4219185⟩,
  ⟨3964279,4219095⟩,
  ⟨3964184,4219006⟩,
  ⟨3964089,4218917⟩,
  ⟨3963995,4218827⟩,
  ⟨3963900,4218738⟩,
  ⟨3963806,4218648⟩,
  ⟨3963711,4218559⟩,
  ⟨3963617,4218470⟩,
  ⟨3963522,4218381⟩,
  ⟨3963428,4218291⟩,
  ⟨3963334,4218202⟩,
  ⟨3963239,4218113⟩
]

theorem screenA353500Block05024_05056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05024 screenA353500Boundary05056 screenA353500Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5024 screenA353500Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05056_05088 : List CellEndpoint := [
  ⟨3963145,4218024⟩,
  ⟨3963050,4217934⟩,
  ⟨3962956,4217845⟩,
  ⟨3962862,4217756⟩,
  ⟨3962767,4217667⟩,
  ⟨3962673,4217578⟩,
  ⟨3962579,4217489⟩,
  ⟨3962484,4217399⟩,
  ⟨3962390,4217310⟩,
  ⟨3962296,4217221⟩,
  ⟨3962202,4217132⟩,
  ⟨3962107,4217043⟩,
  ⟨3962013,4216954⟩,
  ⟨3961919,4216865⟩,
  ⟨3961825,4216776⟩,
  ⟨3961731,4216687⟩,
  ⟨3961637,4216598⟩,
  ⟨3961542,4216509⟩,
  ⟨3961448,4216420⟩,
  ⟨3961354,4216331⟩,
  ⟨3961260,4216242⟩,
  ⟨3961166,4216154⟩,
  ⟨3961072,4216065⟩,
  ⟨3960978,4215976⟩,
  ⟨3960884,4215887⟩,
  ⟨3960790,4215798⟩,
  ⟨3960696,4215709⟩,
  ⟨3960602,4215621⟩,
  ⟨3960508,4215532⟩,
  ⟨3960414,4215443⟩,
  ⟨3960320,4215354⟩,
  ⟨3960227,4215265⟩
]

theorem screenA353500Block05056_05088 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05056 screenA353500Boundary05088 screenA353500Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5056 screenA353500Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows05088_05120 : List CellEndpoint := [
  ⟨3960133,4215177⟩,
  ⟨3960039,4215088⟩,
  ⟨3959945,4214999⟩,
  ⟨3959851,4214911⟩,
  ⟨3959757,4214822⟩,
  ⟨3959664,4214733⟩,
  ⟨3959570,4214645⟩,
  ⟨3959476,4214556⟩,
  ⟨3959382,4214468⟩,
  ⟨3959289,4214379⟩,
  ⟨3959195,4214290⟩,
  ⟨3959101,4214202⟩,
  ⟨3959007,4214113⟩,
  ⟨3958914,4214025⟩,
  ⟨3958820,4213936⟩,
  ⟨3958726,4213848⟩,
  ⟨3958633,4213759⟩,
  ⟨3958539,4213671⟩,
  ⟨3958446,4213583⟩,
  ⟨3958352,4213494⟩,
  ⟨3958259,4213406⟩,
  ⟨3958165,4213317⟩,
  ⟨3958072,4213229⟩,
  ⟨3957978,4213141⟩,
  ⟨3957885,4213052⟩,
  ⟨3957791,4212964⟩,
  ⟨3957698,4212876⟩,
  ⟨3957604,4212787⟩,
  ⟨3957511,4212699⟩,
  ⟨3957417,4212611⟩,
  ⟨3957324,4212523⟩,
  ⟨3957231,4212434⟩
]

theorem screenA353500Block05088_05120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05088 screenA353500Boundary05120 screenA353500Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 5088 screenA353500Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows04608_04672 : List CellEndpoint := screenA353500Rows04608_04640++screenA353500Rows04640_04672
theorem screenA353500Block04608_04672 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04608 screenA353500Boundary04672 screenA353500Rows04608_04672 :=
  screenA353500Block04608_04640.append screenA353500Block04640_04672

def screenA353500Rows04672_04736 : List CellEndpoint := screenA353500Rows04672_04704++screenA353500Rows04704_04736
theorem screenA353500Block04672_04736 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04672 screenA353500Boundary04736 screenA353500Rows04672_04736 :=
  screenA353500Block04672_04704.append screenA353500Block04704_04736

def screenA353500Rows04608_04736 : List CellEndpoint := screenA353500Rows04608_04672++screenA353500Rows04672_04736
theorem screenA353500Block04608_04736 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04608 screenA353500Boundary04736 screenA353500Rows04608_04736 :=
  screenA353500Block04608_04672.append screenA353500Block04672_04736

def screenA353500Rows04736_04800 : List CellEndpoint := screenA353500Rows04736_04768++screenA353500Rows04768_04800
theorem screenA353500Block04736_04800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04736 screenA353500Boundary04800 screenA353500Rows04736_04800 :=
  screenA353500Block04736_04768.append screenA353500Block04768_04800

def screenA353500Rows04800_04864 : List CellEndpoint := screenA353500Rows04800_04832++screenA353500Rows04832_04864
theorem screenA353500Block04800_04864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04800 screenA353500Boundary04864 screenA353500Rows04800_04864 :=
  screenA353500Block04800_04832.append screenA353500Block04832_04864

def screenA353500Rows04736_04864 : List CellEndpoint := screenA353500Rows04736_04800++screenA353500Rows04800_04864
theorem screenA353500Block04736_04864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04736 screenA353500Boundary04864 screenA353500Rows04736_04864 :=
  screenA353500Block04736_04800.append screenA353500Block04800_04864

def screenA353500Rows04608_04864 : List CellEndpoint := screenA353500Rows04608_04736++screenA353500Rows04736_04864
theorem screenA353500Block04608_04864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04608 screenA353500Boundary04864 screenA353500Rows04608_04864 :=
  screenA353500Block04608_04736.append screenA353500Block04736_04864

def screenA353500Rows04864_04928 : List CellEndpoint := screenA353500Rows04864_04896++screenA353500Rows04896_04928
theorem screenA353500Block04864_04928 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04864 screenA353500Boundary04928 screenA353500Rows04864_04928 :=
  screenA353500Block04864_04896.append screenA353500Block04896_04928

def screenA353500Rows04928_04992 : List CellEndpoint := screenA353500Rows04928_04960++screenA353500Rows04960_04992
theorem screenA353500Block04928_04992 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04928 screenA353500Boundary04992 screenA353500Rows04928_04992 :=
  screenA353500Block04928_04960.append screenA353500Block04960_04992

def screenA353500Rows04864_04992 : List CellEndpoint := screenA353500Rows04864_04928++screenA353500Rows04928_04992
theorem screenA353500Block04864_04992 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04864 screenA353500Boundary04992 screenA353500Rows04864_04992 :=
  screenA353500Block04864_04928.append screenA353500Block04928_04992

def screenA353500Rows04992_05056 : List CellEndpoint := screenA353500Rows04992_05024++screenA353500Rows05024_05056
theorem screenA353500Block04992_05056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04992 screenA353500Boundary05056 screenA353500Rows04992_05056 :=
  screenA353500Block04992_05024.append screenA353500Block05024_05056

def screenA353500Rows05056_05120 : List CellEndpoint := screenA353500Rows05056_05088++screenA353500Rows05088_05120
theorem screenA353500Block05056_05120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05056 screenA353500Boundary05120 screenA353500Rows05056_05120 :=
  screenA353500Block05056_05088.append screenA353500Block05088_05120

def screenA353500Rows04992_05120 : List CellEndpoint := screenA353500Rows04992_05056++screenA353500Rows05056_05120
theorem screenA353500Block04992_05120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04992 screenA353500Boundary05120 screenA353500Rows04992_05120 :=
  screenA353500Block04992_05056.append screenA353500Block05056_05120

def screenA353500Rows04864_05120 : List CellEndpoint := screenA353500Rows04864_04992++screenA353500Rows04992_05120
theorem screenA353500Block04864_05120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04864 screenA353500Boundary05120 screenA353500Rows04864_05120 :=
  screenA353500Block04864_04992.append screenA353500Block04992_05120

def screenA353500Rows04608_05120 : List CellEndpoint := screenA353500Rows04608_04864++screenA353500Rows04864_05120
theorem screenA353500Block04608_05120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04608 screenA353500Boundary05120 screenA353500Rows04608_05120 :=
  screenA353500Block04608_04864.append screenA353500Block04864_05120

end V8.RealModel.ScreenGrid
