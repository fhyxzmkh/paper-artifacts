import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows04608_04640 : List CellEndpoint := [
  ⟨3985047,4238735⟩,
  ⟨3984944,4238638⟩,
  ⟨3984841,4238540⟩,
  ⟨3984738,4238443⟩,
  ⟨3984635,4238345⟩,
  ⟨3984532,4238248⟩,
  ⟨3984429,4238151⟩,
  ⟨3984326,4238053⟩,
  ⟨3984223,4237956⟩,
  ⟨3984121,4237859⟩,
  ⟨3984018,4237762⟩,
  ⟨3983915,4237664⟩,
  ⟨3983812,4237567⟩,
  ⟨3983709,4237470⟩,
  ⟨3983607,4237373⟩,
  ⟨3983504,4237275⟩,
  ⟨3983401,4237178⟩,
  ⟨3983298,4237081⟩,
  ⟨3983196,4236984⟩,
  ⟨3983093,4236887⟩,
  ⟨3982990,4236790⟩,
  ⟨3982888,4236693⟩,
  ⟨3982785,4236596⟩,
  ⟨3982682,4236499⟩,
  ⟨3982580,4236402⟩,
  ⟨3982477,4236305⟩,
  ⟨3982375,4236208⟩,
  ⟨3982272,4236111⟩,
  ⟨3982170,4236014⟩,
  ⟨3982067,4235917⟩,
  ⟨3981965,4235820⟩,
  ⟨3981862,4235723⟩
]

theorem screenA322300Block04608_04640 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04608 screenA322300Boundary04640 screenA322300Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4608 screenA322300Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04640_04672 : List CellEndpoint := [
  ⟨3981760,4235626⟩,
  ⟨3981657,4235529⟩,
  ⟨3981555,4235433⟩,
  ⟨3981453,4235336⟩,
  ⟨3981350,4235239⟩,
  ⟨3981248,4235142⟩,
  ⟨3981146,4235046⟩,
  ⟨3981043,4234949⟩,
  ⟨3980941,4234852⟩,
  ⟨3980839,4234755⟩,
  ⟨3980737,4234659⟩,
  ⟨3980634,4234562⟩,
  ⟨3980532,4234466⟩,
  ⟨3980430,4234369⟩,
  ⟨3980328,4234272⟩,
  ⟨3980226,4234176⟩,
  ⟨3980124,4234079⟩,
  ⟨3980022,4233983⟩,
  ⟨3979920,4233886⟩,
  ⟨3979817,4233790⟩,
  ⟨3979715,4233693⟩,
  ⟨3979613,4233597⟩,
  ⟨3979511,4233500⟩,
  ⟨3979409,4233404⟩,
  ⟨3979307,4233307⟩,
  ⟨3979206,4233211⟩,
  ⟨3979104,4233115⟩,
  ⟨3979002,4233018⟩,
  ⟨3978900,4232922⟩,
  ⟨3978798,4232826⟩,
  ⟨3978696,4232729⟩,
  ⟨3978594,4232633⟩
]

theorem screenA322300Block04640_04672 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04640 screenA322300Boundary04672 screenA322300Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4640 screenA322300Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04672_04704 : List CellEndpoint := [
  ⟨3978493,4232537⟩,
  ⟨3978391,4232441⟩,
  ⟨3978289,4232344⟩,
  ⟨3978187,4232248⟩,
  ⟨3978086,4232152⟩,
  ⟨3977984,4232056⟩,
  ⟨3977882,4231960⟩,
  ⟨3977780,4231864⟩,
  ⟨3977679,4231767⟩,
  ⟨3977577,4231671⟩,
  ⟨3977476,4231575⟩,
  ⟨3977374,4231479⟩,
  ⟨3977272,4231383⟩,
  ⟨3977171,4231287⟩,
  ⟨3977069,4231191⟩,
  ⟨3976968,4231095⟩,
  ⟨3976866,4230999⟩,
  ⟨3976765,4230903⟩,
  ⟨3976663,4230807⟩,
  ⟨3976562,4230712⟩,
  ⟨3976461,4230616⟩,
  ⟨3976359,4230520⟩,
  ⟨3976258,4230424⟩,
  ⟨3976156,4230328⟩,
  ⟨3976055,4230232⟩,
  ⟨3975954,4230136⟩,
  ⟨3975853,4230041⟩,
  ⟨3975751,4229945⟩,
  ⟨3975650,4229849⟩,
  ⟨3975549,4229753⟩,
  ⟨3975448,4229658⟩,
  ⟨3975346,4229562⟩
]

theorem screenA322300Block04672_04704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04672 screenA322300Boundary04704 screenA322300Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4672 screenA322300Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04704_04736 : List CellEndpoint := [
  ⟨3975245,4229466⟩,
  ⟨3975144,4229371⟩,
  ⟨3975043,4229275⟩,
  ⟨3974942,4229180⟩,
  ⟨3974841,4229084⟩,
  ⟨3974740,4228988⟩,
  ⟨3974638,4228893⟩,
  ⟨3974537,4228797⟩,
  ⟨3974436,4228702⟩,
  ⟨3974335,4228606⟩,
  ⟨3974234,4228511⟩,
  ⟨3974133,4228415⟩,
  ⟨3974032,4228320⟩,
  ⟨3973932,4228224⟩,
  ⟨3973831,4228129⟩,
  ⟨3973730,4228034⟩,
  ⟨3973629,4227938⟩,
  ⟨3973528,4227843⟩,
  ⟨3973427,4227748⟩,
  ⟨3973326,4227652⟩,
  ⟨3973225,4227557⟩,
  ⟨3973125,4227462⟩,
  ⟨3973024,4227366⟩,
  ⟨3972923,4227271⟩,
  ⟨3972822,4227176⟩,
  ⟨3972722,4227081⟩,
  ⟨3972621,4226986⟩,
  ⟨3972520,4226890⟩,
  ⟨3972420,4226795⟩,
  ⟨3972319,4226700⟩,
  ⟨3972219,4226605⟩,
  ⟨3972118,4226510⟩
]

theorem screenA322300Block04704_04736 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04704 screenA322300Boundary04736 screenA322300Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4704 screenA322300Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04736_04768 : List CellEndpoint := [
  ⟨3972017,4226415⟩,
  ⟨3971917,4226320⟩,
  ⟨3971816,4226225⟩,
  ⟨3971716,4226130⟩,
  ⟨3971615,4226035⟩,
  ⟨3971515,4225940⟩,
  ⟨3971414,4225845⟩,
  ⟨3971314,4225750⟩,
  ⟨3971213,4225655⟩,
  ⟨3971113,4225560⟩,
  ⟨3971013,4225465⟩,
  ⟨3970912,4225370⟩,
  ⟨3970812,4225275⟩,
  ⟨3970712,4225180⟩,
  ⟨3970611,4225086⟩,
  ⟨3970511,4224991⟩,
  ⟨3970411,4224896⟩,
  ⟨3970310,4224801⟩,
  ⟨3970210,4224706⟩,
  ⟨3970110,4224612⟩,
  ⟨3970010,4224517⟩,
  ⟨3969910,4224422⟩,
  ⟨3969809,4224328⟩,
  ⟨3969709,4224233⟩,
  ⟨3969609,4224138⟩,
  ⟨3969509,4224044⟩,
  ⟨3969409,4223949⟩,
  ⟨3969309,4223854⟩,
  ⟨3969209,4223760⟩,
  ⟨3969109,4223665⟩,
  ⟨3969009,4223571⟩,
  ⟨3968909,4223476⟩
]

theorem screenA322300Block04736_04768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04736 screenA322300Boundary04768 screenA322300Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4736 screenA322300Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04768_04800 : List CellEndpoint := [
  ⟨3968809,4223382⟩,
  ⟨3968709,4223287⟩,
  ⟨3968609,4223193⟩,
  ⟨3968509,4223098⟩,
  ⟨3968409,4223004⟩,
  ⟨3968309,4222910⟩,
  ⟨3968209,4222815⟩,
  ⟨3968110,4222721⟩,
  ⟨3968010,4222626⟩,
  ⟨3967910,4222532⟩,
  ⟨3967810,4222438⟩,
  ⟨3967710,4222343⟩,
  ⟨3967611,4222249⟩,
  ⟨3967511,4222155⟩,
  ⟨3967411,4222061⟩,
  ⟨3967312,4221966⟩,
  ⟨3967212,4221872⟩,
  ⟨3967112,4221778⟩,
  ⟨3967013,4221684⟩,
  ⟨3966913,4221590⟩,
  ⟨3966813,4221495⟩,
  ⟨3966714,4221401⟩,
  ⟨3966614,4221307⟩,
  ⟨3966515,4221213⟩,
  ⟨3966415,4221119⟩,
  ⟨3966316,4221025⟩,
  ⟨3966216,4220931⟩,
  ⟨3966117,4220837⟩,
  ⟨3966017,4220743⟩,
  ⟨3965918,4220649⟩,
  ⟨3965818,4220555⟩,
  ⟨3965719,4220461⟩
]

theorem screenA322300Block04768_04800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04768 screenA322300Boundary04800 screenA322300Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4768 screenA322300Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04800_04832 : List CellEndpoint := [
  ⟨3965620,4220367⟩,
  ⟨3965520,4220273⟩,
  ⟨3965421,4220179⟩,
  ⟨3965322,4220085⟩,
  ⟨3965222,4219992⟩,
  ⟨3965123,4219898⟩,
  ⟨3965024,4219804⟩,
  ⟨3964924,4219710⟩,
  ⟨3964825,4219616⟩,
  ⟨3964726,4219522⟩,
  ⟨3964627,4219429⟩,
  ⟨3964528,4219335⟩,
  ⟨3964429,4219241⟩,
  ⟨3964329,4219148⟩,
  ⟨3964230,4219054⟩,
  ⟨3964131,4218960⟩,
  ⟨3964032,4218867⟩,
  ⟨3963933,4218773⟩,
  ⟨3963834,4218679⟩,
  ⟨3963735,4218586⟩,
  ⟨3963636,4218492⟩,
  ⟨3963537,4218398⟩,
  ⟨3963438,4218305⟩,
  ⟨3963339,4218211⟩,
  ⟨3963240,4218118⟩,
  ⟨3963141,4218024⟩,
  ⟨3963042,4217931⟩,
  ⟨3962943,4217837⟩,
  ⟨3962844,4217744⟩,
  ⟨3962746,4217651⟩,
  ⟨3962647,4217557⟩,
  ⟨3962548,4217464⟩
]

theorem screenA322300Block04800_04832 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04800 screenA322300Boundary04832 screenA322300Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4800 screenA322300Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04832_04864 : List CellEndpoint := [
  ⟨3962449,4217370⟩,
  ⟨3962350,4217277⟩,
  ⟨3962252,4217184⟩,
  ⟨3962153,4217090⟩,
  ⟨3962054,4216997⟩,
  ⟨3961956,4216904⟩,
  ⟨3961857,4216811⟩,
  ⟨3961758,4216717⟩,
  ⟨3961660,4216624⟩,
  ⟨3961561,4216531⟩,
  ⟨3961462,4216438⟩,
  ⟨3961364,4216344⟩,
  ⟨3961265,4216251⟩,
  ⟨3961167,4216158⟩,
  ⟨3961068,4216065⟩,
  ⟨3960969,4215972⟩,
  ⟨3960871,4215879⟩,
  ⟨3960772,4215786⟩,
  ⟨3960674,4215693⟩,
  ⟨3960576,4215600⟩,
  ⟨3960477,4215507⟩,
  ⟨3960379,4215414⟩,
  ⟨3960280,4215321⟩,
  ⟨3960182,4215228⟩,
  ⟨3960084,4215135⟩,
  ⟨3959985,4215042⟩,
  ⟨3959887,4214949⟩,
  ⟨3959789,4214856⟩,
  ⟨3959690,4214763⟩,
  ⟨3959592,4214670⟩,
  ⟨3959494,4214577⟩,
  ⟨3959396,4214484⟩
]

theorem screenA322300Block04832_04864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04832 screenA322300Boundary04864 screenA322300Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4832 screenA322300Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04864_04896 : List CellEndpoint := [
  ⟨3959297,4214392⟩,
  ⟨3959199,4214299⟩,
  ⟨3959101,4214206⟩,
  ⟨3959003,4214113⟩,
  ⟨3958905,4214021⟩,
  ⟨3958807,4213928⟩,
  ⟨3958708,4213835⟩,
  ⟨3958610,4213742⟩,
  ⟨3958512,4213650⟩,
  ⟨3958414,4213557⟩,
  ⟨3958316,4213464⟩,
  ⟨3958218,4213372⟩,
  ⟨3958120,4213279⟩,
  ⟨3958022,4213187⟩,
  ⟨3957924,4213094⟩,
  ⟨3957826,4213001⟩,
  ⟨3957728,4212909⟩,
  ⟨3957630,4212816⟩,
  ⟨3957533,4212724⟩,
  ⟨3957435,4212631⟩,
  ⟨3957337,4212539⟩,
  ⟨3957239,4212446⟩,
  ⟨3957141,4212354⟩,
  ⟨3957043,4212262⟩,
  ⟨3956946,4212169⟩,
  ⟨3956848,4212077⟩,
  ⟨3956750,4211984⟩,
  ⟨3956652,4211892⟩,
  ⟨3956555,4211800⟩,
  ⟨3956457,4211707⟩,
  ⟨3956359,4211615⟩,
  ⟨3956262,4211523⟩
]

theorem screenA322300Block04864_04896 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04864 screenA322300Boundary04896 screenA322300Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4864 screenA322300Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04896_04928 : List CellEndpoint := [
  ⟨3956164,4211431⟩,
  ⟨3956066,4211338⟩,
  ⟨3955969,4211246⟩,
  ⟨3955871,4211154⟩,
  ⟨3955774,4211062⟩,
  ⟨3955676,4210969⟩,
  ⟨3955578,4210877⟩,
  ⟨3955481,4210785⟩,
  ⟨3955383,4210693⟩,
  ⟨3955286,4210601⟩,
  ⟨3955188,4210509⟩,
  ⟨3955091,4210417⟩,
  ⟨3954994,4210325⟩,
  ⟨3954896,4210233⟩,
  ⟨3954799,4210141⟩,
  ⟨3954701,4210048⟩,
  ⟨3954604,4209956⟩,
  ⟨3954507,4209865⟩,
  ⟨3954409,4209773⟩,
  ⟨3954312,4209681⟩,
  ⟨3954215,4209589⟩,
  ⟨3954118,4209497⟩,
  ⟨3954020,4209405⟩,
  ⟨3953923,4209313⟩,
  ⟨3953826,4209221⟩,
  ⟨3953729,4209129⟩,
  ⟨3953631,4209037⟩,
  ⟨3953534,4208946⟩,
  ⟨3953437,4208854⟩,
  ⟨3953340,4208762⟩,
  ⟨3953243,4208670⟩,
  ⟨3953146,4208579⟩
]

theorem screenA322300Block04896_04928 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04896 screenA322300Boundary04928 screenA322300Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4896 screenA322300Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04928_04960 : List CellEndpoint := [
  ⟨3953049,4208487⟩,
  ⟨3952952,4208395⟩,
  ⟨3952855,4208303⟩,
  ⟨3952758,4208212⟩,
  ⟨3952661,4208120⟩,
  ⟨3952564,4208028⟩,
  ⟨3952467,4207937⟩,
  ⟨3952370,4207845⟩,
  ⟨3952273,4207754⟩,
  ⟨3952176,4207662⟩,
  ⟨3952079,4207570⟩,
  ⟨3951982,4207479⟩,
  ⟨3951885,4207387⟩,
  ⟨3951788,4207296⟩,
  ⟨3951691,4207204⟩,
  ⟨3951595,4207113⟩,
  ⟨3951498,4207021⟩,
  ⟨3951401,4206930⟩,
  ⟨3951304,4206839⟩,
  ⟨3951208,4206747⟩,
  ⟨3951111,4206656⟩,
  ⟨3951014,4206564⟩,
  ⟨3950917,4206473⟩,
  ⟨3950821,4206382⟩,
  ⟨3950724,4206290⟩,
  ⟨3950627,4206199⟩,
  ⟨3950531,4206108⟩,
  ⟨3950434,4206016⟩,
  ⟨3950338,4205925⟩,
  ⟨3950241,4205834⟩,
  ⟨3950144,4205743⟩,
  ⟨3950048,4205651⟩
]

theorem screenA322300Block04928_04960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04928 screenA322300Boundary04960 screenA322300Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4928 screenA322300Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04960_04992 : List CellEndpoint := [
  ⟨3949951,4205560⟩,
  ⟨3949855,4205469⟩,
  ⟨3949758,4205378⟩,
  ⟨3949662,4205287⟩,
  ⟨3949565,4205196⟩,
  ⟨3949469,4205105⟩,
  ⟨3949373,4205013⟩,
  ⟨3949276,4204922⟩,
  ⟨3949180,4204831⟩,
  ⟨3949083,4204740⟩,
  ⟨3948987,4204649⟩,
  ⟨3948891,4204558⟩,
  ⟨3948794,4204467⟩,
  ⟨3948698,4204376⟩,
  ⟨3948602,4204285⟩,
  ⟨3948506,4204194⟩,
  ⟨3948409,4204103⟩,
  ⟨3948313,4204012⟩,
  ⟨3948217,4203922⟩,
  ⟨3948121,4203831⟩,
  ⟨3948025,4203740⟩,
  ⟨3947928,4203649⟩,
  ⟨3947832,4203558⟩,
  ⟨3947736,4203467⟩,
  ⟨3947640,4203377⟩,
  ⟨3947544,4203286⟩,
  ⟨3947448,4203195⟩,
  ⟨3947352,4203104⟩,
  ⟨3947256,4203013⟩,
  ⟨3947160,4202923⟩,
  ⟨3947064,4202832⟩,
  ⟨3946968,4202741⟩
]

theorem screenA322300Block04960_04992 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04960 screenA322300Boundary04992 screenA322300Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4960 screenA322300Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04992_05024 : List CellEndpoint := [
  ⟨3946872,4202651⟩,
  ⟨3946776,4202560⟩,
  ⟨3946680,4202469⟩,
  ⟨3946584,4202379⟩,
  ⟨3946488,4202288⟩,
  ⟨3946392,4202198⟩,
  ⟨3946296,4202107⟩,
  ⟨3946200,4202016⟩,
  ⟨3946105,4201926⟩,
  ⟨3946009,4201835⟩,
  ⟨3945913,4201745⟩,
  ⟨3945817,4201654⟩,
  ⟨3945721,4201564⟩,
  ⟨3945626,4201474⟩,
  ⟨3945530,4201383⟩,
  ⟨3945434,4201293⟩,
  ⟨3945339,4201202⟩,
  ⟨3945243,4201112⟩,
  ⟨3945147,4201021⟩,
  ⟨3945052,4200931⟩,
  ⟨3944956,4200841⟩,
  ⟨3944860,4200750⟩,
  ⟨3944765,4200660⟩,
  ⟨3944669,4200570⟩,
  ⟨3944574,4200480⟩,
  ⟨3944478,4200389⟩,
  ⟨3944382,4200299⟩,
  ⟨3944287,4200209⟩,
  ⟨3944191,4200119⟩,
  ⟨3944096,4200028⟩,
  ⟨3944001,4199938⟩,
  ⟨3943905,4199848⟩
]

theorem screenA322300Block04992_05024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04992 screenA322300Boundary05024 screenA322300Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4992 screenA322300Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05024_05056 : List CellEndpoint := [
  ⟨3943810,4199758⟩,
  ⟨3943714,4199668⟩,
  ⟨3943619,4199578⟩,
  ⟨3943523,4199488⟩,
  ⟨3943428,4199398⟩,
  ⟨3943333,4199307⟩,
  ⟨3943237,4199217⟩,
  ⟨3943142,4199127⟩,
  ⟨3943047,4199037⟩,
  ⟨3942952,4198947⟩,
  ⟨3942856,4198857⟩,
  ⟨3942761,4198767⟩,
  ⟨3942666,4198677⟩,
  ⟨3942571,4198587⟩,
  ⟨3942475,4198498⟩,
  ⟨3942380,4198408⟩,
  ⟨3942285,4198318⟩,
  ⟨3942190,4198228⟩,
  ⟨3942095,4198138⟩,
  ⟨3942000,4198048⟩,
  ⟨3941905,4197958⟩,
  ⟨3941810,4197869⟩,
  ⟨3941715,4197779⟩,
  ⟨3941619,4197689⟩,
  ⟨3941524,4197599⟩,
  ⟨3941429,4197509⟩,
  ⟨3941334,4197420⟩,
  ⟨3941239,4197330⟩,
  ⟨3941145,4197240⟩,
  ⟨3941050,4197151⟩,
  ⟨3940955,4197061⟩,
  ⟨3940860,4196971⟩
]

theorem screenA322300Block05024_05056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05024 screenA322300Boundary05056 screenA322300Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5024 screenA322300Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05056_05088 : List CellEndpoint := [
  ⟨3940765,4196882⟩,
  ⟨3940670,4196792⟩,
  ⟨3940575,4196703⟩,
  ⟨3940480,4196613⟩,
  ⟨3940385,4196523⟩,
  ⟨3940291,4196434⟩,
  ⟨3940196,4196344⟩,
  ⟨3940101,4196255⟩,
  ⟨3940006,4196165⟩,
  ⟨3939912,4196076⟩,
  ⟨3939817,4195986⟩,
  ⟨3939722,4195897⟩,
  ⟨3939627,4195807⟩,
  ⟨3939533,4195718⟩,
  ⟨3939438,4195629⟩,
  ⟨3939343,4195539⟩,
  ⟨3939249,4195450⟩,
  ⟨3939154,4195360⟩,
  ⟨3939060,4195271⟩,
  ⟨3938965,4195182⟩,
  ⟨3938871,4195092⟩,
  ⟨3938776,4195003⟩,
  ⟨3938681,4194914⟩,
  ⟨3938587,4194825⟩,
  ⟨3938492,4194735⟩,
  ⟨3938398,4194646⟩,
  ⟨3938304,4194557⟩,
  ⟨3938209,4194468⟩,
  ⟨3938115,4194378⟩,
  ⟨3938020,4194289⟩,
  ⟨3937926,4194200⟩,
  ⟨3937831,4194111⟩
]

theorem screenA322300Block05056_05088 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05056 screenA322300Boundary05088 screenA322300Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5056 screenA322300Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows05088_05120 : List CellEndpoint := [
  ⟨3937737,4194022⟩,
  ⟨3937643,4193933⟩,
  ⟨3937548,4193844⟩,
  ⟨3937454,4193755⟩,
  ⟨3937360,4193666⟩,
  ⟨3937266,4193577⟩,
  ⟨3937171,4193487⟩,
  ⟨3937077,4193398⟩,
  ⟨3936983,4193309⟩,
  ⟨3936889,4193220⟩,
  ⟨3936794,4193132⟩,
  ⟨3936700,4193043⟩,
  ⟨3936606,4192954⟩,
  ⟨3936512,4192865⟩,
  ⟨3936418,4192776⟩,
  ⟨3936324,4192687⟩,
  ⟨3936230,4192598⟩,
  ⟨3936135,4192509⟩,
  ⟨3936041,4192420⟩,
  ⟨3935947,4192332⟩,
  ⟨3935853,4192243⟩,
  ⟨3935759,4192154⟩,
  ⟨3935665,4192065⟩,
  ⟨3935571,4191976⟩,
  ⟨3935477,4191888⟩,
  ⟨3935383,4191799⟩,
  ⟨3935289,4191710⟩,
  ⟨3935196,4191622⟩,
  ⟨3935102,4191533⟩,
  ⟨3935008,4191444⟩,
  ⟨3934914,4191356⟩,
  ⟨3934820,4191267⟩
]

theorem screenA322300Block05088_05120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05088 screenA322300Boundary05120 screenA322300Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 5088 screenA322300Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04608_04672 : List CellEndpoint := screenA322300Rows04608_04640++screenA322300Rows04640_04672
theorem screenA322300Block04608_04672 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04608 screenA322300Boundary04672 screenA322300Rows04608_04672 :=
  screenA322300Block04608_04640.append screenA322300Block04640_04672

def screenA322300Rows04672_04736 : List CellEndpoint := screenA322300Rows04672_04704++screenA322300Rows04704_04736
theorem screenA322300Block04672_04736 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04672 screenA322300Boundary04736 screenA322300Rows04672_04736 :=
  screenA322300Block04672_04704.append screenA322300Block04704_04736

def screenA322300Rows04608_04736 : List CellEndpoint := screenA322300Rows04608_04672++screenA322300Rows04672_04736
theorem screenA322300Block04608_04736 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04608 screenA322300Boundary04736 screenA322300Rows04608_04736 :=
  screenA322300Block04608_04672.append screenA322300Block04672_04736

def screenA322300Rows04736_04800 : List CellEndpoint := screenA322300Rows04736_04768++screenA322300Rows04768_04800
theorem screenA322300Block04736_04800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04736 screenA322300Boundary04800 screenA322300Rows04736_04800 :=
  screenA322300Block04736_04768.append screenA322300Block04768_04800

def screenA322300Rows04800_04864 : List CellEndpoint := screenA322300Rows04800_04832++screenA322300Rows04832_04864
theorem screenA322300Block04800_04864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04800 screenA322300Boundary04864 screenA322300Rows04800_04864 :=
  screenA322300Block04800_04832.append screenA322300Block04832_04864

def screenA322300Rows04736_04864 : List CellEndpoint := screenA322300Rows04736_04800++screenA322300Rows04800_04864
theorem screenA322300Block04736_04864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04736 screenA322300Boundary04864 screenA322300Rows04736_04864 :=
  screenA322300Block04736_04800.append screenA322300Block04800_04864

def screenA322300Rows04608_04864 : List CellEndpoint := screenA322300Rows04608_04736++screenA322300Rows04736_04864
theorem screenA322300Block04608_04864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04608 screenA322300Boundary04864 screenA322300Rows04608_04864 :=
  screenA322300Block04608_04736.append screenA322300Block04736_04864

def screenA322300Rows04864_04928 : List CellEndpoint := screenA322300Rows04864_04896++screenA322300Rows04896_04928
theorem screenA322300Block04864_04928 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04864 screenA322300Boundary04928 screenA322300Rows04864_04928 :=
  screenA322300Block04864_04896.append screenA322300Block04896_04928

def screenA322300Rows04928_04992 : List CellEndpoint := screenA322300Rows04928_04960++screenA322300Rows04960_04992
theorem screenA322300Block04928_04992 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04928 screenA322300Boundary04992 screenA322300Rows04928_04992 :=
  screenA322300Block04928_04960.append screenA322300Block04960_04992

def screenA322300Rows04864_04992 : List CellEndpoint := screenA322300Rows04864_04928++screenA322300Rows04928_04992
theorem screenA322300Block04864_04992 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04864 screenA322300Boundary04992 screenA322300Rows04864_04992 :=
  screenA322300Block04864_04928.append screenA322300Block04928_04992

def screenA322300Rows04992_05056 : List CellEndpoint := screenA322300Rows04992_05024++screenA322300Rows05024_05056
theorem screenA322300Block04992_05056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04992 screenA322300Boundary05056 screenA322300Rows04992_05056 :=
  screenA322300Block04992_05024.append screenA322300Block05024_05056

def screenA322300Rows05056_05120 : List CellEndpoint := screenA322300Rows05056_05088++screenA322300Rows05088_05120
theorem screenA322300Block05056_05120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05056 screenA322300Boundary05120 screenA322300Rows05056_05120 :=
  screenA322300Block05056_05088.append screenA322300Block05088_05120

def screenA322300Rows04992_05120 : List CellEndpoint := screenA322300Rows04992_05056++screenA322300Rows05056_05120
theorem screenA322300Block04992_05120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04992 screenA322300Boundary05120 screenA322300Rows04992_05120 :=
  screenA322300Block04992_05056.append screenA322300Block05056_05120

def screenA322300Rows04864_05120 : List CellEndpoint := screenA322300Rows04864_04992++screenA322300Rows04992_05120
theorem screenA322300Block04864_05120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04864 screenA322300Boundary05120 screenA322300Rows04864_05120 :=
  screenA322300Block04864_04992.append screenA322300Block04992_05120

def screenA322300Rows04608_05120 : List CellEndpoint := screenA322300Rows04608_04864++screenA322300Rows04864_05120
theorem screenA322300Block04608_05120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04608 screenA322300Boundary05120 screenA322300Rows04608_05120 :=
  screenA322300Block04608_04864.append screenA322300Block04864_05120

end V8.RealModel.ScreenGrid
