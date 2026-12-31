import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows06144_06176 : List CellEndpoint := [
  ⟨4006834,4259338⟩,
  ⟨4006757,4259265⟩,
  ⟨4006681,4259193⟩,
  ⟨4006604,4259120⟩,
  ⟨4006527,4259047⟩,
  ⟨4006450,4258974⟩,
  ⟨4006373,4258902⟩,
  ⟨4006296,4258829⟩,
  ⟨4006219,4258756⟩,
  ⟨4006142,4258684⟩,
  ⟨4006065,4258611⟩,
  ⟨4005989,4258538⟩,
  ⟨4005912,4258466⟩,
  ⟨4005835,4258393⟩,
  ⟨4005758,4258320⟩,
  ⟨4005681,4258248⟩,
  ⟨4005605,4258175⟩,
  ⟨4005528,4258103⟩,
  ⟨4005451,4258030⟩,
  ⟨4005374,4257957⟩,
  ⟨4005298,4257885⟩,
  ⟨4005221,4257812⟩,
  ⟨4005144,4257740⟩,
  ⟨4005068,4257667⟩,
  ⟨4004991,4257595⟩,
  ⟨4004914,4257522⟩,
  ⟨4004838,4257450⟩,
  ⟨4004761,4257377⟩,
  ⟨4004684,4257305⟩,
  ⟨4004608,4257232⟩,
  ⟨4004531,4257160⟩,
  ⟨4004454,4257087⟩
]

theorem screenA606900Block06144_06176 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06144 screenA606900Boundary06176 screenA606900Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6144 screenA606900Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06176_06208 : List CellEndpoint := [
  ⟨4004378,4257015⟩,
  ⟨4004301,4256943⟩,
  ⟨4004225,4256870⟩,
  ⟨4004148,4256798⟩,
  ⟨4004072,4256725⟩,
  ⟨4003995,4256653⟩,
  ⟨4003918,4256581⟩,
  ⟨4003842,4256508⟩,
  ⟨4003765,4256436⟩,
  ⟨4003689,4256364⟩,
  ⟨4003612,4256291⟩,
  ⟨4003536,4256219⟩,
  ⟨4003460,4256147⟩,
  ⟨4003383,4256074⟩,
  ⟨4003307,4256002⟩,
  ⟨4003230,4255930⟩,
  ⟨4003154,4255857⟩,
  ⟨4003077,4255785⟩,
  ⟨4003001,4255713⟩,
  ⟨4002925,4255641⟩,
  ⟨4002848,4255569⟩,
  ⟨4002772,4255496⟩,
  ⟨4002695,4255424⟩,
  ⟨4002619,4255352⟩,
  ⟨4002543,4255280⟩,
  ⟨4002466,4255208⟩,
  ⟨4002390,4255135⟩,
  ⟨4002314,4255063⟩,
  ⟨4002238,4254991⟩,
  ⟨4002161,4254919⟩,
  ⟨4002085,4254847⟩,
  ⟨4002009,4254775⟩
]

theorem screenA606900Block06176_06208 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06176 screenA606900Boundary06208 screenA606900Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6176 screenA606900Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06208_06240 : List CellEndpoint := [
  ⟨4001933,4254703⟩,
  ⟨4001856,4254631⟩,
  ⟨4001780,4254559⟩,
  ⟨4001704,4254486⟩,
  ⟨4001628,4254414⟩,
  ⟨4001551,4254342⟩,
  ⟨4001475,4254270⟩,
  ⟨4001399,4254198⟩,
  ⟨4001323,4254126⟩,
  ⟨4001247,4254054⟩,
  ⟨4001171,4253982⟩,
  ⟨4001095,4253910⟩,
  ⟨4001018,4253838⟩,
  ⟨4000942,4253766⟩,
  ⟨4000866,4253694⟩,
  ⟨4000790,4253623⟩,
  ⟨4000714,4253551⟩,
  ⟨4000638,4253479⟩,
  ⟨4000562,4253407⟩,
  ⟨4000486,4253335⟩,
  ⟨4000410,4253263⟩,
  ⟨4000334,4253191⟩,
  ⟨4000258,4253119⟩,
  ⟨4000182,4253047⟩,
  ⟨4000106,4252976⟩,
  ⟨4000030,4252904⟩,
  ⟨3999954,4252832⟩,
  ⟨3999878,4252760⟩,
  ⟨3999802,4252688⟩,
  ⟨3999726,4252617⟩,
  ⟨3999650,4252545⟩,
  ⟨3999574,4252473⟩
]

theorem screenA606900Block06208_06240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06208 screenA606900Boundary06240 screenA606900Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6208 screenA606900Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06240_06272 : List CellEndpoint := [
  ⟨3999498,4252401⟩,
  ⟨3999423,4252329⟩,
  ⟨3999347,4252258⟩,
  ⟨3999271,4252186⟩,
  ⟨3999195,4252114⟩,
  ⟨3999119,4252043⟩,
  ⟨3999043,4251971⟩,
  ⟨3998967,4251899⟩,
  ⟨3998892,4251827⟩,
  ⟨3998816,4251756⟩,
  ⟨3998740,4251684⟩,
  ⟨3998664,4251613⟩,
  ⟨3998588,4251541⟩,
  ⟨3998513,4251469⟩,
  ⟨3998437,4251398⟩,
  ⟨3998361,4251326⟩,
  ⟨3998285,4251254⟩,
  ⟨3998210,4251183⟩,
  ⟨3998134,4251111⟩,
  ⟨3998058,4251040⟩,
  ⟨3997983,4250968⟩,
  ⟨3997907,4250897⟩,
  ⟨3997831,4250825⟩,
  ⟨3997756,4250754⟩,
  ⟨3997680,4250682⟩,
  ⟨3997604,4250611⟩,
  ⟨3997529,4250539⟩,
  ⟨3997453,4250468⟩,
  ⟨3997378,4250396⟩,
  ⟨3997302,4250325⟩,
  ⟨3997226,4250253⟩,
  ⟨3997151,4250182⟩
]

theorem screenA606900Block06240_06272 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06240 screenA606900Boundary06272 screenA606900Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6240 screenA606900Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06272_06304 : List CellEndpoint := [
  ⟨3997075,4250110⟩,
  ⟨3997000,4250039⟩,
  ⟨3996924,4249968⟩,
  ⟨3996849,4249896⟩,
  ⟨3996773,4249825⟩,
  ⟨3996698,4249753⟩,
  ⟨3996622,4249682⟩,
  ⟨3996547,4249611⟩,
  ⟨3996471,4249539⟩,
  ⟨3996396,4249468⟩,
  ⟨3996320,4249397⟩,
  ⟨3996245,4249325⟩,
  ⟨3996169,4249254⟩,
  ⟨3996094,4249183⟩,
  ⟨3996019,4249111⟩,
  ⟨3995943,4249040⟩,
  ⟨3995868,4248969⟩,
  ⟨3995793,4248898⟩,
  ⟨3995717,4248826⟩,
  ⟨3995642,4248755⟩,
  ⟨3995566,4248684⟩,
  ⟨3995491,4248613⟩,
  ⟨3995416,4248542⟩,
  ⟨3995341,4248470⟩,
  ⟨3995265,4248399⟩,
  ⟨3995190,4248328⟩,
  ⟨3995115,4248257⟩,
  ⟨3995039,4248186⟩,
  ⟨3994964,4248115⟩,
  ⟨3994889,4248043⟩,
  ⟨3994814,4247972⟩,
  ⟨3994738,4247901⟩
]

theorem screenA606900Block06272_06304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06272 screenA606900Boundary06304 screenA606900Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6272 screenA606900Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06304_06336 : List CellEndpoint := [
  ⟨3994663,4247830⟩,
  ⟨3994588,4247759⟩,
  ⟨3994513,4247688⟩,
  ⟨3994438,4247617⟩,
  ⟨3994362,4247546⟩,
  ⟨3994287,4247475⟩,
  ⟨3994212,4247404⟩,
  ⟨3994137,4247333⟩,
  ⟨3994062,4247262⟩,
  ⟨3993987,4247191⟩,
  ⟨3993912,4247120⟩,
  ⟨3993837,4247049⟩,
  ⟨3993761,4246978⟩,
  ⟨3993686,4246907⟩,
  ⟨3993611,4246836⟩,
  ⟨3993536,4246765⟩,
  ⟨3993461,4246694⟩,
  ⟨3993386,4246623⟩,
  ⟨3993311,4246552⟩,
  ⟨3993236,4246481⟩,
  ⟨3993161,4246410⟩,
  ⟨3993086,4246339⟩,
  ⟨3993011,4246268⟩,
  ⟨3992936,4246198⟩,
  ⟨3992861,4246127⟩,
  ⟨3992786,4246056⟩,
  ⟨3992711,4245985⟩,
  ⟨3992636,4245914⟩,
  ⟨3992562,4245843⟩,
  ⟨3992487,4245773⟩,
  ⟨3992412,4245702⟩,
  ⟨3992337,4245631⟩
]

theorem screenA606900Block06304_06336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06304 screenA606900Boundary06336 screenA606900Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6304 screenA606900Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06336_06368 : List CellEndpoint := [
  ⟨3992262,4245560⟩,
  ⟨3992187,4245489⟩,
  ⟨3992112,4245419⟩,
  ⟨3992037,4245348⟩,
  ⟨3991963,4245277⟩,
  ⟨3991888,4245206⟩,
  ⟨3991813,4245136⟩,
  ⟨3991738,4245065⟩,
  ⟨3991663,4244994⟩,
  ⟨3991589,4244924⟩,
  ⟨3991514,4244853⟩,
  ⟨3991439,4244782⟩,
  ⟨3991364,4244712⟩,
  ⟨3991289,4244641⟩,
  ⟨3991215,4244570⟩,
  ⟨3991140,4244500⟩,
  ⟨3991065,4244429⟩,
  ⟨3990991,4244359⟩,
  ⟨3990916,4244288⟩,
  ⟨3990841,4244217⟩,
  ⟨3990767,4244147⟩,
  ⟨3990692,4244076⟩,
  ⟨3990617,4244006⟩,
  ⟨3990543,4243935⟩,
  ⟨3990468,4243865⟩,
  ⟨3990393,4243794⟩,
  ⟨3990319,4243724⟩,
  ⟨3990244,4243653⟩,
  ⟨3990170,4243583⟩,
  ⟨3990095,4243512⟩,
  ⟨3990020,4243442⟩,
  ⟨3989946,4243371⟩
]

theorem screenA606900Block06336_06368 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06336 screenA606900Boundary06368 screenA606900Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6336 screenA606900Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06368_06400 : List CellEndpoint := [
  ⟨3989871,4243301⟩,
  ⟨3989797,4243230⟩,
  ⟨3989722,4243160⟩,
  ⟨3989648,4243089⟩,
  ⟨3989573,4243019⟩,
  ⟨3989499,4242949⟩,
  ⟨3989424,4242878⟩,
  ⟨3989350,4242808⟩,
  ⟨3989275,4242737⟩,
  ⟨3989201,4242667⟩,
  ⟨3989126,4242597⟩,
  ⟨3989052,4242526⟩,
  ⟨3988978,4242456⟩,
  ⟨3988903,4242386⟩,
  ⟨3988829,4242315⟩,
  ⟨3988754,4242245⟩,
  ⟨3988680,4242175⟩,
  ⟨3988606,4242104⟩,
  ⟨3988531,4242034⟩,
  ⟨3988457,4241964⟩,
  ⟨3988383,4241894⟩,
  ⟨3988308,4241823⟩,
  ⟨3988234,4241753⟩,
  ⟨3988160,4241683⟩,
  ⟨3988085,4241613⟩,
  ⟨3988011,4241542⟩,
  ⟨3987937,4241472⟩,
  ⟨3987863,4241402⟩,
  ⟨3987788,4241332⟩,
  ⟨3987714,4241262⟩,
  ⟨3987640,4241192⟩,
  ⟨3987566,4241121⟩
]

theorem screenA606900Block06368_06400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06368 screenA606900Boundary06400 screenA606900Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6368 screenA606900Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06400_06432 : List CellEndpoint := [
  ⟨3987491,4241051⟩,
  ⟨3987417,4240981⟩,
  ⟨3987343,4240911⟩,
  ⟨3987269,4240841⟩,
  ⟨3987195,4240771⟩,
  ⟨3987120,4240701⟩,
  ⟨3987046,4240631⟩,
  ⟨3986972,4240561⟩,
  ⟨3986898,4240491⟩,
  ⟨3986824,4240421⟩,
  ⟨3986750,4240351⟩,
  ⟨3986676,4240280⟩,
  ⟨3986602,4240210⟩,
  ⟨3986528,4240140⟩,
  ⟨3986454,4240070⟩,
  ⟨3986379,4240000⟩,
  ⟨3986305,4239930⟩,
  ⟨3986231,4239861⟩,
  ⟨3986157,4239791⟩,
  ⟨3986083,4239721⟩,
  ⟨3986009,4239651⟩,
  ⟨3985935,4239581⟩,
  ⟨3985861,4239511⟩,
  ⟨3985787,4239441⟩,
  ⟨3985713,4239371⟩,
  ⟨3985639,4239301⟩,
  ⟨3985565,4239231⟩,
  ⟨3985492,4239161⟩,
  ⟨3985418,4239092⟩,
  ⟨3985344,4239022⟩,
  ⟨3985270,4238952⟩,
  ⟨3985196,4238882⟩
]

theorem screenA606900Block06400_06432 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06400 screenA606900Boundary06432 screenA606900Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6400 screenA606900Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06432_06464 : List CellEndpoint := [
  ⟨3985122,4238812⟩,
  ⟨3985048,4238742⟩,
  ⟨3984974,4238673⟩,
  ⟨3984900,4238603⟩,
  ⟨3984827,4238533⟩,
  ⟨3984753,4238463⟩,
  ⟨3984679,4238393⟩,
  ⟨3984605,4238324⟩,
  ⟨3984531,4238254⟩,
  ⟨3984458,4238184⟩,
  ⟨3984384,4238114⟩,
  ⟨3984310,4238045⟩,
  ⟨3984236,4237975⟩,
  ⟨3984162,4237905⟩,
  ⟨3984089,4237836⟩,
  ⟨3984015,4237766⟩,
  ⟨3983941,4237696⟩,
  ⟨3983868,4237627⟩,
  ⟨3983794,4237557⟩,
  ⟨3983720,4237487⟩,
  ⟨3983646,4237418⟩,
  ⟨3983573,4237348⟩,
  ⟨3983499,4237279⟩,
  ⟨3983425,4237209⟩,
  ⟨3983352,4237139⟩,
  ⟨3983278,4237070⟩,
  ⟨3983205,4237000⟩,
  ⟨3983131,4236931⟩,
  ⟨3983057,4236861⟩,
  ⟨3982984,4236792⟩,
  ⟨3982910,4236722⟩,
  ⟨3982837,4236653⟩
]

theorem screenA606900Block06432_06464 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06432 screenA606900Boundary06464 screenA606900Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6432 screenA606900Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06464_06496 : List CellEndpoint := [
  ⟨3982763,4236583⟩,
  ⟨3982690,4236514⟩,
  ⟨3982616,4236444⟩,
  ⟨3982542,4236375⟩,
  ⟨3982469,4236305⟩,
  ⟨3982395,4236236⟩,
  ⟨3982322,4236166⟩,
  ⟨3982248,4236097⟩,
  ⟨3982175,4236027⟩,
  ⟨3982101,4235958⟩,
  ⟨3982028,4235888⟩,
  ⟨3981955,4235819⟩,
  ⟨3981881,4235750⟩,
  ⟨3981808,4235680⟩,
  ⟨3981734,4235611⟩,
  ⟨3981661,4235542⟩,
  ⟨3981587,4235472⟩,
  ⟨3981514,4235403⟩,
  ⟨3981441,4235334⟩,
  ⟨3981367,4235264⟩,
  ⟨3981294,4235195⟩,
  ⟨3981221,4235126⟩,
  ⟨3981147,4235056⟩,
  ⟨3981074,4234987⟩,
  ⟨3981001,4234918⟩,
  ⟨3980927,4234848⟩,
  ⟨3980854,4234779⟩,
  ⟨3980781,4234710⟩,
  ⟨3980707,4234641⟩,
  ⟨3980634,4234572⟩,
  ⟨3980561,4234502⟩,
  ⟨3980488,4234433⟩
]

theorem screenA606900Block06464_06496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06464 screenA606900Boundary06496 screenA606900Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6464 screenA606900Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06496_06528 : List CellEndpoint := [
  ⟨3980414,4234364⟩,
  ⟨3980341,4234295⟩,
  ⟨3980268,4234226⟩,
  ⟨3980195,4234156⟩,
  ⟨3980121,4234087⟩,
  ⟨3980048,4234018⟩,
  ⟨3979975,4233949⟩,
  ⟨3979902,4233880⟩,
  ⟨3979829,4233811⟩,
  ⟨3979756,4233742⟩,
  ⟨3979682,4233672⟩,
  ⟨3979609,4233603⟩,
  ⟨3979536,4233534⟩,
  ⟨3979463,4233465⟩,
  ⟨3979390,4233396⟩,
  ⟨3979317,4233327⟩,
  ⟨3979244,4233258⟩,
  ⟨3979171,4233189⟩,
  ⟨3979098,4233120⟩,
  ⟨3979025,4233051⟩,
  ⟨3978952,4232982⟩,
  ⟨3978879,4232913⟩,
  ⟨3978806,4232844⟩,
  ⟨3978733,4232775⟩,
  ⟨3978660,4232706⟩,
  ⟨3978587,4232637⟩,
  ⟨3978514,4232568⟩,
  ⟨3978441,4232499⟩,
  ⟨3978368,4232430⟩,
  ⟨3978295,4232361⟩,
  ⟨3978222,4232292⟩,
  ⟨3978149,4232223⟩
]

theorem screenA606900Block06496_06528 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06496 screenA606900Boundary06528 screenA606900Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6496 screenA606900Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06528_06560 : List CellEndpoint := [
  ⟨3978076,4232155⟩,
  ⟨3978003,4232086⟩,
  ⟨3977930,4232017⟩,
  ⟨3977857,4231948⟩,
  ⟨3977784,4231879⟩,
  ⟨3977711,4231810⟩,
  ⟨3977639,4231741⟩,
  ⟨3977566,4231673⟩,
  ⟨3977493,4231604⟩,
  ⟨3977420,4231535⟩,
  ⟨3977347,4231466⟩,
  ⟨3977274,4231397⟩,
  ⟨3977202,4231329⟩,
  ⟨3977129,4231260⟩,
  ⟨3977056,4231191⟩,
  ⟨3976983,4231122⟩,
  ⟨3976910,4231054⟩,
  ⟨3976838,4230985⟩,
  ⟨3976765,4230916⟩,
  ⟨3976692,4230847⟩,
  ⟨3976620,4230779⟩,
  ⟨3976547,4230710⟩,
  ⟨3976474,4230641⟩,
  ⟨3976401,4230573⟩,
  ⟨3976329,4230504⟩,
  ⟨3976256,4230435⟩,
  ⟨3976183,4230367⟩,
  ⟨3976111,4230298⟩,
  ⟨3976038,4230229⟩,
  ⟨3975965,4230161⟩,
  ⟨3975893,4230092⟩,
  ⟨3975820,4230024⟩
]

theorem screenA606900Block06528_06560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06528 screenA606900Boundary06560 screenA606900Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6528 screenA606900Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06560_06592 : List CellEndpoint := [
  ⟨3975748,4229955⟩,
  ⟨3975675,4229886⟩,
  ⟨3975602,4229818⟩,
  ⟨3975530,4229749⟩,
  ⟨3975457,4229681⟩,
  ⟨3975385,4229612⟩,
  ⟨3975312,4229544⟩,
  ⟨3975240,4229475⟩,
  ⟨3975167,4229407⟩,
  ⟨3975095,4229338⟩,
  ⟨3975022,4229270⟩,
  ⟨3974950,4229201⟩,
  ⟨3974877,4229133⟩,
  ⟨3974805,4229064⟩,
  ⟨3974732,4228996⟩,
  ⟨3974660,4228927⟩,
  ⟨3974587,4228859⟩,
  ⟨3974515,4228790⟩,
  ⟨3974442,4228722⟩,
  ⟨3974370,4228654⟩,
  ⟨3974297,4228585⟩,
  ⟨3974225,4228517⟩,
  ⟨3974153,4228448⟩,
  ⟨3974080,4228380⟩,
  ⟨3974008,4228312⟩,
  ⟨3973936,4228243⟩,
  ⟨3973863,4228175⟩,
  ⟨3973791,4228107⟩,
  ⟨3973718,4228038⟩,
  ⟨3973646,4227970⟩,
  ⟨3973574,4227902⟩,
  ⟨3973502,4227833⟩
]

theorem screenA606900Block06560_06592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06560 screenA606900Boundary06592 screenA606900Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6560 screenA606900Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06592_06624 : List CellEndpoint := [
  ⟨3973429,4227765⟩,
  ⟨3973357,4227697⟩,
  ⟨3973285,4227629⟩,
  ⟨3973212,4227560⟩,
  ⟨3973140,4227492⟩,
  ⟨3973068,4227424⟩,
  ⟨3972996,4227356⟩,
  ⟨3972923,4227287⟩,
  ⟨3972851,4227219⟩,
  ⟨3972779,4227151⟩,
  ⟨3972707,4227083⟩,
  ⟨3972635,4227015⟩,
  ⟨3972562,4226946⟩,
  ⟨3972490,4226878⟩,
  ⟨3972418,4226810⟩,
  ⟨3972346,4226742⟩,
  ⟨3972274,4226674⟩,
  ⟨3972202,4226606⟩,
  ⟨3972130,4226538⟩,
  ⟨3972057,4226469⟩,
  ⟨3971985,4226401⟩,
  ⟨3971913,4226333⟩,
  ⟨3971841,4226265⟩,
  ⟨3971769,4226197⟩,
  ⟨3971697,4226129⟩,
  ⟨3971625,4226061⟩,
  ⟨3971553,4225993⟩,
  ⟨3971481,4225925⟩,
  ⟨3971409,4225857⟩,
  ⟨3971337,4225789⟩,
  ⟨3971265,4225721⟩,
  ⟨3971193,4225653⟩
]

theorem screenA606900Block06592_06624 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06592 screenA606900Boundary06624 screenA606900Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6592 screenA606900Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06624_06656 : List CellEndpoint := [
  ⟨3971121,4225585⟩,
  ⟨3971049,4225517⟩,
  ⟨3970977,4225449⟩,
  ⟨3970905,4225381⟩,
  ⟨3970833,4225313⟩,
  ⟨3970761,4225245⟩,
  ⟨3970689,4225177⟩,
  ⟨3970617,4225109⟩,
  ⟨3970545,4225041⟩,
  ⟨3970473,4224973⟩,
  ⟨3970401,4224905⟩,
  ⟨3970330,4224838⟩,
  ⟨3970258,4224770⟩,
  ⟨3970186,4224702⟩,
  ⟨3970114,4224634⟩,
  ⟨3970042,4224566⟩,
  ⟨3969970,4224498⟩,
  ⟨3969898,4224430⟩,
  ⟨3969827,4224363⟩,
  ⟨3969755,4224295⟩,
  ⟨3969683,4224227⟩,
  ⟨3969611,4224159⟩,
  ⟨3969540,4224091⟩,
  ⟨3969468,4224024⟩,
  ⟨3969396,4223956⟩,
  ⟨3969324,4223888⟩,
  ⟨3969253,4223820⟩,
  ⟨3969181,4223753⟩,
  ⟨3969109,4223685⟩,
  ⟨3969037,4223617⟩,
  ⟨3968966,4223549⟩,
  ⟨3968894,4223482⟩
]

theorem screenA606900Block06624_06656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06624 screenA606900Boundary06656 screenA606900Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6624 screenA606900Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06144_06208 : List CellEndpoint := screenA606900Rows06144_06176++screenA606900Rows06176_06208
theorem screenA606900Block06144_06208 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06144 screenA606900Boundary06208 screenA606900Rows06144_06208 :=
  screenA606900Block06144_06176.append screenA606900Block06176_06208

def screenA606900Rows06208_06272 : List CellEndpoint := screenA606900Rows06208_06240++screenA606900Rows06240_06272
theorem screenA606900Block06208_06272 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06208 screenA606900Boundary06272 screenA606900Rows06208_06272 :=
  screenA606900Block06208_06240.append screenA606900Block06240_06272

def screenA606900Rows06144_06272 : List CellEndpoint := screenA606900Rows06144_06208++screenA606900Rows06208_06272
theorem screenA606900Block06144_06272 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06144 screenA606900Boundary06272 screenA606900Rows06144_06272 :=
  screenA606900Block06144_06208.append screenA606900Block06208_06272

def screenA606900Rows06272_06336 : List CellEndpoint := screenA606900Rows06272_06304++screenA606900Rows06304_06336
theorem screenA606900Block06272_06336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06272 screenA606900Boundary06336 screenA606900Rows06272_06336 :=
  screenA606900Block06272_06304.append screenA606900Block06304_06336

def screenA606900Rows06336_06400 : List CellEndpoint := screenA606900Rows06336_06368++screenA606900Rows06368_06400
theorem screenA606900Block06336_06400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06336 screenA606900Boundary06400 screenA606900Rows06336_06400 :=
  screenA606900Block06336_06368.append screenA606900Block06368_06400

def screenA606900Rows06272_06400 : List CellEndpoint := screenA606900Rows06272_06336++screenA606900Rows06336_06400
theorem screenA606900Block06272_06400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06272 screenA606900Boundary06400 screenA606900Rows06272_06400 :=
  screenA606900Block06272_06336.append screenA606900Block06336_06400

def screenA606900Rows06144_06400 : List CellEndpoint := screenA606900Rows06144_06272++screenA606900Rows06272_06400
theorem screenA606900Block06144_06400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06144 screenA606900Boundary06400 screenA606900Rows06144_06400 :=
  screenA606900Block06144_06272.append screenA606900Block06272_06400

def screenA606900Rows06400_06464 : List CellEndpoint := screenA606900Rows06400_06432++screenA606900Rows06432_06464
theorem screenA606900Block06400_06464 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06400 screenA606900Boundary06464 screenA606900Rows06400_06464 :=
  screenA606900Block06400_06432.append screenA606900Block06432_06464

def screenA606900Rows06464_06528 : List CellEndpoint := screenA606900Rows06464_06496++screenA606900Rows06496_06528
theorem screenA606900Block06464_06528 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06464 screenA606900Boundary06528 screenA606900Rows06464_06528 :=
  screenA606900Block06464_06496.append screenA606900Block06496_06528

def screenA606900Rows06400_06528 : List CellEndpoint := screenA606900Rows06400_06464++screenA606900Rows06464_06528
theorem screenA606900Block06400_06528 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06400 screenA606900Boundary06528 screenA606900Rows06400_06528 :=
  screenA606900Block06400_06464.append screenA606900Block06464_06528

def screenA606900Rows06528_06592 : List CellEndpoint := screenA606900Rows06528_06560++screenA606900Rows06560_06592
theorem screenA606900Block06528_06592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06528 screenA606900Boundary06592 screenA606900Rows06528_06592 :=
  screenA606900Block06528_06560.append screenA606900Block06560_06592

def screenA606900Rows06592_06656 : List CellEndpoint := screenA606900Rows06592_06624++screenA606900Rows06624_06656
theorem screenA606900Block06592_06656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06592 screenA606900Boundary06656 screenA606900Rows06592_06656 :=
  screenA606900Block06592_06624.append screenA606900Block06624_06656

def screenA606900Rows06528_06656 : List CellEndpoint := screenA606900Rows06528_06592++screenA606900Rows06592_06656
theorem screenA606900Block06528_06656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06528 screenA606900Boundary06656 screenA606900Rows06528_06656 :=
  screenA606900Block06528_06592.append screenA606900Block06592_06656

def screenA606900Rows06400_06656 : List CellEndpoint := screenA606900Rows06400_06528++screenA606900Rows06528_06656
theorem screenA606900Block06400_06656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06400 screenA606900Boundary06656 screenA606900Rows06400_06656 :=
  screenA606900Block06400_06528.append screenA606900Block06528_06656

def screenA606900Rows06144_06656 : List CellEndpoint := screenA606900Rows06144_06400++screenA606900Rows06400_06656
theorem screenA606900Block06144_06656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06144 screenA606900Boundary06656 screenA606900Rows06144_06656 :=
  screenA606900Block06144_06400.append screenA606900Block06400_06656

end V8.RealModel.ScreenGrid
