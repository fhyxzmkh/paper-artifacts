import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows06144_06176 : List CellEndpoint := [
  ⟨3995117,4248261⟩,
  ⟨3995040,4248188⟩,
  ⟨3994963,4248115⟩,
  ⟨3994886,4248042⟩,
  ⟨3994808,4247969⟩,
  ⟨3994731,4247896⟩,
  ⟨3994654,4247823⟩,
  ⟨3994577,4247750⟩,
  ⟨3994500,4247678⟩,
  ⟨3994423,4247605⟩,
  ⟨3994346,4247532⟩,
  ⟨3994269,4247459⟩,
  ⟨3994192,4247386⟩,
  ⟨3994115,4247313⟩,
  ⟨3994038,4247241⟩,
  ⟨3993961,4247168⟩,
  ⟨3993884,4247095⟩,
  ⟨3993807,4247022⟩,
  ⟨3993730,4246950⟩,
  ⟨3993653,4246877⟩,
  ⟨3993576,4246804⟩,
  ⟨3993499,4246731⟩,
  ⟨3993422,4246659⟩,
  ⟨3993345,4246586⟩,
  ⟨3993268,4246513⟩,
  ⟨3993191,4246441⟩,
  ⟨3993115,4246368⟩,
  ⟨3993038,4246295⟩,
  ⟨3992961,4246223⟩,
  ⟨3992884,4246150⟩,
  ⟨3992807,4246077⟩,
  ⟨3992730,4246005⟩
]

theorem screenB577900Block06144_06176 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06144 screenB577900Boundary06176 screenB577900Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6144 screenB577900Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06176_06208 : List CellEndpoint := [
  ⟨3992654,4245932⟩,
  ⟨3992577,4245860⟩,
  ⟨3992500,4245787⟩,
  ⟨3992423,4245714⟩,
  ⟨3992346,4245642⟩,
  ⟨3992270,4245569⟩,
  ⟨3992193,4245497⟩,
  ⟨3992116,4245424⟩,
  ⟨3992039,4245352⟩,
  ⟨3991963,4245279⟩,
  ⟨3991886,4245207⟩,
  ⟨3991809,4245134⟩,
  ⟨3991733,4245062⟩,
  ⟨3991656,4244989⟩,
  ⟨3991579,4244917⟩,
  ⟨3991503,4244844⟩,
  ⟨3991426,4244772⟩,
  ⟨3991349,4244699⟩,
  ⟨3991273,4244627⟩,
  ⟨3991196,4244555⟩,
  ⟨3991120,4244482⟩,
  ⟨3991043,4244410⟩,
  ⟨3990967,4244338⟩,
  ⟨3990890,4244265⟩,
  ⟨3990813,4244193⟩,
  ⟨3990737,4244120⟩,
  ⟨3990660,4244048⟩,
  ⟨3990584,4243976⟩,
  ⟨3990507,4243903⟩,
  ⟨3990431,4243831⟩,
  ⟨3990354,4243759⟩,
  ⟨3990278,4243687⟩
]

theorem screenB577900Block06176_06208 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06176 screenB577900Boundary06208 screenB577900Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6176 screenB577900Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06208_06240 : List CellEndpoint := [
  ⟨3990201,4243614⟩,
  ⟨3990125,4243542⟩,
  ⟨3990049,4243470⟩,
  ⟨3989972,4243398⟩,
  ⟨3989896,4243325⟩,
  ⟨3989819,4243253⟩,
  ⟨3989743,4243181⟩,
  ⟨3989667,4243109⟩,
  ⟨3989590,4243037⟩,
  ⟨3989514,4242964⟩,
  ⟨3989437,4242892⟩,
  ⟨3989361,4242820⟩,
  ⟨3989285,4242748⟩,
  ⟨3989208,4242676⟩,
  ⟨3989132,4242604⟩,
  ⟨3989056,4242532⟩,
  ⟨3988980,4242460⟩,
  ⟨3988903,4242387⟩,
  ⟨3988827,4242315⟩,
  ⟨3988751,4242243⟩,
  ⟨3988675,4242171⟩,
  ⟨3988598,4242099⟩,
  ⟨3988522,4242027⟩,
  ⟨3988446,4241955⟩,
  ⟨3988370,4241883⟩,
  ⟨3988293,4241811⟩,
  ⟨3988217,4241739⟩,
  ⟨3988141,4241667⟩,
  ⟨3988065,4241595⟩,
  ⟨3987989,4241523⟩,
  ⟨3987913,4241451⟩,
  ⟨3987837,4241379⟩
]

theorem screenB577900Block06208_06240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06208 screenB577900Boundary06240 screenB577900Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6208 screenB577900Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06240_06272 : List CellEndpoint := [
  ⟨3987760,4241307⟩,
  ⟨3987684,4241235⟩,
  ⟨3987608,4241164⟩,
  ⟨3987532,4241092⟩,
  ⟨3987456,4241020⟩,
  ⟨3987380,4240948⟩,
  ⟨3987304,4240876⟩,
  ⟨3987228,4240804⟩,
  ⟨3987152,4240732⟩,
  ⟨3987076,4240660⟩,
  ⟨3987000,4240589⟩,
  ⟨3986924,4240517⟩,
  ⟨3986848,4240445⟩,
  ⟨3986772,4240373⟩,
  ⟨3986696,4240301⟩,
  ⟨3986620,4240230⟩,
  ⟨3986544,4240158⟩,
  ⟨3986468,4240086⟩,
  ⟨3986392,4240014⟩,
  ⟨3986316,4239943⟩,
  ⟨3986241,4239871⟩,
  ⟨3986165,4239799⟩,
  ⟨3986089,4239728⟩,
  ⟨3986013,4239656⟩,
  ⟨3985937,4239584⟩,
  ⟨3985861,4239512⟩,
  ⟨3985785,4239441⟩,
  ⟨3985710,4239369⟩,
  ⟨3985634,4239298⟩,
  ⟨3985558,4239226⟩,
  ⟨3985482,4239154⟩,
  ⟨3985406,4239083⟩
]

theorem screenB577900Block06240_06272 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06240 screenB577900Boundary06272 screenB577900Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6240 screenB577900Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06272_06304 : List CellEndpoint := [
  ⟨3985331,4239011⟩,
  ⟨3985255,4238939⟩,
  ⟨3985179,4238868⟩,
  ⟨3985103,4238796⟩,
  ⟨3985028,4238725⟩,
  ⟨3984952,4238653⟩,
  ⟨3984876,4238582⟩,
  ⟨3984801,4238510⟩,
  ⟨3984725,4238439⟩,
  ⟨3984649,4238367⟩,
  ⟨3984574,4238296⟩,
  ⟨3984498,4238224⟩,
  ⟨3984422,4238153⟩,
  ⟨3984347,4238081⟩,
  ⟨3984271,4238010⟩,
  ⟨3984195,4237938⟩,
  ⟨3984120,4237867⟩,
  ⟨3984044,4237795⟩,
  ⟨3983969,4237724⟩,
  ⟨3983893,4237653⟩,
  ⟨3983818,4237581⟩,
  ⟨3983742,4237510⟩,
  ⟨3983666,4237438⟩,
  ⟨3983591,4237367⟩,
  ⟨3983515,4237296⟩,
  ⟨3983440,4237224⟩,
  ⟨3983364,4237153⟩,
  ⟨3983289,4237082⟩,
  ⟨3983214,4237010⟩,
  ⟨3983138,4236939⟩,
  ⟨3983063,4236868⟩,
  ⟨3982987,4236797⟩
]

theorem screenB577900Block06272_06304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06272 screenB577900Boundary06304 screenB577900Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6272 screenB577900Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06304_06336 : List CellEndpoint := [
  ⟨3982912,4236725⟩,
  ⟨3982836,4236654⟩,
  ⟨3982761,4236583⟩,
  ⟨3982686,4236512⟩,
  ⟨3982610,4236440⟩,
  ⟨3982535,4236369⟩,
  ⟨3982459,4236298⟩,
  ⟨3982384,4236227⟩,
  ⟨3982309,4236156⟩,
  ⟨3982233,4236084⟩,
  ⟨3982158,4236013⟩,
  ⟨3982083,4235942⟩,
  ⟨3982007,4235871⟩,
  ⟨3981932,4235800⟩,
  ⟨3981857,4235729⟩,
  ⟨3981782,4235657⟩,
  ⟨3981706,4235586⟩,
  ⟨3981631,4235515⟩,
  ⟨3981556,4235444⟩,
  ⟨3981481,4235373⟩,
  ⟨3981405,4235302⟩,
  ⟨3981330,4235231⟩,
  ⟨3981255,4235160⟩,
  ⟨3981180,4235089⟩,
  ⟨3981105,4235018⟩,
  ⟨3981030,4234947⟩,
  ⟨3980954,4234876⟩,
  ⟨3980879,4234805⟩,
  ⟨3980804,4234734⟩,
  ⟨3980729,4234663⟩,
  ⟨3980654,4234592⟩,
  ⟨3980579,4234521⟩
]

theorem screenB577900Block06304_06336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06304 screenB577900Boundary06336 screenB577900Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6304 screenB577900Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06336_06368 : List CellEndpoint := [
  ⟨3980504,4234450⟩,
  ⟨3980429,4234379⟩,
  ⟨3980354,4234308⟩,
  ⟨3980278,4234237⟩,
  ⟨3980203,4234166⟩,
  ⟨3980128,4234095⟩,
  ⟨3980053,4234025⟩,
  ⟨3979978,4233954⟩,
  ⟨3979903,4233883⟩,
  ⟨3979828,4233812⟩,
  ⟨3979753,4233741⟩,
  ⟨3979678,4233670⟩,
  ⟨3979603,4233599⟩,
  ⟨3979528,4233529⟩,
  ⟨3979454,4233458⟩,
  ⟨3979379,4233387⟩,
  ⟨3979304,4233316⟩,
  ⟨3979229,4233245⟩,
  ⟨3979154,4233175⟩,
  ⟨3979079,4233104⟩,
  ⟨3979004,4233033⟩,
  ⟨3978929,4232962⟩,
  ⟨3978854,4232892⟩,
  ⟨3978780,4232821⟩,
  ⟨3978705,4232750⟩,
  ⟨3978630,4232680⟩,
  ⟨3978555,4232609⟩,
  ⟨3978480,4232538⟩,
  ⟨3978405,4232468⟩,
  ⟨3978331,4232397⟩,
  ⟨3978256,4232326⟩,
  ⟨3978181,4232256⟩
]

theorem screenB577900Block06336_06368 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06336 screenB577900Boundary06368 screenB577900Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6336 screenB577900Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06368_06400 : List CellEndpoint := [
  ⟨3978106,4232185⟩,
  ⟨3978032,4232114⟩,
  ⟨3977957,4232044⟩,
  ⟨3977882,4231973⟩,
  ⟨3977807,4231903⟩,
  ⟨3977733,4231832⟩,
  ⟨3977658,4231762⟩,
  ⟨3977583,4231691⟩,
  ⟨3977509,4231620⟩,
  ⟨3977434,4231550⟩,
  ⟨3977359,4231479⟩,
  ⟨3977285,4231409⟩,
  ⟨3977210,4231338⟩,
  ⟨3977135,4231268⟩,
  ⟨3977061,4231197⟩,
  ⟨3976986,4231127⟩,
  ⟨3976912,4231056⟩,
  ⟨3976837,4230986⟩,
  ⟨3976763,4230916⟩,
  ⟨3976688,4230845⟩,
  ⟨3976613,4230775⟩,
  ⟨3976539,4230704⟩,
  ⟨3976464,4230634⟩,
  ⟨3976390,4230563⟩,
  ⟨3976315,4230493⟩,
  ⟨3976241,4230423⟩,
  ⟨3976166,4230352⟩,
  ⟨3976092,4230282⟩,
  ⟨3976017,4230212⟩,
  ⟨3975943,4230141⟩,
  ⟨3975869,4230071⟩,
  ⟨3975794,4230001⟩
]

theorem screenB577900Block06368_06400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06368 screenB577900Boundary06400 screenB577900Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6368 screenB577900Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06400_06432 : List CellEndpoint := [
  ⟨3975720,4229930⟩,
  ⟨3975645,4229860⟩,
  ⟨3975571,4229790⟩,
  ⟨3975496,4229720⟩,
  ⟨3975422,4229649⟩,
  ⟨3975348,4229579⟩,
  ⟨3975273,4229509⟩,
  ⟨3975199,4229439⟩,
  ⟨3975125,4229368⟩,
  ⟨3975050,4229298⟩,
  ⟨3974976,4229228⟩,
  ⟨3974902,4229158⟩,
  ⟨3974827,4229088⟩,
  ⟨3974753,4229017⟩,
  ⟨3974679,4228947⟩,
  ⟨3974605,4228877⟩,
  ⟨3974530,4228807⟩,
  ⟨3974456,4228737⟩,
  ⟨3974382,4228667⟩,
  ⟨3974308,4228596⟩,
  ⟨3974233,4228526⟩,
  ⟨3974159,4228456⟩,
  ⟨3974085,4228386⟩,
  ⟨3974011,4228316⟩,
  ⟨3973937,4228246⟩,
  ⟨3973862,4228176⟩,
  ⟨3973788,4228106⟩,
  ⟨3973714,4228036⟩,
  ⟨3973640,4227966⟩,
  ⟨3973566,4227896⟩,
  ⟨3973492,4227826⟩,
  ⟨3973418,4227756⟩
]

theorem screenB577900Block06400_06432 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06400 screenB577900Boundary06432 screenB577900Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6400 screenB577900Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06432_06464 : List CellEndpoint := [
  ⟨3973344,4227686⟩,
  ⟨3973269,4227616⟩,
  ⟨3973195,4227546⟩,
  ⟨3973121,4227476⟩,
  ⟨3973047,4227406⟩,
  ⟨3972973,4227336⟩,
  ⟨3972899,4227266⟩,
  ⟨3972825,4227196⟩,
  ⟨3972751,4227126⟩,
  ⟨3972677,4227056⟩,
  ⟨3972603,4226987⟩,
  ⟨3972529,4226917⟩,
  ⟨3972455,4226847⟩,
  ⟨3972381,4226777⟩,
  ⟨3972307,4226707⟩,
  ⟨3972233,4226637⟩,
  ⟨3972159,4226567⟩,
  ⟨3972085,4226498⟩,
  ⟨3972012,4226428⟩,
  ⟨3971938,4226358⟩,
  ⟨3971864,4226288⟩,
  ⟨3971790,4226218⟩,
  ⟨3971716,4226149⟩,
  ⟨3971642,4226079⟩,
  ⟨3971568,4226009⟩,
  ⟨3971494,4225939⟩,
  ⟨3971421,4225870⟩,
  ⟨3971347,4225800⟩,
  ⟨3971273,4225730⟩,
  ⟨3971199,4225660⟩,
  ⟨3971125,4225591⟩,
  ⟨3971052,4225521⟩
]

theorem screenB577900Block06432_06464 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06432 screenB577900Boundary06464 screenB577900Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6432 screenB577900Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06464_06496 : List CellEndpoint := [
  ⟨3970978,4225451⟩,
  ⟨3970904,4225382⟩,
  ⟨3970830,4225312⟩,
  ⟨3970757,4225242⟩,
  ⟨3970683,4225173⟩,
  ⟨3970609,4225103⟩,
  ⟨3970535,4225034⟩,
  ⟨3970462,4224964⟩,
  ⟨3970388,4224894⟩,
  ⟨3970314,4224825⟩,
  ⟨3970241,4224755⟩,
  ⟨3970167,4224686⟩,
  ⟨3970093,4224616⟩,
  ⟨3970020,4224547⟩,
  ⟨3969946,4224477⟩,
  ⟨3969872,4224407⟩,
  ⟨3969799,4224338⟩,
  ⟨3969725,4224268⟩,
  ⟨3969652,4224199⟩,
  ⟨3969578,4224129⟩,
  ⟨3969504,4224060⟩,
  ⟨3969431,4223990⟩,
  ⟨3969357,4223921⟩,
  ⟨3969284,4223852⟩,
  ⟨3969210,4223782⟩,
  ⟨3969137,4223713⟩,
  ⟨3969063,4223643⟩,
  ⟨3968990,4223574⟩,
  ⟨3968916,4223504⟩,
  ⟨3968843,4223435⟩,
  ⟨3968769,4223366⟩,
  ⟨3968696,4223296⟩
]

theorem screenB577900Block06464_06496 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06464 screenB577900Boundary06496 screenB577900Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6464 screenB577900Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06496_06528 : List CellEndpoint := [
  ⟨3968622,4223227⟩,
  ⟨3968549,4223158⟩,
  ⟨3968476,4223088⟩,
  ⟨3968402,4223019⟩,
  ⟨3968329,4222950⟩,
  ⟨3968255,4222880⟩,
  ⟨3968182,4222811⟩,
  ⟨3968109,4222742⟩,
  ⟨3968035,4222672⟩,
  ⟨3967962,4222603⟩,
  ⟨3967888,4222534⟩,
  ⟨3967815,4222465⟩,
  ⟨3967742,4222395⟩,
  ⟨3967668,4222326⟩,
  ⟨3967595,4222257⟩,
  ⟨3967522,4222188⟩,
  ⟨3967449,4222118⟩,
  ⟨3967375,4222049⟩,
  ⟨3967302,4221980⟩,
  ⟨3967229,4221911⟩,
  ⟨3967155,4221842⟩,
  ⟨3967082,4221772⟩,
  ⟨3967009,4221703⟩,
  ⟨3966936,4221634⟩,
  ⟨3966863,4221565⟩,
  ⟨3966789,4221496⟩,
  ⟨3966716,4221427⟩,
  ⟨3966643,4221358⟩,
  ⟨3966570,4221289⟩,
  ⟨3966497,4221219⟩,
  ⟨3966424,4221150⟩,
  ⟨3966350,4221081⟩
]

theorem screenB577900Block06496_06528 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06496 screenB577900Boundary06528 screenB577900Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6496 screenB577900Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06528_06560 : List CellEndpoint := [
  ⟨3966277,4221012⟩,
  ⟨3966204,4220943⟩,
  ⟨3966131,4220874⟩,
  ⟨3966058,4220805⟩,
  ⟨3965985,4220736⟩,
  ⟨3965912,4220667⟩,
  ⟨3965839,4220598⟩,
  ⟨3965766,4220529⟩,
  ⟨3965693,4220460⟩,
  ⟨3965619,4220391⟩,
  ⟨3965546,4220322⟩,
  ⟨3965473,4220253⟩,
  ⟨3965400,4220184⟩,
  ⟨3965327,4220115⟩,
  ⟨3965254,4220046⟩,
  ⟨3965181,4219978⟩,
  ⟨3965108,4219909⟩,
  ⟨3965035,4219840⟩,
  ⟨3964962,4219771⟩,
  ⟨3964890,4219702⟩,
  ⟨3964817,4219633⟩,
  ⟨3964744,4219564⟩,
  ⟨3964671,4219495⟩,
  ⟨3964598,4219427⟩,
  ⟨3964525,4219358⟩,
  ⟨3964452,4219289⟩,
  ⟨3964379,4219220⟩,
  ⟨3964306,4219151⟩,
  ⟨3964233,4219083⟩,
  ⟨3964161,4219014⟩,
  ⟨3964088,4218945⟩,
  ⟨3964015,4218876⟩
]

theorem screenB577900Block06528_06560 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06528 screenB577900Boundary06560 screenB577900Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6528 screenB577900Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06560_06592 : List CellEndpoint := [
  ⟨3963942,4218807⟩,
  ⟨3963869,4218739⟩,
  ⟨3963797,4218670⟩,
  ⟨3963724,4218601⟩,
  ⟨3963651,4218533⟩,
  ⟨3963578,4218464⟩,
  ⟨3963505,4218395⟩,
  ⟨3963433,4218326⟩,
  ⟨3963360,4218258⟩,
  ⟨3963287,4218189⟩,
  ⟨3963214,4218120⟩,
  ⟨3963142,4218052⟩,
  ⟨3963069,4217983⟩,
  ⟨3962996,4217914⟩,
  ⟨3962924,4217846⟩,
  ⟨3962851,4217777⟩,
  ⟨3962778,4217709⟩,
  ⟨3962706,4217640⟩,
  ⟨3962633,4217571⟩,
  ⟨3962560,4217503⟩,
  ⟨3962488,4217434⟩,
  ⟨3962415,4217366⟩,
  ⟨3962343,4217297⟩,
  ⟨3962270,4217229⟩,
  ⟨3962197,4217160⟩,
  ⟨3962125,4217092⟩,
  ⟨3962052,4217023⟩,
  ⟨3961980,4216955⟩,
  ⟨3961907,4216886⟩,
  ⟨3961835,4216818⟩,
  ⟨3961762,4216749⟩,
  ⟨3961690,4216681⟩
]

theorem screenB577900Block06560_06592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06560 screenB577900Boundary06592 screenB577900Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6560 screenB577900Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06592_06624 : List CellEndpoint := [
  ⟨3961617,4216612⟩,
  ⟨3961545,4216544⟩,
  ⟨3961472,4216475⟩,
  ⟨3961400,4216407⟩,
  ⟨3961327,4216339⟩,
  ⟨3961255,4216270⟩,
  ⟨3961182,4216202⟩,
  ⟨3961110,4216133⟩,
  ⟨3961037,4216065⟩,
  ⟨3960965,4215997⟩,
  ⟨3960893,4215928⟩,
  ⟨3960820,4215860⟩,
  ⟨3960748,4215792⟩,
  ⟨3960675,4215723⟩,
  ⟨3960603,4215655⟩,
  ⟨3960531,4215587⟩,
  ⟨3960458,4215518⟩,
  ⟨3960386,4215450⟩,
  ⟨3960314,4215382⟩,
  ⟨3960241,4215313⟩,
  ⟨3960169,4215245⟩,
  ⟨3960097,4215177⟩,
  ⟨3960024,4215109⟩,
  ⟨3959952,4215040⟩,
  ⟨3959880,4214972⟩,
  ⟨3959808,4214904⟩,
  ⟨3959735,4214836⟩,
  ⟨3959663,4214768⟩,
  ⟨3959591,4214699⟩,
  ⟨3959519,4214631⟩,
  ⟨3959446,4214563⟩,
  ⟨3959374,4214495⟩
]

theorem screenB577900Block06592_06624 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06592 screenB577900Boundary06624 screenB577900Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6592 screenB577900Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06624_06656 : List CellEndpoint := [
  ⟨3959302,4214427⟩,
  ⟨3959230,4214359⟩,
  ⟨3959158,4214290⟩,
  ⟨3959086,4214222⟩,
  ⟨3959013,4214154⟩,
  ⟨3958941,4214086⟩,
  ⟨3958869,4214018⟩,
  ⟨3958797,4213950⟩,
  ⟨3958725,4213882⟩,
  ⟨3958653,4213814⟩,
  ⟨3958581,4213746⟩,
  ⟨3958509,4213678⟩,
  ⟨3958436,4213610⟩,
  ⟨3958364,4213542⟩,
  ⟨3958292,4213474⟩,
  ⟨3958220,4213406⟩,
  ⟨3958148,4213337⟩,
  ⟨3958076,4213270⟩,
  ⟨3958004,4213202⟩,
  ⟨3957932,4213134⟩,
  ⟨3957860,4213066⟩,
  ⟨3957788,4212998⟩,
  ⟨3957716,4212930⟩,
  ⟨3957644,4212862⟩,
  ⟨3957572,4212794⟩,
  ⟨3957500,4212726⟩,
  ⟨3957428,4212658⟩,
  ⟨3957356,4212590⟩,
  ⟨3957284,4212522⟩,
  ⟨3957212,4212454⟩,
  ⟨3957141,4212386⟩,
  ⟨3957069,4212319⟩
]

theorem screenB577900Block06624_06656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06624 screenB577900Boundary06656 screenB577900Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6624 screenB577900Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06656_06688 : List CellEndpoint := [
  ⟨3956997,4212251⟩,
  ⟨3956925,4212183⟩,
  ⟨3956853,4212115⟩,
  ⟨3956781,4212047⟩,
  ⟨3956709,4211979⟩,
  ⟨3956637,4211911⟩,
  ⟨3956566,4211844⟩,
  ⟨3956494,4211776⟩,
  ⟨3956422,4211708⟩,
  ⟨3956350,4211640⟩,
  ⟨3956278,4211573⟩,
  ⟨3956207,4211505⟩,
  ⟨3956135,4211437⟩,
  ⟨3956063,4211369⟩,
  ⟨3955991,4211302⟩,
  ⟨3955920,4211234⟩,
  ⟨3955848,4211166⟩,
  ⟨3955776,4211098⟩,
  ⟨3955704,4211031⟩,
  ⟨3955633,4210963⟩,
  ⟨3955561,4210895⟩,
  ⟨3955489,4210828⟩,
  ⟨3955418,4210760⟩,
  ⟨3955346,4210692⟩,
  ⟨3955274,4210625⟩,
  ⟨3955203,4210557⟩,
  ⟨3955131,4210490⟩,
  ⟨3955059,4210422⟩,
  ⟨3954988,4210354⟩,
  ⟨3954916,4210287⟩,
  ⟨3954844,4210219⟩,
  ⟨3954773,4210152⟩
]

theorem screenB577900Block06656_06688 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06656 screenB577900Boundary06688 screenB577900Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6656 screenB577900Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06688_06720 : List CellEndpoint := [
  ⟨3954701,4210084⟩,
  ⟨3954630,4210016⟩,
  ⟨3954558,4209949⟩,
  ⟨3954487,4209881⟩,
  ⟨3954415,4209814⟩,
  ⟨3954343,4209746⟩,
  ⟨3954272,4209679⟩,
  ⟨3954200,4209611⟩,
  ⟨3954129,4209544⟩,
  ⟨3954057,4209476⟩,
  ⟨3953986,4209409⟩,
  ⟨3953914,4209341⟩,
  ⟨3953843,4209274⟩,
  ⟨3953771,4209206⟩,
  ⟨3953700,4209139⟩,
  ⟨3953629,4209072⟩,
  ⟨3953557,4209004⟩,
  ⟨3953486,4208937⟩,
  ⟨3953414,4208869⟩,
  ⟨3953343,4208802⟩,
  ⟨3953271,4208735⟩,
  ⟨3953200,4208667⟩,
  ⟨3953129,4208600⟩,
  ⟨3953057,4208533⟩,
  ⟨3952986,4208465⟩,
  ⟨3952915,4208398⟩,
  ⟨3952843,4208331⟩,
  ⟨3952772,4208263⟩,
  ⟨3952701,4208196⟩,
  ⟨3952629,4208129⟩,
  ⟨3952558,4208061⟩,
  ⟨3952487,4207994⟩
]

theorem screenB577900Block06688_06720 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06688 screenB577900Boundary06720 screenB577900Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6688 screenB577900Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06720_06752 : List CellEndpoint := [
  ⟨3952415,4207927⟩,
  ⟨3952344,4207859⟩,
  ⟨3952273,4207792⟩,
  ⟨3952202,4207725⟩,
  ⟨3952130,4207658⟩,
  ⟨3952059,4207590⟩,
  ⟨3951988,4207523⟩,
  ⟨3951917,4207456⟩,
  ⟨3951845,4207389⟩,
  ⟨3951774,4207322⟩,
  ⟨3951703,4207254⟩,
  ⟨3951632,4207187⟩,
  ⟨3951561,4207120⟩,
  ⟨3951490,4207053⟩,
  ⟨3951418,4206986⟩,
  ⟨3951347,4206919⟩,
  ⟨3951276,4206852⟩,
  ⟨3951205,4206784⟩,
  ⟨3951134,4206717⟩,
  ⟨3951063,4206650⟩,
  ⟨3950992,4206583⟩,
  ⟨3950921,4206516⟩,
  ⟨3950850,4206449⟩,
  ⟨3950778,4206382⟩,
  ⟨3950707,4206315⟩,
  ⟨3950636,4206248⟩,
  ⟨3950565,4206181⟩,
  ⟨3950494,4206114⟩,
  ⟨3950423,4206047⟩,
  ⟨3950352,4205980⟩,
  ⟨3950281,4205913⟩,
  ⟨3950210,4205846⟩
]

theorem screenB577900Block06720_06752 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06720 screenB577900Boundary06752 screenB577900Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6720 screenB577900Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06752_06784 : List CellEndpoint := [
  ⟨3950139,4205779⟩,
  ⟨3950068,4205712⟩,
  ⟨3949997,4205645⟩,
  ⟨3949926,4205578⟩,
  ⟨3949855,4205511⟩,
  ⟨3949784,4205444⟩,
  ⟨3949713,4205377⟩,
  ⟨3949642,4205310⟩,
  ⟨3949572,4205243⟩,
  ⟨3949501,4205176⟩,
  ⟨3949430,4205109⟩,
  ⟨3949359,4205042⟩,
  ⟨3949288,4204976⟩,
  ⟨3949217,4204909⟩,
  ⟨3949146,4204842⟩,
  ⟨3949075,4204775⟩,
  ⟨3949005,4204708⟩,
  ⟨3948934,4204641⟩,
  ⟨3948863,4204574⟩,
  ⟨3948792,4204508⟩,
  ⟨3948721,4204441⟩,
  ⟨3948650,4204374⟩,
  ⟨3948580,4204307⟩,
  ⟨3948509,4204240⟩,
  ⟨3948438,4204174⟩,
  ⟨3948367,4204107⟩,
  ⟨3948297,4204040⟩,
  ⟨3948226,4203973⟩,
  ⟨3948155,4203907⟩,
  ⟨3948084,4203840⟩,
  ⟨3948014,4203773⟩,
  ⟨3947943,4203706⟩
]

theorem screenB577900Block06752_06784 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06752 screenB577900Boundary06784 screenB577900Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6752 screenB577900Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06784_06816 : List CellEndpoint := [
  ⟨3947872,4203640⟩,
  ⟨3947802,4203573⟩,
  ⟨3947731,4203506⟩,
  ⟨3947660,4203440⟩,
  ⟨3947590,4203373⟩,
  ⟨3947519,4203306⟩,
  ⟨3947448,4203240⟩,
  ⟨3947378,4203173⟩,
  ⟨3947307,4203106⟩,
  ⟨3947236,4203040⟩,
  ⟨3947166,4202973⟩,
  ⟨3947095,4202907⟩,
  ⟨3947025,4202840⟩,
  ⟨3946954,4202773⟩,
  ⟨3946883,4202707⟩,
  ⟨3946813,4202640⟩,
  ⟨3946742,4202574⟩,
  ⟨3946672,4202507⟩,
  ⟨3946601,4202441⟩,
  ⟨3946531,4202374⟩,
  ⟨3946460,4202308⟩,
  ⟨3946390,4202241⟩,
  ⟨3946319,4202175⟩,
  ⟨3946249,4202108⟩,
  ⟨3946178,4202042⟩,
  ⟨3946108,4201975⟩,
  ⟨3946037,4201909⟩,
  ⟨3945967,4201842⟩,
  ⟨3945896,4201776⟩,
  ⟨3945826,4201709⟩,
  ⟨3945756,4201643⟩,
  ⟨3945685,4201576⟩
]

theorem screenB577900Block06784_06816 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06784 screenB577900Boundary06816 screenB577900Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6784 screenB577900Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06816_06848 : List CellEndpoint := [
  ⟨3945615,4201510⟩,
  ⟨3945544,4201444⟩,
  ⟨3945474,4201377⟩,
  ⟨3945404,4201311⟩,
  ⟨3945333,4201244⟩,
  ⟨3945263,4201178⟩,
  ⟨3945193,4201112⟩,
  ⟨3945122,4201045⟩,
  ⟨3945052,4200979⟩,
  ⟨3944982,4200913⟩,
  ⟨3944911,4200846⟩,
  ⟨3944841,4200780⟩,
  ⟨3944771,4200714⟩,
  ⟨3944700,4200647⟩,
  ⟨3944630,4200581⟩,
  ⟨3944560,4200515⟩,
  ⟨3944490,4200448⟩,
  ⟨3944419,4200382⟩,
  ⟨3944349,4200316⟩,
  ⟨3944279,4200250⟩,
  ⟨3944209,4200183⟩,
  ⟨3944139,4200117⟩,
  ⟨3944068,4200051⟩,
  ⟨3943998,4199985⟩,
  ⟨3943928,4199919⟩,
  ⟨3943858,4199852⟩,
  ⟨3943788,4199786⟩,
  ⟨3943717,4199720⟩,
  ⟨3943647,4199654⟩,
  ⟨3943577,4199588⟩,
  ⟨3943507,4199521⟩,
  ⟨3943437,4199455⟩
]

theorem screenB577900Block06816_06848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06816 screenB577900Boundary06848 screenB577900Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6816 screenB577900Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06848_06880 : List CellEndpoint := [
  ⟨3943367,4199389⟩,
  ⟨3943297,4199323⟩,
  ⟨3943227,4199257⟩,
  ⟨3943157,4199191⟩,
  ⟨3943086,4199125⟩,
  ⟨3943016,4199059⟩,
  ⟨3942946,4198993⟩,
  ⟨3942876,4198926⟩,
  ⟨3942806,4198860⟩,
  ⟨3942736,4198794⟩,
  ⟨3942666,4198728⟩,
  ⟨3942596,4198662⟩,
  ⟨3942526,4198596⟩,
  ⟨3942456,4198530⟩,
  ⟨3942386,4198464⟩,
  ⟨3942316,4198398⟩,
  ⟨3942246,4198332⟩,
  ⟨3942176,4198266⟩,
  ⟨3942106,4198200⟩,
  ⟨3942036,4198134⟩,
  ⟨3941966,4198068⟩,
  ⟨3941896,4198002⟩,
  ⟨3941826,4197936⟩,
  ⟨3941757,4197870⟩,
  ⟨3941687,4197804⟩,
  ⟨3941617,4197738⟩,
  ⟨3941547,4197673⟩,
  ⟨3941477,4197607⟩,
  ⟨3941407,4197541⟩,
  ⟨3941337,4197475⟩,
  ⟨3941267,4197409⟩,
  ⟨3941198,4197343⟩
]

theorem screenB577900Block06848_06880 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06848 screenB577900Boundary06880 screenB577900Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6848 screenB577900Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06880_06912 : List CellEndpoint := [
  ⟨3941128,4197277⟩,
  ⟨3941058,4197211⟩,
  ⟨3940988,4197146⟩,
  ⟨3940918,4197080⟩,
  ⟨3940849,4197014⟩,
  ⟨3940779,4196948⟩,
  ⟨3940709,4196882⟩,
  ⟨3940639,4196816⟩,
  ⟨3940569,4196751⟩,
  ⟨3940500,4196685⟩,
  ⟨3940430,4196619⟩,
  ⟨3940360,4196553⟩,
  ⟨3940291,4196488⟩,
  ⟨3940221,4196422⟩,
  ⟨3940151,4196356⟩,
  ⟨3940081,4196290⟩,
  ⟨3940012,4196225⟩,
  ⟨3939942,4196159⟩,
  ⟨3939872,4196093⟩,
  ⟨3939803,4196028⟩,
  ⟨3939733,4195962⟩,
  ⟨3939663,4195896⟩,
  ⟨3939594,4195830⟩,
  ⟨3939524,4195765⟩,
  ⟨3939455,4195699⟩,
  ⟨3939385,4195634⟩,
  ⟨3939315,4195568⟩,
  ⟨3939246,4195502⟩,
  ⟨3939176,4195437⟩,
  ⟨3939107,4195371⟩,
  ⟨3939037,4195305⟩,
  ⟨3938967,4195240⟩
]

theorem screenB577900Block06880_06912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06880 screenB577900Boundary06912 screenB577900Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6880 screenB577900Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06912_06944 : List CellEndpoint := [
  ⟨3938898,4195174⟩,
  ⟨3938828,4195109⟩,
  ⟨3938759,4195043⟩,
  ⟨3938689,4194978⟩,
  ⟨3938620,4194912⟩,
  ⟨3938550,4194846⟩,
  ⟨3938481,4194781⟩,
  ⟨3938411,4194715⟩,
  ⟨3938342,4194650⟩,
  ⟨3938272,4194584⟩,
  ⟨3938203,4194519⟩,
  ⟨3938134,4194453⟩,
  ⟨3938064,4194388⟩,
  ⟨3937995,4194322⟩,
  ⟨3937925,4194257⟩,
  ⟨3937856,4194191⟩,
  ⟨3937786,4194126⟩,
  ⟨3937717,4194061⟩,
  ⟨3937648,4193995⟩,
  ⟨3937578,4193930⟩,
  ⟨3937509,4193864⟩,
  ⟨3937440,4193799⟩,
  ⟨3937370,4193733⟩,
  ⟨3937301,4193668⟩,
  ⟨3937232,4193603⟩,
  ⟨3937162,4193537⟩,
  ⟨3937093,4193472⟩,
  ⟨3937024,4193407⟩,
  ⟨3936954,4193341⟩,
  ⟨3936885,4193276⟩,
  ⟨3936816,4193211⟩,
  ⟨3936746,4193145⟩
]

theorem screenB577900Block06912_06944 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06912 screenB577900Boundary06944 screenB577900Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6912 screenB577900Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06944_06976 : List CellEndpoint := [
  ⟨3936677,4193080⟩,
  ⟨3936608,4193015⟩,
  ⟨3936539,4192949⟩,
  ⟨3936469,4192884⟩,
  ⟨3936400,4192819⟩,
  ⟨3936331,4192753⟩,
  ⟨3936262,4192688⟩,
  ⟨3936193,4192623⟩,
  ⟨3936123,4192558⟩,
  ⟨3936054,4192492⟩,
  ⟨3935985,4192427⟩,
  ⟨3935916,4192362⟩,
  ⟨3935847,4192297⟩,
  ⟨3935778,4192232⟩,
  ⟨3935708,4192166⟩,
  ⟨3935639,4192101⟩,
  ⟨3935570,4192036⟩,
  ⟨3935501,4191971⟩,
  ⟨3935432,4191906⟩,
  ⟨3935363,4191841⟩,
  ⟨3935294,4191775⟩,
  ⟨3935225,4191710⟩,
  ⟨3935156,4191645⟩,
  ⟨3935087,4191580⟩,
  ⟨3935018,4191515⟩,
  ⟨3934949,4191450⟩,
  ⟨3934879,4191385⟩,
  ⟨3934810,4191320⟩,
  ⟨3934741,4191255⟩,
  ⟨3934672,4191190⟩,
  ⟨3934603,4191124⟩,
  ⟨3934534,4191059⟩
]

theorem screenB577900Block06944_06976 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06944 screenB577900Boundary06976 screenB577900Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6944 screenB577900Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06976_07008 : List CellEndpoint := [
  ⟨3934465,4190994⟩,
  ⟨3934396,4190929⟩,
  ⟨3934327,4190864⟩,
  ⟨3934259,4190799⟩,
  ⟨3934190,4190734⟩,
  ⟨3934121,4190669⟩,
  ⟨3934052,4190604⟩,
  ⟨3933983,4190539⟩,
  ⟨3933914,4190474⟩,
  ⟨3933845,4190409⟩,
  ⟨3933776,4190344⟩,
  ⟨3933707,4190279⟩,
  ⟨3933638,4190214⟩,
  ⟨3933569,4190150⟩,
  ⟨3933501,4190085⟩,
  ⟨3933432,4190020⟩,
  ⟨3933363,4189955⟩,
  ⟨3933294,4189890⟩,
  ⟨3933225,4189825⟩,
  ⟨3933156,4189760⟩,
  ⟨3933087,4189695⟩,
  ⟨3933019,4189630⟩,
  ⟨3932950,4189565⟩,
  ⟨3932881,4189501⟩,
  ⟨3932812,4189436⟩,
  ⟨3932744,4189371⟩,
  ⟨3932675,4189306⟩,
  ⟨3932606,4189241⟩,
  ⟨3932537,4189177⟩,
  ⟨3932469,4189112⟩,
  ⟨3932400,4189047⟩,
  ⟨3932331,4188982⟩
]

theorem screenB577900Block06976_07008 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06976 screenB577900Boundary07008 screenB577900Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 6976 screenB577900Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07008_07040 : List CellEndpoint := [
  ⟨3932262,4188917⟩,
  ⟨3932194,4188853⟩,
  ⟨3932125,4188788⟩,
  ⟨3932056,4188723⟩,
  ⟨3931988,4188658⟩,
  ⟨3931919,4188594⟩,
  ⟨3931850,4188529⟩,
  ⟨3931782,4188464⟩,
  ⟨3931713,4188399⟩,
  ⟨3931644,4188335⟩,
  ⟨3931576,4188270⟩,
  ⟨3931507,4188205⟩,
  ⟨3931439,4188141⟩,
  ⟨3931370,4188076⟩,
  ⟨3931301,4188011⟩,
  ⟨3931233,4187947⟩,
  ⟨3931164,4187882⟩,
  ⟨3931096,4187817⟩,
  ⟨3931027,4187753⟩,
  ⟨3930959,4187688⟩,
  ⟨3930890,4187624⟩,
  ⟨3930821,4187559⟩,
  ⟨3930753,4187494⟩,
  ⟨3930684,4187430⟩,
  ⟨3930616,4187365⟩,
  ⟨3930547,4187301⟩,
  ⟨3930479,4187236⟩,
  ⟨3930411,4187172⟩,
  ⟨3930342,4187107⟩,
  ⟨3930274,4187042⟩,
  ⟨3930205,4186978⟩,
  ⟨3930137,4186913⟩
]

theorem screenB577900Block07008_07040 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07008 screenB577900Boundary07040 screenB577900Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7008 screenB577900Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07040_07072 : List CellEndpoint := [
  ⟨3930068,4186849⟩,
  ⟨3930000,4186784⟩,
  ⟨3929931,4186720⟩,
  ⟨3929863,4186655⟩,
  ⟨3929795,4186591⟩,
  ⟨3929726,4186526⟩,
  ⟨3929658,4186462⟩,
  ⟨3929589,4186398⟩,
  ⟨3929521,4186333⟩,
  ⟨3929453,4186269⟩,
  ⟨3929384,4186204⟩,
  ⟨3929316,4186140⟩,
  ⟨3929248,4186075⟩,
  ⟨3929179,4186011⟩,
  ⟨3929111,4185947⟩,
  ⟨3929043,4185882⟩,
  ⟨3928974,4185818⟩,
  ⟨3928906,4185753⟩,
  ⟨3928838,4185689⟩,
  ⟨3928770,4185625⟩,
  ⟨3928701,4185560⟩,
  ⟨3928633,4185496⟩,
  ⟨3928565,4185432⟩,
  ⟨3928497,4185367⟩,
  ⟨3928428,4185303⟩,
  ⟨3928360,4185239⟩,
  ⟨3928292,4185174⟩,
  ⟨3928224,4185110⟩,
  ⟨3928156,4185046⟩,
  ⟨3928087,4184982⟩,
  ⟨3928019,4184917⟩,
  ⟨3927951,4184853⟩
]

theorem screenB577900Block07040_07072 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07040 screenB577900Boundary07072 screenB577900Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7040 screenB577900Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07072_07104 : List CellEndpoint := [
  ⟨3927883,4184789⟩,
  ⟨3927815,4184725⟩,
  ⟨3927747,4184660⟩,
  ⟨3927678,4184596⟩,
  ⟨3927610,4184532⟩,
  ⟨3927542,4184468⟩,
  ⟨3927474,4184404⟩,
  ⟨3927406,4184339⟩,
  ⟨3927338,4184275⟩,
  ⟨3927270,4184211⟩,
  ⟨3927202,4184147⟩,
  ⟨3927134,4184083⟩,
  ⟨3927066,4184019⟩,
  ⟨3926998,4183954⟩,
  ⟨3926930,4183890⟩,
  ⟨3926861,4183826⟩,
  ⟨3926793,4183762⟩,
  ⟨3926725,4183698⟩,
  ⟨3926657,4183634⟩,
  ⟨3926589,4183570⟩,
  ⟨3926521,4183506⟩,
  ⟨3926453,4183442⟩,
  ⟨3926385,4183377⟩,
  ⟨3926317,4183313⟩,
  ⟨3926250,4183249⟩,
  ⟨3926182,4183185⟩,
  ⟨3926114,4183121⟩,
  ⟨3926046,4183057⟩,
  ⟨3925978,4182993⟩,
  ⟨3925910,4182929⟩,
  ⟨3925842,4182865⟩,
  ⟨3925774,4182801⟩
]

theorem screenB577900Block07072_07104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07072 screenB577900Boundary07104 screenB577900Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7072 screenB577900Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07104_07136 : List CellEndpoint := [
  ⟨3925706,4182737⟩,
  ⟨3925638,4182673⟩,
  ⟨3925570,4182609⟩,
  ⟨3925502,4182545⟩,
  ⟨3925435,4182481⟩,
  ⟨3925367,4182417⟩,
  ⟨3925299,4182354⟩,
  ⟨3925231,4182290⟩,
  ⟨3925163,4182226⟩,
  ⟨3925095,4182162⟩,
  ⟨3925028,4182098⟩,
  ⟨3924960,4182034⟩,
  ⟨3924892,4181970⟩,
  ⟨3924824,4181906⟩,
  ⟨3924756,4181842⟩,
  ⟨3924689,4181778⟩,
  ⟨3924621,4181715⟩,
  ⟨3924553,4181651⟩,
  ⟨3924485,4181587⟩,
  ⟨3924418,4181523⟩,
  ⟨3924350,4181459⟩,
  ⟨3924282,4181395⟩,
  ⟨3924214,4181332⟩,
  ⟨3924147,4181268⟩,
  ⟨3924079,4181204⟩,
  ⟨3924011,4181140⟩,
  ⟨3923944,4181076⟩,
  ⟨3923876,4181013⟩,
  ⟨3923808,4180949⟩,
  ⟨3923741,4180885⟩,
  ⟨3923673,4180821⟩,
  ⟨3923605,4180758⟩
]

theorem screenB577900Block07104_07136 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07104 screenB577900Boundary07136 screenB577900Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7104 screenB577900Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07136_07168 : List CellEndpoint := [
  ⟨3923538,4180694⟩,
  ⟨3923470,4180630⟩,
  ⟨3923403,4180567⟩,
  ⟨3923335,4180503⟩,
  ⟨3923267,4180439⟩,
  ⟨3923200,4180375⟩,
  ⟨3923132,4180312⟩,
  ⟨3923065,4180248⟩,
  ⟨3922997,4180184⟩,
  ⟨3922929,4180121⟩,
  ⟨3922862,4180057⟩,
  ⟨3922794,4179993⟩,
  ⟨3922727,4179930⟩,
  ⟨3922659,4179866⟩,
  ⟨3922592,4179803⟩,
  ⟨3922524,4179739⟩,
  ⟨3922457,4179675⟩,
  ⟨3922389,4179612⟩,
  ⟨3922322,4179548⟩,
  ⟨3922254,4179485⟩,
  ⟨3922187,4179421⟩,
  ⟨3922120,4179358⟩,
  ⟨3922052,4179294⟩,
  ⟨3921985,4179230⟩,
  ⟨3921917,4179167⟩,
  ⟨3921850,4179103⟩,
  ⟨3921782,4179040⟩,
  ⟨3921715,4178976⟩,
  ⟨3921648,4178913⟩,
  ⟨3921580,4178849⟩,
  ⟨3921513,4178786⟩,
  ⟨3921445,4178722⟩
]

theorem screenB577900Block07136_07168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07136 screenB577900Boundary07168 screenB577900Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7136 screenB577900Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows06144_06208 : List CellEndpoint := screenB577900Rows06144_06176++screenB577900Rows06176_06208
theorem screenB577900Block06144_06208 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06144 screenB577900Boundary06208 screenB577900Rows06144_06208 :=
  screenB577900Block06144_06176.append screenB577900Block06176_06208

def screenB577900Rows06208_06272 : List CellEndpoint := screenB577900Rows06208_06240++screenB577900Rows06240_06272
theorem screenB577900Block06208_06272 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06208 screenB577900Boundary06272 screenB577900Rows06208_06272 :=
  screenB577900Block06208_06240.append screenB577900Block06240_06272

def screenB577900Rows06144_06272 : List CellEndpoint := screenB577900Rows06144_06208++screenB577900Rows06208_06272
theorem screenB577900Block06144_06272 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06144 screenB577900Boundary06272 screenB577900Rows06144_06272 :=
  screenB577900Block06144_06208.append screenB577900Block06208_06272

def screenB577900Rows06272_06336 : List CellEndpoint := screenB577900Rows06272_06304++screenB577900Rows06304_06336
theorem screenB577900Block06272_06336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06272 screenB577900Boundary06336 screenB577900Rows06272_06336 :=
  screenB577900Block06272_06304.append screenB577900Block06304_06336

def screenB577900Rows06336_06400 : List CellEndpoint := screenB577900Rows06336_06368++screenB577900Rows06368_06400
theorem screenB577900Block06336_06400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06336 screenB577900Boundary06400 screenB577900Rows06336_06400 :=
  screenB577900Block06336_06368.append screenB577900Block06368_06400

def screenB577900Rows06272_06400 : List CellEndpoint := screenB577900Rows06272_06336++screenB577900Rows06336_06400
theorem screenB577900Block06272_06400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06272 screenB577900Boundary06400 screenB577900Rows06272_06400 :=
  screenB577900Block06272_06336.append screenB577900Block06336_06400

def screenB577900Rows06144_06400 : List CellEndpoint := screenB577900Rows06144_06272++screenB577900Rows06272_06400
theorem screenB577900Block06144_06400 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06144 screenB577900Boundary06400 screenB577900Rows06144_06400 :=
  screenB577900Block06144_06272.append screenB577900Block06272_06400

def screenB577900Rows06400_06464 : List CellEndpoint := screenB577900Rows06400_06432++screenB577900Rows06432_06464
theorem screenB577900Block06400_06464 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06400 screenB577900Boundary06464 screenB577900Rows06400_06464 :=
  screenB577900Block06400_06432.append screenB577900Block06432_06464

def screenB577900Rows06464_06528 : List CellEndpoint := screenB577900Rows06464_06496++screenB577900Rows06496_06528
theorem screenB577900Block06464_06528 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06464 screenB577900Boundary06528 screenB577900Rows06464_06528 :=
  screenB577900Block06464_06496.append screenB577900Block06496_06528

def screenB577900Rows06400_06528 : List CellEndpoint := screenB577900Rows06400_06464++screenB577900Rows06464_06528
theorem screenB577900Block06400_06528 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06400 screenB577900Boundary06528 screenB577900Rows06400_06528 :=
  screenB577900Block06400_06464.append screenB577900Block06464_06528

def screenB577900Rows06528_06592 : List CellEndpoint := screenB577900Rows06528_06560++screenB577900Rows06560_06592
theorem screenB577900Block06528_06592 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06528 screenB577900Boundary06592 screenB577900Rows06528_06592 :=
  screenB577900Block06528_06560.append screenB577900Block06560_06592

def screenB577900Rows06592_06656 : List CellEndpoint := screenB577900Rows06592_06624++screenB577900Rows06624_06656
theorem screenB577900Block06592_06656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06592 screenB577900Boundary06656 screenB577900Rows06592_06656 :=
  screenB577900Block06592_06624.append screenB577900Block06624_06656

def screenB577900Rows06528_06656 : List CellEndpoint := screenB577900Rows06528_06592++screenB577900Rows06592_06656
theorem screenB577900Block06528_06656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06528 screenB577900Boundary06656 screenB577900Rows06528_06656 :=
  screenB577900Block06528_06592.append screenB577900Block06592_06656

def screenB577900Rows06400_06656 : List CellEndpoint := screenB577900Rows06400_06528++screenB577900Rows06528_06656
theorem screenB577900Block06400_06656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06400 screenB577900Boundary06656 screenB577900Rows06400_06656 :=
  screenB577900Block06400_06528.append screenB577900Block06528_06656

def screenB577900Rows06144_06656 : List CellEndpoint := screenB577900Rows06144_06400++screenB577900Rows06400_06656
theorem screenB577900Block06144_06656 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06144 screenB577900Boundary06656 screenB577900Rows06144_06656 :=
  screenB577900Block06144_06400.append screenB577900Block06400_06656

def screenB577900Rows06656_06720 : List CellEndpoint := screenB577900Rows06656_06688++screenB577900Rows06688_06720
theorem screenB577900Block06656_06720 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06656 screenB577900Boundary06720 screenB577900Rows06656_06720 :=
  screenB577900Block06656_06688.append screenB577900Block06688_06720

def screenB577900Rows06720_06784 : List CellEndpoint := screenB577900Rows06720_06752++screenB577900Rows06752_06784
theorem screenB577900Block06720_06784 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06720 screenB577900Boundary06784 screenB577900Rows06720_06784 :=
  screenB577900Block06720_06752.append screenB577900Block06752_06784

def screenB577900Rows06656_06784 : List CellEndpoint := screenB577900Rows06656_06720++screenB577900Rows06720_06784
theorem screenB577900Block06656_06784 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06656 screenB577900Boundary06784 screenB577900Rows06656_06784 :=
  screenB577900Block06656_06720.append screenB577900Block06720_06784

def screenB577900Rows06784_06848 : List CellEndpoint := screenB577900Rows06784_06816++screenB577900Rows06816_06848
theorem screenB577900Block06784_06848 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06784 screenB577900Boundary06848 screenB577900Rows06784_06848 :=
  screenB577900Block06784_06816.append screenB577900Block06816_06848

def screenB577900Rows06848_06912 : List CellEndpoint := screenB577900Rows06848_06880++screenB577900Rows06880_06912
theorem screenB577900Block06848_06912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06848 screenB577900Boundary06912 screenB577900Rows06848_06912 :=
  screenB577900Block06848_06880.append screenB577900Block06880_06912

def screenB577900Rows06784_06912 : List CellEndpoint := screenB577900Rows06784_06848++screenB577900Rows06848_06912
theorem screenB577900Block06784_06912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06784 screenB577900Boundary06912 screenB577900Rows06784_06912 :=
  screenB577900Block06784_06848.append screenB577900Block06848_06912

def screenB577900Rows06656_06912 : List CellEndpoint := screenB577900Rows06656_06784++screenB577900Rows06784_06912
theorem screenB577900Block06656_06912 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06656 screenB577900Boundary06912 screenB577900Rows06656_06912 :=
  screenB577900Block06656_06784.append screenB577900Block06784_06912

def screenB577900Rows06912_06976 : List CellEndpoint := screenB577900Rows06912_06944++screenB577900Rows06944_06976
theorem screenB577900Block06912_06976 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06912 screenB577900Boundary06976 screenB577900Rows06912_06976 :=
  screenB577900Block06912_06944.append screenB577900Block06944_06976

def screenB577900Rows06976_07040 : List CellEndpoint := screenB577900Rows06976_07008++screenB577900Rows07008_07040
theorem screenB577900Block06976_07040 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06976 screenB577900Boundary07040 screenB577900Rows06976_07040 :=
  screenB577900Block06976_07008.append screenB577900Block07008_07040

def screenB577900Rows06912_07040 : List CellEndpoint := screenB577900Rows06912_06976++screenB577900Rows06976_07040
theorem screenB577900Block06912_07040 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06912 screenB577900Boundary07040 screenB577900Rows06912_07040 :=
  screenB577900Block06912_06976.append screenB577900Block06976_07040

def screenB577900Rows07040_07104 : List CellEndpoint := screenB577900Rows07040_07072++screenB577900Rows07072_07104
theorem screenB577900Block07040_07104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07040 screenB577900Boundary07104 screenB577900Rows07040_07104 :=
  screenB577900Block07040_07072.append screenB577900Block07072_07104

def screenB577900Rows07104_07168 : List CellEndpoint := screenB577900Rows07104_07136++screenB577900Rows07136_07168
theorem screenB577900Block07104_07168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07104 screenB577900Boundary07168 screenB577900Rows07104_07168 :=
  screenB577900Block07104_07136.append screenB577900Block07136_07168

def screenB577900Rows07040_07168 : List CellEndpoint := screenB577900Rows07040_07104++screenB577900Rows07104_07168
theorem screenB577900Block07040_07168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07040 screenB577900Boundary07168 screenB577900Rows07040_07168 :=
  screenB577900Block07040_07104.append screenB577900Block07104_07168

def screenB577900Rows06912_07168 : List CellEndpoint := screenB577900Rows06912_07040++screenB577900Rows07040_07168
theorem screenB577900Block06912_07168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06912 screenB577900Boundary07168 screenB577900Rows06912_07168 :=
  screenB577900Block06912_07040.append screenB577900Block07040_07168

def screenB577900Rows06656_07168 : List CellEndpoint := screenB577900Rows06656_06912++screenB577900Rows06912_07168
theorem screenB577900Block06656_07168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06656 screenB577900Boundary07168 screenB577900Rows06656_07168 :=
  screenB577900Block06656_06912.append screenB577900Block06912_07168

def screenB577900Rows06144_07168 : List CellEndpoint := screenB577900Rows06144_06656++screenB577900Rows06656_07168
theorem screenB577900Block06144_07168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06144 screenB577900Boundary07168 screenB577900Rows06144_07168 :=
  screenB577900Block06144_06656.append screenB577900Block06656_07168

end V8.RealModel.ScreenGrid
