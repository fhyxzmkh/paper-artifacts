import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows14336_14368 : List CellEndpoint := [
  ⟨3546817,3833413⟩,
  ⟨3546779,3833379⟩,
  ⟨3546740,3833344⟩,
  ⟨3546702,3833310⟩,
  ⟨3546664,3833276⟩,
  ⟨3546625,3833241⟩,
  ⟨3546587,3833207⟩,
  ⟨3546548,3833173⟩,
  ⟨3546510,3833139⟩,
  ⟨3546472,3833104⟩,
  ⟨3546433,3833070⟩,
  ⟨3546395,3833036⟩,
  ⟨3546356,3833001⟩,
  ⟨3546318,3832967⟩,
  ⟨3546280,3832933⟩,
  ⟨3546241,3832899⟩,
  ⟨3546203,3832864⟩,
  ⟨3546165,3832830⟩,
  ⟨3546126,3832796⟩,
  ⟨3546088,3832762⟩,
  ⟨3546049,3832727⟩,
  ⟨3546011,3832693⟩,
  ⟨3545973,3832659⟩,
  ⟨3545934,3832625⟩,
  ⟨3545896,3832590⟩,
  ⟨3545858,3832556⟩,
  ⟨3545819,3832522⟩,
  ⟨3545781,3832488⟩,
  ⟨3545743,3832453⟩,
  ⟨3545704,3832419⟩,
  ⟨3545666,3832385⟩,
  ⟨3545628,3832351⟩
]

theorem screenB536700Block14336_14368 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14336 screenB536700Boundary14368 screenB536700Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14336 screenB536700Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14368_14400 : List CellEndpoint := [
  ⟨3545589,3832316⟩,
  ⟨3545551,3832282⟩,
  ⟨3545512,3832248⟩,
  ⟨3545474,3832214⟩,
  ⟨3545436,3832179⟩,
  ⟨3545397,3832145⟩,
  ⟨3545359,3832111⟩,
  ⟨3545321,3832077⟩,
  ⟨3545283,3832043⟩,
  ⟨3545244,3832008⟩,
  ⟨3545206,3831974⟩,
  ⟨3545168,3831940⟩,
  ⟨3545129,3831906⟩,
  ⟨3545091,3831872⟩,
  ⟨3545053,3831837⟩,
  ⟨3545014,3831803⟩,
  ⟨3544976,3831769⟩,
  ⟨3544938,3831735⟩,
  ⟨3544899,3831700⟩,
  ⟨3544861,3831666⟩,
  ⟨3544823,3831632⟩,
  ⟨3544785,3831598⟩,
  ⟨3544746,3831564⟩,
  ⟨3544708,3831530⟩,
  ⟨3544670,3831495⟩,
  ⟨3544631,3831461⟩,
  ⟨3544593,3831427⟩,
  ⟨3544555,3831393⟩,
  ⟨3544516,3831359⟩,
  ⟨3544478,3831324⟩,
  ⟨3544440,3831290⟩,
  ⟨3544402,3831256⟩
]

theorem screenB536700Block14368_14400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14368 screenB536700Boundary14400 screenB536700Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14368 screenB536700Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14400_14432 : List CellEndpoint := [
  ⟨3544363,3831222⟩,
  ⟨3544325,3831188⟩,
  ⟨3544287,3831154⟩,
  ⟨3544249,3831119⟩,
  ⟨3544210,3831085⟩,
  ⟨3544172,3831051⟩,
  ⟨3544134,3831017⟩,
  ⟨3544096,3830983⟩,
  ⟨3544057,3830949⟩,
  ⟨3544019,3830915⟩,
  ⟨3543981,3830880⟩,
  ⟨3543943,3830846⟩,
  ⟨3543904,3830812⟩,
  ⟨3543866,3830778⟩,
  ⟨3543828,3830744⟩,
  ⟨3543790,3830710⟩,
  ⟨3543751,3830676⟩,
  ⟨3543713,3830641⟩,
  ⟨3543675,3830607⟩,
  ⟨3543637,3830573⟩,
  ⟨3543598,3830539⟩,
  ⟨3543560,3830505⟩,
  ⟨3543522,3830471⟩,
  ⟨3543484,3830437⟩,
  ⟨3543446,3830403⟩,
  ⟨3543407,3830368⟩,
  ⟨3543369,3830334⟩,
  ⟨3543331,3830300⟩,
  ⟨3543293,3830266⟩,
  ⟨3543254,3830232⟩,
  ⟨3543216,3830198⟩,
  ⟨3543178,3830164⟩
]

theorem screenB536700Block14400_14432 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14400 screenB536700Boundary14432 screenB536700Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14400 screenB536700Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14432_14464 : List CellEndpoint := [
  ⟨3543140,3830130⟩,
  ⟨3543102,3830096⟩,
  ⟨3543063,3830061⟩,
  ⟨3543025,3830027⟩,
  ⟨3542987,3829993⟩,
  ⟨3542949,3829959⟩,
  ⟨3542911,3829925⟩,
  ⟨3542872,3829891⟩,
  ⟨3542834,3829857⟩,
  ⟨3542796,3829823⟩,
  ⟨3542758,3829789⟩,
  ⟨3542720,3829755⟩,
  ⟨3542682,3829721⟩,
  ⟨3542643,3829687⟩,
  ⟨3542605,3829652⟩,
  ⟨3542567,3829618⟩,
  ⟨3542529,3829584⟩,
  ⟨3542491,3829550⟩,
  ⟨3542453,3829516⟩,
  ⟨3542414,3829482⟩,
  ⟨3542376,3829448⟩,
  ⟨3542338,3829414⟩,
  ⟨3542300,3829380⟩,
  ⟨3542262,3829346⟩,
  ⟨3542224,3829312⟩,
  ⟨3542185,3829278⟩,
  ⟨3542147,3829244⟩,
  ⟨3542109,3829210⟩,
  ⟨3542071,3829176⟩,
  ⟨3542033,3829142⟩,
  ⟨3541995,3829108⟩,
  ⟨3541957,3829074⟩
]

theorem screenB536700Block14432_14464 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14432 screenB536700Boundary14464 screenB536700Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14432 screenB536700Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14464_14496 : List CellEndpoint := [
  ⟨3541918,3829040⟩,
  ⟨3541880,3829005⟩,
  ⟨3541842,3828971⟩,
  ⟨3541804,3828937⟩,
  ⟨3541766,3828903⟩,
  ⟨3541728,3828869⟩,
  ⟨3541690,3828835⟩,
  ⟨3541652,3828801⟩,
  ⟨3541613,3828767⟩,
  ⟨3541575,3828733⟩,
  ⟨3541537,3828699⟩,
  ⟨3541499,3828665⟩,
  ⟨3541461,3828631⟩,
  ⟨3541423,3828597⟩,
  ⟨3541385,3828563⟩,
  ⟨3541347,3828529⟩,
  ⟨3541309,3828495⟩,
  ⟨3541270,3828461⟩,
  ⟨3541232,3828427⟩,
  ⟨3541194,3828393⟩,
  ⟨3541156,3828359⟩,
  ⟨3541118,3828325⟩,
  ⟨3541080,3828291⟩,
  ⟨3541042,3828257⟩,
  ⟨3541004,3828223⟩,
  ⟨3540966,3828189⟩,
  ⟨3540928,3828155⟩,
  ⟨3540889,3828121⟩,
  ⟨3540851,3828087⟩,
  ⟨3540813,3828053⟩,
  ⟨3540775,3828019⟩,
  ⟨3540737,3827985⟩
]

theorem screenB536700Block14464_14496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14464 screenB536700Boundary14496 screenB536700Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14464 screenB536700Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14496_14528 : List CellEndpoint := [
  ⟨3540699,3827952⟩,
  ⟨3540661,3827918⟩,
  ⟨3540623,3827884⟩,
  ⟨3540585,3827850⟩,
  ⟨3540547,3827816⟩,
  ⟨3540509,3827782⟩,
  ⟨3540471,3827748⟩,
  ⟨3540432,3827714⟩,
  ⟨3540394,3827680⟩,
  ⟨3540356,3827646⟩,
  ⟨3540318,3827612⟩,
  ⟨3540280,3827578⟩,
  ⟨3540242,3827544⟩,
  ⟨3540204,3827510⟩,
  ⟨3540166,3827476⟩,
  ⟨3540128,3827442⟩,
  ⟨3540090,3827408⟩,
  ⟨3540052,3827374⟩,
  ⟨3540014,3827340⟩,
  ⟨3539976,3827307⟩,
  ⟨3539938,3827273⟩,
  ⟨3539900,3827239⟩,
  ⟨3539862,3827205⟩,
  ⟨3539824,3827171⟩,
  ⟨3539786,3827137⟩,
  ⟨3539748,3827103⟩,
  ⟨3539710,3827069⟩,
  ⟨3539672,3827035⟩,
  ⟨3539634,3827001⟩,
  ⟨3539596,3826967⟩,
  ⟨3539558,3826933⟩,
  ⟨3539520,3826900⟩
]

theorem screenB536700Block14496_14528 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14496 screenB536700Boundary14528 screenB536700Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14496 screenB536700Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14528_14560 : List CellEndpoint := [
  ⟨3539482,3826866⟩,
  ⟨3539444,3826832⟩,
  ⟨3539406,3826798⟩,
  ⟨3539368,3826764⟩,
  ⟨3539330,3826730⟩,
  ⟨3539292,3826696⟩,
  ⟨3539254,3826662⟩,
  ⟨3539216,3826628⟩,
  ⟨3539178,3826595⟩,
  ⟨3539140,3826561⟩,
  ⟨3539102,3826527⟩,
  ⟨3539064,3826493⟩,
  ⟨3539026,3826459⟩,
  ⟨3538988,3826425⟩,
  ⟨3538950,3826391⟩,
  ⟨3538912,3826357⟩,
  ⟨3538874,3826323⟩,
  ⟨3538836,3826290⟩,
  ⟨3538798,3826256⟩,
  ⟨3538760,3826222⟩,
  ⟨3538722,3826188⟩,
  ⟨3538684,3826154⟩,
  ⟨3538646,3826120⟩,
  ⟨3538608,3826086⟩,
  ⟨3538570,3826053⟩,
  ⟨3538532,3826019⟩,
  ⟨3538494,3825985⟩,
  ⟨3538456,3825951⟩,
  ⟨3538418,3825917⟩,
  ⟨3538380,3825883⟩,
  ⟨3538342,3825850⟩,
  ⟨3538304,3825816⟩
]

theorem screenB536700Block14528_14560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14528 screenB536700Boundary14560 screenB536700Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14528 screenB536700Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14560_14592 : List CellEndpoint := [
  ⟨3538266,3825782⟩,
  ⟨3538228,3825748⟩,
  ⟨3538190,3825714⟩,
  ⟨3538152,3825680⟩,
  ⟨3538115,3825647⟩,
  ⟨3538077,3825613⟩,
  ⟨3538039,3825579⟩,
  ⟨3538001,3825545⟩,
  ⟨3537963,3825511⟩,
  ⟨3537925,3825477⟩,
  ⟨3537887,3825444⟩,
  ⟨3537849,3825410⟩,
  ⟨3537811,3825376⟩,
  ⟨3537773,3825342⟩,
  ⟨3537735,3825308⟩,
  ⟨3537697,3825275⟩,
  ⟨3537659,3825241⟩,
  ⟨3537622,3825207⟩,
  ⟨3537584,3825173⟩,
  ⟨3537546,3825139⟩,
  ⟨3537508,3825106⟩,
  ⟨3537470,3825072⟩,
  ⟨3537432,3825038⟩,
  ⟨3537394,3825004⟩,
  ⟨3537356,3824970⟩,
  ⟨3537318,3824937⟩,
  ⟨3537280,3824903⟩,
  ⟨3537243,3824869⟩,
  ⟨3537205,3824835⟩,
  ⟨3537167,3824802⟩,
  ⟨3537129,3824768⟩,
  ⟨3537091,3824734⟩
]

theorem screenB536700Block14560_14592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14560 screenB536700Boundary14592 screenB536700Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14560 screenB536700Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14592_14624 : List CellEndpoint := [
  ⟨3537053,3824700⟩,
  ⟨3537015,3824666⟩,
  ⟨3536977,3824633⟩,
  ⟨3536940,3824599⟩,
  ⟨3536902,3824565⟩,
  ⟨3536864,3824531⟩,
  ⟨3536826,3824498⟩,
  ⟨3536788,3824464⟩,
  ⟨3536750,3824430⟩,
  ⟨3536712,3824396⟩,
  ⟨3536674,3824363⟩,
  ⟨3536637,3824329⟩,
  ⟨3536599,3824295⟩,
  ⟨3536561,3824261⟩,
  ⟨3536523,3824228⟩,
  ⟨3536485,3824194⟩,
  ⟨3536447,3824160⟩,
  ⟨3536410,3824126⟩,
  ⟨3536372,3824093⟩,
  ⟨3536334,3824059⟩,
  ⟨3536296,3824025⟩,
  ⟨3536258,3823992⟩,
  ⟨3536220,3823958⟩,
  ⟨3536183,3823924⟩,
  ⟨3536145,3823890⟩,
  ⟨3536107,3823857⟩,
  ⟨3536069,3823823⟩,
  ⟨3536031,3823789⟩,
  ⟨3535993,3823755⟩,
  ⟨3535956,3823722⟩,
  ⟨3535918,3823688⟩,
  ⟨3535880,3823654⟩
]

theorem screenB536700Block14592_14624 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14592 screenB536700Boundary14624 screenB536700Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14592 screenB536700Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14624_14656 : List CellEndpoint := [
  ⟨3535842,3823621⟩,
  ⟨3535804,3823587⟩,
  ⟨3535767,3823553⟩,
  ⟨3535729,3823520⟩,
  ⟨3535691,3823486⟩,
  ⟨3535653,3823452⟩,
  ⟨3535615,3823418⟩,
  ⟨3535578,3823385⟩,
  ⟨3535540,3823351⟩,
  ⟨3535502,3823317⟩,
  ⟨3535464,3823284⟩,
  ⟨3535426,3823250⟩,
  ⟨3535389,3823216⟩,
  ⟨3535351,3823183⟩,
  ⟨3535313,3823149⟩,
  ⟨3535275,3823115⟩,
  ⟨3535237,3823082⟩,
  ⟨3535200,3823048⟩,
  ⟨3535162,3823014⟩,
  ⟨3535124,3822981⟩,
  ⟨3535086,3822947⟩,
  ⟨3535049,3822913⟩,
  ⟨3535011,3822880⟩,
  ⟨3534973,3822846⟩,
  ⟨3534935,3822812⟩,
  ⟨3534897,3822779⟩,
  ⟨3534860,3822745⟩,
  ⟨3534822,3822711⟩,
  ⟨3534784,3822678⟩,
  ⟨3534746,3822644⟩,
  ⟨3534709,3822610⟩,
  ⟨3534671,3822577⟩
]

theorem screenB536700Block14624_14656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14624 screenB536700Boundary14656 screenB536700Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14624 screenB536700Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14656_14688 : List CellEndpoint := [
  ⟨3534633,3822543⟩,
  ⟨3534595,3822510⟩,
  ⟨3534558,3822476⟩,
  ⟨3534520,3822442⟩,
  ⟨3534482,3822409⟩,
  ⟨3534444,3822375⟩,
  ⟨3534407,3822341⟩,
  ⟨3534369,3822308⟩,
  ⟨3534331,3822274⟩,
  ⟨3534293,3822240⟩,
  ⟨3534256,3822207⟩,
  ⟨3534218,3822173⟩,
  ⟨3534180,3822140⟩,
  ⟨3534143,3822106⟩,
  ⟨3534105,3822072⟩,
  ⟨3534067,3822039⟩,
  ⟨3534029,3822005⟩,
  ⟨3533992,3821972⟩,
  ⟨3533954,3821938⟩,
  ⟨3533916,3821904⟩,
  ⟨3533878,3821871⟩,
  ⟨3533841,3821837⟩,
  ⟨3533803,3821804⟩,
  ⟨3533765,3821770⟩,
  ⟨3533728,3821736⟩,
  ⟨3533690,3821703⟩,
  ⟨3533652,3821669⟩,
  ⟨3533615,3821636⟩,
  ⟨3533577,3821602⟩,
  ⟨3533539,3821568⟩,
  ⟨3533501,3821535⟩,
  ⟨3533464,3821501⟩
]

theorem screenB536700Block14656_14688 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14656 screenB536700Boundary14688 screenB536700Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14656 screenB536700Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14688_14720 : List CellEndpoint := [
  ⟨3533426,3821468⟩,
  ⟨3533388,3821434⟩,
  ⟨3533351,3821401⟩,
  ⟨3533313,3821367⟩,
  ⟨3533275,3821333⟩,
  ⟨3533238,3821300⟩,
  ⟨3533200,3821266⟩,
  ⟨3533162,3821233⟩,
  ⟨3533125,3821199⟩,
  ⟨3533087,3821166⟩,
  ⟨3533049,3821132⟩,
  ⟨3533012,3821099⟩,
  ⟨3532974,3821065⟩,
  ⟨3532936,3821031⟩,
  ⟨3532899,3820998⟩,
  ⟨3532861,3820964⟩,
  ⟨3532823,3820931⟩,
  ⟨3532786,3820897⟩,
  ⟨3532748,3820864⟩,
  ⟨3532710,3820830⟩,
  ⟨3532673,3820797⟩,
  ⟨3532635,3820763⟩,
  ⟨3532597,3820730⟩,
  ⟨3532560,3820696⟩,
  ⟨3532522,3820663⟩,
  ⟨3532484,3820629⟩,
  ⟨3532447,3820596⟩,
  ⟨3532409,3820562⟩,
  ⟨3532372,3820528⟩,
  ⟨3532334,3820495⟩,
  ⟨3532296,3820461⟩,
  ⟨3532259,3820428⟩
]

theorem screenB536700Block14688_14720 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14688 screenB536700Boundary14720 screenB536700Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14688 screenB536700Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14720_14752 : List CellEndpoint := [
  ⟨3532221,3820394⟩,
  ⟨3532183,3820361⟩,
  ⟨3532146,3820327⟩,
  ⟨3532108,3820294⟩,
  ⟨3532071,3820260⟩,
  ⟨3532033,3820227⟩,
  ⟨3531995,3820193⟩,
  ⟨3531958,3820160⟩,
  ⟨3531920,3820126⟩,
  ⟨3531882,3820093⟩,
  ⟨3531845,3820059⟩,
  ⟨3531807,3820026⟩,
  ⟨3531770,3819992⟩,
  ⟨3531732,3819959⟩,
  ⟨3531695,3819925⟩,
  ⟨3531657,3819892⟩,
  ⟨3531619,3819859⟩,
  ⟨3531582,3819825⟩,
  ⟨3531544,3819792⟩,
  ⟨3531507,3819758⟩,
  ⟨3531469,3819725⟩,
  ⟨3531431,3819691⟩,
  ⟨3531394,3819658⟩,
  ⟨3531356,3819624⟩,
  ⟨3531319,3819591⟩,
  ⟨3531281,3819557⟩,
  ⟨3531244,3819524⟩,
  ⟨3531206,3819490⟩,
  ⟨3531168,3819457⟩,
  ⟨3531131,3819424⟩,
  ⟨3531093,3819390⟩,
  ⟨3531056,3819357⟩
]

theorem screenB536700Block14720_14752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14720 screenB536700Boundary14752 screenB536700Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14720 screenB536700Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14752_14784 : List CellEndpoint := [
  ⟨3531018,3819323⟩,
  ⟨3530981,3819290⟩,
  ⟨3530943,3819256⟩,
  ⟨3530905,3819223⟩,
  ⟨3530868,3819189⟩,
  ⟨3530830,3819156⟩,
  ⟨3530793,3819123⟩,
  ⟨3530755,3819089⟩,
  ⟨3530718,3819056⟩,
  ⟨3530680,3819022⟩,
  ⟨3530643,3818989⟩,
  ⟨3530605,3818955⟩,
  ⟨3530568,3818922⟩,
  ⟨3530530,3818889⟩,
  ⟨3530493,3818855⟩,
  ⟨3530455,3818822⟩,
  ⟨3530417,3818788⟩,
  ⟨3530380,3818755⟩,
  ⟨3530342,3818721⟩,
  ⟨3530305,3818688⟩,
  ⟨3530267,3818655⟩,
  ⟨3530230,3818621⟩,
  ⟨3530192,3818588⟩,
  ⟨3530155,3818554⟩,
  ⟨3530117,3818521⟩,
  ⟨3530080,3818488⟩,
  ⟨3530042,3818454⟩,
  ⟨3530005,3818421⟩,
  ⟨3529967,3818387⟩,
  ⟨3529930,3818354⟩,
  ⟨3529892,3818321⟩,
  ⟨3529855,3818287⟩
]

theorem screenB536700Block14752_14784 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14752 screenB536700Boundary14784 screenB536700Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14752 screenB536700Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14784_14816 : List CellEndpoint := [
  ⟨3529817,3818254⟩,
  ⟨3529780,3818221⟩,
  ⟨3529742,3818187⟩,
  ⟨3529705,3818154⟩,
  ⟨3529667,3818120⟩,
  ⟨3529630,3818087⟩,
  ⟨3529592,3818054⟩,
  ⟨3529555,3818020⟩,
  ⟨3529517,3817987⟩,
  ⟨3529480,3817954⟩,
  ⟨3529442,3817920⟩,
  ⟨3529405,3817887⟩,
  ⟨3529367,3817854⟩,
  ⟨3529330,3817820⟩,
  ⟨3529293,3817787⟩,
  ⟨3529255,3817753⟩,
  ⟨3529218,3817720⟩,
  ⟨3529180,3817687⟩,
  ⟨3529143,3817653⟩,
  ⟨3529105,3817620⟩,
  ⟨3529068,3817587⟩,
  ⟨3529030,3817553⟩,
  ⟨3528993,3817520⟩,
  ⟨3528955,3817487⟩,
  ⟨3528918,3817453⟩,
  ⟨3528880,3817420⟩,
  ⟨3528843,3817387⟩,
  ⟨3528806,3817353⟩,
  ⟨3528768,3817320⟩,
  ⟨3528731,3817287⟩,
  ⟨3528693,3817253⟩,
  ⟨3528656,3817220⟩
]

theorem screenB536700Block14784_14816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14784 screenB536700Boundary14816 screenB536700Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14784 screenB536700Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14816_14848 : List CellEndpoint := [
  ⟨3528618,3817187⟩,
  ⟨3528581,3817153⟩,
  ⟨3528544,3817120⟩,
  ⟨3528506,3817087⟩,
  ⟨3528469,3817054⟩,
  ⟨3528431,3817020⟩,
  ⟨3528394,3816987⟩,
  ⟨3528356,3816954⟩,
  ⟨3528319,3816920⟩,
  ⟨3528282,3816887⟩,
  ⟨3528244,3816854⟩,
  ⟨3528207,3816820⟩,
  ⟨3528169,3816787⟩,
  ⟨3528132,3816754⟩,
  ⟨3528094,3816721⟩,
  ⟨3528057,3816687⟩,
  ⟨3528020,3816654⟩,
  ⟨3527982,3816621⟩,
  ⟨3527945,3816587⟩,
  ⟨3527907,3816554⟩,
  ⟨3527870,3816521⟩,
  ⟨3527833,3816488⟩,
  ⟨3527795,3816454⟩,
  ⟨3527758,3816421⟩,
  ⟨3527720,3816388⟩,
  ⟨3527683,3816354⟩,
  ⟨3527646,3816321⟩,
  ⟨3527608,3816288⟩,
  ⟨3527571,3816255⟩,
  ⟨3527534,3816221⟩,
  ⟨3527496,3816188⟩,
  ⟨3527459,3816155⟩
]

theorem screenB536700Block14816_14848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14816 screenB536700Boundary14848 screenB536700Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14816 screenB536700Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14848_14880 : List CellEndpoint := [
  ⟨3527421,3816122⟩,
  ⟨3527384,3816088⟩,
  ⟨3527347,3816055⟩,
  ⟨3527309,3816022⟩,
  ⟨3527272,3815989⟩,
  ⟨3527235,3815955⟩,
  ⟨3527197,3815922⟩,
  ⟨3527160,3815889⟩,
  ⟨3527123,3815856⟩,
  ⟨3527085,3815822⟩,
  ⟨3527048,3815789⟩,
  ⟨3527010,3815756⟩,
  ⟨3526973,3815723⟩,
  ⟨3526936,3815690⟩,
  ⟨3526898,3815656⟩,
  ⟨3526861,3815623⟩,
  ⟨3526824,3815590⟩,
  ⟨3526786,3815557⟩,
  ⟨3526749,3815523⟩,
  ⟨3526712,3815490⟩,
  ⟨3526674,3815457⟩,
  ⟨3526637,3815424⟩,
  ⟨3526600,3815391⟩,
  ⟨3526562,3815357⟩,
  ⟨3526525,3815324⟩,
  ⟨3526488,3815291⟩,
  ⟨3526450,3815258⟩,
  ⟨3526413,3815225⟩,
  ⟨3526376,3815191⟩,
  ⟨3526339,3815158⟩,
  ⟨3526301,3815125⟩,
  ⟨3526264,3815092⟩
]

theorem screenB536700Block14848_14880 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14848 screenB536700Boundary14880 screenB536700Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14848 screenB536700Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14880_14912 : List CellEndpoint := [
  ⟨3526227,3815059⟩,
  ⟨3526189,3815025⟩,
  ⟨3526152,3814992⟩,
  ⟨3526115,3814959⟩,
  ⟨3526077,3814926⟩,
  ⟨3526040,3814893⟩,
  ⟨3526003,3814859⟩,
  ⟨3525965,3814826⟩,
  ⟨3525928,3814793⟩,
  ⟨3525891,3814760⟩,
  ⟨3525854,3814727⟩,
  ⟨3525816,3814694⟩,
  ⟨3525779,3814660⟩,
  ⟨3525742,3814627⟩,
  ⟨3525704,3814594⟩,
  ⟨3525667,3814561⟩,
  ⟨3525630,3814528⟩,
  ⟨3525593,3814495⟩,
  ⟨3525555,3814461⟩,
  ⟨3525518,3814428⟩,
  ⟨3525481,3814395⟩,
  ⟨3525444,3814362⟩,
  ⟨3525406,3814329⟩,
  ⟨3525369,3814296⟩,
  ⟨3525332,3814263⟩,
  ⟨3525294,3814229⟩,
  ⟨3525257,3814196⟩,
  ⟨3525220,3814163⟩,
  ⟨3525183,3814130⟩,
  ⟨3525145,3814097⟩,
  ⟨3525108,3814064⟩,
  ⟨3525071,3814031⟩
]

theorem screenB536700Block14880_14912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14880 screenB536700Boundary14912 screenB536700Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14880 screenB536700Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14912_14944 : List CellEndpoint := [
  ⟨3525034,3813997⟩,
  ⟨3524996,3813964⟩,
  ⟨3524959,3813931⟩,
  ⟨3524922,3813898⟩,
  ⟨3524885,3813865⟩,
  ⟨3524847,3813832⟩,
  ⟨3524810,3813799⟩,
  ⟨3524773,3813766⟩,
  ⟨3524736,3813732⟩,
  ⟨3524699,3813699⟩,
  ⟨3524661,3813666⟩,
  ⟨3524624,3813633⟩,
  ⟨3524587,3813600⟩,
  ⟨3524550,3813567⟩,
  ⟨3524512,3813534⟩,
  ⟨3524475,3813501⟩,
  ⟨3524438,3813468⟩,
  ⟨3524401,3813435⟩,
  ⟨3524364,3813401⟩,
  ⟨3524326,3813368⟩,
  ⟨3524289,3813335⟩,
  ⟨3524252,3813302⟩,
  ⟨3524215,3813269⟩,
  ⟨3524178,3813236⟩,
  ⟨3524140,3813203⟩,
  ⟨3524103,3813170⟩,
  ⟨3524066,3813137⟩,
  ⟨3524029,3813104⟩,
  ⟨3523992,3813071⟩,
  ⟨3523954,3813038⟩,
  ⟨3523917,3813005⟩,
  ⟨3523880,3812971⟩
]

theorem screenB536700Block14912_14944 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14912 screenB536700Boundary14944 screenB536700Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14912 screenB536700Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14944_14976 : List CellEndpoint := [
  ⟨3523843,3812938⟩,
  ⟨3523806,3812905⟩,
  ⟨3523768,3812872⟩,
  ⟨3523731,3812839⟩,
  ⟨3523694,3812806⟩,
  ⟨3523657,3812773⟩,
  ⟨3523620,3812740⟩,
  ⟨3523583,3812707⟩,
  ⟨3523545,3812674⟩,
  ⟨3523508,3812641⟩,
  ⟨3523471,3812608⟩,
  ⟨3523434,3812575⟩,
  ⟨3523397,3812542⟩,
  ⟨3523360,3812509⟩,
  ⟨3523322,3812476⟩,
  ⟨3523285,3812443⟩,
  ⟨3523248,3812410⟩,
  ⟨3523211,3812377⟩,
  ⟨3523174,3812344⟩,
  ⟨3523137,3812310⟩,
  ⟨3523099,3812277⟩,
  ⟨3523062,3812244⟩,
  ⟨3523025,3812211⟩,
  ⟨3522988,3812178⟩,
  ⟨3522951,3812145⟩,
  ⟨3522914,3812112⟩,
  ⟨3522877,3812079⟩,
  ⟨3522839,3812046⟩,
  ⟨3522802,3812013⟩,
  ⟨3522765,3811980⟩,
  ⟨3522728,3811947⟩,
  ⟨3522691,3811914⟩
]

theorem screenB536700Block14944_14976 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14944 screenB536700Boundary14976 screenB536700Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14944 screenB536700Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14976_15008 : List CellEndpoint := [
  ⟨3522654,3811881⟩,
  ⟨3522617,3811848⟩,
  ⟨3522580,3811815⟩,
  ⟨3522542,3811782⟩,
  ⟨3522505,3811749⟩,
  ⟨3522468,3811716⟩,
  ⟨3522431,3811683⟩,
  ⟨3522394,3811650⟩,
  ⟨3522357,3811617⟩,
  ⟨3522320,3811584⟩,
  ⟨3522283,3811551⟩,
  ⟨3522246,3811518⟩,
  ⟨3522208,3811485⟩,
  ⟨3522171,3811452⟩,
  ⟨3522134,3811419⟩,
  ⟨3522097,3811386⟩,
  ⟨3522060,3811354⟩,
  ⟨3522023,3811321⟩,
  ⟨3521986,3811288⟩,
  ⟨3521949,3811255⟩,
  ⟨3521912,3811222⟩,
  ⟨3521875,3811189⟩,
  ⟨3521838,3811156⟩,
  ⟨3521800,3811123⟩,
  ⟨3521763,3811090⟩,
  ⟨3521726,3811057⟩,
  ⟨3521689,3811024⟩,
  ⟨3521652,3810991⟩,
  ⟨3521615,3810958⟩,
  ⟨3521578,3810925⟩,
  ⟨3521541,3810892⟩,
  ⟨3521504,3810859⟩
]

theorem screenB536700Block14976_15008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14976 screenB536700Boundary15008 screenB536700Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14976 screenB536700Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15008_15040 : List CellEndpoint := [
  ⟨3521467,3810826⟩,
  ⟨3521430,3810793⟩,
  ⟨3521393,3810760⟩,
  ⟨3521356,3810727⟩,
  ⟨3521319,3810694⟩,
  ⟨3521282,3810662⟩,
  ⟨3521244,3810629⟩,
  ⟨3521207,3810596⟩,
  ⟨3521170,3810563⟩,
  ⟨3521133,3810530⟩,
  ⟨3521096,3810497⟩,
  ⟨3521059,3810464⟩,
  ⟨3521022,3810431⟩,
  ⟨3520985,3810398⟩,
  ⟨3520948,3810365⟩,
  ⟨3520911,3810332⟩,
  ⟨3520874,3810299⟩,
  ⟨3520837,3810267⟩,
  ⟨3520800,3810234⟩,
  ⟨3520763,3810201⟩,
  ⟨3520726,3810168⟩,
  ⟨3520689,3810135⟩,
  ⟨3520652,3810102⟩,
  ⟨3520615,3810069⟩,
  ⟨3520578,3810036⟩,
  ⟨3520541,3810003⟩,
  ⟨3520504,3809970⟩,
  ⟨3520467,3809938⟩,
  ⟨3520430,3809905⟩,
  ⟨3520393,3809872⟩,
  ⟨3520356,3809839⟩,
  ⟨3520319,3809806⟩
]

theorem screenB536700Block15008_15040 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15008 screenB536700Boundary15040 screenB536700Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15008 screenB536700Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15040_15072 : List CellEndpoint := [
  ⟨3520282,3809773⟩,
  ⟨3520245,3809740⟩,
  ⟨3520208,3809707⟩,
  ⟨3520171,3809675⟩,
  ⟨3520134,3809642⟩,
  ⟨3520097,3809609⟩,
  ⟨3520060,3809576⟩,
  ⟨3520023,3809543⟩,
  ⟨3519986,3809510⟩,
  ⟨3519949,3809477⟩,
  ⟨3519912,3809444⟩,
  ⟨3519875,3809412⟩,
  ⟨3519838,3809379⟩,
  ⟨3519801,3809346⟩,
  ⟨3519764,3809313⟩,
  ⟨3519727,3809280⟩,
  ⟨3519690,3809247⟩,
  ⟨3519653,3809214⟩,
  ⟨3519616,3809182⟩,
  ⟨3519579,3809149⟩,
  ⟨3519542,3809116⟩,
  ⟨3519505,3809083⟩,
  ⟨3519468,3809050⟩,
  ⟨3519431,3809017⟩,
  ⟨3519394,3808985⟩,
  ⟨3519357,3808952⟩,
  ⟨3519320,3808919⟩,
  ⟨3519283,3808886⟩,
  ⟨3519247,3808853⟩,
  ⟨3519210,3808820⟩,
  ⟨3519173,3808788⟩,
  ⟨3519136,3808755⟩
]

theorem screenB536700Block15040_15072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15040 screenB536700Boundary15072 screenB536700Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15040 screenB536700Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15072_15104 : List CellEndpoint := [
  ⟨3519099,3808722⟩,
  ⟨3519062,3808689⟩,
  ⟨3519025,3808656⟩,
  ⟨3518988,3808624⟩,
  ⟨3518951,3808591⟩,
  ⟨3518914,3808558⟩,
  ⟨3518877,3808525⟩,
  ⟨3518840,3808492⟩,
  ⟨3518803,3808460⟩,
  ⟨3518766,3808427⟩,
  ⟨3518729,3808394⟩,
  ⟨3518693,3808361⟩,
  ⟨3518656,3808328⟩,
  ⟨3518619,3808296⟩,
  ⟨3518582,3808263⟩,
  ⟨3518545,3808230⟩,
  ⟨3518508,3808197⟩,
  ⟨3518471,3808164⟩,
  ⟨3518434,3808132⟩,
  ⟨3518397,3808099⟩,
  ⟨3518360,3808066⟩,
  ⟨3518323,3808033⟩,
  ⟨3518287,3808001⟩,
  ⟨3518250,3807968⟩,
  ⟨3518213,3807935⟩,
  ⟨3518176,3807902⟩,
  ⟨3518139,3807869⟩,
  ⟨3518102,3807837⟩,
  ⟨3518065,3807804⟩,
  ⟨3518028,3807771⟩,
  ⟨3517991,3807738⟩,
  ⟨3517955,3807706⟩
]

theorem screenB536700Block15072_15104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15072 screenB536700Boundary15104 screenB536700Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15072 screenB536700Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15104_15136 : List CellEndpoint := [
  ⟨3517918,3807673⟩,
  ⟨3517881,3807640⟩,
  ⟨3517844,3807607⟩,
  ⟨3517807,3807575⟩,
  ⟨3517770,3807542⟩,
  ⟨3517733,3807509⟩,
  ⟨3517696,3807476⟩,
  ⟨3517660,3807444⟩,
  ⟨3517623,3807411⟩,
  ⟨3517586,3807378⟩,
  ⟨3517549,3807345⟩,
  ⟨3517512,3807313⟩,
  ⟨3517475,3807280⟩,
  ⟨3517438,3807247⟩,
  ⟨3517402,3807214⟩,
  ⟨3517365,3807182⟩,
  ⟨3517328,3807149⟩,
  ⟨3517291,3807116⟩,
  ⟨3517254,3807084⟩,
  ⟨3517217,3807051⟩,
  ⟨3517180,3807018⟩,
  ⟨3517144,3806985⟩,
  ⟨3517107,3806953⟩,
  ⟨3517070,3806920⟩,
  ⟨3517033,3806887⟩,
  ⟨3516996,3806855⟩,
  ⟨3516959,3806822⟩,
  ⟨3516923,3806789⟩,
  ⟨3516886,3806756⟩,
  ⟨3516849,3806724⟩,
  ⟨3516812,3806691⟩,
  ⟨3516775,3806658⟩
]

theorem screenB536700Block15104_15136 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15104 screenB536700Boundary15136 screenB536700Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15104 screenB536700Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15136_15168 : List CellEndpoint := [
  ⟨3516738,3806626⟩,
  ⟨3516702,3806593⟩,
  ⟨3516665,3806560⟩,
  ⟨3516628,3806528⟩,
  ⟨3516591,3806495⟩,
  ⟨3516554,3806462⟩,
  ⟨3516518,3806430⟩,
  ⟨3516481,3806397⟩,
  ⟨3516444,3806364⟩,
  ⟨3516407,3806332⟩,
  ⟨3516370,3806299⟩,
  ⟨3516334,3806266⟩,
  ⟨3516297,3806234⟩,
  ⟨3516260,3806201⟩,
  ⟨3516223,3806168⟩,
  ⟨3516186,3806136⟩,
  ⟨3516150,3806103⟩,
  ⟨3516113,3806070⟩,
  ⟨3516076,3806038⟩,
  ⟨3516039,3806005⟩,
  ⟨3516002,3805972⟩,
  ⟨3515966,3805940⟩,
  ⟨3515929,3805907⟩,
  ⟨3515892,3805874⟩,
  ⟨3515855,3805842⟩,
  ⟨3515819,3805809⟩,
  ⟨3515782,3805776⟩,
  ⟨3515745,3805744⟩,
  ⟨3515708,3805711⟩,
  ⟨3515671,3805678⟩,
  ⟨3515635,3805646⟩,
  ⟨3515598,3805613⟩
]

theorem screenB536700Block15136_15168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15136 screenB536700Boundary15168 screenB536700Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15136 screenB536700Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15168_15200 : List CellEndpoint := [
  ⟨3515561,3805580⟩,
  ⟨3515524,3805548⟩,
  ⟨3515488,3805515⟩,
  ⟨3515451,3805483⟩,
  ⟨3515414,3805450⟩,
  ⟨3515377,3805417⟩,
  ⟨3515341,3805385⟩,
  ⟨3515304,3805352⟩,
  ⟨3515267,3805319⟩,
  ⟨3515230,3805287⟩,
  ⟨3515194,3805254⟩,
  ⟨3515157,3805222⟩,
  ⟨3515120,3805189⟩,
  ⟨3515083,3805156⟩,
  ⟨3515047,3805124⟩,
  ⟨3515010,3805091⟩,
  ⟨3514973,3805059⟩,
  ⟨3514936,3805026⟩,
  ⟨3514900,3804993⟩,
  ⟨3514863,3804961⟩,
  ⟨3514826,3804928⟩,
  ⟨3514790,3804896⟩,
  ⟨3514753,3804863⟩,
  ⟨3514716,3804830⟩,
  ⟨3514679,3804798⟩,
  ⟨3514643,3804765⟩,
  ⟨3514606,3804733⟩,
  ⟨3514569,3804700⟩,
  ⟨3514533,3804667⟩,
  ⟨3514496,3804635⟩,
  ⟨3514459,3804602⟩,
  ⟨3514422,3804570⟩
]

theorem screenB536700Block15168_15200 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15168 screenB536700Boundary15200 screenB536700Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15168 screenB536700Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15200_15232 : List CellEndpoint := [
  ⟨3514386,3804537⟩,
  ⟨3514349,3804505⟩,
  ⟨3514312,3804472⟩,
  ⟨3514276,3804439⟩,
  ⟨3514239,3804407⟩,
  ⟨3514202,3804374⟩,
  ⟨3514166,3804342⟩,
  ⟨3514129,3804309⟩,
  ⟨3514092,3804277⟩,
  ⟨3514056,3804244⟩,
  ⟨3514019,3804212⟩,
  ⟨3513982,3804179⟩,
  ⟨3513945,3804146⟩,
  ⟨3513909,3804114⟩,
  ⟨3513872,3804081⟩,
  ⟨3513835,3804049⟩,
  ⟨3513799,3804016⟩,
  ⟨3513762,3803984⟩,
  ⟨3513725,3803951⟩,
  ⟨3513689,3803919⟩,
  ⟨3513652,3803886⟩,
  ⟨3513615,3803854⟩,
  ⟨3513579,3803821⟩,
  ⟨3513542,3803789⟩,
  ⟨3513505,3803756⟩,
  ⟨3513469,3803723⟩,
  ⟨3513432,3803691⟩,
  ⟨3513396,3803658⟩,
  ⟨3513359,3803626⟩,
  ⟨3513322,3803593⟩,
  ⟨3513286,3803561⟩,
  ⟨3513249,3803528⟩
]

theorem screenB536700Block15200_15232 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15200 screenB536700Boundary15232 screenB536700Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15200 screenB536700Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15232_15264 : List CellEndpoint := [
  ⟨3513212,3803496⟩,
  ⟨3513176,3803463⟩,
  ⟨3513139,3803431⟩,
  ⟨3513102,3803398⟩,
  ⟨3513066,3803366⟩,
  ⟨3513029,3803333⟩,
  ⟨3512993,3803301⟩,
  ⟨3512956,3803268⟩,
  ⟨3512919,3803236⟩,
  ⟨3512883,3803203⟩,
  ⟨3512846,3803171⟩,
  ⟨3512809,3803138⟩,
  ⟨3512773,3803106⟩,
  ⟨3512736,3803073⟩,
  ⟨3512700,3803041⟩,
  ⟨3512663,3803008⟩,
  ⟨3512626,3802976⟩,
  ⟨3512590,3802943⟩,
  ⟨3512553,3802911⟩,
  ⟨3512517,3802878⟩,
  ⟨3512480,3802846⟩,
  ⟨3512443,3802814⟩,
  ⟨3512407,3802781⟩,
  ⟨3512370,3802749⟩,
  ⟨3512334,3802716⟩,
  ⟨3512297,3802684⟩,
  ⟨3512260,3802651⟩,
  ⟨3512224,3802619⟩,
  ⟨3512187,3802586⟩,
  ⟨3512151,3802554⟩,
  ⟨3512114,3802521⟩,
  ⟨3512077,3802489⟩
]

theorem screenB536700Block15232_15264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15232 screenB536700Boundary15264 screenB536700Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15232 screenB536700Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15264_15296 : List CellEndpoint := [
  ⟨3512041,3802456⟩,
  ⟨3512004,3802424⟩,
  ⟨3511968,3802392⟩,
  ⟨3511931,3802359⟩,
  ⟨3511895,3802327⟩,
  ⟨3511858,3802294⟩,
  ⟨3511821,3802262⟩,
  ⟨3511785,3802229⟩,
  ⟨3511748,3802197⟩,
  ⟨3511712,3802164⟩,
  ⟨3511675,3802132⟩,
  ⟨3511639,3802100⟩,
  ⟨3511602,3802067⟩,
  ⟨3511566,3802035⟩,
  ⟨3511529,3802002⟩,
  ⟨3511492,3801970⟩,
  ⟨3511456,3801937⟩,
  ⟨3511419,3801905⟩,
  ⟨3511383,3801873⟩,
  ⟨3511346,3801840⟩,
  ⟨3511310,3801808⟩,
  ⟨3511273,3801775⟩,
  ⟨3511237,3801743⟩,
  ⟨3511200,3801711⟩,
  ⟨3511164,3801678⟩,
  ⟨3511127,3801646⟩,
  ⟨3511090,3801613⟩,
  ⟨3511054,3801581⟩,
  ⟨3511017,3801549⟩,
  ⟨3510981,3801516⟩,
  ⟨3510944,3801484⟩,
  ⟨3510908,3801451⟩
]

theorem screenB536700Block15264_15296 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15264 screenB536700Boundary15296 screenB536700Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15264 screenB536700Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15296_15328 : List CellEndpoint := [
  ⟨3510871,3801419⟩,
  ⟨3510835,3801387⟩,
  ⟨3510798,3801354⟩,
  ⟨3510762,3801322⟩,
  ⟨3510725,3801289⟩,
  ⟨3510689,3801257⟩,
  ⟨3510652,3801225⟩,
  ⟨3510616,3801192⟩,
  ⟨3510579,3801160⟩,
  ⟨3510543,3801128⟩,
  ⟨3510506,3801095⟩,
  ⟨3510470,3801063⟩,
  ⟨3510433,3801030⟩,
  ⟨3510397,3800998⟩,
  ⟨3510360,3800966⟩,
  ⟨3510324,3800933⟩,
  ⟨3510287,3800901⟩,
  ⟨3510251,3800869⟩,
  ⟨3510214,3800836⟩,
  ⟨3510178,3800804⟩,
  ⟨3510141,3800772⟩,
  ⟨3510105,3800739⟩,
  ⟨3510068,3800707⟩,
  ⟨3510032,3800674⟩,
  ⟨3509995,3800642⟩,
  ⟨3509959,3800610⟩,
  ⟨3509922,3800577⟩,
  ⟨3509886,3800545⟩,
  ⟨3509849,3800513⟩,
  ⟨3509813,3800480⟩,
  ⟨3509776,3800448⟩,
  ⟨3509740,3800416⟩
]

theorem screenB536700Block15296_15328 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15296 screenB536700Boundary15328 screenB536700Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15296 screenB536700Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15328_15360 : List CellEndpoint := [
  ⟨3509703,3800383⟩,
  ⟨3509667,3800351⟩,
  ⟨3509631,3800319⟩,
  ⟨3509594,3800286⟩,
  ⟨3509558,3800254⟩,
  ⟨3509521,3800222⟩,
  ⟨3509485,3800189⟩,
  ⟨3509448,3800157⟩,
  ⟨3509412,3800125⟩,
  ⟨3509375,3800092⟩,
  ⟨3509339,3800060⟩,
  ⟨3509302,3800028⟩,
  ⟨3509266,3799996⟩,
  ⟨3509230,3799963⟩,
  ⟨3509193,3799931⟩,
  ⟨3509157,3799899⟩,
  ⟨3509120,3799866⟩,
  ⟨3509084,3799834⟩,
  ⟨3509047,3799802⟩,
  ⟨3509011,3799769⟩,
  ⟨3508974,3799737⟩,
  ⟨3508938,3799705⟩,
  ⟨3508902,3799673⟩,
  ⟨3508865,3799640⟩,
  ⟨3508829,3799608⟩,
  ⟨3508792,3799576⟩,
  ⟨3508756,3799543⟩,
  ⟨3508720,3799511⟩,
  ⟨3508683,3799479⟩,
  ⟨3508647,3799447⟩,
  ⟨3508610,3799414⟩,
  ⟨3508574,3799382⟩
]

theorem screenB536700Block15328_15360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15328 screenB536700Boundary15360 screenB536700Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15328 screenB536700Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14336_14400 : List CellEndpoint := screenB536700Rows14336_14368++screenB536700Rows14368_14400
theorem screenB536700Block14336_14400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14336 screenB536700Boundary14400 screenB536700Rows14336_14400 :=
  screenB536700Block14336_14368.append screenB536700Block14368_14400

def screenB536700Rows14400_14464 : List CellEndpoint := screenB536700Rows14400_14432++screenB536700Rows14432_14464
theorem screenB536700Block14400_14464 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14400 screenB536700Boundary14464 screenB536700Rows14400_14464 :=
  screenB536700Block14400_14432.append screenB536700Block14432_14464

def screenB536700Rows14336_14464 : List CellEndpoint := screenB536700Rows14336_14400++screenB536700Rows14400_14464
theorem screenB536700Block14336_14464 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14336 screenB536700Boundary14464 screenB536700Rows14336_14464 :=
  screenB536700Block14336_14400.append screenB536700Block14400_14464

def screenB536700Rows14464_14528 : List CellEndpoint := screenB536700Rows14464_14496++screenB536700Rows14496_14528
theorem screenB536700Block14464_14528 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14464 screenB536700Boundary14528 screenB536700Rows14464_14528 :=
  screenB536700Block14464_14496.append screenB536700Block14496_14528

def screenB536700Rows14528_14592 : List CellEndpoint := screenB536700Rows14528_14560++screenB536700Rows14560_14592
theorem screenB536700Block14528_14592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14528 screenB536700Boundary14592 screenB536700Rows14528_14592 :=
  screenB536700Block14528_14560.append screenB536700Block14560_14592

def screenB536700Rows14464_14592 : List CellEndpoint := screenB536700Rows14464_14528++screenB536700Rows14528_14592
theorem screenB536700Block14464_14592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14464 screenB536700Boundary14592 screenB536700Rows14464_14592 :=
  screenB536700Block14464_14528.append screenB536700Block14528_14592

def screenB536700Rows14336_14592 : List CellEndpoint := screenB536700Rows14336_14464++screenB536700Rows14464_14592
theorem screenB536700Block14336_14592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14336 screenB536700Boundary14592 screenB536700Rows14336_14592 :=
  screenB536700Block14336_14464.append screenB536700Block14464_14592

def screenB536700Rows14592_14656 : List CellEndpoint := screenB536700Rows14592_14624++screenB536700Rows14624_14656
theorem screenB536700Block14592_14656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14592 screenB536700Boundary14656 screenB536700Rows14592_14656 :=
  screenB536700Block14592_14624.append screenB536700Block14624_14656

def screenB536700Rows14656_14720 : List CellEndpoint := screenB536700Rows14656_14688++screenB536700Rows14688_14720
theorem screenB536700Block14656_14720 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14656 screenB536700Boundary14720 screenB536700Rows14656_14720 :=
  screenB536700Block14656_14688.append screenB536700Block14688_14720

def screenB536700Rows14592_14720 : List CellEndpoint := screenB536700Rows14592_14656++screenB536700Rows14656_14720
theorem screenB536700Block14592_14720 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14592 screenB536700Boundary14720 screenB536700Rows14592_14720 :=
  screenB536700Block14592_14656.append screenB536700Block14656_14720

def screenB536700Rows14720_14784 : List CellEndpoint := screenB536700Rows14720_14752++screenB536700Rows14752_14784
theorem screenB536700Block14720_14784 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14720 screenB536700Boundary14784 screenB536700Rows14720_14784 :=
  screenB536700Block14720_14752.append screenB536700Block14752_14784

def screenB536700Rows14784_14848 : List CellEndpoint := screenB536700Rows14784_14816++screenB536700Rows14816_14848
theorem screenB536700Block14784_14848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14784 screenB536700Boundary14848 screenB536700Rows14784_14848 :=
  screenB536700Block14784_14816.append screenB536700Block14816_14848

def screenB536700Rows14720_14848 : List CellEndpoint := screenB536700Rows14720_14784++screenB536700Rows14784_14848
theorem screenB536700Block14720_14848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14720 screenB536700Boundary14848 screenB536700Rows14720_14848 :=
  screenB536700Block14720_14784.append screenB536700Block14784_14848

def screenB536700Rows14592_14848 : List CellEndpoint := screenB536700Rows14592_14720++screenB536700Rows14720_14848
theorem screenB536700Block14592_14848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14592 screenB536700Boundary14848 screenB536700Rows14592_14848 :=
  screenB536700Block14592_14720.append screenB536700Block14720_14848

def screenB536700Rows14336_14848 : List CellEndpoint := screenB536700Rows14336_14592++screenB536700Rows14592_14848
theorem screenB536700Block14336_14848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14336 screenB536700Boundary14848 screenB536700Rows14336_14848 :=
  screenB536700Block14336_14592.append screenB536700Block14592_14848

def screenB536700Rows14848_14912 : List CellEndpoint := screenB536700Rows14848_14880++screenB536700Rows14880_14912
theorem screenB536700Block14848_14912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14848 screenB536700Boundary14912 screenB536700Rows14848_14912 :=
  screenB536700Block14848_14880.append screenB536700Block14880_14912

def screenB536700Rows14912_14976 : List CellEndpoint := screenB536700Rows14912_14944++screenB536700Rows14944_14976
theorem screenB536700Block14912_14976 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14912 screenB536700Boundary14976 screenB536700Rows14912_14976 :=
  screenB536700Block14912_14944.append screenB536700Block14944_14976

def screenB536700Rows14848_14976 : List CellEndpoint := screenB536700Rows14848_14912++screenB536700Rows14912_14976
theorem screenB536700Block14848_14976 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14848 screenB536700Boundary14976 screenB536700Rows14848_14976 :=
  screenB536700Block14848_14912.append screenB536700Block14912_14976

def screenB536700Rows14976_15040 : List CellEndpoint := screenB536700Rows14976_15008++screenB536700Rows15008_15040
theorem screenB536700Block14976_15040 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14976 screenB536700Boundary15040 screenB536700Rows14976_15040 :=
  screenB536700Block14976_15008.append screenB536700Block15008_15040

def screenB536700Rows15040_15104 : List CellEndpoint := screenB536700Rows15040_15072++screenB536700Rows15072_15104
theorem screenB536700Block15040_15104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15040 screenB536700Boundary15104 screenB536700Rows15040_15104 :=
  screenB536700Block15040_15072.append screenB536700Block15072_15104

def screenB536700Rows14976_15104 : List CellEndpoint := screenB536700Rows14976_15040++screenB536700Rows15040_15104
theorem screenB536700Block14976_15104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14976 screenB536700Boundary15104 screenB536700Rows14976_15104 :=
  screenB536700Block14976_15040.append screenB536700Block15040_15104

def screenB536700Rows14848_15104 : List CellEndpoint := screenB536700Rows14848_14976++screenB536700Rows14976_15104
theorem screenB536700Block14848_15104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14848 screenB536700Boundary15104 screenB536700Rows14848_15104 :=
  screenB536700Block14848_14976.append screenB536700Block14976_15104

def screenB536700Rows15104_15168 : List CellEndpoint := screenB536700Rows15104_15136++screenB536700Rows15136_15168
theorem screenB536700Block15104_15168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15104 screenB536700Boundary15168 screenB536700Rows15104_15168 :=
  screenB536700Block15104_15136.append screenB536700Block15136_15168

def screenB536700Rows15168_15232 : List CellEndpoint := screenB536700Rows15168_15200++screenB536700Rows15200_15232
theorem screenB536700Block15168_15232 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15168 screenB536700Boundary15232 screenB536700Rows15168_15232 :=
  screenB536700Block15168_15200.append screenB536700Block15200_15232

def screenB536700Rows15104_15232 : List CellEndpoint := screenB536700Rows15104_15168++screenB536700Rows15168_15232
theorem screenB536700Block15104_15232 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15104 screenB536700Boundary15232 screenB536700Rows15104_15232 :=
  screenB536700Block15104_15168.append screenB536700Block15168_15232

def screenB536700Rows15232_15296 : List CellEndpoint := screenB536700Rows15232_15264++screenB536700Rows15264_15296
theorem screenB536700Block15232_15296 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15232 screenB536700Boundary15296 screenB536700Rows15232_15296 :=
  screenB536700Block15232_15264.append screenB536700Block15264_15296

def screenB536700Rows15296_15360 : List CellEndpoint := screenB536700Rows15296_15328++screenB536700Rows15328_15360
theorem screenB536700Block15296_15360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15296 screenB536700Boundary15360 screenB536700Rows15296_15360 :=
  screenB536700Block15296_15328.append screenB536700Block15328_15360

def screenB536700Rows15232_15360 : List CellEndpoint := screenB536700Rows15232_15296++screenB536700Rows15296_15360
theorem screenB536700Block15232_15360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15232 screenB536700Boundary15360 screenB536700Rows15232_15360 :=
  screenB536700Block15232_15296.append screenB536700Block15296_15360

def screenB536700Rows15104_15360 : List CellEndpoint := screenB536700Rows15104_15232++screenB536700Rows15232_15360
theorem screenB536700Block15104_15360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15104 screenB536700Boundary15360 screenB536700Rows15104_15360 :=
  screenB536700Block15104_15232.append screenB536700Block15232_15360

def screenB536700Rows14848_15360 : List CellEndpoint := screenB536700Rows14848_15104++screenB536700Rows15104_15360
theorem screenB536700Block14848_15360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14848 screenB536700Boundary15360 screenB536700Rows14848_15360 :=
  screenB536700Block14848_15104.append screenB536700Block15104_15360

def screenB536700Rows14336_15360 : List CellEndpoint := screenB536700Rows14336_14848++screenB536700Rows14848_15360
theorem screenB536700Block14336_15360 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14336 screenB536700Boundary15360 screenB536700Rows14336_15360 :=
  screenB536700Block14336_14848.append screenB536700Block14848_15360

end V8.RealModel.ScreenGrid
