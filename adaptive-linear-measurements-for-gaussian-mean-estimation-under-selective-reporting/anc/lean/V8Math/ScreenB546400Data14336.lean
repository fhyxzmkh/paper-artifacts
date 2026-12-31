import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows14336_14368 : List CellEndpoint := [
  ⟨3551784,3837851⟩,
  ⟨3551745,3837817⟩,
  ⟨3551707,3837783⟩,
  ⟨3551669,3837748⟩,
  ⟨3551631,3837714⟩,
  ⟨3551592,3837680⟩,
  ⟨3551554,3837645⟩,
  ⟨3551516,3837611⟩,
  ⟨3551477,3837577⟩,
  ⟨3551439,3837543⟩,
  ⟨3551401,3837508⟩,
  ⟨3551362,3837474⟩,
  ⟨3551324,3837440⟩,
  ⟨3551286,3837406⟩,
  ⟨3551247,3837372⟩,
  ⟨3551209,3837337⟩,
  ⟨3551171,3837303⟩,
  ⟨3551133,3837269⟩,
  ⟨3551094,3837235⟩,
  ⟨3551056,3837200⟩,
  ⟨3551018,3837166⟩,
  ⟨3550979,3837132⟩,
  ⟨3550941,3837098⟩,
  ⟨3550903,3837063⟩,
  ⟨3550865,3837029⟩,
  ⟨3550826,3836995⟩,
  ⟨3550788,3836961⟩,
  ⟨3550750,3836927⟩,
  ⟨3550711,3836892⟩,
  ⟨3550673,3836858⟩,
  ⟨3550635,3836824⟩,
  ⟨3550597,3836790⟩
]

theorem screenB546400Block14336_14368 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14336 screenB546400Boundary14368 screenB546400Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14336 screenB546400Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14368_14400 : List CellEndpoint := [
  ⟨3550558,3836756⟩,
  ⟨3550520,3836721⟩,
  ⟨3550482,3836687⟩,
  ⟨3550444,3836653⟩,
  ⟨3550405,3836619⟩,
  ⟨3550367,3836585⟩,
  ⟨3550329,3836550⟩,
  ⟨3550291,3836516⟩,
  ⟨3550252,3836482⟩,
  ⟨3550214,3836448⟩,
  ⟨3550176,3836414⟩,
  ⟨3550138,3836380⟩,
  ⟨3550099,3836345⟩,
  ⟨3550061,3836311⟩,
  ⟨3550023,3836277⟩,
  ⟨3549985,3836243⟩,
  ⟨3549946,3836209⟩,
  ⟨3549908,3836174⟩,
  ⟨3549870,3836140⟩,
  ⟨3549832,3836106⟩,
  ⟨3549793,3836072⟩,
  ⟨3549755,3836038⟩,
  ⟨3549717,3836004⟩,
  ⟨3549679,3835970⟩,
  ⟨3549641,3835935⟩,
  ⟨3549602,3835901⟩,
  ⟨3549564,3835867⟩,
  ⟨3549526,3835833⟩,
  ⟨3549488,3835799⟩,
  ⟨3549450,3835765⟩,
  ⟨3549411,3835731⟩,
  ⟨3549373,3835696⟩
]

theorem screenB546400Block14368_14400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14368 screenB546400Boundary14400 screenB546400Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14368 screenB546400Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14400_14432 : List CellEndpoint := [
  ⟨3549335,3835662⟩,
  ⟨3549297,3835628⟩,
  ⟨3549259,3835594⟩,
  ⟨3549220,3835560⟩,
  ⟨3549182,3835526⟩,
  ⟨3549144,3835492⟩,
  ⟨3549106,3835458⟩,
  ⟨3549068,3835423⟩,
  ⟨3549030,3835389⟩,
  ⟨3548991,3835355⟩,
  ⟨3548953,3835321⟩,
  ⟨3548915,3835287⟩,
  ⟨3548877,3835253⟩,
  ⟨3548839,3835219⟩,
  ⟨3548800,3835185⟩,
  ⟨3548762,3835151⟩,
  ⟨3548724,3835116⟩,
  ⟨3548686,3835082⟩,
  ⟨3548648,3835048⟩,
  ⟨3548610,3835014⟩,
  ⟨3548572,3834980⟩,
  ⟨3548533,3834946⟩,
  ⟨3548495,3834912⟩,
  ⟨3548457,3834878⟩,
  ⟨3548419,3834844⟩,
  ⟨3548381,3834810⟩,
  ⟨3548343,3834776⟩,
  ⟨3548305,3834741⟩,
  ⟨3548266,3834707⟩,
  ⟨3548228,3834673⟩,
  ⟨3548190,3834639⟩,
  ⟨3548152,3834605⟩
]

theorem screenB546400Block14400_14432 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14400 screenB546400Boundary14432 screenB546400Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14400 screenB546400Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14432_14464 : List CellEndpoint := [
  ⟨3548114,3834571⟩,
  ⟨3548076,3834537⟩,
  ⟨3548038,3834503⟩,
  ⟨3548000,3834469⟩,
  ⟨3547961,3834435⟩,
  ⟨3547923,3834401⟩,
  ⟨3547885,3834367⟩,
  ⟨3547847,3834333⟩,
  ⟨3547809,3834299⟩,
  ⟨3547771,3834265⟩,
  ⟨3547733,3834231⟩,
  ⟨3547695,3834197⟩,
  ⟨3547657,3834163⟩,
  ⟨3547618,3834128⟩,
  ⟨3547580,3834094⟩,
  ⟨3547542,3834060⟩,
  ⟨3547504,3834026⟩,
  ⟨3547466,3833992⟩,
  ⟨3547428,3833958⟩,
  ⟨3547390,3833924⟩,
  ⟨3547352,3833890⟩,
  ⟨3547314,3833856⟩,
  ⟨3547276,3833822⟩,
  ⟨3547238,3833788⟩,
  ⟨3547200,3833754⟩,
  ⟨3547161,3833720⟩,
  ⟨3547123,3833686⟩,
  ⟨3547085,3833652⟩,
  ⟨3547047,3833618⟩,
  ⟨3547009,3833584⟩,
  ⟨3546971,3833550⟩,
  ⟨3546933,3833516⟩
]

theorem screenB546400Block14432_14464 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14432 screenB546400Boundary14464 screenB546400Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14432 screenB546400Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14464_14496 : List CellEndpoint := [
  ⟨3546895,3833482⟩,
  ⟨3546857,3833448⟩,
  ⟨3546819,3833414⟩,
  ⟨3546781,3833380⟩,
  ⟨3546743,3833346⟩,
  ⟨3546705,3833312⟩,
  ⟨3546667,3833278⟩,
  ⟨3546629,3833244⟩,
  ⟨3546590,3833210⟩,
  ⟨3546552,3833176⟩,
  ⟨3546514,3833142⟩,
  ⟨3546476,3833108⟩,
  ⟨3546438,3833074⟩,
  ⟨3546400,3833040⟩,
  ⟨3546362,3833006⟩,
  ⟨3546324,3832972⟩,
  ⟨3546286,3832938⟩,
  ⟨3546248,3832904⟩,
  ⟨3546210,3832871⟩,
  ⟨3546172,3832837⟩,
  ⟨3546134,3832803⟩,
  ⟨3546096,3832769⟩,
  ⟨3546058,3832735⟩,
  ⟨3546020,3832701⟩,
  ⟨3545982,3832667⟩,
  ⟨3545944,3832633⟩,
  ⟨3545906,3832599⟩,
  ⟨3545868,3832565⟩,
  ⟨3545830,3832531⟩,
  ⟨3545792,3832497⟩,
  ⟨3545754,3832463⟩,
  ⟨3545716,3832429⟩
]

theorem screenB546400Block14464_14496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14464 screenB546400Boundary14496 screenB546400Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14464 screenB546400Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14496_14528 : List CellEndpoint := [
  ⟨3545678,3832395⟩,
  ⟨3545640,3832361⟩,
  ⟨3545602,3832327⟩,
  ⟨3545564,3832293⟩,
  ⟨3545526,3832260⟩,
  ⟨3545488,3832226⟩,
  ⟨3545450,3832192⟩,
  ⟨3545412,3832158⟩,
  ⟨3545374,3832124⟩,
  ⟨3545336,3832090⟩,
  ⟨3545298,3832056⟩,
  ⟨3545260,3832022⟩,
  ⟨3545222,3831988⟩,
  ⟨3545184,3831954⟩,
  ⟨3545146,3831920⟩,
  ⟨3545108,3831887⟩,
  ⟨3545070,3831853⟩,
  ⟨3545032,3831819⟩,
  ⟨3544994,3831785⟩,
  ⟨3544956,3831751⟩,
  ⟨3544918,3831717⟩,
  ⟨3544880,3831683⟩,
  ⟨3544842,3831649⟩,
  ⟨3544804,3831615⟩,
  ⟨3544766,3831581⟩,
  ⟨3544728,3831548⟩,
  ⟨3544691,3831514⟩,
  ⟨3544653,3831480⟩,
  ⟨3544615,3831446⟩,
  ⟨3544577,3831412⟩,
  ⟨3544539,3831378⟩,
  ⟨3544501,3831344⟩
]

theorem screenB546400Block14496_14528 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14496 screenB546400Boundary14528 screenB546400Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14496 screenB546400Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14528_14560 : List CellEndpoint := [
  ⟨3544463,3831310⟩,
  ⟨3544425,3831277⟩,
  ⟨3544387,3831243⟩,
  ⟨3544349,3831209⟩,
  ⟨3544311,3831175⟩,
  ⟨3544273,3831141⟩,
  ⟨3544235,3831107⟩,
  ⟨3544197,3831073⟩,
  ⟨3544160,3831040⟩,
  ⟨3544122,3831006⟩,
  ⟨3544084,3830972⟩,
  ⟨3544046,3830938⟩,
  ⟨3544008,3830904⟩,
  ⟨3543970,3830870⟩,
  ⟨3543932,3830837⟩,
  ⟨3543894,3830803⟩,
  ⟨3543856,3830769⟩,
  ⟨3543818,3830735⟩,
  ⟨3543780,3830701⟩,
  ⟨3543743,3830667⟩,
  ⟨3543705,3830634⟩,
  ⟨3543667,3830600⟩,
  ⟨3543629,3830566⟩,
  ⟨3543591,3830532⟩,
  ⟨3543553,3830498⟩,
  ⟨3543515,3830465⟩,
  ⟨3543477,3830431⟩,
  ⟨3543440,3830397⟩,
  ⟨3543402,3830363⟩,
  ⟨3543364,3830329⟩,
  ⟨3543326,3830295⟩,
  ⟨3543288,3830262⟩
]

theorem screenB546400Block14528_14560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14528 screenB546400Boundary14560 screenB546400Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14528 screenB546400Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14560_14592 : List CellEndpoint := [
  ⟨3543250,3830228⟩,
  ⟨3543212,3830194⟩,
  ⟨3543174,3830160⟩,
  ⟨3543137,3830126⟩,
  ⟨3543099,3830093⟩,
  ⟨3543061,3830059⟩,
  ⟨3543023,3830025⟩,
  ⟨3542985,3829991⟩,
  ⟨3542947,3829958⟩,
  ⟨3542909,3829924⟩,
  ⟨3542872,3829890⟩,
  ⟨3542834,3829856⟩,
  ⟨3542796,3829822⟩,
  ⟨3542758,3829789⟩,
  ⟨3542720,3829755⟩,
  ⟨3542682,3829721⟩,
  ⟨3542645,3829687⟩,
  ⟨3542607,3829654⟩,
  ⟨3542569,3829620⟩,
  ⟨3542531,3829586⟩,
  ⟨3542493,3829552⟩,
  ⟨3542455,3829519⟩,
  ⟨3542418,3829485⟩,
  ⟨3542380,3829451⟩,
  ⟨3542342,3829417⟩,
  ⟨3542304,3829384⟩,
  ⟨3542266,3829350⟩,
  ⟨3542229,3829316⟩,
  ⟨3542191,3829282⟩,
  ⟨3542153,3829249⟩,
  ⟨3542115,3829215⟩,
  ⟨3542077,3829181⟩
]

theorem screenB546400Block14560_14592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14560 screenB546400Boundary14592 screenB546400Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14560 screenB546400Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14592_14624 : List CellEndpoint := [
  ⟨3542040,3829147⟩,
  ⟨3542002,3829114⟩,
  ⟨3541964,3829080⟩,
  ⟨3541926,3829046⟩,
  ⟨3541888,3829012⟩,
  ⟨3541851,3828979⟩,
  ⟨3541813,3828945⟩,
  ⟨3541775,3828911⟩,
  ⟨3541737,3828878⟩,
  ⟨3541699,3828844⟩,
  ⟨3541662,3828810⟩,
  ⟨3541624,3828776⟩,
  ⟨3541586,3828743⟩,
  ⟨3541548,3828709⟩,
  ⟨3541511,3828675⟩,
  ⟨3541473,3828642⟩,
  ⟨3541435,3828608⟩,
  ⟨3541397,3828574⟩,
  ⟨3541359,3828540⟩,
  ⟨3541322,3828507⟩,
  ⟨3541284,3828473⟩,
  ⟨3541246,3828439⟩,
  ⟨3541208,3828406⟩,
  ⟨3541171,3828372⟩,
  ⟨3541133,3828338⟩,
  ⟨3541095,3828305⟩,
  ⟨3541057,3828271⟩,
  ⟨3541020,3828237⟩,
  ⟨3540982,3828204⟩,
  ⟨3540944,3828170⟩,
  ⟨3540906,3828136⟩,
  ⟨3540869,3828103⟩
]

theorem screenB546400Block14592_14624 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14592 screenB546400Boundary14624 screenB546400Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14592 screenB546400Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14624_14656 : List CellEndpoint := [
  ⟨3540831,3828069⟩,
  ⟨3540793,3828035⟩,
  ⟨3540755,3828002⟩,
  ⟨3540718,3827968⟩,
  ⟨3540680,3827934⟩,
  ⟨3540642,3827901⟩,
  ⟨3540604,3827867⟩,
  ⟨3540567,3827833⟩,
  ⟨3540529,3827800⟩,
  ⟨3540491,3827766⟩,
  ⟨3540454,3827732⟩,
  ⟨3540416,3827699⟩,
  ⟨3540378,3827665⟩,
  ⟨3540340,3827631⟩,
  ⟨3540303,3827598⟩,
  ⟨3540265,3827564⟩,
  ⟨3540227,3827530⟩,
  ⟨3540190,3827497⟩,
  ⟨3540152,3827463⟩,
  ⟨3540114,3827430⟩,
  ⟨3540076,3827396⟩,
  ⟨3540039,3827362⟩,
  ⟨3540001,3827329⟩,
  ⟨3539963,3827295⟩,
  ⟨3539926,3827261⟩,
  ⟨3539888,3827228⟩,
  ⟨3539850,3827194⟩,
  ⟨3539813,3827161⟩,
  ⟨3539775,3827127⟩,
  ⟨3539737,3827093⟩,
  ⟨3539700,3827060⟩,
  ⟨3539662,3827026⟩
]

theorem screenB546400Block14624_14656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14624 screenB546400Boundary14656 screenB546400Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14624 screenB546400Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14656_14688 : List CellEndpoint := [
  ⟨3539624,3826993⟩,
  ⟨3539586,3826959⟩,
  ⟨3539549,3826925⟩,
  ⟨3539511,3826892⟩,
  ⟨3539473,3826858⟩,
  ⟨3539436,3826825⟩,
  ⟨3539398,3826791⟩,
  ⟨3539360,3826757⟩,
  ⟨3539323,3826724⟩,
  ⟨3539285,3826690⟩,
  ⟨3539247,3826657⟩,
  ⟨3539210,3826623⟩,
  ⟨3539172,3826589⟩,
  ⟨3539135,3826556⟩,
  ⟨3539097,3826522⟩,
  ⟨3539059,3826489⟩,
  ⟨3539022,3826455⟩,
  ⟨3538984,3826422⟩,
  ⟨3538946,3826388⟩,
  ⟨3538909,3826354⟩,
  ⟨3538871,3826321⟩,
  ⟨3538833,3826287⟩,
  ⟨3538796,3826254⟩,
  ⟨3538758,3826220⟩,
  ⟨3538720,3826187⟩,
  ⟨3538683,3826153⟩,
  ⟨3538645,3826120⟩,
  ⟨3538608,3826086⟩,
  ⟨3538570,3826052⟩,
  ⟨3538532,3826019⟩,
  ⟨3538495,3825985⟩,
  ⟨3538457,3825952⟩
]

theorem screenB546400Block14656_14688 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14656 screenB546400Boundary14688 screenB546400Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14656 screenB546400Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14688_14720 : List CellEndpoint := [
  ⟨3538420,3825918⟩,
  ⟨3538382,3825885⟩,
  ⟨3538344,3825851⟩,
  ⟨3538307,3825818⟩,
  ⟨3538269,3825784⟩,
  ⟨3538232,3825751⟩,
  ⟨3538194,3825717⟩,
  ⟨3538156,3825684⟩,
  ⟨3538119,3825650⟩,
  ⟨3538081,3825616⟩,
  ⟨3538044,3825583⟩,
  ⟨3538006,3825549⟩,
  ⟨3537968,3825516⟩,
  ⟨3537931,3825482⟩,
  ⟨3537893,3825449⟩,
  ⟨3537856,3825415⟩,
  ⟨3537818,3825382⟩,
  ⟨3537780,3825348⟩,
  ⟨3537743,3825315⟩,
  ⟨3537705,3825281⟩,
  ⟨3537668,3825248⟩,
  ⟨3537630,3825214⟩,
  ⟨3537593,3825181⟩,
  ⟨3537555,3825147⟩,
  ⟨3537517,3825114⟩,
  ⟨3537480,3825080⟩,
  ⟨3537442,3825047⟩,
  ⟨3537405,3825013⟩,
  ⟨3537367,3824980⟩,
  ⟨3537330,3824946⟩,
  ⟨3537292,3824913⟩,
  ⟨3537255,3824879⟩
]

theorem screenB546400Block14688_14720 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14688 screenB546400Boundary14720 screenB546400Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14688 screenB546400Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14720_14752 : List CellEndpoint := [
  ⟨3537217,3824846⟩,
  ⟨3537180,3824813⟩,
  ⟨3537142,3824779⟩,
  ⟨3537104,3824746⟩,
  ⟨3537067,3824712⟩,
  ⟨3537029,3824679⟩,
  ⟨3536992,3824645⟩,
  ⟨3536954,3824612⟩,
  ⟨3536917,3824578⟩,
  ⟨3536879,3824545⟩,
  ⟨3536842,3824511⟩,
  ⟨3536804,3824478⟩,
  ⟨3536767,3824444⟩,
  ⟨3536729,3824411⟩,
  ⟨3536692,3824378⟩,
  ⟨3536654,3824344⟩,
  ⟨3536617,3824311⟩,
  ⟨3536579,3824277⟩,
  ⟨3536542,3824244⟩,
  ⟨3536504,3824210⟩,
  ⟨3536467,3824177⟩,
  ⟨3536429,3824144⟩,
  ⟨3536392,3824110⟩,
  ⟨3536354,3824077⟩,
  ⟨3536317,3824043⟩,
  ⟨3536279,3824010⟩,
  ⟨3536242,3823976⟩,
  ⟨3536204,3823943⟩,
  ⟨3536167,3823910⟩,
  ⟨3536129,3823876⟩,
  ⟨3536092,3823843⟩,
  ⟨3536054,3823809⟩
]

theorem screenB546400Block14720_14752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14720 screenB546400Boundary14752 screenB546400Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14720 screenB546400Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14752_14784 : List CellEndpoint := [
  ⟨3536017,3823776⟩,
  ⟨3535979,3823742⟩,
  ⟨3535942,3823709⟩,
  ⟨3535904,3823676⟩,
  ⟨3535867,3823642⟩,
  ⟨3535829,3823609⟩,
  ⟨3535792,3823575⟩,
  ⟨3535754,3823542⟩,
  ⟨3535717,3823509⟩,
  ⟨3535679,3823475⟩,
  ⟨3535642,3823442⟩,
  ⟨3535604,3823408⟩,
  ⟨3535567,3823375⟩,
  ⟨3535530,3823342⟩,
  ⟨3535492,3823308⟩,
  ⟨3535455,3823275⟩,
  ⟨3535417,3823242⟩,
  ⟨3535380,3823208⟩,
  ⟨3535342,3823175⟩,
  ⟨3535305,3823141⟩,
  ⟨3535267,3823108⟩,
  ⟨3535230,3823075⟩,
  ⟨3535193,3823041⟩,
  ⟨3535155,3823008⟩,
  ⟨3535118,3822975⟩,
  ⟨3535080,3822941⟩,
  ⟨3535043,3822908⟩,
  ⟨3535005,3822875⟩,
  ⟨3534968,3822841⟩,
  ⟨3534930,3822808⟩,
  ⟨3534893,3822774⟩,
  ⟨3534856,3822741⟩
]

theorem screenB546400Block14752_14784 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14752 screenB546400Boundary14784 screenB546400Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14752 screenB546400Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14784_14816 : List CellEndpoint := [
  ⟨3534818,3822708⟩,
  ⟨3534781,3822674⟩,
  ⟨3534743,3822641⟩,
  ⟨3534706,3822608⟩,
  ⟨3534669,3822574⟩,
  ⟨3534631,3822541⟩,
  ⟨3534594,3822508⟩,
  ⟨3534556,3822474⟩,
  ⟨3534519,3822441⟩,
  ⟨3534481,3822408⟩,
  ⟨3534444,3822374⟩,
  ⟨3534407,3822341⟩,
  ⟨3534369,3822308⟩,
  ⟨3534332,3822274⟩,
  ⟨3534294,3822241⟩,
  ⟨3534257,3822208⟩,
  ⟨3534220,3822174⟩,
  ⟨3534182,3822141⟩,
  ⟨3534145,3822108⟩,
  ⟨3534108,3822075⟩,
  ⟨3534070,3822041⟩,
  ⟨3534033,3822008⟩,
  ⟨3533995,3821975⟩,
  ⟨3533958,3821941⟩,
  ⟨3533921,3821908⟩,
  ⟨3533883,3821875⟩,
  ⟨3533846,3821841⟩,
  ⟨3533808,3821808⟩,
  ⟨3533771,3821775⟩,
  ⟨3533734,3821742⟩,
  ⟨3533696,3821708⟩,
  ⟨3533659,3821675⟩
]

theorem screenB546400Block14784_14816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14784 screenB546400Boundary14816 screenB546400Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14784 screenB546400Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14816_14848 : List CellEndpoint := [
  ⟨3533622,3821642⟩,
  ⟨3533584,3821608⟩,
  ⟨3533547,3821575⟩,
  ⟨3533510,3821542⟩,
  ⟨3533472,3821509⟩,
  ⟨3533435,3821475⟩,
  ⟨3533398,3821442⟩,
  ⟨3533360,3821409⟩,
  ⟨3533323,3821376⟩,
  ⟨3533285,3821342⟩,
  ⟨3533248,3821309⟩,
  ⟨3533211,3821276⟩,
  ⟨3533173,3821242⟩,
  ⟨3533136,3821209⟩,
  ⟨3533099,3821176⟩,
  ⟨3533061,3821143⟩,
  ⟨3533024,3821109⟩,
  ⟨3532987,3821076⟩,
  ⟨3532949,3821043⟩,
  ⟨3532912,3821010⟩,
  ⟨3532875,3820976⟩,
  ⟨3532838,3820943⟩,
  ⟨3532800,3820910⟩,
  ⟨3532763,3820877⟩,
  ⟨3532726,3820844⟩,
  ⟨3532688,3820810⟩,
  ⟨3532651,3820777⟩,
  ⟨3532614,3820744⟩,
  ⟨3532576,3820711⟩,
  ⟨3532539,3820677⟩,
  ⟨3532502,3820644⟩,
  ⟨3532464,3820611⟩
]

theorem screenB546400Block14816_14848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14816 screenB546400Boundary14848 screenB546400Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14816 screenB546400Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14848_14880 : List CellEndpoint := [
  ⟨3532427,3820578⟩,
  ⟨3532390,3820544⟩,
  ⟨3532353,3820511⟩,
  ⟨3532315,3820478⟩,
  ⟨3532278,3820445⟩,
  ⟨3532241,3820412⟩,
  ⟨3532203,3820378⟩,
  ⟨3532166,3820345⟩,
  ⟨3532129,3820312⟩,
  ⟨3532092,3820279⟩,
  ⟨3532054,3820246⟩,
  ⟨3532017,3820212⟩,
  ⟨3531980,3820179⟩,
  ⟨3531942,3820146⟩,
  ⟨3531905,3820113⟩,
  ⟨3531868,3820080⟩,
  ⟨3531831,3820046⟩,
  ⟨3531793,3820013⟩,
  ⟨3531756,3819980⟩,
  ⟨3531719,3819947⟩,
  ⟨3531682,3819914⟩,
  ⟨3531644,3819881⟩,
  ⟨3531607,3819847⟩,
  ⟨3531570,3819814⟩,
  ⟨3531533,3819781⟩,
  ⟨3531495,3819748⟩,
  ⟨3531458,3819715⟩,
  ⟨3531421,3819681⟩,
  ⟨3531384,3819648⟩,
  ⟨3531346,3819615⟩,
  ⟨3531309,3819582⟩,
  ⟨3531272,3819549⟩
]

theorem screenB546400Block14848_14880 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14848 screenB546400Boundary14880 screenB546400Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14848 screenB546400Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14880_14912 : List CellEndpoint := [
  ⟨3531235,3819516⟩,
  ⟨3531197,3819483⟩,
  ⟨3531160,3819449⟩,
  ⟨3531123,3819416⟩,
  ⟨3531086,3819383⟩,
  ⟨3531049,3819350⟩,
  ⟨3531011,3819317⟩,
  ⟨3530974,3819284⟩,
  ⟨3530937,3819251⟩,
  ⟨3530900,3819217⟩,
  ⟨3530862,3819184⟩,
  ⟨3530825,3819151⟩,
  ⟨3530788,3819118⟩,
  ⟨3530751,3819085⟩,
  ⟨3530714,3819052⟩,
  ⟨3530676,3819019⟩,
  ⟨3530639,3818985⟩,
  ⟨3530602,3818952⟩,
  ⟨3530565,3818919⟩,
  ⟨3530528,3818886⟩,
  ⟨3530490,3818853⟩,
  ⟨3530453,3818820⟩,
  ⟨3530416,3818787⟩,
  ⟨3530379,3818754⟩,
  ⟨3530342,3818721⟩,
  ⟨3530304,3818687⟩,
  ⟨3530267,3818654⟩,
  ⟨3530230,3818621⟩,
  ⟨3530193,3818588⟩,
  ⟨3530156,3818555⟩,
  ⟨3530119,3818522⟩,
  ⟨3530081,3818489⟩
]

theorem screenB546400Block14880_14912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14880 screenB546400Boundary14912 screenB546400Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14880 screenB546400Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14912_14944 : List CellEndpoint := [
  ⟨3530044,3818456⟩,
  ⟨3530007,3818423⟩,
  ⟨3529970,3818390⟩,
  ⟨3529933,3818356⟩,
  ⟨3529896,3818323⟩,
  ⟨3529858,3818290⟩,
  ⟨3529821,3818257⟩,
  ⟨3529784,3818224⟩,
  ⟨3529747,3818191⟩,
  ⟨3529710,3818158⟩,
  ⟨3529673,3818125⟩,
  ⟨3529635,3818092⟩,
  ⟨3529598,3818059⟩,
  ⟨3529561,3818026⟩,
  ⟨3529524,3817993⟩,
  ⟨3529487,3817960⟩,
  ⟨3529450,3817926⟩,
  ⟨3529413,3817893⟩,
  ⟨3529376,3817860⟩,
  ⟨3529338,3817827⟩,
  ⟨3529301,3817794⟩,
  ⟨3529264,3817761⟩,
  ⟨3529227,3817728⟩,
  ⟨3529190,3817695⟩,
  ⟨3529153,3817662⟩,
  ⟨3529116,3817629⟩,
  ⟨3529078,3817596⟩,
  ⟨3529041,3817563⟩,
  ⟨3529004,3817530⟩,
  ⟨3528967,3817497⟩,
  ⟨3528930,3817464⟩,
  ⟨3528893,3817431⟩
]

theorem screenB546400Block14912_14944 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14912 screenB546400Boundary14944 screenB546400Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14912 screenB546400Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14944_14976 : List CellEndpoint := [
  ⟨3528856,3817398⟩,
  ⟨3528819,3817365⟩,
  ⟨3528782,3817332⟩,
  ⟨3528744,3817299⟩,
  ⟨3528707,3817266⟩,
  ⟨3528670,3817233⟩,
  ⟨3528633,3817200⟩,
  ⟨3528596,3817167⟩,
  ⟨3528559,3817134⟩,
  ⟨3528522,3817101⟩,
  ⟨3528485,3817068⟩,
  ⟨3528448,3817035⟩,
  ⟨3528411,3817002⟩,
  ⟨3528373,3816969⟩,
  ⟨3528336,3816936⟩,
  ⟨3528299,3816903⟩,
  ⟨3528262,3816870⟩,
  ⟨3528225,3816837⟩,
  ⟨3528188,3816804⟩,
  ⟨3528151,3816771⟩,
  ⟨3528114,3816738⟩,
  ⟨3528077,3816705⟩,
  ⟨3528040,3816672⟩,
  ⟨3528003,3816639⟩,
  ⟨3527966,3816606⟩,
  ⟨3527929,3816573⟩,
  ⟨3527892,3816540⟩,
  ⟨3527854,3816507⟩,
  ⟨3527817,3816474⟩,
  ⟨3527780,3816441⟩,
  ⟨3527743,3816408⟩,
  ⟨3527706,3816375⟩
]

theorem screenB546400Block14944_14976 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14944 screenB546400Boundary14976 screenB546400Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14944 screenB546400Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14976_15008 : List CellEndpoint := [
  ⟨3527669,3816342⟩,
  ⟨3527632,3816309⟩,
  ⟨3527595,3816276⟩,
  ⟨3527558,3816243⟩,
  ⟨3527521,3816210⟩,
  ⟨3527484,3816177⟩,
  ⟨3527447,3816144⟩,
  ⟨3527410,3816111⟩,
  ⟨3527373,3816078⟩,
  ⟨3527336,3816045⟩,
  ⟨3527299,3816012⟩,
  ⟨3527262,3815979⟩,
  ⟨3527225,3815946⟩,
  ⟨3527188,3815913⟩,
  ⟨3527151,3815880⟩,
  ⟨3527114,3815847⟩,
  ⟨3527077,3815815⟩,
  ⟨3527040,3815782⟩,
  ⟨3527003,3815749⟩,
  ⟨3526966,3815716⟩,
  ⟨3526929,3815683⟩,
  ⟨3526892,3815650⟩,
  ⟨3526855,3815617⟩,
  ⟨3526818,3815584⟩,
  ⟨3526781,3815551⟩,
  ⟨3526744,3815518⟩,
  ⟨3526707,3815485⟩,
  ⟨3526670,3815452⟩,
  ⟨3526633,3815419⟩,
  ⟨3526596,3815387⟩,
  ⟨3526559,3815354⟩,
  ⟨3526522,3815321⟩
]

theorem screenB546400Block14976_15008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14976 screenB546400Boundary15008 screenB546400Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14976 screenB546400Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15008_15040 : List CellEndpoint := [
  ⟨3526485,3815288⟩,
  ⟨3526448,3815255⟩,
  ⟨3526411,3815222⟩,
  ⟨3526374,3815189⟩,
  ⟨3526337,3815156⟩,
  ⟨3526300,3815123⟩,
  ⟨3526263,3815090⟩,
  ⟨3526226,3815058⟩,
  ⟨3526189,3815025⟩,
  ⟨3526152,3814992⟩,
  ⟨3526115,3814959⟩,
  ⟨3526078,3814926⟩,
  ⟨3526041,3814893⟩,
  ⟨3526004,3814860⟩,
  ⟨3525967,3814827⟩,
  ⟨3525930,3814794⟩,
  ⟨3525893,3814762⟩,
  ⟨3525856,3814729⟩,
  ⟨3525819,3814696⟩,
  ⟨3525782,3814663⟩,
  ⟨3525745,3814630⟩,
  ⟨3525708,3814597⟩,
  ⟨3525671,3814564⟩,
  ⟨3525634,3814531⟩,
  ⟨3525598,3814499⟩,
  ⟨3525561,3814466⟩,
  ⟨3525524,3814433⟩,
  ⟨3525487,3814400⟩,
  ⟨3525450,3814367⟩,
  ⟨3525413,3814334⟩,
  ⟨3525376,3814302⟩,
  ⟨3525339,3814269⟩
]

theorem screenB546400Block15008_15040 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15008 screenB546400Boundary15040 screenB546400Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15008 screenB546400Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15040_15072 : List CellEndpoint := [
  ⟨3525302,3814236⟩,
  ⟨3525265,3814203⟩,
  ⟨3525228,3814170⟩,
  ⟨3525191,3814137⟩,
  ⟨3525154,3814104⟩,
  ⟨3525117,3814072⟩,
  ⟨3525080,3814039⟩,
  ⟨3525044,3814006⟩,
  ⟨3525007,3813973⟩,
  ⟨3524970,3813940⟩,
  ⟨3524933,3813907⟩,
  ⟨3524896,3813875⟩,
  ⟨3524859,3813842⟩,
  ⟨3524822,3813809⟩,
  ⟨3524785,3813776⟩,
  ⟨3524748,3813743⟩,
  ⟨3524711,3813711⟩,
  ⟨3524675,3813678⟩,
  ⟨3524638,3813645⟩,
  ⟨3524601,3813612⟩,
  ⟨3524564,3813579⟩,
  ⟨3524527,3813547⟩,
  ⟨3524490,3813514⟩,
  ⟨3524453,3813481⟩,
  ⟨3524416,3813448⟩,
  ⟨3524379,3813415⟩,
  ⟨3524343,3813383⟩,
  ⟨3524306,3813350⟩,
  ⟨3524269,3813317⟩,
  ⟨3524232,3813284⟩,
  ⟨3524195,3813251⟩,
  ⟨3524158,3813219⟩
]

theorem screenB546400Block15040_15072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15040 screenB546400Boundary15072 screenB546400Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15040 screenB546400Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15072_15104 : List CellEndpoint := [
  ⟨3524121,3813186⟩,
  ⟨3524085,3813153⟩,
  ⟨3524048,3813120⟩,
  ⟨3524011,3813087⟩,
  ⟨3523974,3813055⟩,
  ⟨3523937,3813022⟩,
  ⟨3523900,3812989⟩,
  ⟨3523863,3812956⟩,
  ⟨3523827,3812924⟩,
  ⟨3523790,3812891⟩,
  ⟨3523753,3812858⟩,
  ⟨3523716,3812825⟩,
  ⟨3523679,3812793⟩,
  ⟨3523642,3812760⟩,
  ⟨3523605,3812727⟩,
  ⟨3523569,3812694⟩,
  ⟨3523532,3812662⟩,
  ⟨3523495,3812629⟩,
  ⟨3523458,3812596⟩,
  ⟨3523421,3812563⟩,
  ⟨3523384,3812531⟩,
  ⟨3523348,3812498⟩,
  ⟨3523311,3812465⟩,
  ⟨3523274,3812432⟩,
  ⟨3523237,3812400⟩,
  ⟨3523200,3812367⟩,
  ⟨3523164,3812334⟩,
  ⟨3523127,3812301⟩,
  ⟨3523090,3812269⟩,
  ⟨3523053,3812236⟩,
  ⟨3523016,3812203⟩,
  ⟨3522979,3812170⟩
]

theorem screenB546400Block15072_15104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15072 screenB546400Boundary15104 screenB546400Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15072 screenB546400Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15104_15136 : List CellEndpoint := [
  ⟨3522943,3812138⟩,
  ⟨3522906,3812105⟩,
  ⟨3522869,3812072⟩,
  ⟨3522832,3812040⟩,
  ⟨3522795,3812007⟩,
  ⟨3522759,3811974⟩,
  ⟨3522722,3811941⟩,
  ⟨3522685,3811909⟩,
  ⟨3522648,3811876⟩,
  ⟨3522611,3811843⟩,
  ⟨3522575,3811811⟩,
  ⟨3522538,3811778⟩,
  ⟨3522501,3811745⟩,
  ⟨3522464,3811713⟩,
  ⟨3522428,3811680⟩,
  ⟨3522391,3811647⟩,
  ⟨3522354,3811614⟩,
  ⟨3522317,3811582⟩,
  ⟨3522280,3811549⟩,
  ⟨3522244,3811516⟩,
  ⟨3522207,3811484⟩,
  ⟨3522170,3811451⟩,
  ⟨3522133,3811418⟩,
  ⟨3522097,3811386⟩,
  ⟨3522060,3811353⟩,
  ⟨3522023,3811320⟩,
  ⟨3521986,3811288⟩,
  ⟨3521950,3811255⟩,
  ⟨3521913,3811222⟩,
  ⟨3521876,3811190⟩,
  ⟨3521839,3811157⟩,
  ⟨3521803,3811124⟩
]

theorem screenB546400Block15104_15136 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15104 screenB546400Boundary15136 screenB546400Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15104 screenB546400Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15136_15168 : List CellEndpoint := [
  ⟨3521766,3811092⟩,
  ⟨3521729,3811059⟩,
  ⟨3521692,3811026⟩,
  ⟨3521656,3810994⟩,
  ⟨3521619,3810961⟩,
  ⟨3521582,3810928⟩,
  ⟨3521545,3810896⟩,
  ⟨3521509,3810863⟩,
  ⟨3521472,3810830⟩,
  ⟨3521435,3810798⟩,
  ⟨3521398,3810765⟩,
  ⟨3521362,3810733⟩,
  ⟨3521325,3810700⟩,
  ⟨3521288,3810667⟩,
  ⟨3521252,3810635⟩,
  ⟨3521215,3810602⟩,
  ⟨3521178,3810569⟩,
  ⟨3521141,3810537⟩,
  ⟨3521105,3810504⟩,
  ⟨3521068,3810471⟩,
  ⟨3521031,3810439⟩,
  ⟨3520995,3810406⟩,
  ⟨3520958,3810374⟩,
  ⟨3520921,3810341⟩,
  ⟨3520884,3810308⟩,
  ⟨3520848,3810276⟩,
  ⟨3520811,3810243⟩,
  ⟨3520774,3810211⟩,
  ⟨3520738,3810178⟩,
  ⟨3520701,3810145⟩,
  ⟨3520664,3810113⟩,
  ⟨3520628,3810080⟩
]

theorem screenB546400Block15136_15168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15136 screenB546400Boundary15168 screenB546400Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15136 screenB546400Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15168_15200 : List CellEndpoint := [
  ⟨3520591,3810048⟩,
  ⟨3520554,3810015⟩,
  ⟨3520518,3809982⟩,
  ⟨3520481,3809950⟩,
  ⟨3520444,3809917⟩,
  ⟨3520408,3809885⟩,
  ⟨3520371,3809852⟩,
  ⟨3520334,3809819⟩,
  ⟨3520298,3809787⟩,
  ⟨3520261,3809754⟩,
  ⟨3520224,3809722⟩,
  ⟨3520188,3809689⟩,
  ⟨3520151,3809656⟩,
  ⟨3520114,3809624⟩,
  ⟨3520078,3809591⟩,
  ⟨3520041,3809559⟩,
  ⟨3520004,3809526⟩,
  ⟨3519968,3809494⟩,
  ⟨3519931,3809461⟩,
  ⟨3519894,3809429⟩,
  ⟨3519858,3809396⟩,
  ⟨3519821,3809363⟩,
  ⟨3519784,3809331⟩,
  ⟨3519748,3809298⟩,
  ⟨3519711,3809266⟩,
  ⟨3519674,3809233⟩,
  ⟨3519638,3809201⟩,
  ⟨3519601,3809168⟩,
  ⟨3519565,3809136⟩,
  ⟨3519528,3809103⟩,
  ⟨3519491,3809070⟩,
  ⟨3519455,3809038⟩
]

theorem screenB546400Block15168_15200 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15168 screenB546400Boundary15200 screenB546400Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15168 screenB546400Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15200_15232 : List CellEndpoint := [
  ⟨3519418,3809005⟩,
  ⟨3519381,3808973⟩,
  ⟨3519345,3808940⟩,
  ⟨3519308,3808908⟩,
  ⟨3519272,3808875⟩,
  ⟨3519235,3808843⟩,
  ⟨3519198,3808810⟩,
  ⟨3519162,3808778⟩,
  ⟨3519125,3808745⟩,
  ⟨3519088,3808713⟩,
  ⟨3519052,3808680⟩,
  ⟨3519015,3808648⟩,
  ⟨3518979,3808615⟩,
  ⟨3518942,3808583⟩,
  ⟨3518905,3808550⟩,
  ⟨3518869,3808518⟩,
  ⟨3518832,3808485⟩,
  ⟨3518796,3808452⟩,
  ⟨3518759,3808420⟩,
  ⟨3518723,3808387⟩,
  ⟨3518686,3808355⟩,
  ⟨3518649,3808322⟩,
  ⟨3518613,3808290⟩,
  ⟨3518576,3808257⟩,
  ⟨3518540,3808225⟩,
  ⟨3518503,3808193⟩,
  ⟨3518466,3808160⟩,
  ⟨3518430,3808128⟩,
  ⟨3518393,3808095⟩,
  ⟨3518357,3808063⟩,
  ⟨3518320,3808030⟩,
  ⟨3518284,3807998⟩
]

theorem screenB546400Block15200_15232 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15200 screenB546400Boundary15232 screenB546400Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15200 screenB546400Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15232_15264 : List CellEndpoint := [
  ⟨3518247,3807965⟩,
  ⟨3518210,3807933⟩,
  ⟨3518174,3807900⟩,
  ⟨3518137,3807868⟩,
  ⟨3518101,3807835⟩,
  ⟨3518064,3807803⟩,
  ⟨3518028,3807770⟩,
  ⟨3517991,3807738⟩,
  ⟨3517955,3807705⟩,
  ⟨3517918,3807673⟩,
  ⟨3517881,3807640⟩,
  ⟨3517845,3807608⟩,
  ⟨3517808,3807576⟩,
  ⟨3517772,3807543⟩,
  ⟨3517735,3807511⟩,
  ⟨3517699,3807478⟩,
  ⟨3517662,3807446⟩,
  ⟨3517626,3807413⟩,
  ⟨3517589,3807381⟩,
  ⟨3517553,3807348⟩,
  ⟨3517516,3807316⟩,
  ⟨3517480,3807283⟩,
  ⟨3517443,3807251⟩,
  ⟨3517407,3807219⟩,
  ⟨3517370,3807186⟩,
  ⟨3517334,3807154⟩,
  ⟨3517297,3807121⟩,
  ⟨3517260,3807089⟩,
  ⟨3517224,3807056⟩,
  ⟨3517187,3807024⟩,
  ⟨3517151,3806992⟩,
  ⟨3517114,3806959⟩
]

theorem screenB546400Block15232_15264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15232 screenB546400Boundary15264 screenB546400Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15232 screenB546400Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15264_15296 : List CellEndpoint := [
  ⟨3517078,3806927⟩,
  ⟨3517041,3806894⟩,
  ⟨3517005,3806862⟩,
  ⟨3516968,3806830⟩,
  ⟨3516932,3806797⟩,
  ⟨3516895,3806765⟩,
  ⟨3516859,3806732⟩,
  ⟨3516822,3806700⟩,
  ⟨3516786,3806668⟩,
  ⟨3516749,3806635⟩,
  ⟨3516713,3806603⟩,
  ⟨3516676,3806570⟩,
  ⟨3516640,3806538⟩,
  ⟨3516603,3806506⟩,
  ⟨3516567,3806473⟩,
  ⟨3516530,3806441⟩,
  ⟨3516494,3806408⟩,
  ⟨3516458,3806376⟩,
  ⟨3516421,3806344⟩,
  ⟨3516385,3806311⟩,
  ⟨3516348,3806279⟩,
  ⟨3516312,3806246⟩,
  ⟨3516275,3806214⟩,
  ⟨3516239,3806182⟩,
  ⟨3516202,3806149⟩,
  ⟨3516166,3806117⟩,
  ⟨3516129,3806085⟩,
  ⟨3516093,3806052⟩,
  ⟨3516056,3806020⟩,
  ⟨3516020,3805987⟩,
  ⟨3515983,3805955⟩,
  ⟨3515947,3805923⟩
]

theorem screenB546400Block15264_15296 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15264 screenB546400Boundary15296 screenB546400Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15264 screenB546400Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15296_15328 : List CellEndpoint := [
  ⟨3515911,3805890⟩,
  ⟨3515874,3805858⟩,
  ⟨3515838,3805826⟩,
  ⟨3515801,3805793⟩,
  ⟨3515765,3805761⟩,
  ⟨3515728,3805729⟩,
  ⟨3515692,3805696⟩,
  ⟨3515655,3805664⟩,
  ⟨3515619,3805632⟩,
  ⟨3515583,3805599⟩,
  ⟨3515546,3805567⟩,
  ⟨3515510,3805535⟩,
  ⟨3515473,3805502⟩,
  ⟨3515437,3805470⟩,
  ⟨3515400,3805438⟩,
  ⟨3515364,3805405⟩,
  ⟨3515328,3805373⟩,
  ⟨3515291,3805341⟩,
  ⟨3515255,3805308⟩,
  ⟨3515218,3805276⟩,
  ⟨3515182,3805244⟩,
  ⟨3515146,3805211⟩,
  ⟨3515109,3805179⟩,
  ⟨3515073,3805147⟩,
  ⟨3515036,3805114⟩,
  ⟨3515000,3805082⟩,
  ⟨3514964,3805050⟩,
  ⟨3514927,3805017⟩,
  ⟨3514891,3804985⟩,
  ⟨3514854,3804953⟩,
  ⟨3514818,3804921⟩,
  ⟨3514782,3804888⟩
]

theorem screenB546400Block15296_15328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15296 screenB546400Boundary15328 screenB546400Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15296 screenB546400Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows15328_15360 : List CellEndpoint := [
  ⟨3514745,3804856⟩,
  ⟨3514709,3804824⟩,
  ⟨3514672,3804791⟩,
  ⟨3514636,3804759⟩,
  ⟨3514600,3804727⟩,
  ⟨3514563,3804694⟩,
  ⟨3514527,3804662⟩,
  ⟨3514490,3804630⟩,
  ⟨3514454,3804598⟩,
  ⟨3514418,3804565⟩,
  ⟨3514381,3804533⟩,
  ⟨3514345,3804501⟩,
  ⟨3514309,3804468⟩,
  ⟨3514272,3804436⟩,
  ⟨3514236,3804404⟩,
  ⟨3514200,3804372⟩,
  ⟨3514163,3804339⟩,
  ⟨3514127,3804307⟩,
  ⟨3514090,3804275⟩,
  ⟨3514054,3804243⟩,
  ⟨3514018,3804210⟩,
  ⟨3513981,3804178⟩,
  ⟨3513945,3804146⟩,
  ⟨3513909,3804114⟩,
  ⟨3513872,3804081⟩,
  ⟨3513836,3804049⟩,
  ⟨3513800,3804017⟩,
  ⟨3513763,3803985⟩,
  ⟨3513727,3803952⟩,
  ⟨3513691,3803920⟩,
  ⟨3513654,3803888⟩,
  ⟨3513618,3803856⟩
]

theorem screenB546400Block15328_15360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15328 screenB546400Boundary15360 screenB546400Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 15328 screenB546400Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14336_14400 : List CellEndpoint := screenB546400Rows14336_14368++screenB546400Rows14368_14400
theorem screenB546400Block14336_14400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14336 screenB546400Boundary14400 screenB546400Rows14336_14400 :=
  screenB546400Block14336_14368.append screenB546400Block14368_14400

def screenB546400Rows14400_14464 : List CellEndpoint := screenB546400Rows14400_14432++screenB546400Rows14432_14464
theorem screenB546400Block14400_14464 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14400 screenB546400Boundary14464 screenB546400Rows14400_14464 :=
  screenB546400Block14400_14432.append screenB546400Block14432_14464

def screenB546400Rows14336_14464 : List CellEndpoint := screenB546400Rows14336_14400++screenB546400Rows14400_14464
theorem screenB546400Block14336_14464 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14336 screenB546400Boundary14464 screenB546400Rows14336_14464 :=
  screenB546400Block14336_14400.append screenB546400Block14400_14464

def screenB546400Rows14464_14528 : List CellEndpoint := screenB546400Rows14464_14496++screenB546400Rows14496_14528
theorem screenB546400Block14464_14528 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14464 screenB546400Boundary14528 screenB546400Rows14464_14528 :=
  screenB546400Block14464_14496.append screenB546400Block14496_14528

def screenB546400Rows14528_14592 : List CellEndpoint := screenB546400Rows14528_14560++screenB546400Rows14560_14592
theorem screenB546400Block14528_14592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14528 screenB546400Boundary14592 screenB546400Rows14528_14592 :=
  screenB546400Block14528_14560.append screenB546400Block14560_14592

def screenB546400Rows14464_14592 : List CellEndpoint := screenB546400Rows14464_14528++screenB546400Rows14528_14592
theorem screenB546400Block14464_14592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14464 screenB546400Boundary14592 screenB546400Rows14464_14592 :=
  screenB546400Block14464_14528.append screenB546400Block14528_14592

def screenB546400Rows14336_14592 : List CellEndpoint := screenB546400Rows14336_14464++screenB546400Rows14464_14592
theorem screenB546400Block14336_14592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14336 screenB546400Boundary14592 screenB546400Rows14336_14592 :=
  screenB546400Block14336_14464.append screenB546400Block14464_14592

def screenB546400Rows14592_14656 : List CellEndpoint := screenB546400Rows14592_14624++screenB546400Rows14624_14656
theorem screenB546400Block14592_14656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14592 screenB546400Boundary14656 screenB546400Rows14592_14656 :=
  screenB546400Block14592_14624.append screenB546400Block14624_14656

def screenB546400Rows14656_14720 : List CellEndpoint := screenB546400Rows14656_14688++screenB546400Rows14688_14720
theorem screenB546400Block14656_14720 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14656 screenB546400Boundary14720 screenB546400Rows14656_14720 :=
  screenB546400Block14656_14688.append screenB546400Block14688_14720

def screenB546400Rows14592_14720 : List CellEndpoint := screenB546400Rows14592_14656++screenB546400Rows14656_14720
theorem screenB546400Block14592_14720 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14592 screenB546400Boundary14720 screenB546400Rows14592_14720 :=
  screenB546400Block14592_14656.append screenB546400Block14656_14720

def screenB546400Rows14720_14784 : List CellEndpoint := screenB546400Rows14720_14752++screenB546400Rows14752_14784
theorem screenB546400Block14720_14784 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14720 screenB546400Boundary14784 screenB546400Rows14720_14784 :=
  screenB546400Block14720_14752.append screenB546400Block14752_14784

def screenB546400Rows14784_14848 : List CellEndpoint := screenB546400Rows14784_14816++screenB546400Rows14816_14848
theorem screenB546400Block14784_14848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14784 screenB546400Boundary14848 screenB546400Rows14784_14848 :=
  screenB546400Block14784_14816.append screenB546400Block14816_14848

def screenB546400Rows14720_14848 : List CellEndpoint := screenB546400Rows14720_14784++screenB546400Rows14784_14848
theorem screenB546400Block14720_14848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14720 screenB546400Boundary14848 screenB546400Rows14720_14848 :=
  screenB546400Block14720_14784.append screenB546400Block14784_14848

def screenB546400Rows14592_14848 : List CellEndpoint := screenB546400Rows14592_14720++screenB546400Rows14720_14848
theorem screenB546400Block14592_14848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14592 screenB546400Boundary14848 screenB546400Rows14592_14848 :=
  screenB546400Block14592_14720.append screenB546400Block14720_14848

def screenB546400Rows14336_14848 : List CellEndpoint := screenB546400Rows14336_14592++screenB546400Rows14592_14848
theorem screenB546400Block14336_14848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14336 screenB546400Boundary14848 screenB546400Rows14336_14848 :=
  screenB546400Block14336_14592.append screenB546400Block14592_14848

def screenB546400Rows14848_14912 : List CellEndpoint := screenB546400Rows14848_14880++screenB546400Rows14880_14912
theorem screenB546400Block14848_14912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14848 screenB546400Boundary14912 screenB546400Rows14848_14912 :=
  screenB546400Block14848_14880.append screenB546400Block14880_14912

def screenB546400Rows14912_14976 : List CellEndpoint := screenB546400Rows14912_14944++screenB546400Rows14944_14976
theorem screenB546400Block14912_14976 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14912 screenB546400Boundary14976 screenB546400Rows14912_14976 :=
  screenB546400Block14912_14944.append screenB546400Block14944_14976

def screenB546400Rows14848_14976 : List CellEndpoint := screenB546400Rows14848_14912++screenB546400Rows14912_14976
theorem screenB546400Block14848_14976 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14848 screenB546400Boundary14976 screenB546400Rows14848_14976 :=
  screenB546400Block14848_14912.append screenB546400Block14912_14976

def screenB546400Rows14976_15040 : List CellEndpoint := screenB546400Rows14976_15008++screenB546400Rows15008_15040
theorem screenB546400Block14976_15040 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14976 screenB546400Boundary15040 screenB546400Rows14976_15040 :=
  screenB546400Block14976_15008.append screenB546400Block15008_15040

def screenB546400Rows15040_15104 : List CellEndpoint := screenB546400Rows15040_15072++screenB546400Rows15072_15104
theorem screenB546400Block15040_15104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15040 screenB546400Boundary15104 screenB546400Rows15040_15104 :=
  screenB546400Block15040_15072.append screenB546400Block15072_15104

def screenB546400Rows14976_15104 : List CellEndpoint := screenB546400Rows14976_15040++screenB546400Rows15040_15104
theorem screenB546400Block14976_15104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14976 screenB546400Boundary15104 screenB546400Rows14976_15104 :=
  screenB546400Block14976_15040.append screenB546400Block15040_15104

def screenB546400Rows14848_15104 : List CellEndpoint := screenB546400Rows14848_14976++screenB546400Rows14976_15104
theorem screenB546400Block14848_15104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14848 screenB546400Boundary15104 screenB546400Rows14848_15104 :=
  screenB546400Block14848_14976.append screenB546400Block14976_15104

def screenB546400Rows15104_15168 : List CellEndpoint := screenB546400Rows15104_15136++screenB546400Rows15136_15168
theorem screenB546400Block15104_15168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15104 screenB546400Boundary15168 screenB546400Rows15104_15168 :=
  screenB546400Block15104_15136.append screenB546400Block15136_15168

def screenB546400Rows15168_15232 : List CellEndpoint := screenB546400Rows15168_15200++screenB546400Rows15200_15232
theorem screenB546400Block15168_15232 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15168 screenB546400Boundary15232 screenB546400Rows15168_15232 :=
  screenB546400Block15168_15200.append screenB546400Block15200_15232

def screenB546400Rows15104_15232 : List CellEndpoint := screenB546400Rows15104_15168++screenB546400Rows15168_15232
theorem screenB546400Block15104_15232 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15104 screenB546400Boundary15232 screenB546400Rows15104_15232 :=
  screenB546400Block15104_15168.append screenB546400Block15168_15232

def screenB546400Rows15232_15296 : List CellEndpoint := screenB546400Rows15232_15264++screenB546400Rows15264_15296
theorem screenB546400Block15232_15296 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15232 screenB546400Boundary15296 screenB546400Rows15232_15296 :=
  screenB546400Block15232_15264.append screenB546400Block15264_15296

def screenB546400Rows15296_15360 : List CellEndpoint := screenB546400Rows15296_15328++screenB546400Rows15328_15360
theorem screenB546400Block15296_15360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15296 screenB546400Boundary15360 screenB546400Rows15296_15360 :=
  screenB546400Block15296_15328.append screenB546400Block15328_15360

def screenB546400Rows15232_15360 : List CellEndpoint := screenB546400Rows15232_15296++screenB546400Rows15296_15360
theorem screenB546400Block15232_15360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15232 screenB546400Boundary15360 screenB546400Rows15232_15360 :=
  screenB546400Block15232_15296.append screenB546400Block15296_15360

def screenB546400Rows15104_15360 : List CellEndpoint := screenB546400Rows15104_15232++screenB546400Rows15232_15360
theorem screenB546400Block15104_15360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary15104 screenB546400Boundary15360 screenB546400Rows15104_15360 :=
  screenB546400Block15104_15232.append screenB546400Block15232_15360

def screenB546400Rows14848_15360 : List CellEndpoint := screenB546400Rows14848_15104++screenB546400Rows15104_15360
theorem screenB546400Block14848_15360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14848 screenB546400Boundary15360 screenB546400Rows14848_15360 :=
  screenB546400Block14848_15104.append screenB546400Block15104_15360

def screenB546400Rows14336_15360 : List CellEndpoint := screenB546400Rows14336_14848++screenB546400Rows14848_15360
theorem screenB546400Block14336_15360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14336 screenB546400Boundary15360 screenB546400Rows14336_15360 :=
  screenB546400Block14336_14848.append screenB546400Block14848_15360

end V8.RealModel.ScreenGrid
