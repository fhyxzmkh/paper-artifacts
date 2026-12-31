import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows10752_10784 : List CellEndpoint := [
  ⟨3443798,3733103⟩,
  ⟨3443747,3733056⟩,
  ⟨3443695,3733009⟩,
  ⟨3443644,3732962⟩,
  ⟨3443592,3732915⟩,
  ⟨3443541,3732869⟩,
  ⟨3443490,3732822⟩,
  ⟨3443438,3732775⟩,
  ⟨3443387,3732728⟩,
  ⟨3443335,3732681⟩,
  ⟨3443284,3732634⟩,
  ⟨3443233,3732588⟩,
  ⟨3443181,3732541⟩,
  ⟨3443130,3732494⟩,
  ⟨3443078,3732447⟩,
  ⟨3443027,3732401⟩,
  ⟨3442976,3732354⟩,
  ⟨3442924,3732307⟩,
  ⟨3442873,3732260⟩,
  ⟨3442821,3732213⟩,
  ⟨3442770,3732167⟩,
  ⟨3442719,3732120⟩,
  ⟨3442667,3732073⟩,
  ⟨3442616,3732026⟩,
  ⟨3442565,3731980⟩,
  ⟨3442513,3731933⟩,
  ⟨3442462,3731886⟩,
  ⟨3442411,3731840⟩,
  ⟨3442359,3731793⟩,
  ⟨3442308,3731746⟩,
  ⟨3442257,3731699⟩,
  ⟨3442205,3731653⟩
]

theorem screenA213700Block10752_10784 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10752 screenA213700Boundary10784 screenA213700Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10752 screenA213700Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10784_10816 : List CellEndpoint := [
  ⟨3442154,3731606⟩,
  ⟨3442103,3731559⟩,
  ⟨3442051,3731513⟩,
  ⟨3442000,3731466⟩,
  ⟨3441949,3731419⟩,
  ⟨3441897,3731372⟩,
  ⟨3441846,3731326⟩,
  ⟨3441795,3731279⟩,
  ⟨3441744,3731232⟩,
  ⟨3441692,3731186⟩,
  ⟨3441641,3731139⟩,
  ⟨3441590,3731092⟩,
  ⟨3441538,3731046⟩,
  ⟨3441487,3730999⟩,
  ⟨3441436,3730952⟩,
  ⟨3441385,3730906⟩,
  ⟨3441333,3730859⟩,
  ⟨3441282,3730812⟩,
  ⟨3441231,3730766⟩,
  ⟨3441180,3730719⟩,
  ⟨3441128,3730672⟩,
  ⟨3441077,3730626⟩,
  ⟨3441026,3730579⟩,
  ⟨3440975,3730533⟩,
  ⟨3440923,3730486⟩,
  ⟨3440872,3730439⟩,
  ⟨3440821,3730393⟩,
  ⟨3440770,3730346⟩,
  ⟨3440719,3730300⟩,
  ⟨3440667,3730253⟩,
  ⟨3440616,3730206⟩,
  ⟨3440565,3730160⟩
]

theorem screenA213700Block10784_10816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10784 screenA213700Boundary10816 screenA213700Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10784 screenA213700Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10816_10848 : List CellEndpoint := [
  ⟨3440514,3730113⟩,
  ⟨3440462,3730067⟩,
  ⟨3440411,3730020⟩,
  ⟨3440360,3729973⟩,
  ⟨3440309,3729927⟩,
  ⟨3440258,3729880⟩,
  ⟨3440206,3729834⟩,
  ⟨3440155,3729787⟩,
  ⟨3440104,3729741⟩,
  ⟨3440053,3729694⟩,
  ⟨3440002,3729647⟩,
  ⟨3439951,3729601⟩,
  ⟨3439899,3729554⟩,
  ⟨3439848,3729508⟩,
  ⟨3439797,3729461⟩,
  ⟨3439746,3729415⟩,
  ⟨3439695,3729368⟩,
  ⟨3439644,3729322⟩,
  ⟨3439593,3729275⟩,
  ⟨3439541,3729229⟩,
  ⟨3439490,3729182⟩,
  ⟨3439439,3729136⟩,
  ⟨3439388,3729089⟩,
  ⟨3439337,3729043⟩,
  ⟨3439286,3728996⟩,
  ⟨3439235,3728950⟩,
  ⟨3439184,3728903⟩,
  ⟨3439132,3728857⟩,
  ⟨3439081,3728810⟩,
  ⟨3439030,3728764⟩,
  ⟨3438979,3728717⟩,
  ⟨3438928,3728671⟩
]

theorem screenA213700Block10816_10848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10816 screenA213700Boundary10848 screenA213700Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10816 screenA213700Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10848_10880 : List CellEndpoint := [
  ⟨3438877,3728624⟩,
  ⟨3438826,3728578⟩,
  ⟨3438775,3728531⟩,
  ⟨3438724,3728485⟩,
  ⟨3438673,3728438⟩,
  ⟨3438622,3728392⟩,
  ⟨3438571,3728346⟩,
  ⟨3438520,3728299⟩,
  ⟨3438468,3728253⟩,
  ⟨3438417,3728206⟩,
  ⟨3438366,3728160⟩,
  ⟨3438315,3728113⟩,
  ⟨3438264,3728067⟩,
  ⟨3438213,3728020⟩,
  ⟨3438162,3727974⟩,
  ⟨3438111,3727928⟩,
  ⟨3438060,3727881⟩,
  ⟨3438009,3727835⟩,
  ⟨3437958,3727788⟩,
  ⟨3437907,3727742⟩,
  ⟨3437856,3727696⟩,
  ⟨3437805,3727649⟩,
  ⟨3437754,3727603⟩,
  ⟨3437703,3727556⟩,
  ⟨3437652,3727510⟩,
  ⟨3437601,3727464⟩,
  ⟨3437550,3727417⟩,
  ⟨3437499,3727371⟩,
  ⟨3437448,3727325⟩,
  ⟨3437397,3727278⟩,
  ⟨3437346,3727232⟩,
  ⟨3437295,3727186⟩
]

theorem screenA213700Block10848_10880 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10848 screenA213700Boundary10880 screenA213700Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10848 screenA213700Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10880_10912 : List CellEndpoint := [
  ⟨3437244,3727139⟩,
  ⟨3437193,3727093⟩,
  ⟨3437142,3727047⟩,
  ⟨3437091,3727000⟩,
  ⟨3437040,3726954⟩,
  ⟨3436990,3726907⟩,
  ⟨3436939,3726861⟩,
  ⟨3436888,3726815⟩,
  ⟨3436837,3726769⟩,
  ⟨3436786,3726722⟩,
  ⟨3436735,3726676⟩,
  ⟨3436684,3726630⟩,
  ⟨3436633,3726583⟩,
  ⟨3436582,3726537⟩,
  ⟨3436531,3726491⟩,
  ⟨3436480,3726444⟩,
  ⟨3436429,3726398⟩,
  ⟨3436378,3726352⟩,
  ⟨3436328,3726306⟩,
  ⟨3436277,3726259⟩,
  ⟨3436226,3726213⟩,
  ⟨3436175,3726167⟩,
  ⟨3436124,3726120⟩,
  ⟨3436073,3726074⟩,
  ⟨3436022,3726028⟩,
  ⟨3435971,3725982⟩,
  ⟨3435920,3725935⟩,
  ⟨3435870,3725889⟩,
  ⟨3435819,3725843⟩,
  ⟨3435768,3725797⟩,
  ⟨3435717,3725750⟩,
  ⟨3435666,3725704⟩
]

theorem screenA213700Block10880_10912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10880 screenA213700Boundary10912 screenA213700Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10880 screenA213700Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10912_10944 : List CellEndpoint := [
  ⟨3435615,3725658⟩,
  ⟨3435564,3725612⟩,
  ⟨3435514,3725566⟩,
  ⟨3435463,3725519⟩,
  ⟨3435412,3725473⟩,
  ⟨3435361,3725427⟩,
  ⟨3435310,3725381⟩,
  ⟨3435259,3725334⟩,
  ⟨3435209,3725288⟩,
  ⟨3435158,3725242⟩,
  ⟨3435107,3725196⟩,
  ⟨3435056,3725150⟩,
  ⟨3435005,3725104⟩,
  ⟨3434955,3725057⟩,
  ⟨3434904,3725011⟩,
  ⟨3434853,3724965⟩,
  ⟨3434802,3724919⟩,
  ⟨3434751,3724873⟩,
  ⟨3434701,3724826⟩,
  ⟨3434650,3724780⟩,
  ⟨3434599,3724734⟩,
  ⟨3434548,3724688⟩,
  ⟨3434498,3724642⟩,
  ⟨3434447,3724596⟩,
  ⟨3434396,3724550⟩,
  ⟨3434345,3724503⟩,
  ⟨3434295,3724457⟩,
  ⟨3434244,3724411⟩,
  ⟨3434193,3724365⟩,
  ⟨3434142,3724319⟩,
  ⟨3434092,3724273⟩,
  ⟨3434041,3724227⟩
]

theorem screenA213700Block10912_10944 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10912 screenA213700Boundary10944 screenA213700Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10912 screenA213700Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10944_10976 : List CellEndpoint := [
  ⟨3433990,3724181⟩,
  ⟨3433939,3724134⟩,
  ⟨3433889,3724088⟩,
  ⟨3433838,3724042⟩,
  ⟨3433787,3723996⟩,
  ⟨3433736,3723950⟩,
  ⟨3433686,3723904⟩,
  ⟨3433635,3723858⟩,
  ⟨3433584,3723812⟩,
  ⟨3433534,3723766⟩,
  ⟨3433483,3723720⟩,
  ⟨3433432,3723674⟩,
  ⟨3433382,3723628⟩,
  ⟨3433331,3723581⟩,
  ⟨3433280,3723535⟩,
  ⟨3433230,3723489⟩,
  ⟨3433179,3723443⟩,
  ⟨3433128,3723397⟩,
  ⟨3433078,3723351⟩,
  ⟨3433027,3723305⟩,
  ⟨3432976,3723259⟩,
  ⟨3432926,3723213⟩,
  ⟨3432875,3723167⟩,
  ⟨3432824,3723121⟩,
  ⟨3432774,3723075⟩,
  ⟨3432723,3723029⟩,
  ⟨3432672,3722983⟩,
  ⟨3432622,3722937⟩,
  ⟨3432571,3722891⟩,
  ⟨3432521,3722845⟩,
  ⟨3432470,3722799⟩,
  ⟨3432419,3722753⟩
]

theorem screenA213700Block10944_10976 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10944 screenA213700Boundary10976 screenA213700Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10944 screenA213700Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10976_11008 : List CellEndpoint := [
  ⟨3432369,3722707⟩,
  ⟨3432318,3722661⟩,
  ⟨3432267,3722615⟩,
  ⟨3432217,3722569⟩,
  ⟨3432166,3722523⟩,
  ⟨3432116,3722477⟩,
  ⟨3432065,3722431⟩,
  ⟨3432014,3722385⟩,
  ⟨3431964,3722339⟩,
  ⟨3431913,3722293⟩,
  ⟨3431863,3722247⟩,
  ⟨3431812,3722201⟩,
  ⟨3431762,3722155⟩,
  ⟨3431711,3722109⟩,
  ⟨3431660,3722063⟩,
  ⟨3431610,3722018⟩,
  ⟨3431559,3721972⟩,
  ⟨3431509,3721926⟩,
  ⟨3431458,3721880⟩,
  ⟨3431408,3721834⟩,
  ⟨3431357,3721788⟩,
  ⟨3431307,3721742⟩,
  ⟨3431256,3721696⟩,
  ⟨3431205,3721650⟩,
  ⟨3431155,3721604⟩,
  ⟨3431104,3721558⟩,
  ⟨3431054,3721512⟩,
  ⟨3431003,3721467⟩,
  ⟨3430953,3721421⟩,
  ⟨3430902,3721375⟩,
  ⟨3430852,3721329⟩,
  ⟨3430801,3721283⟩
]

theorem screenA213700Block10976_11008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10976 screenA213700Boundary11008 screenA213700Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10976 screenA213700Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11008_11040 : List CellEndpoint := [
  ⟨3430751,3721237⟩,
  ⟨3430700,3721191⟩,
  ⟨3430650,3721145⟩,
  ⟨3430599,3721100⟩,
  ⟨3430549,3721054⟩,
  ⟨3430498,3721008⟩,
  ⟨3430448,3720962⟩,
  ⟨3430397,3720916⟩,
  ⟨3430347,3720870⟩,
  ⟨3430296,3720824⟩,
  ⟨3430246,3720779⟩,
  ⟨3430195,3720733⟩,
  ⟨3430145,3720687⟩,
  ⟨3430095,3720641⟩,
  ⟨3430044,3720595⟩,
  ⟨3429994,3720549⟩,
  ⟨3429943,3720504⟩,
  ⟨3429893,3720458⟩,
  ⟨3429842,3720412⟩,
  ⟨3429792,3720366⟩,
  ⟨3429741,3720320⟩,
  ⟨3429691,3720275⟩,
  ⟨3429641,3720229⟩,
  ⟨3429590,3720183⟩,
  ⟨3429540,3720137⟩,
  ⟨3429489,3720091⟩,
  ⟨3429439,3720046⟩,
  ⟨3429389,3720000⟩,
  ⟨3429338,3719954⟩,
  ⟨3429288,3719908⟩,
  ⟨3429237,3719863⟩,
  ⟨3429187,3719817⟩
]

theorem screenA213700Block11008_11040 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11008 screenA213700Boundary11040 screenA213700Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11008 screenA213700Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11040_11072 : List CellEndpoint := [
  ⟨3429137,3719771⟩,
  ⟨3429086,3719725⟩,
  ⟨3429036,3719680⟩,
  ⟨3428985,3719634⟩,
  ⟨3428935,3719588⟩,
  ⟨3428885,3719542⟩,
  ⟨3428834,3719497⟩,
  ⟨3428784,3719451⟩,
  ⟨3428734,3719405⟩,
  ⟨3428683,3719359⟩,
  ⟨3428633,3719314⟩,
  ⟨3428583,3719268⟩,
  ⟨3428532,3719222⟩,
  ⟨3428482,3719177⟩,
  ⟨3428432,3719131⟩,
  ⟨3428381,3719085⟩,
  ⟨3428331,3719039⟩,
  ⟨3428281,3718994⟩,
  ⟨3428230,3718948⟩,
  ⟨3428180,3718902⟩,
  ⟨3428130,3718857⟩,
  ⟨3428079,3718811⟩,
  ⟨3428029,3718765⟩,
  ⟨3427979,3718720⟩,
  ⟨3427928,3718674⟩,
  ⟨3427878,3718628⟩,
  ⟨3427828,3718583⟩,
  ⟨3427778,3718537⟩,
  ⟨3427727,3718491⟩,
  ⟨3427677,3718446⟩,
  ⟨3427627,3718400⟩,
  ⟨3427576,3718354⟩
]

theorem screenA213700Block11040_11072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11040 screenA213700Boundary11072 screenA213700Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11040 screenA213700Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11072_11104 : List CellEndpoint := [
  ⟨3427526,3718309⟩,
  ⟨3427476,3718263⟩,
  ⟨3427426,3718217⟩,
  ⟨3427375,3718172⟩,
  ⟨3427325,3718126⟩,
  ⟨3427275,3718081⟩,
  ⟨3427225,3718035⟩,
  ⟨3427174,3717989⟩,
  ⟨3427124,3717944⟩,
  ⟨3427074,3717898⟩,
  ⟨3427024,3717852⟩,
  ⟨3426973,3717807⟩,
  ⟨3426923,3717761⟩,
  ⟨3426873,3717716⟩,
  ⟨3426823,3717670⟩,
  ⟨3426773,3717625⟩,
  ⟨3426722,3717579⟩,
  ⟨3426672,3717533⟩,
  ⟨3426622,3717488⟩,
  ⟨3426572,3717442⟩,
  ⟨3426522,3717397⟩,
  ⟨3426471,3717351⟩,
  ⟨3426421,3717305⟩,
  ⟨3426371,3717260⟩,
  ⟨3426321,3717214⟩,
  ⟨3426271,3717169⟩,
  ⟨3426220,3717123⟩,
  ⟨3426170,3717078⟩,
  ⟨3426120,3717032⟩,
  ⟨3426070,3716987⟩,
  ⟨3426020,3716941⟩,
  ⟨3425970,3716896⟩
]

theorem screenA213700Block11072_11104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11072 screenA213700Boundary11104 screenA213700Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11072 screenA213700Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11104_11136 : List CellEndpoint := [
  ⟨3425919,3716850⟩,
  ⟨3425869,3716805⟩,
  ⟨3425819,3716759⟩,
  ⟨3425769,3716714⟩,
  ⟨3425719,3716668⟩,
  ⟨3425669,3716622⟩,
  ⟨3425619,3716577⟩,
  ⟨3425568,3716531⟩,
  ⟨3425518,3716486⟩,
  ⟨3425468,3716440⟩,
  ⟨3425418,3716395⟩,
  ⟨3425368,3716350⟩,
  ⟨3425318,3716304⟩,
  ⟨3425268,3716259⟩,
  ⟨3425218,3716213⟩,
  ⟨3425167,3716168⟩,
  ⟨3425117,3716122⟩,
  ⟨3425067,3716077⟩,
  ⟨3425017,3716031⟩,
  ⟨3424967,3715986⟩,
  ⟨3424917,3715940⟩,
  ⟨3424867,3715895⟩,
  ⟨3424817,3715849⟩,
  ⟨3424767,3715804⟩,
  ⟨3424717,3715759⟩,
  ⟨3424667,3715713⟩,
  ⟨3424616,3715668⟩,
  ⟨3424566,3715622⟩,
  ⟨3424516,3715577⟩,
  ⟨3424466,3715531⟩,
  ⟨3424416,3715486⟩,
  ⟨3424366,3715441⟩
]

theorem screenA213700Block11104_11136 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11104 screenA213700Boundary11136 screenA213700Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11104 screenA213700Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11136_11168 : List CellEndpoint := [
  ⟨3424316,3715395⟩,
  ⟨3424266,3715350⟩,
  ⟨3424216,3715304⟩,
  ⟨3424166,3715259⟩,
  ⟨3424116,3715214⟩,
  ⟨3424066,3715168⟩,
  ⟨3424016,3715123⟩,
  ⟨3423966,3715077⟩,
  ⟨3423916,3715032⟩,
  ⟨3423866,3714987⟩,
  ⟨3423816,3714941⟩,
  ⟨3423766,3714896⟩,
  ⟨3423716,3714850⟩,
  ⟨3423666,3714805⟩,
  ⟨3423616,3714760⟩,
  ⟨3423566,3714714⟩,
  ⟨3423516,3714669⟩,
  ⟨3423466,3714624⟩,
  ⟨3423416,3714578⟩,
  ⟨3423366,3714533⟩,
  ⟨3423316,3714488⟩,
  ⟨3423266,3714442⟩,
  ⟨3423216,3714397⟩,
  ⟨3423166,3714352⟩,
  ⟨3423116,3714306⟩,
  ⟨3423066,3714261⟩,
  ⟨3423016,3714216⟩,
  ⟨3422966,3714170⟩,
  ⟨3422916,3714125⟩,
  ⟨3422866,3714080⟩,
  ⟨3422816,3714034⟩,
  ⟨3422766,3713989⟩
]

theorem screenA213700Block11136_11168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11136 screenA213700Boundary11168 screenA213700Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11136 screenA213700Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11168_11200 : List CellEndpoint := [
  ⟨3422716,3713944⟩,
  ⟨3422667,3713899⟩,
  ⟨3422617,3713853⟩,
  ⟨3422567,3713808⟩,
  ⟨3422517,3713763⟩,
  ⟨3422467,3713717⟩,
  ⟨3422417,3713672⟩,
  ⟨3422367,3713627⟩,
  ⟨3422317,3713582⟩,
  ⟨3422267,3713536⟩,
  ⟨3422217,3713491⟩,
  ⟨3422168,3713446⟩,
  ⟨3422118,3713401⟩,
  ⟨3422068,3713355⟩,
  ⟨3422018,3713310⟩,
  ⟨3421968,3713265⟩,
  ⟨3421918,3713220⟩,
  ⟨3421868,3713174⟩,
  ⟨3421818,3713129⟩,
  ⟨3421768,3713084⟩,
  ⟨3421719,3713039⟩,
  ⟨3421669,3712993⟩,
  ⟨3421619,3712948⟩,
  ⟨3421569,3712903⟩,
  ⟨3421519,3712858⟩,
  ⟨3421469,3712813⟩,
  ⟨3421420,3712767⟩,
  ⟨3421370,3712722⟩,
  ⟨3421320,3712677⟩,
  ⟨3421270,3712632⟩,
  ⟨3421220,3712587⟩,
  ⟨3421170,3712541⟩
]

theorem screenA213700Block11168_11200 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11168 screenA213700Boundary11200 screenA213700Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11168 screenA213700Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11200_11232 : List CellEndpoint := [
  ⟨3421121,3712496⟩,
  ⟨3421071,3712451⟩,
  ⟨3421021,3712406⟩,
  ⟨3420971,3712361⟩,
  ⟨3420921,3712316⟩,
  ⟨3420871,3712270⟩,
  ⟨3420822,3712225⟩,
  ⟨3420772,3712180⟩,
  ⟨3420722,3712135⟩,
  ⟨3420672,3712090⟩,
  ⟨3420623,3712045⟩,
  ⟨3420573,3711999⟩,
  ⟨3420523,3711954⟩,
  ⟨3420473,3711909⟩,
  ⟨3420423,3711864⟩,
  ⟨3420374,3711819⟩,
  ⟨3420324,3711774⟩,
  ⟨3420274,3711729⟩,
  ⟨3420224,3711684⟩,
  ⟨3420175,3711638⟩,
  ⟨3420125,3711593⟩,
  ⟨3420075,3711548⟩,
  ⟨3420025,3711503⟩,
  ⟨3419976,3711458⟩,
  ⟨3419926,3711413⟩,
  ⟨3419876,3711368⟩,
  ⟨3419826,3711323⟩,
  ⟨3419777,3711278⟩,
  ⟨3419727,3711233⟩,
  ⟨3419677,3711187⟩,
  ⟨3419627,3711142⟩,
  ⟨3419578,3711097⟩
]

theorem screenA213700Block11200_11232 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11200 screenA213700Boundary11232 screenA213700Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11200 screenA213700Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11232_11264 : List CellEndpoint := [
  ⟨3419528,3711052⟩,
  ⟨3419478,3711007⟩,
  ⟨3419429,3710962⟩,
  ⟨3419379,3710917⟩,
  ⟨3419329,3710872⟩,
  ⟨3419279,3710827⟩,
  ⟨3419230,3710782⟩,
  ⟨3419180,3710737⟩,
  ⟨3419130,3710692⟩,
  ⟨3419081,3710647⟩,
  ⟨3419031,3710602⟩,
  ⟨3418981,3710557⟩,
  ⟨3418932,3710512⟩,
  ⟨3418882,3710467⟩,
  ⟨3418832,3710422⟩,
  ⟨3418783,3710377⟩,
  ⟨3418733,3710332⟩,
  ⟨3418683,3710287⟩,
  ⟨3418634,3710242⟩,
  ⟨3418584,3710197⟩,
  ⟨3418534,3710152⟩,
  ⟨3418485,3710107⟩,
  ⟨3418435,3710062⟩,
  ⟨3418386,3710017⟩,
  ⟨3418336,3709972⟩,
  ⟨3418286,3709927⟩,
  ⟨3418237,3709882⟩,
  ⟨3418187,3709837⟩,
  ⟨3418137,3709792⟩,
  ⟨3418088,3709747⟩,
  ⟨3418038,3709702⟩,
  ⟨3417989,3709657⟩
]

theorem screenA213700Block11232_11264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11232 screenA213700Boundary11264 screenA213700Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11232 screenA213700Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10752_10816 : List CellEndpoint := screenA213700Rows10752_10784++screenA213700Rows10784_10816
theorem screenA213700Block10752_10816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10752 screenA213700Boundary10816 screenA213700Rows10752_10816 :=
  screenA213700Block10752_10784.append screenA213700Block10784_10816

def screenA213700Rows10816_10880 : List CellEndpoint := screenA213700Rows10816_10848++screenA213700Rows10848_10880
theorem screenA213700Block10816_10880 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10816 screenA213700Boundary10880 screenA213700Rows10816_10880 :=
  screenA213700Block10816_10848.append screenA213700Block10848_10880

def screenA213700Rows10752_10880 : List CellEndpoint := screenA213700Rows10752_10816++screenA213700Rows10816_10880
theorem screenA213700Block10752_10880 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10752 screenA213700Boundary10880 screenA213700Rows10752_10880 :=
  screenA213700Block10752_10816.append screenA213700Block10816_10880

def screenA213700Rows10880_10944 : List CellEndpoint := screenA213700Rows10880_10912++screenA213700Rows10912_10944
theorem screenA213700Block10880_10944 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10880 screenA213700Boundary10944 screenA213700Rows10880_10944 :=
  screenA213700Block10880_10912.append screenA213700Block10912_10944

def screenA213700Rows10944_11008 : List CellEndpoint := screenA213700Rows10944_10976++screenA213700Rows10976_11008
theorem screenA213700Block10944_11008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10944 screenA213700Boundary11008 screenA213700Rows10944_11008 :=
  screenA213700Block10944_10976.append screenA213700Block10976_11008

def screenA213700Rows10880_11008 : List CellEndpoint := screenA213700Rows10880_10944++screenA213700Rows10944_11008
theorem screenA213700Block10880_11008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10880 screenA213700Boundary11008 screenA213700Rows10880_11008 :=
  screenA213700Block10880_10944.append screenA213700Block10944_11008

def screenA213700Rows10752_11008 : List CellEndpoint := screenA213700Rows10752_10880++screenA213700Rows10880_11008
theorem screenA213700Block10752_11008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10752 screenA213700Boundary11008 screenA213700Rows10752_11008 :=
  screenA213700Block10752_10880.append screenA213700Block10880_11008

def screenA213700Rows11008_11072 : List CellEndpoint := screenA213700Rows11008_11040++screenA213700Rows11040_11072
theorem screenA213700Block11008_11072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11008 screenA213700Boundary11072 screenA213700Rows11008_11072 :=
  screenA213700Block11008_11040.append screenA213700Block11040_11072

def screenA213700Rows11072_11136 : List CellEndpoint := screenA213700Rows11072_11104++screenA213700Rows11104_11136
theorem screenA213700Block11072_11136 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11072 screenA213700Boundary11136 screenA213700Rows11072_11136 :=
  screenA213700Block11072_11104.append screenA213700Block11104_11136

def screenA213700Rows11008_11136 : List CellEndpoint := screenA213700Rows11008_11072++screenA213700Rows11072_11136
theorem screenA213700Block11008_11136 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11008 screenA213700Boundary11136 screenA213700Rows11008_11136 :=
  screenA213700Block11008_11072.append screenA213700Block11072_11136

def screenA213700Rows11136_11200 : List CellEndpoint := screenA213700Rows11136_11168++screenA213700Rows11168_11200
theorem screenA213700Block11136_11200 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11136 screenA213700Boundary11200 screenA213700Rows11136_11200 :=
  screenA213700Block11136_11168.append screenA213700Block11168_11200

def screenA213700Rows11200_11264 : List CellEndpoint := screenA213700Rows11200_11232++screenA213700Rows11232_11264
theorem screenA213700Block11200_11264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11200 screenA213700Boundary11264 screenA213700Rows11200_11264 :=
  screenA213700Block11200_11232.append screenA213700Block11232_11264

def screenA213700Rows11136_11264 : List CellEndpoint := screenA213700Rows11136_11200++screenA213700Rows11200_11264
theorem screenA213700Block11136_11264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11136 screenA213700Boundary11264 screenA213700Rows11136_11264 :=
  screenA213700Block11136_11200.append screenA213700Block11200_11264

def screenA213700Rows11008_11264 : List CellEndpoint := screenA213700Rows11008_11136++screenA213700Rows11136_11264
theorem screenA213700Block11008_11264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11008 screenA213700Boundary11264 screenA213700Rows11008_11264 :=
  screenA213700Block11008_11136.append screenA213700Block11136_11264

def screenA213700Rows10752_11264 : List CellEndpoint := screenA213700Rows10752_11008++screenA213700Rows11008_11264
theorem screenA213700Block10752_11264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10752 screenA213700Boundary11264 screenA213700Rows10752_11264 :=
  screenA213700Block10752_11008.append screenA213700Block11008_11264

end V8.RealModel.ScreenGrid
