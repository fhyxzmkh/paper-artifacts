import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows14336_14368 : List CellEndpoint := [
  ⟨3049607,3378058⟩,
  ⟨3049562,3378020⟩,
  ⟨3049517,3377981⟩,
  ⟨3049473,3377943⟩,
  ⟨3049428,3377905⟩,
  ⟨3049384,3377866⟩,
  ⟨3049339,3377828⟩,
  ⟨3049295,3377789⟩,
  ⟨3049250,3377751⟩,
  ⟨3049206,3377713⟩,
  ⟨3049161,3377674⟩,
  ⟨3049116,3377636⟩,
  ⟨3049072,3377598⟩,
  ⟨3049027,3377559⟩,
  ⟨3048983,3377521⟩,
  ⟨3048938,3377483⟩,
  ⟨3048894,3377444⟩,
  ⟨3048849,3377406⟩,
  ⟨3048805,3377368⟩,
  ⟨3048760,3377329⟩,
  ⟨3048716,3377291⟩,
  ⟨3048671,3377253⟩,
  ⟨3048626,3377215⟩,
  ⟨3048582,3377176⟩,
  ⟨3048537,3377138⟩,
  ⟨3048493,3377100⟩,
  ⟨3048448,3377061⟩,
  ⟨3048404,3377023⟩,
  ⟨3048359,3376985⟩,
  ⟨3048315,3376946⟩,
  ⟨3048270,3376908⟩,
  ⟨3048226,3376870⟩
]

theorem screenA102700Block14336_14368 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14336 screenA102700Boundary14368 screenA102700Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14336 screenA102700Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14368_14400 : List CellEndpoint := [
  ⟨3048181,3376832⟩,
  ⟨3048137,3376793⟩,
  ⟨3048092,3376755⟩,
  ⟨3048048,3376717⟩,
  ⟨3048003,3376678⟩,
  ⟨3047959,3376640⟩,
  ⟨3047914,3376602⟩,
  ⟨3047870,3376564⟩,
  ⟨3047825,3376525⟩,
  ⟨3047781,3376487⟩,
  ⟨3047736,3376449⟩,
  ⟨3047692,3376410⟩,
  ⟨3047647,3376372⟩,
  ⟨3047603,3376334⟩,
  ⟨3047558,3376296⟩,
  ⟨3047514,3376257⟩,
  ⟨3047470,3376219⟩,
  ⟨3047425,3376181⟩,
  ⟨3047381,3376143⟩,
  ⟨3047336,3376104⟩,
  ⟨3047292,3376066⟩,
  ⟨3047247,3376028⟩,
  ⟨3047203,3375990⟩,
  ⟨3047158,3375951⟩,
  ⟨3047114,3375913⟩,
  ⟨3047069,3375875⟩,
  ⟨3047025,3375837⟩,
  ⟨3046981,3375799⟩,
  ⟨3046936,3375760⟩,
  ⟨3046892,3375722⟩,
  ⟨3046847,3375684⟩,
  ⟨3046803,3375646⟩
]

theorem screenA102700Block14368_14400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14368 screenA102700Boundary14400 screenA102700Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14368 screenA102700Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14400_14432 : List CellEndpoint := [
  ⟨3046758,3375607⟩,
  ⟨3046714,3375569⟩,
  ⟨3046670,3375531⟩,
  ⟨3046625,3375493⟩,
  ⟨3046581,3375455⟩,
  ⟨3046536,3375416⟩,
  ⟨3046492,3375378⟩,
  ⟨3046447,3375340⟩,
  ⟨3046403,3375302⟩,
  ⟨3046359,3375264⟩,
  ⟨3046314,3375225⟩,
  ⟨3046270,3375187⟩,
  ⟨3046225,3375149⟩,
  ⟨3046181,3375111⟩,
  ⟨3046137,3375073⟩,
  ⟨3046092,3375034⟩,
  ⟨3046048,3374996⟩,
  ⟨3046003,3374958⟩,
  ⟨3045959,3374920⟩,
  ⟨3045915,3374882⟩,
  ⟨3045870,3374844⟩,
  ⟨3045826,3374805⟩,
  ⟨3045781,3374767⟩,
  ⟨3045737,3374729⟩,
  ⟨3045693,3374691⟩,
  ⟨3045648,3374653⟩,
  ⟨3045604,3374615⟩,
  ⟨3045559,3374576⟩,
  ⟨3045515,3374538⟩,
  ⟨3045471,3374500⟩,
  ⟨3045426,3374462⟩,
  ⟨3045382,3374424⟩
]

theorem screenA102700Block14400_14432 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14400 screenA102700Boundary14432 screenA102700Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14400 screenA102700Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14432_14464 : List CellEndpoint := [
  ⟨3045338,3374386⟩,
  ⟨3045293,3374348⟩,
  ⟨3045249,3374309⟩,
  ⟨3045205,3374271⟩,
  ⟨3045160,3374233⟩,
  ⟨3045116,3374195⟩,
  ⟨3045072,3374157⟩,
  ⟨3045027,3374119⟩,
  ⟨3044983,3374081⟩,
  ⟨3044938,3374042⟩,
  ⟨3044894,3374004⟩,
  ⟨3044850,3373966⟩,
  ⟨3044805,3373928⟩,
  ⟨3044761,3373890⟩,
  ⟨3044717,3373852⟩,
  ⟨3044672,3373814⟩,
  ⟨3044628,3373776⟩,
  ⟨3044584,3373738⟩,
  ⟨3044539,3373699⟩,
  ⟨3044495,3373661⟩,
  ⟨3044451,3373623⟩,
  ⟨3044406,3373585⟩,
  ⟨3044362,3373547⟩,
  ⟨3044318,3373509⟩,
  ⟨3044273,3373471⟩,
  ⟨3044229,3373433⟩,
  ⟨3044185,3373395⟩,
  ⟨3044140,3373357⟩,
  ⟨3044096,3373319⟩,
  ⟨3044052,3373280⟩,
  ⟨3044008,3373242⟩,
  ⟨3043963,3373204⟩
]

theorem screenA102700Block14432_14464 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14432 screenA102700Boundary14464 screenA102700Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14432 screenA102700Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14464_14496 : List CellEndpoint := [
  ⟨3043919,3373166⟩,
  ⟨3043875,3373128⟩,
  ⟨3043830,3373090⟩,
  ⟨3043786,3373052⟩,
  ⟨3043742,3373014⟩,
  ⟨3043697,3372976⟩,
  ⟨3043653,3372938⟩,
  ⟨3043609,3372900⟩,
  ⟨3043565,3372862⟩,
  ⟨3043520,3372824⟩,
  ⟨3043476,3372786⟩,
  ⟨3043432,3372748⟩,
  ⟨3043388,3372710⟩,
  ⟨3043343,3372671⟩,
  ⟨3043299,3372633⟩,
  ⟨3043255,3372595⟩,
  ⟨3043210,3372557⟩,
  ⟨3043166,3372519⟩,
  ⟨3043122,3372481⟩,
  ⟨3043078,3372443⟩,
  ⟨3043033,3372405⟩,
  ⟨3042989,3372367⟩,
  ⟨3042945,3372329⟩,
  ⟨3042901,3372291⟩,
  ⟨3042856,3372253⟩,
  ⟨3042812,3372215⟩,
  ⟨3042768,3372177⟩,
  ⟨3042724,3372139⟩,
  ⟨3042679,3372101⟩,
  ⟨3042635,3372063⟩,
  ⟨3042591,3372025⟩,
  ⟨3042547,3371987⟩
]

theorem screenA102700Block14464_14496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14464 screenA102700Boundary14496 screenA102700Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14464 screenA102700Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14496_14528 : List CellEndpoint := [
  ⟨3042503,3371949⟩,
  ⟨3042458,3371911⟩,
  ⟨3042414,3371873⟩,
  ⟨3042370,3371835⟩,
  ⟨3042326,3371797⟩,
  ⟨3042281,3371759⟩,
  ⟨3042237,3371721⟩,
  ⟨3042193,3371683⟩,
  ⟨3042149,3371645⟩,
  ⟨3042105,3371607⟩,
  ⟨3042060,3371569⟩,
  ⟨3042016,3371531⟩,
  ⟨3041972,3371493⟩,
  ⟨3041928,3371455⟩,
  ⟨3041884,3371417⟩,
  ⟨3041839,3371379⟩,
  ⟨3041795,3371341⟩,
  ⟨3041751,3371303⟩,
  ⟨3041707,3371265⟩,
  ⟨3041663,3371227⟩,
  ⟨3041618,3371190⟩,
  ⟨3041574,3371152⟩,
  ⟨3041530,3371114⟩,
  ⟨3041486,3371076⟩,
  ⟨3041442,3371038⟩,
  ⟨3041398,3371000⟩,
  ⟨3041353,3370962⟩,
  ⟨3041309,3370924⟩,
  ⟨3041265,3370886⟩,
  ⟨3041221,3370848⟩,
  ⟨3041177,3370810⟩,
  ⟨3041133,3370772⟩
]

theorem screenA102700Block14496_14528 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14496 screenA102700Boundary14528 screenA102700Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14496 screenA102700Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14528_14560 : List CellEndpoint := [
  ⟨3041088,3370734⟩,
  ⟨3041044,3370696⟩,
  ⟨3041000,3370658⟩,
  ⟨3040956,3370620⟩,
  ⟨3040912,3370583⟩,
  ⟨3040868,3370545⟩,
  ⟨3040823,3370507⟩,
  ⟨3040779,3370469⟩,
  ⟨3040735,3370431⟩,
  ⟨3040691,3370393⟩,
  ⟨3040647,3370355⟩,
  ⟨3040603,3370317⟩,
  ⟨3040559,3370279⟩,
  ⟨3040514,3370241⟩,
  ⟨3040470,3370203⟩,
  ⟨3040426,3370166⟩,
  ⟨3040382,3370128⟩,
  ⟨3040338,3370090⟩,
  ⟨3040294,3370052⟩,
  ⟨3040250,3370014⟩,
  ⟨3040206,3369976⟩,
  ⟨3040161,3369938⟩,
  ⟨3040117,3369900⟩,
  ⟨3040073,3369862⟩,
  ⟨3040029,3369825⟩,
  ⟨3039985,3369787⟩,
  ⟨3039941,3369749⟩,
  ⟨3039897,3369711⟩,
  ⟨3039853,3369673⟩,
  ⟨3039809,3369635⟩,
  ⟨3039764,3369597⟩,
  ⟨3039720,3369560⟩
]

theorem screenA102700Block14528_14560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14528 screenA102700Boundary14560 screenA102700Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14528 screenA102700Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14560_14592 : List CellEndpoint := [
  ⟨3039676,3369522⟩,
  ⟨3039632,3369484⟩,
  ⟨3039588,3369446⟩,
  ⟨3039544,3369408⟩,
  ⟨3039500,3369370⟩,
  ⟨3039456,3369332⟩,
  ⟨3039412,3369295⟩,
  ⟨3039368,3369257⟩,
  ⟨3039324,3369219⟩,
  ⟨3039280,3369181⟩,
  ⟨3039235,3369143⟩,
  ⟨3039191,3369105⟩,
  ⟨3039147,3369068⟩,
  ⟨3039103,3369030⟩,
  ⟨3039059,3368992⟩,
  ⟨3039015,3368954⟩,
  ⟨3038971,3368916⟩,
  ⟨3038927,3368878⟩,
  ⟨3038883,3368841⟩,
  ⟨3038839,3368803⟩,
  ⟨3038795,3368765⟩,
  ⟨3038751,3368727⟩,
  ⟨3038707,3368689⟩,
  ⟨3038663,3368652⟩,
  ⟨3038619,3368614⟩,
  ⟨3038575,3368576⟩,
  ⟨3038531,3368538⟩,
  ⟨3038487,3368500⟩,
  ⟨3038443,3368463⟩,
  ⟨3038399,3368425⟩,
  ⟨3038355,3368387⟩,
  ⟨3038311,3368349⟩
]

theorem screenA102700Block14560_14592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14560 screenA102700Boundary14592 screenA102700Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14560 screenA102700Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14592_14624 : List CellEndpoint := [
  ⟨3038267,3368311⟩,
  ⟨3038223,3368274⟩,
  ⟨3038178,3368236⟩,
  ⟨3038134,3368198⟩,
  ⟨3038090,3368160⟩,
  ⟨3038046,3368123⟩,
  ⟨3038002,3368085⟩,
  ⟨3037958,3368047⟩,
  ⟨3037914,3368009⟩,
  ⟨3037870,3367971⟩,
  ⟨3037826,3367934⟩,
  ⟨3037782,3367896⟩,
  ⟨3037738,3367858⟩,
  ⟨3037694,3367820⟩,
  ⟨3037650,3367783⟩,
  ⟨3037606,3367745⟩,
  ⟨3037562,3367707⟩,
  ⟨3037518,3367669⟩,
  ⟨3037474,3367632⟩,
  ⟨3037430,3367594⟩,
  ⟨3037386,3367556⟩,
  ⟨3037342,3367518⟩,
  ⟨3037298,3367481⟩,
  ⟨3037255,3367443⟩,
  ⟨3037211,3367405⟩,
  ⟨3037167,3367368⟩,
  ⟨3037123,3367330⟩,
  ⟨3037079,3367292⟩,
  ⟨3037035,3367254⟩,
  ⟨3036991,3367217⟩,
  ⟨3036947,3367179⟩,
  ⟨3036903,3367141⟩
]

theorem screenA102700Block14592_14624 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14592 screenA102700Boundary14624 screenA102700Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14592 screenA102700Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14624_14656 : List CellEndpoint := [
  ⟨3036859,3367103⟩,
  ⟨3036815,3367066⟩,
  ⟨3036771,3367028⟩,
  ⟨3036727,3366990⟩,
  ⟨3036683,3366953⟩,
  ⟨3036639,3366915⟩,
  ⟨3036595,3366877⟩,
  ⟨3036551,3366840⟩,
  ⟨3036507,3366802⟩,
  ⟨3036463,3366764⟩,
  ⟨3036419,3366726⟩,
  ⟨3036375,3366689⟩,
  ⟨3036331,3366651⟩,
  ⟨3036288,3366613⟩,
  ⟨3036244,3366576⟩,
  ⟨3036200,3366538⟩,
  ⟨3036156,3366500⟩,
  ⟨3036112,3366463⟩,
  ⟨3036068,3366425⟩,
  ⟨3036024,3366387⟩,
  ⟨3035980,3366350⟩,
  ⟨3035936,3366312⟩,
  ⟨3035892,3366274⟩,
  ⟨3035848,3366237⟩,
  ⟨3035804,3366199⟩,
  ⟨3035761,3366161⟩,
  ⟨3035717,3366124⟩,
  ⟨3035673,3366086⟩,
  ⟨3035629,3366048⟩,
  ⟨3035585,3366011⟩,
  ⟨3035541,3365973⟩,
  ⟨3035497,3365935⟩
]

theorem screenA102700Block14624_14656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14624 screenA102700Boundary14656 screenA102700Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14624 screenA102700Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14656_14688 : List CellEndpoint := [
  ⟨3035453,3365898⟩,
  ⟨3035409,3365860⟩,
  ⟨3035365,3365822⟩,
  ⟨3035322,3365785⟩,
  ⟨3035278,3365747⟩,
  ⟨3035234,3365710⟩,
  ⟨3035190,3365672⟩,
  ⟨3035146,3365634⟩,
  ⟨3035102,3365597⟩,
  ⟨3035058,3365559⟩,
  ⟨3035014,3365521⟩,
  ⟨3034971,3365484⟩,
  ⟨3034927,3365446⟩,
  ⟨3034883,3365409⟩,
  ⟨3034839,3365371⟩,
  ⟨3034795,3365333⟩,
  ⟨3034751,3365296⟩,
  ⟨3034707,3365258⟩,
  ⟨3034664,3365221⟩,
  ⟨3034620,3365183⟩,
  ⟨3034576,3365145⟩,
  ⟨3034532,3365108⟩,
  ⟨3034488,3365070⟩,
  ⟨3034444,3365033⟩,
  ⟨3034400,3364995⟩,
  ⟨3034357,3364957⟩,
  ⟨3034313,3364920⟩,
  ⟨3034269,3364882⟩,
  ⟨3034225,3364845⟩,
  ⟨3034181,3364807⟩,
  ⟨3034137,3364769⟩,
  ⟨3034094,3364732⟩
]

theorem screenA102700Block14656_14688 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14656 screenA102700Boundary14688 screenA102700Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14656 screenA102700Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14688_14720 : List CellEndpoint := [
  ⟨3034050,3364694⟩,
  ⟨3034006,3364657⟩,
  ⟨3033962,3364619⟩,
  ⟨3033918,3364582⟩,
  ⟨3033875,3364544⟩,
  ⟨3033831,3364506⟩,
  ⟨3033787,3364469⟩,
  ⟨3033743,3364431⟩,
  ⟨3033699,3364394⟩,
  ⟨3033655,3364356⟩,
  ⟨3033612,3364319⟩,
  ⟨3033568,3364281⟩,
  ⟨3033524,3364244⟩,
  ⟨3033480,3364206⟩,
  ⟨3033436,3364168⟩,
  ⟨3033393,3364131⟩,
  ⟨3033349,3364093⟩,
  ⟨3033305,3364056⟩,
  ⟨3033261,3364018⟩,
  ⟨3033218,3363981⟩,
  ⟨3033174,3363943⟩,
  ⟨3033130,3363906⟩,
  ⟨3033086,3363868⟩,
  ⟨3033042,3363831⟩,
  ⟨3032999,3363793⟩,
  ⟨3032955,3363756⟩,
  ⟨3032911,3363718⟩,
  ⟨3032867,3363681⟩,
  ⟨3032824,3363643⟩,
  ⟨3032780,3363606⟩,
  ⟨3032736,3363568⟩,
  ⟨3032692,3363531⟩
]

theorem screenA102700Block14688_14720 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14688 screenA102700Boundary14720 screenA102700Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14688 screenA102700Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14720_14752 : List CellEndpoint := [
  ⟨3032649,3363493⟩,
  ⟨3032605,3363456⟩,
  ⟨3032561,3363418⟩,
  ⟨3032517,3363381⟩,
  ⟨3032474,3363343⟩,
  ⟨3032430,3363306⟩,
  ⟨3032386,3363268⟩,
  ⟨3032342,3363231⟩,
  ⟨3032299,3363193⟩,
  ⟨3032255,3363156⟩,
  ⟨3032211,3363118⟩,
  ⟨3032167,3363081⟩,
  ⟨3032124,3363043⟩,
  ⟨3032080,3363006⟩,
  ⟨3032036,3362968⟩,
  ⟨3031993,3362931⟩,
  ⟨3031949,3362893⟩,
  ⟨3031905,3362856⟩,
  ⟨3031861,3362818⟩,
  ⟨3031818,3362781⟩,
  ⟨3031774,3362743⟩,
  ⟨3031730,3362706⟩,
  ⟨3031687,3362669⟩,
  ⟨3031643,3362631⟩,
  ⟨3031599,3362594⟩,
  ⟨3031555,3362556⟩,
  ⟨3031512,3362519⟩,
  ⟨3031468,3362481⟩,
  ⟨3031424,3362444⟩,
  ⟨3031381,3362406⟩,
  ⟨3031337,3362369⟩,
  ⟨3031293,3362332⟩
]

theorem screenA102700Block14720_14752 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14720 screenA102700Boundary14752 screenA102700Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14720 screenA102700Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14752_14784 : List CellEndpoint := [
  ⟨3031250,3362294⟩,
  ⟨3031206,3362257⟩,
  ⟨3031162,3362219⟩,
  ⟨3031119,3362182⟩,
  ⟨3031075,3362144⟩,
  ⟨3031031,3362107⟩,
  ⟨3030988,3362070⟩,
  ⟨3030944,3362032⟩,
  ⟨3030900,3361995⟩,
  ⟨3030857,3361957⟩,
  ⟨3030813,3361920⟩,
  ⟨3030769,3361882⟩,
  ⟨3030725,3361845⟩,
  ⟨3030682,3361808⟩,
  ⟨3030638,3361770⟩,
  ⟨3030594,3361733⟩,
  ⟨3030551,3361695⟩,
  ⟨3030507,3361658⟩,
  ⟨3030464,3361621⟩,
  ⟨3030420,3361583⟩,
  ⟨3030376,3361546⟩,
  ⟨3030333,3361508⟩,
  ⟨3030289,3361471⟩,
  ⟨3030245,3361434⟩,
  ⟨3030202,3361396⟩,
  ⟨3030158,3361359⟩,
  ⟨3030114,3361322⟩,
  ⟨3030071,3361284⟩,
  ⟨3030027,3361247⟩,
  ⟨3029983,3361209⟩,
  ⟨3029940,3361172⟩,
  ⟨3029896,3361135⟩
]

theorem screenA102700Block14752_14784 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14752 screenA102700Boundary14784 screenA102700Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14752 screenA102700Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14784_14816 : List CellEndpoint := [
  ⟨3029852,3361097⟩,
  ⟨3029809,3361060⟩,
  ⟨3029765,3361023⟩,
  ⟨3029722,3360985⟩,
  ⟨3029678,3360948⟩,
  ⟨3029634,3360911⟩,
  ⟨3029591,3360873⟩,
  ⟨3029547,3360836⟩,
  ⟨3029504,3360798⟩,
  ⟨3029460,3360761⟩,
  ⟨3029416,3360724⟩,
  ⟨3029373,3360686⟩,
  ⟨3029329,3360649⟩,
  ⟨3029286,3360612⟩,
  ⟨3029242,3360574⟩,
  ⟨3029198,3360537⟩,
  ⟨3029155,3360500⟩,
  ⟨3029111,3360462⟩,
  ⟨3029068,3360425⟩,
  ⟨3029024,3360388⟩,
  ⟨3028980,3360350⟩,
  ⟨3028937,3360313⟩,
  ⟨3028893,3360276⟩,
  ⟨3028850,3360239⟩,
  ⟨3028806,3360201⟩,
  ⟨3028762,3360164⟩,
  ⟨3028719,3360127⟩,
  ⟨3028675,3360089⟩,
  ⟨3028632,3360052⟩,
  ⟨3028588,3360015⟩,
  ⟨3028545,3359977⟩,
  ⟨3028501,3359940⟩
]

theorem screenA102700Block14784_14816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14784 screenA102700Boundary14816 screenA102700Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14784 screenA102700Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14816_14848 : List CellEndpoint := [
  ⟨3028458,3359903⟩,
  ⟨3028414,3359865⟩,
  ⟨3028370,3359828⟩,
  ⟨3028327,3359791⟩,
  ⟨3028283,3359754⟩,
  ⟨3028240,3359716⟩,
  ⟨3028196,3359679⟩,
  ⟨3028153,3359642⟩,
  ⟨3028109,3359604⟩,
  ⟨3028066,3359567⟩,
  ⟨3028022,3359530⟩,
  ⟨3027979,3359493⟩,
  ⟨3027935,3359455⟩,
  ⟨3027891,3359418⟩,
  ⟨3027848,3359381⟩,
  ⟨3027804,3359344⟩,
  ⟨3027761,3359306⟩,
  ⟨3027717,3359269⟩,
  ⟨3027674,3359232⟩,
  ⟨3027630,3359195⟩,
  ⟨3027587,3359157⟩,
  ⟨3027543,3359120⟩,
  ⟨3027500,3359083⟩,
  ⟨3027456,3359046⟩,
  ⟨3027413,3359008⟩,
  ⟨3027369,3358971⟩,
  ⟨3027326,3358934⟩,
  ⟨3027282,3358897⟩,
  ⟨3027239,3358859⟩,
  ⟨3027195,3358822⟩,
  ⟨3027152,3358785⟩,
  ⟨3027108,3358748⟩
]

theorem screenA102700Block14816_14848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14816 screenA102700Boundary14848 screenA102700Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14816 screenA102700Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14336_14400 : List CellEndpoint := screenA102700Rows14336_14368++screenA102700Rows14368_14400
theorem screenA102700Block14336_14400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14336 screenA102700Boundary14400 screenA102700Rows14336_14400 :=
  screenA102700Block14336_14368.append screenA102700Block14368_14400

def screenA102700Rows14400_14464 : List CellEndpoint := screenA102700Rows14400_14432++screenA102700Rows14432_14464
theorem screenA102700Block14400_14464 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14400 screenA102700Boundary14464 screenA102700Rows14400_14464 :=
  screenA102700Block14400_14432.append screenA102700Block14432_14464

def screenA102700Rows14336_14464 : List CellEndpoint := screenA102700Rows14336_14400++screenA102700Rows14400_14464
theorem screenA102700Block14336_14464 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14336 screenA102700Boundary14464 screenA102700Rows14336_14464 :=
  screenA102700Block14336_14400.append screenA102700Block14400_14464

def screenA102700Rows14464_14528 : List CellEndpoint := screenA102700Rows14464_14496++screenA102700Rows14496_14528
theorem screenA102700Block14464_14528 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14464 screenA102700Boundary14528 screenA102700Rows14464_14528 :=
  screenA102700Block14464_14496.append screenA102700Block14496_14528

def screenA102700Rows14528_14592 : List CellEndpoint := screenA102700Rows14528_14560++screenA102700Rows14560_14592
theorem screenA102700Block14528_14592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14528 screenA102700Boundary14592 screenA102700Rows14528_14592 :=
  screenA102700Block14528_14560.append screenA102700Block14560_14592

def screenA102700Rows14464_14592 : List CellEndpoint := screenA102700Rows14464_14528++screenA102700Rows14528_14592
theorem screenA102700Block14464_14592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14464 screenA102700Boundary14592 screenA102700Rows14464_14592 :=
  screenA102700Block14464_14528.append screenA102700Block14528_14592

def screenA102700Rows14336_14592 : List CellEndpoint := screenA102700Rows14336_14464++screenA102700Rows14464_14592
theorem screenA102700Block14336_14592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14336 screenA102700Boundary14592 screenA102700Rows14336_14592 :=
  screenA102700Block14336_14464.append screenA102700Block14464_14592

def screenA102700Rows14592_14656 : List CellEndpoint := screenA102700Rows14592_14624++screenA102700Rows14624_14656
theorem screenA102700Block14592_14656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14592 screenA102700Boundary14656 screenA102700Rows14592_14656 :=
  screenA102700Block14592_14624.append screenA102700Block14624_14656

def screenA102700Rows14656_14720 : List CellEndpoint := screenA102700Rows14656_14688++screenA102700Rows14688_14720
theorem screenA102700Block14656_14720 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14656 screenA102700Boundary14720 screenA102700Rows14656_14720 :=
  screenA102700Block14656_14688.append screenA102700Block14688_14720

def screenA102700Rows14592_14720 : List CellEndpoint := screenA102700Rows14592_14656++screenA102700Rows14656_14720
theorem screenA102700Block14592_14720 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14592 screenA102700Boundary14720 screenA102700Rows14592_14720 :=
  screenA102700Block14592_14656.append screenA102700Block14656_14720

def screenA102700Rows14720_14784 : List CellEndpoint := screenA102700Rows14720_14752++screenA102700Rows14752_14784
theorem screenA102700Block14720_14784 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14720 screenA102700Boundary14784 screenA102700Rows14720_14784 :=
  screenA102700Block14720_14752.append screenA102700Block14752_14784

def screenA102700Rows14784_14848 : List CellEndpoint := screenA102700Rows14784_14816++screenA102700Rows14816_14848
theorem screenA102700Block14784_14848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14784 screenA102700Boundary14848 screenA102700Rows14784_14848 :=
  screenA102700Block14784_14816.append screenA102700Block14816_14848

def screenA102700Rows14720_14848 : List CellEndpoint := screenA102700Rows14720_14784++screenA102700Rows14784_14848
theorem screenA102700Block14720_14848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14720 screenA102700Boundary14848 screenA102700Rows14720_14848 :=
  screenA102700Block14720_14784.append screenA102700Block14784_14848

def screenA102700Rows14592_14848 : List CellEndpoint := screenA102700Rows14592_14720++screenA102700Rows14720_14848
theorem screenA102700Block14592_14848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14592 screenA102700Boundary14848 screenA102700Rows14592_14848 :=
  screenA102700Block14592_14720.append screenA102700Block14720_14848

def screenA102700Rows14336_14848 : List CellEndpoint := screenA102700Rows14336_14592++screenA102700Rows14592_14848
theorem screenA102700Block14336_14848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14336 screenA102700Boundary14848 screenA102700Rows14336_14848 :=
  screenA102700Block14336_14592.append screenA102700Block14592_14848

end V8.RealModel.ScreenGrid
