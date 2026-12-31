import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows10240_10272 : List CellEndpoint := [
  ⟨3725590,3995792⟩,
  ⟨3725540,3995746⟩,
  ⟨3725489,3995700⟩,
  ⟨3725439,3995653⟩,
  ⟨3725389,3995607⟩,
  ⟨3725339,3995561⟩,
  ⟨3725289,3995515⟩,
  ⟨3725239,3995468⟩,
  ⟨3725189,3995422⟩,
  ⟨3725139,3995376⟩,
  ⟨3725088,3995330⟩,
  ⟨3725038,3995283⟩,
  ⟨3724988,3995237⟩,
  ⟨3724938,3995191⟩,
  ⟨3724888,3995145⟩,
  ⟨3724838,3995099⟩,
  ⟨3724788,3995052⟩,
  ⟨3724738,3995006⟩,
  ⟨3724688,3994960⟩,
  ⟨3724638,3994914⟩,
  ⟨3724588,3994868⟩,
  ⟨3724538,3994821⟩,
  ⟨3724487,3994775⟩,
  ⟨3724437,3994729⟩,
  ⟨3724387,3994683⟩,
  ⟨3724337,3994637⟩,
  ⟨3724287,3994591⟩,
  ⟨3724237,3994544⟩,
  ⟨3724187,3994498⟩,
  ⟨3724137,3994452⟩,
  ⟨3724087,3994406⟩,
  ⟨3724037,3994360⟩
]

theorem screenB536700Block10240_10272 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10240 screenB536700Boundary10272 screenB536700Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10240 screenB536700Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10272_10304 : List CellEndpoint := [
  ⟨3723987,3994314⟩,
  ⟨3723937,3994267⟩,
  ⟨3723887,3994221⟩,
  ⟨3723837,3994175⟩,
  ⟨3723787,3994129⟩,
  ⟨3723737,3994083⟩,
  ⟨3723687,3994037⟩,
  ⟨3723637,3993991⟩,
  ⟨3723587,3993945⟩,
  ⟨3723537,3993899⟩,
  ⟨3723487,3993852⟩,
  ⟨3723437,3993806⟩,
  ⟨3723387,3993760⟩,
  ⟨3723337,3993714⟩,
  ⟨3723287,3993668⟩,
  ⟨3723237,3993622⟩,
  ⟨3723187,3993576⟩,
  ⟨3723137,3993530⟩,
  ⟨3723087,3993484⟩,
  ⟨3723037,3993438⟩,
  ⟨3722988,3993392⟩,
  ⟨3722938,3993346⟩,
  ⟨3722888,3993300⟩,
  ⟨3722838,3993254⟩,
  ⟨3722788,3993208⟩,
  ⟨3722738,3993161⟩,
  ⟨3722688,3993115⟩,
  ⟨3722638,3993069⟩,
  ⟨3722588,3993023⟩,
  ⟨3722538,3992977⟩,
  ⟨3722488,3992931⟩,
  ⟨3722438,3992885⟩
]

theorem screenB536700Block10272_10304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10272 screenB536700Boundary10304 screenB536700Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10272 screenB536700Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10304_10336 : List CellEndpoint := [
  ⟨3722389,3992839⟩,
  ⟨3722339,3992793⟩,
  ⟨3722289,3992747⟩,
  ⟨3722239,3992701⟩,
  ⟨3722189,3992655⟩,
  ⟨3722139,3992609⟩,
  ⟨3722089,3992563⟩,
  ⟨3722039,3992517⟩,
  ⟨3721990,3992471⟩,
  ⟨3721940,3992425⟩,
  ⟨3721890,3992379⟩,
  ⟨3721840,3992333⟩,
  ⟨3721790,3992287⟩,
  ⟨3721740,3992242⟩,
  ⟨3721690,3992196⟩,
  ⟨3721641,3992150⟩,
  ⟨3721591,3992104⟩,
  ⟨3721541,3992058⟩,
  ⟨3721491,3992012⟩,
  ⟨3721441,3991966⟩,
  ⟨3721391,3991920⟩,
  ⟨3721342,3991874⟩,
  ⟨3721292,3991828⟩,
  ⟨3721242,3991782⟩,
  ⟨3721192,3991736⟩,
  ⟨3721142,3991690⟩,
  ⟨3721093,3991644⟩,
  ⟨3721043,3991599⟩,
  ⟨3720993,3991553⟩,
  ⟨3720943,3991507⟩,
  ⟨3720894,3991461⟩,
  ⟨3720844,3991415⟩
]

theorem screenB536700Block10304_10336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10304 screenB536700Boundary10336 screenB536700Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10304 screenB536700Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10336_10368 : List CellEndpoint := [
  ⟨3720794,3991369⟩,
  ⟨3720744,3991323⟩,
  ⟨3720694,3991277⟩,
  ⟨3720645,3991231⟩,
  ⟨3720595,3991186⟩,
  ⟨3720545,3991140⟩,
  ⟨3720495,3991094⟩,
  ⟨3720446,3991048⟩,
  ⟨3720396,3991002⟩,
  ⟨3720346,3990956⟩,
  ⟨3720297,3990910⟩,
  ⟨3720247,3990865⟩,
  ⟨3720197,3990819⟩,
  ⟨3720147,3990773⟩,
  ⟨3720098,3990727⟩,
  ⟨3720048,3990681⟩,
  ⟨3719998,3990635⟩,
  ⟨3719949,3990590⟩,
  ⟨3719899,3990544⟩,
  ⟨3719849,3990498⟩,
  ⟨3719799,3990452⟩,
  ⟨3719750,3990406⟩,
  ⟨3719700,3990361⟩,
  ⟨3719650,3990315⟩,
  ⟨3719601,3990269⟩,
  ⟨3719551,3990223⟩,
  ⟨3719501,3990178⟩,
  ⟨3719452,3990132⟩,
  ⟨3719402,3990086⟩,
  ⟨3719352,3990040⟩,
  ⟨3719303,3989994⟩,
  ⟨3719253,3989949⟩
]

theorem screenB536700Block10336_10368 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10336 screenB536700Boundary10368 screenB536700Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10336 screenB536700Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10368_10400 : List CellEndpoint := [
  ⟨3719203,3989903⟩,
  ⟨3719154,3989857⟩,
  ⟨3719104,3989811⟩,
  ⟨3719055,3989766⟩,
  ⟨3719005,3989720⟩,
  ⟨3718955,3989674⟩,
  ⟨3718906,3989628⟩,
  ⟨3718856,3989583⟩,
  ⟨3718806,3989537⟩,
  ⟨3718757,3989491⟩,
  ⟨3718707,3989446⟩,
  ⟨3718658,3989400⟩,
  ⟨3718608,3989354⟩,
  ⟨3718558,3989308⟩,
  ⟨3718509,3989263⟩,
  ⟨3718459,3989217⟩,
  ⟨3718410,3989171⟩,
  ⟨3718360,3989126⟩,
  ⟨3718311,3989080⟩,
  ⟨3718261,3989034⟩,
  ⟨3718211,3988989⟩,
  ⟨3718162,3988943⟩,
  ⟨3718112,3988897⟩,
  ⟨3718063,3988852⟩,
  ⟨3718013,3988806⟩,
  ⟨3717964,3988760⟩,
  ⟨3717914,3988715⟩,
  ⟨3717865,3988669⟩,
  ⟨3717815,3988623⟩,
  ⟨3717766,3988578⟩,
  ⟨3717716,3988532⟩,
  ⟨3717667,3988486⟩
]

theorem screenB536700Block10368_10400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10368 screenB536700Boundary10400 screenB536700Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10368 screenB536700Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10400_10432 : List CellEndpoint := [
  ⟨3717617,3988441⟩,
  ⟨3717568,3988395⟩,
  ⟨3717518,3988350⟩,
  ⟨3717468,3988304⟩,
  ⟨3717419,3988258⟩,
  ⟨3717369,3988213⟩,
  ⟨3717320,3988167⟩,
  ⟨3717271,3988121⟩,
  ⟨3717221,3988076⟩,
  ⟨3717172,3988030⟩,
  ⟨3717122,3987985⟩,
  ⟨3717073,3987939⟩,
  ⟨3717023,3987893⟩,
  ⟨3716974,3987848⟩,
  ⟨3716924,3987802⟩,
  ⟨3716875,3987757⟩,
  ⟨3716825,3987711⟩,
  ⟨3716776,3987666⟩,
  ⟨3716726,3987620⟩,
  ⟨3716677,3987575⟩,
  ⟨3716627,3987529⟩,
  ⟨3716578,3987483⟩,
  ⟨3716529,3987438⟩,
  ⟨3716479,3987392⟩,
  ⟨3716430,3987347⟩,
  ⟨3716380,3987301⟩,
  ⟨3716331,3987256⟩,
  ⟨3716281,3987210⟩,
  ⟨3716232,3987165⟩,
  ⟨3716183,3987119⟩,
  ⟨3716133,3987074⟩,
  ⟨3716084,3987028⟩
]

theorem screenB536700Block10400_10432 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10400 screenB536700Boundary10432 screenB536700Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10400 screenB536700Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10432_10464 : List CellEndpoint := [
  ⟨3716034,3986983⟩,
  ⟨3715985,3986937⟩,
  ⟨3715936,3986892⟩,
  ⟨3715886,3986846⟩,
  ⟨3715837,3986801⟩,
  ⟨3715787,3986755⟩,
  ⟨3715738,3986710⟩,
  ⟨3715689,3986664⟩,
  ⟨3715639,3986619⟩,
  ⟨3715590,3986573⟩,
  ⟨3715541,3986528⟩,
  ⟨3715491,3986482⟩,
  ⟨3715442,3986437⟩,
  ⟨3715393,3986391⟩,
  ⟨3715343,3986346⟩,
  ⟨3715294,3986301⟩,
  ⟨3715245,3986255⟩,
  ⟨3715195,3986210⟩,
  ⟨3715146,3986164⟩,
  ⟨3715097,3986119⟩,
  ⟨3715047,3986073⟩,
  ⟨3714998,3986028⟩,
  ⟨3714949,3985982⟩,
  ⟨3714899,3985937⟩,
  ⟨3714850,3985892⟩,
  ⟨3714801,3985846⟩,
  ⟨3714751,3985801⟩,
  ⟨3714702,3985755⟩,
  ⟨3714653,3985710⟩,
  ⟨3714604,3985665⟩,
  ⟨3714554,3985619⟩,
  ⟨3714505,3985574⟩
]

theorem screenB536700Block10432_10464 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10432 screenB536700Boundary10464 screenB536700Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10432 screenB536700Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10464_10496 : List CellEndpoint := [
  ⟨3714456,3985528⟩,
  ⟨3714406,3985483⟩,
  ⟨3714357,3985438⟩,
  ⟨3714308,3985392⟩,
  ⟨3714259,3985347⟩,
  ⟨3714209,3985302⟩,
  ⟨3714160,3985256⟩,
  ⟨3714111,3985211⟩,
  ⟨3714062,3985166⟩,
  ⟨3714012,3985120⟩,
  ⟨3713963,3985075⟩,
  ⟨3713914,3985030⟩,
  ⟨3713865,3984984⟩,
  ⟨3713815,3984939⟩,
  ⟨3713766,3984894⟩,
  ⟨3713717,3984848⟩,
  ⟨3713668,3984803⟩,
  ⟨3713619,3984758⟩,
  ⟨3713569,3984712⟩,
  ⟨3713520,3984667⟩,
  ⟨3713471,3984622⟩,
  ⟨3713422,3984576⟩,
  ⟨3713373,3984531⟩,
  ⟨3713323,3984486⟩,
  ⟨3713274,3984440⟩,
  ⟨3713225,3984395⟩,
  ⟨3713176,3984350⟩,
  ⟨3713127,3984305⟩,
  ⟨3713077,3984259⟩,
  ⟨3713028,3984214⟩,
  ⟨3712979,3984169⟩,
  ⟨3712930,3984124⟩
]

theorem screenB536700Block10464_10496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10464 screenB536700Boundary10496 screenB536700Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10464 screenB536700Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10496_10528 : List CellEndpoint := [
  ⟨3712881,3984078⟩,
  ⟨3712832,3984033⟩,
  ⟨3712783,3983988⟩,
  ⟨3712733,3983943⟩,
  ⟨3712684,3983897⟩,
  ⟨3712635,3983852⟩,
  ⟨3712586,3983807⟩,
  ⟨3712537,3983762⟩,
  ⟨3712488,3983716⟩,
  ⟨3712439,3983671⟩,
  ⟨3712390,3983626⟩,
  ⟨3712340,3983581⟩,
  ⟨3712291,3983536⟩,
  ⟨3712242,3983490⟩,
  ⟨3712193,3983445⟩,
  ⟨3712144,3983400⟩,
  ⟨3712095,3983355⟩,
  ⟨3712046,3983310⟩,
  ⟨3711997,3983264⟩,
  ⟨3711948,3983219⟩,
  ⟨3711899,3983174⟩,
  ⟨3711850,3983129⟩,
  ⟨3711801,3983084⟩,
  ⟨3711752,3983038⟩,
  ⟨3711702,3982993⟩,
  ⟨3711653,3982948⟩,
  ⟨3711604,3982903⟩,
  ⟨3711555,3982858⟩,
  ⟨3711506,3982813⟩,
  ⟨3711457,3982767⟩,
  ⟨3711408,3982722⟩,
  ⟨3711359,3982677⟩
]

theorem screenB536700Block10496_10528 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10496 screenB536700Boundary10528 screenB536700Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10496 screenB536700Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10528_10560 : List CellEndpoint := [
  ⟨3711310,3982632⟩,
  ⟨3711261,3982587⟩,
  ⟨3711212,3982542⟩,
  ⟨3711163,3982497⟩,
  ⟨3711114,3982452⟩,
  ⟨3711065,3982406⟩,
  ⟨3711016,3982361⟩,
  ⟨3710967,3982316⟩,
  ⟨3710918,3982271⟩,
  ⟨3710869,3982226⟩,
  ⟨3710820,3982181⟩,
  ⟨3710771,3982136⟩,
  ⟨3710722,3982091⟩,
  ⟨3710673,3982046⟩,
  ⟨3710624,3982001⟩,
  ⟨3710575,3981956⟩,
  ⟨3710526,3981910⟩,
  ⟨3710477,3981865⟩,
  ⟨3710428,3981820⟩,
  ⟨3710379,3981775⟩,
  ⟨3710330,3981730⟩,
  ⟨3710281,3981685⟩,
  ⟨3710232,3981640⟩,
  ⟨3710183,3981595⟩,
  ⟨3710134,3981550⟩,
  ⟨3710085,3981505⟩,
  ⟨3710036,3981460⟩,
  ⟨3709988,3981415⟩,
  ⟨3709939,3981370⟩,
  ⟨3709890,3981325⟩,
  ⟨3709841,3981280⟩,
  ⟨3709792,3981235⟩
]

theorem screenB536700Block10528_10560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10528 screenB536700Boundary10560 screenB536700Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10528 screenB536700Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10560_10592 : List CellEndpoint := [
  ⟨3709743,3981190⟩,
  ⟨3709694,3981145⟩,
  ⟨3709645,3981100⟩,
  ⟨3709596,3981055⟩,
  ⟨3709547,3981010⟩,
  ⟨3709498,3980965⟩,
  ⟨3709450,3980920⟩,
  ⟨3709401,3980875⟩,
  ⟨3709352,3980830⟩,
  ⟨3709303,3980785⟩,
  ⟨3709254,3980740⟩,
  ⟨3709205,3980695⟩,
  ⟨3709156,3980650⟩,
  ⟨3709107,3980605⟩,
  ⟨3709059,3980560⟩,
  ⟨3709010,3980515⟩,
  ⟨3708961,3980470⟩,
  ⟨3708912,3980425⟩,
  ⟨3708863,3980380⟩,
  ⟨3708814,3980335⟩,
  ⟨3708765,3980290⟩,
  ⟨3708717,3980245⟩,
  ⟨3708668,3980200⟩,
  ⟨3708619,3980155⟩,
  ⟨3708570,3980111⟩,
  ⟨3708521,3980066⟩,
  ⟨3708472,3980021⟩,
  ⟨3708424,3979976⟩,
  ⟨3708375,3979931⟩,
  ⟨3708326,3979886⟩,
  ⟨3708277,3979841⟩,
  ⟨3708228,3979796⟩
]

theorem screenB536700Block10560_10592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10560 screenB536700Boundary10592 screenB536700Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10560 screenB536700Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10592_10624 : List CellEndpoint := [
  ⟨3708180,3979751⟩,
  ⟨3708131,3979706⟩,
  ⟨3708082,3979662⟩,
  ⟨3708033,3979617⟩,
  ⟨3707984,3979572⟩,
  ⟨3707936,3979527⟩,
  ⟨3707887,3979482⟩,
  ⟨3707838,3979437⟩,
  ⟨3707789,3979392⟩,
  ⟨3707741,3979347⟩,
  ⟨3707692,3979303⟩,
  ⟨3707643,3979258⟩,
  ⟨3707594,3979213⟩,
  ⟨3707546,3979168⟩,
  ⟨3707497,3979123⟩,
  ⟨3707448,3979078⟩,
  ⟨3707399,3979034⟩,
  ⟨3707351,3978989⟩,
  ⟨3707302,3978944⟩,
  ⟨3707253,3978899⟩,
  ⟨3707205,3978854⟩,
  ⟨3707156,3978809⟩,
  ⟨3707107,3978765⟩,
  ⟨3707058,3978720⟩,
  ⟨3707010,3978675⟩,
  ⟨3706961,3978630⟩,
  ⟨3706912,3978585⟩,
  ⟨3706864,3978541⟩,
  ⟨3706815,3978496⟩,
  ⟨3706766,3978451⟩,
  ⟨3706718,3978406⟩,
  ⟨3706669,3978362⟩
]

theorem screenB536700Block10592_10624 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10592 screenB536700Boundary10624 screenB536700Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10592 screenB536700Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10624_10656 : List CellEndpoint := [
  ⟨3706620,3978317⟩,
  ⟨3706572,3978272⟩,
  ⟨3706523,3978227⟩,
  ⟨3706474,3978182⟩,
  ⟨3706426,3978138⟩,
  ⟨3706377,3978093⟩,
  ⟨3706328,3978048⟩,
  ⟨3706280,3978003⟩,
  ⟨3706231,3977959⟩,
  ⟨3706182,3977914⟩,
  ⟨3706134,3977869⟩,
  ⟨3706085,3977825⟩,
  ⟨3706037,3977780⟩,
  ⟨3705988,3977735⟩,
  ⟨3705939,3977690⟩,
  ⟨3705891,3977646⟩,
  ⟨3705842,3977601⟩,
  ⟨3705793,3977556⟩,
  ⟨3705745,3977512⟩,
  ⟨3705696,3977467⟩,
  ⟨3705648,3977422⟩,
  ⟨3705599,3977377⟩,
  ⟨3705550,3977333⟩,
  ⟨3705502,3977288⟩,
  ⟨3705453,3977243⟩,
  ⟨3705405,3977199⟩,
  ⟨3705356,3977154⟩,
  ⟨3705308,3977109⟩,
  ⟨3705259,3977065⟩,
  ⟨3705210,3977020⟩,
  ⟨3705162,3976975⟩,
  ⟨3705113,3976931⟩
]

theorem screenB536700Block10624_10656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10624 screenB536700Boundary10656 screenB536700Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10624 screenB536700Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10656_10688 : List CellEndpoint := [
  ⟨3705065,3976886⟩,
  ⟨3705016,3976841⟩,
  ⟨3704968,3976797⟩,
  ⟨3704919,3976752⟩,
  ⟨3704871,3976708⟩,
  ⟨3704822,3976663⟩,
  ⟨3704774,3976618⟩,
  ⟨3704725,3976574⟩,
  ⟨3704676,3976529⟩,
  ⟨3704628,3976484⟩,
  ⟨3704579,3976440⟩,
  ⟨3704531,3976395⟩,
  ⟨3704482,3976351⟩,
  ⟨3704434,3976306⟩,
  ⟨3704385,3976261⟩,
  ⟨3704337,3976217⟩,
  ⟨3704288,3976172⟩,
  ⟨3704240,3976128⟩,
  ⟨3704191,3976083⟩,
  ⟨3704143,3976038⟩,
  ⟨3704094,3975994⟩,
  ⟨3704046,3975949⟩,
  ⟨3703997,3975905⟩,
  ⟨3703949,3975860⟩,
  ⟨3703900,3975816⟩,
  ⟨3703852,3975771⟩,
  ⟨3703804,3975726⟩,
  ⟨3703755,3975682⟩,
  ⟨3703707,3975637⟩,
  ⟨3703658,3975593⟩,
  ⟨3703610,3975548⟩,
  ⟨3703561,3975504⟩
]

theorem screenB536700Block10656_10688 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10656 screenB536700Boundary10688 screenB536700Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10656 screenB536700Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10688_10720 : List CellEndpoint := [
  ⟨3703513,3975459⟩,
  ⟨3703464,3975415⟩,
  ⟨3703416,3975370⟩,
  ⟨3703367,3975326⟩,
  ⟨3703319,3975281⟩,
  ⟨3703271,3975237⟩,
  ⟨3703222,3975192⟩,
  ⟨3703174,3975148⟩,
  ⟨3703125,3975103⟩,
  ⟨3703077,3975059⟩,
  ⟨3703029,3975014⟩,
  ⟨3702980,3974970⟩,
  ⟨3702932,3974925⟩,
  ⟨3702883,3974881⟩,
  ⟨3702835,3974836⟩,
  ⟨3702787,3974792⟩,
  ⟨3702738,3974747⟩,
  ⟨3702690,3974703⟩,
  ⟨3702641,3974658⟩,
  ⟨3702593,3974614⟩,
  ⟨3702545,3974569⟩,
  ⟨3702496,3974525⟩,
  ⟨3702448,3974480⟩,
  ⟨3702400,3974436⟩,
  ⟨3702351,3974392⟩,
  ⟨3702303,3974347⟩,
  ⟨3702255,3974303⟩,
  ⟨3702206,3974258⟩,
  ⟨3702158,3974214⟩,
  ⟨3702110,3974169⟩,
  ⟨3702061,3974125⟩,
  ⟨3702013,3974081⟩
]

theorem screenB536700Block10688_10720 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10688 screenB536700Boundary10720 screenB536700Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10688 screenB536700Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10720_10752 : List CellEndpoint := [
  ⟨3701965,3974036⟩,
  ⟨3701916,3973992⟩,
  ⟨3701868,3973947⟩,
  ⟨3701820,3973903⟩,
  ⟨3701771,3973859⟩,
  ⟨3701723,3973814⟩,
  ⟨3701675,3973770⟩,
  ⟨3701626,3973725⟩,
  ⟨3701578,3973681⟩,
  ⟨3701530,3973637⟩,
  ⟨3701482,3973592⟩,
  ⟨3701433,3973548⟩,
  ⟨3701385,3973503⟩,
  ⟨3701337,3973459⟩,
  ⟨3701288,3973415⟩,
  ⟨3701240,3973370⟩,
  ⟨3701192,3973326⟩,
  ⟨3701144,3973282⟩,
  ⟨3701095,3973237⟩,
  ⟨3701047,3973193⟩,
  ⟨3700999,3973149⟩,
  ⟨3700951,3973104⟩,
  ⟨3700902,3973060⟩,
  ⟨3700854,3973016⟩,
  ⟨3700806,3972971⟩,
  ⟨3700758,3972927⟩,
  ⟨3700709,3972883⟩,
  ⟨3700661,3972838⟩,
  ⟨3700613,3972794⟩,
  ⟨3700565,3972750⟩,
  ⟨3700517,3972705⟩,
  ⟨3700468,3972661⟩
]

theorem screenB536700Block10720_10752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10720 screenB536700Boundary10752 screenB536700Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10720 screenB536700Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10752_10784 : List CellEndpoint := [
  ⟨3700420,3972617⟩,
  ⟨3700372,3972573⟩,
  ⟨3700324,3972528⟩,
  ⟨3700276,3972484⟩,
  ⟨3700227,3972440⟩,
  ⟨3700179,3972395⟩,
  ⟨3700131,3972351⟩,
  ⟨3700083,3972307⟩,
  ⟨3700035,3972263⟩,
  ⟨3699987,3972218⟩,
  ⟨3699938,3972174⟩,
  ⟨3699890,3972130⟩,
  ⟨3699842,3972086⟩,
  ⟨3699794,3972041⟩,
  ⟨3699746,3971997⟩,
  ⟨3699698,3971953⟩,
  ⟨3699649,3971909⟩,
  ⟨3699601,3971864⟩,
  ⟨3699553,3971820⟩,
  ⟨3699505,3971776⟩,
  ⟨3699457,3971732⟩,
  ⟨3699409,3971687⟩,
  ⟨3699361,3971643⟩,
  ⟨3699313,3971599⟩,
  ⟨3699264,3971555⟩,
  ⟨3699216,3971511⟩,
  ⟨3699168,3971466⟩,
  ⟨3699120,3971422⟩,
  ⟨3699072,3971378⟩,
  ⟨3699024,3971334⟩,
  ⟨3698976,3971290⟩,
  ⟨3698928,3971246⟩
]

theorem screenB536700Block10752_10784 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10752 screenB536700Boundary10784 screenB536700Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10752 screenB536700Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10784_10816 : List CellEndpoint := [
  ⟨3698880,3971201⟩,
  ⟨3698832,3971157⟩,
  ⟨3698783,3971113⟩,
  ⟨3698735,3971069⟩,
  ⟨3698687,3971025⟩,
  ⟨3698639,3970980⟩,
  ⟨3698591,3970936⟩,
  ⟨3698543,3970892⟩,
  ⟨3698495,3970848⟩,
  ⟨3698447,3970804⟩,
  ⟨3698399,3970760⟩,
  ⟨3698351,3970716⟩,
  ⟨3698303,3970671⟩,
  ⟨3698255,3970627⟩,
  ⟨3698207,3970583⟩,
  ⟨3698159,3970539⟩,
  ⟨3698111,3970495⟩,
  ⟨3698063,3970451⟩,
  ⟨3698015,3970407⟩,
  ⟨3697967,3970363⟩,
  ⟨3697919,3970319⟩,
  ⟨3697871,3970274⟩,
  ⟨3697823,3970230⟩,
  ⟨3697775,3970186⟩,
  ⟨3697727,3970142⟩,
  ⟨3697678,3970098⟩,
  ⟨3697630,3970054⟩,
  ⟨3697582,3970010⟩,
  ⟨3697534,3969966⟩,
  ⟨3697486,3969922⟩,
  ⟨3697438,3969878⟩,
  ⟨3697391,3969834⟩
]

theorem screenB536700Block10784_10816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10784 screenB536700Boundary10816 screenB536700Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10784 screenB536700Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10816_10848 : List CellEndpoint := [
  ⟨3697343,3969790⟩,
  ⟨3697295,3969745⟩,
  ⟨3697247,3969701⟩,
  ⟨3697199,3969657⟩,
  ⟨3697151,3969613⟩,
  ⟨3697103,3969569⟩,
  ⟨3697055,3969525⟩,
  ⟨3697007,3969481⟩,
  ⟨3696959,3969437⟩,
  ⟨3696911,3969393⟩,
  ⟨3696863,3969349⟩,
  ⟨3696815,3969305⟩,
  ⟨3696767,3969261⟩,
  ⟨3696719,3969217⟩,
  ⟨3696671,3969173⟩,
  ⟨3696623,3969129⟩,
  ⟨3696575,3969085⟩,
  ⟨3696527,3969041⟩,
  ⟨3696479,3968997⟩,
  ⟨3696432,3968953⟩,
  ⟨3696384,3968909⟩,
  ⟨3696336,3968865⟩,
  ⟨3696288,3968821⟩,
  ⟨3696240,3968777⟩,
  ⟨3696192,3968733⟩,
  ⟨3696144,3968689⟩,
  ⟨3696096,3968645⟩,
  ⟨3696048,3968601⟩,
  ⟨3696000,3968557⟩,
  ⟨3695953,3968513⟩,
  ⟨3695905,3968469⟩,
  ⟨3695857,3968425⟩
]

theorem screenB536700Block10816_10848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10816 screenB536700Boundary10848 screenB536700Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10816 screenB536700Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10848_10880 : List CellEndpoint := [
  ⟨3695809,3968381⟩,
  ⟨3695761,3968338⟩,
  ⟨3695713,3968294⟩,
  ⟨3695665,3968250⟩,
  ⟨3695618,3968206⟩,
  ⟨3695570,3968162⟩,
  ⟨3695522,3968118⟩,
  ⟨3695474,3968074⟩,
  ⟨3695426,3968030⟩,
  ⟨3695378,3967986⟩,
  ⟨3695331,3967942⟩,
  ⟨3695283,3967898⟩,
  ⟨3695235,3967854⟩,
  ⟨3695187,3967811⟩,
  ⟨3695139,3967767⟩,
  ⟨3695091,3967723⟩,
  ⟨3695044,3967679⟩,
  ⟨3694996,3967635⟩,
  ⟨3694948,3967591⟩,
  ⟨3694900,3967547⟩,
  ⟨3694852,3967503⟩,
  ⟨3694805,3967459⟩,
  ⟨3694757,3967416⟩,
  ⟨3694709,3967372⟩,
  ⟨3694661,3967328⟩,
  ⟨3694614,3967284⟩,
  ⟨3694566,3967240⟩,
  ⟨3694518,3967196⟩,
  ⟨3694470,3967152⟩,
  ⟨3694422,3967109⟩,
  ⟨3694375,3967065⟩,
  ⟨3694327,3967021⟩
]

theorem screenB536700Block10848_10880 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10848 screenB536700Boundary10880 screenB536700Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10848 screenB536700Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10880_10912 : List CellEndpoint := [
  ⟨3694279,3966977⟩,
  ⟨3694231,3966933⟩,
  ⟨3694184,3966889⟩,
  ⟨3694136,3966846⟩,
  ⟨3694088,3966802⟩,
  ⟨3694041,3966758⟩,
  ⟨3693993,3966714⟩,
  ⟨3693945,3966670⟩,
  ⟨3693897,3966627⟩,
  ⟨3693850,3966583⟩,
  ⟨3693802,3966539⟩,
  ⟨3693754,3966495⟩,
  ⟨3693707,3966451⟩,
  ⟨3693659,3966408⟩,
  ⟨3693611,3966364⟩,
  ⟨3693563,3966320⟩,
  ⟨3693516,3966276⟩,
  ⟨3693468,3966233⟩,
  ⟨3693420,3966189⟩,
  ⟨3693373,3966145⟩,
  ⟨3693325,3966101⟩,
  ⟨3693277,3966058⟩,
  ⟨3693230,3966014⟩,
  ⟨3693182,3965970⟩,
  ⟨3693134,3965926⟩,
  ⟨3693087,3965883⟩,
  ⟨3693039,3965839⟩,
  ⟨3692991,3965795⟩,
  ⟨3692944,3965751⟩,
  ⟨3692896,3965708⟩,
  ⟨3692848,3965664⟩,
  ⟨3692801,3965620⟩
]

theorem screenB536700Block10880_10912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10880 screenB536700Boundary10912 screenB536700Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10880 screenB536700Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10912_10944 : List CellEndpoint := [
  ⟨3692753,3965576⟩,
  ⟨3692706,3965533⟩,
  ⟨3692658,3965489⟩,
  ⟨3692610,3965445⟩,
  ⟨3692563,3965402⟩,
  ⟨3692515,3965358⟩,
  ⟨3692467,3965314⟩,
  ⟨3692420,3965271⟩,
  ⟨3692372,3965227⟩,
  ⟨3692325,3965183⟩,
  ⟨3692277,3965139⟩,
  ⟨3692229,3965096⟩,
  ⟨3692182,3965052⟩,
  ⟨3692134,3965008⟩,
  ⟨3692087,3964965⟩,
  ⟨3692039,3964921⟩,
  ⟨3691991,3964877⟩,
  ⟨3691944,3964834⟩,
  ⟨3691896,3964790⟩,
  ⟨3691849,3964747⟩,
  ⟨3691801,3964703⟩,
  ⟨3691754,3964659⟩,
  ⟨3691706,3964616⟩,
  ⟨3691659,3964572⟩,
  ⟨3691611,3964528⟩,
  ⟨3691563,3964485⟩,
  ⟨3691516,3964441⟩,
  ⟨3691468,3964397⟩,
  ⟨3691421,3964354⟩,
  ⟨3691373,3964310⟩,
  ⟨3691326,3964267⟩,
  ⟨3691278,3964223⟩
]

theorem screenB536700Block10912_10944 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10912 screenB536700Boundary10944 screenB536700Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10912 screenB536700Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10944_10976 : List CellEndpoint := [
  ⟨3691231,3964179⟩,
  ⟨3691183,3964136⟩,
  ⟨3691136,3964092⟩,
  ⟨3691088,3964049⟩,
  ⟨3691041,3964005⟩,
  ⟨3690993,3963961⟩,
  ⟨3690946,3963918⟩,
  ⟨3690898,3963874⟩,
  ⟨3690851,3963831⟩,
  ⟨3690803,3963787⟩,
  ⟨3690756,3963744⟩,
  ⟨3690708,3963700⟩,
  ⟨3690661,3963656⟩,
  ⟨3690613,3963613⟩,
  ⟨3690566,3963569⟩,
  ⟨3690518,3963526⟩,
  ⟨3690471,3963482⟩,
  ⟨3690423,3963439⟩,
  ⟨3690376,3963395⟩,
  ⟨3690328,3963352⟩,
  ⟨3690281,3963308⟩,
  ⟨3690233,3963265⟩,
  ⟨3690186,3963221⟩,
  ⟨3690138,3963178⟩,
  ⟨3690091,3963134⟩,
  ⟨3690044,3963091⟩,
  ⟨3689996,3963047⟩,
  ⟨3689949,3963004⟩,
  ⟨3689901,3962960⟩,
  ⟨3689854,3962917⟩,
  ⟨3689806,3962873⟩,
  ⟨3689759,3962830⟩
]

theorem screenB536700Block10944_10976 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10944 screenB536700Boundary10976 screenB536700Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10944 screenB536700Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10976_11008 : List CellEndpoint := [
  ⟨3689712,3962786⟩,
  ⟨3689664,3962743⟩,
  ⟨3689617,3962699⟩,
  ⟨3689569,3962656⟩,
  ⟨3689522,3962612⟩,
  ⟨3689475,3962569⟩,
  ⟨3689427,3962525⟩,
  ⟨3689380,3962482⟩,
  ⟨3689332,3962438⟩,
  ⟨3689285,3962395⟩,
  ⟨3689238,3962351⟩,
  ⟨3689190,3962308⟩,
  ⟨3689143,3962264⟩,
  ⟨3689095,3962221⟩,
  ⟨3689048,3962178⟩,
  ⟨3689001,3962134⟩,
  ⟨3688953,3962091⟩,
  ⟨3688906,3962047⟩,
  ⟨3688859,3962004⟩,
  ⟨3688811,3961960⟩,
  ⟨3688764,3961917⟩,
  ⟨3688717,3961874⟩,
  ⟨3688669,3961830⟩,
  ⟨3688622,3961787⟩,
  ⟨3688575,3961743⟩,
  ⟨3688527,3961700⟩,
  ⟨3688480,3961657⟩,
  ⟨3688433,3961613⟩,
  ⟨3688385,3961570⟩,
  ⟨3688338,3961526⟩,
  ⟨3688291,3961483⟩,
  ⟨3688243,3961440⟩
]

theorem screenB536700Block10976_11008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10976 screenB536700Boundary11008 screenB536700Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 10976 screenB536700Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11008_11040 : List CellEndpoint := [
  ⟨3688196,3961396⟩,
  ⟨3688149,3961353⟩,
  ⟨3688102,3961310⟩,
  ⟨3688054,3961266⟩,
  ⟨3688007,3961223⟩,
  ⟨3687960,3961179⟩,
  ⟨3687912,3961136⟩,
  ⟨3687865,3961093⟩,
  ⟨3687818,3961049⟩,
  ⟨3687771,3961006⟩,
  ⟨3687723,3960963⟩,
  ⟨3687676,3960919⟩,
  ⟨3687629,3960876⟩,
  ⟨3687582,3960833⟩,
  ⟨3687534,3960789⟩,
  ⟨3687487,3960746⟩,
  ⟨3687440,3960703⟩,
  ⟨3687393,3960659⟩,
  ⟨3687345,3960616⟩,
  ⟨3687298,3960573⟩,
  ⟨3687251,3960529⟩,
  ⟨3687204,3960486⟩,
  ⟨3687156,3960443⟩,
  ⟨3687109,3960400⟩,
  ⟨3687062,3960356⟩,
  ⟨3687015,3960313⟩,
  ⟨3686967,3960270⟩,
  ⟨3686920,3960226⟩,
  ⟨3686873,3960183⟩,
  ⟨3686826,3960140⟩,
  ⟨3686779,3960097⟩,
  ⟨3686731,3960053⟩
]

theorem screenB536700Block11008_11040 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11008 screenB536700Boundary11040 screenB536700Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11008 screenB536700Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11040_11072 : List CellEndpoint := [
  ⟨3686684,3960010⟩,
  ⟨3686637,3959967⟩,
  ⟨3686590,3959924⟩,
  ⟨3686543,3959880⟩,
  ⟨3686495,3959837⟩,
  ⟨3686448,3959794⟩,
  ⟨3686401,3959751⟩,
  ⟨3686354,3959707⟩,
  ⟨3686307,3959664⟩,
  ⟨3686260,3959621⟩,
  ⟨3686212,3959578⟩,
  ⟨3686165,3959534⟩,
  ⟨3686118,3959491⟩,
  ⟨3686071,3959448⟩,
  ⟨3686024,3959405⟩,
  ⟨3685977,3959362⟩,
  ⟨3685930,3959318⟩,
  ⟨3685882,3959275⟩,
  ⟨3685835,3959232⟩,
  ⟨3685788,3959189⟩,
  ⟨3685741,3959146⟩,
  ⟨3685694,3959102⟩,
  ⟨3685647,3959059⟩,
  ⟨3685600,3959016⟩,
  ⟨3685553,3958973⟩,
  ⟨3685505,3958930⟩,
  ⟨3685458,3958886⟩,
  ⟨3685411,3958843⟩,
  ⟨3685364,3958800⟩,
  ⟨3685317,3958757⟩,
  ⟨3685270,3958714⟩,
  ⟨3685223,3958671⟩
]

theorem screenB536700Block11040_11072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11040 screenB536700Boundary11072 screenB536700Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11040 screenB536700Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11072_11104 : List CellEndpoint := [
  ⟨3685176,3958627⟩,
  ⟨3685129,3958584⟩,
  ⟨3685082,3958541⟩,
  ⟨3685035,3958498⟩,
  ⟨3684988,3958455⟩,
  ⟨3684940,3958412⟩,
  ⟨3684893,3958369⟩,
  ⟨3684846,3958326⟩,
  ⟨3684799,3958282⟩,
  ⟨3684752,3958239⟩,
  ⟨3684705,3958196⟩,
  ⟨3684658,3958153⟩,
  ⟨3684611,3958110⟩,
  ⟨3684564,3958067⟩,
  ⟨3684517,3958024⟩,
  ⟨3684470,3957981⟩,
  ⟨3684423,3957938⟩,
  ⟨3684376,3957894⟩,
  ⟨3684329,3957851⟩,
  ⟨3684282,3957808⟩,
  ⟨3684235,3957765⟩,
  ⟨3684188,3957722⟩,
  ⟨3684141,3957679⟩,
  ⟨3684094,3957636⟩,
  ⟨3684047,3957593⟩,
  ⟨3684000,3957550⟩,
  ⟨3683953,3957507⟩,
  ⟨3683906,3957464⟩,
  ⟨3683859,3957421⟩,
  ⟨3683812,3957378⟩,
  ⟨3683765,3957335⟩,
  ⟨3683718,3957291⟩
]

theorem screenB536700Block11072_11104 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11072 screenB536700Boundary11104 screenB536700Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11072 screenB536700Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11104_11136 : List CellEndpoint := [
  ⟨3683671,3957248⟩,
  ⟨3683624,3957205⟩,
  ⟨3683577,3957162⟩,
  ⟨3683530,3957119⟩,
  ⟨3683483,3957076⟩,
  ⟨3683436,3957033⟩,
  ⟨3683389,3956990⟩,
  ⟨3683342,3956947⟩,
  ⟨3683295,3956904⟩,
  ⟨3683248,3956861⟩,
  ⟨3683201,3956818⟩,
  ⟨3683154,3956775⟩,
  ⟨3683107,3956732⟩,
  ⟨3683061,3956689⟩,
  ⟨3683014,3956646⟩,
  ⟨3682967,3956603⟩,
  ⟨3682920,3956560⟩,
  ⟨3682873,3956517⟩,
  ⟨3682826,3956474⟩,
  ⟨3682779,3956431⟩,
  ⟨3682732,3956388⟩,
  ⟨3682685,3956345⟩,
  ⟨3682638,3956302⟩,
  ⟨3682591,3956259⟩,
  ⟨3682545,3956216⟩,
  ⟨3682498,3956174⟩,
  ⟨3682451,3956131⟩,
  ⟨3682404,3956088⟩,
  ⟨3682357,3956045⟩,
  ⟨3682310,3956002⟩,
  ⟨3682263,3955959⟩,
  ⟨3682216,3955916⟩
]

theorem screenB536700Block11104_11136 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11104 screenB536700Boundary11136 screenB536700Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11104 screenB536700Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11136_11168 : List CellEndpoint := [
  ⟨3682170,3955873⟩,
  ⟨3682123,3955830⟩,
  ⟨3682076,3955787⟩,
  ⟨3682029,3955744⟩,
  ⟨3681982,3955701⟩,
  ⟨3681935,3955658⟩,
  ⟨3681888,3955615⟩,
  ⟨3681842,3955573⟩,
  ⟨3681795,3955530⟩,
  ⟨3681748,3955487⟩,
  ⟨3681701,3955444⟩,
  ⟨3681654,3955401⟩,
  ⟨3681607,3955358⟩,
  ⟨3681561,3955315⟩,
  ⟨3681514,3955272⟩,
  ⟨3681467,3955229⟩,
  ⟨3681420,3955187⟩,
  ⟨3681373,3955144⟩,
  ⟨3681326,3955101⟩,
  ⟨3681280,3955058⟩,
  ⟨3681233,3955015⟩,
  ⟨3681186,3954972⟩,
  ⟨3681139,3954929⟩,
  ⟨3681092,3954886⟩,
  ⟨3681046,3954844⟩,
  ⟨3680999,3954801⟩,
  ⟨3680952,3954758⟩,
  ⟨3680905,3954715⟩,
  ⟨3680858,3954672⟩,
  ⟨3680812,3954629⟩,
  ⟨3680765,3954587⟩,
  ⟨3680718,3954544⟩
]

theorem screenB536700Block11136_11168 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11136 screenB536700Boundary11168 screenB536700Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11136 screenB536700Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11168_11200 : List CellEndpoint := [
  ⟨3680671,3954501⟩,
  ⟨3680625,3954458⟩,
  ⟨3680578,3954415⟩,
  ⟨3680531,3954373⟩,
  ⟨3680484,3954330⟩,
  ⟨3680438,3954287⟩,
  ⟨3680391,3954244⟩,
  ⟨3680344,3954201⟩,
  ⟨3680297,3954159⟩,
  ⟨3680251,3954116⟩,
  ⟨3680204,3954073⟩,
  ⟨3680157,3954030⟩,
  ⟨3680111,3953987⟩,
  ⟨3680064,3953945⟩,
  ⟨3680017,3953902⟩,
  ⟨3679970,3953859⟩,
  ⟨3679924,3953816⟩,
  ⟨3679877,3953774⟩,
  ⟨3679830,3953731⟩,
  ⟨3679784,3953688⟩,
  ⟨3679737,3953645⟩,
  ⟨3679690,3953602⟩,
  ⟨3679643,3953560⟩,
  ⟨3679597,3953517⟩,
  ⟨3679550,3953474⟩,
  ⟨3679503,3953432⟩,
  ⟨3679457,3953389⟩,
  ⟨3679410,3953346⟩,
  ⟨3679363,3953303⟩,
  ⟨3679317,3953261⟩,
  ⟨3679270,3953218⟩,
  ⟨3679223,3953175⟩
]

theorem screenB536700Block11168_11200 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11168 screenB536700Boundary11200 screenB536700Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11168 screenB536700Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11200_11232 : List CellEndpoint := [
  ⟨3679177,3953132⟩,
  ⟨3679130,3953090⟩,
  ⟨3679084,3953047⟩,
  ⟨3679037,3953004⟩,
  ⟨3678990,3952962⟩,
  ⟨3678944,3952919⟩,
  ⟨3678897,3952876⟩,
  ⟨3678850,3952834⟩,
  ⟨3678804,3952791⟩,
  ⟨3678757,3952748⟩,
  ⟨3678710,3952706⟩,
  ⟨3678664,3952663⟩,
  ⟨3678617,3952620⟩,
  ⟨3678571,3952578⟩,
  ⟨3678524,3952535⟩,
  ⟨3678477,3952492⟩,
  ⟨3678431,3952450⟩,
  ⟨3678384,3952407⟩,
  ⟨3678338,3952364⟩,
  ⟨3678291,3952322⟩,
  ⟨3678244,3952279⟩,
  ⟨3678198,3952236⟩,
  ⟨3678151,3952194⟩,
  ⟨3678105,3952151⟩,
  ⟨3678058,3952108⟩,
  ⟨3678012,3952066⟩,
  ⟨3677965,3952023⟩,
  ⟨3677918,3951981⟩,
  ⟨3677872,3951938⟩,
  ⟨3677825,3951895⟩,
  ⟨3677779,3951853⟩,
  ⟨3677732,3951810⟩
]

theorem screenB536700Block11200_11232 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11200 screenB536700Boundary11232 screenB536700Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11200 screenB536700Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows11232_11264 : List CellEndpoint := [
  ⟨3677686,3951767⟩,
  ⟨3677639,3951725⟩,
  ⟨3677593,3951682⟩,
  ⟨3677546,3951640⟩,
  ⟨3677500,3951597⟩,
  ⟨3677453,3951554⟩,
  ⟨3677406,3951512⟩,
  ⟨3677360,3951469⟩,
  ⟨3677313,3951427⟩,
  ⟨3677267,3951384⟩,
  ⟨3677220,3951342⟩,
  ⟨3677174,3951299⟩,
  ⟨3677127,3951256⟩,
  ⟨3677081,3951214⟩,
  ⟨3677034,3951171⟩,
  ⟨3676988,3951129⟩,
  ⟨3676941,3951086⟩,
  ⟨3676895,3951044⟩,
  ⟨3676848,3951001⟩,
  ⟨3676802,3950959⟩,
  ⟨3676756,3950916⟩,
  ⟨3676709,3950874⟩,
  ⟨3676663,3950831⟩,
  ⟨3676616,3950788⟩,
  ⟨3676570,3950746⟩,
  ⟨3676523,3950703⟩,
  ⟨3676477,3950661⟩,
  ⟨3676430,3950618⟩,
  ⟨3676384,3950576⟩,
  ⟨3676337,3950533⟩,
  ⟨3676291,3950491⟩,
  ⟨3676244,3950448⟩
]

theorem screenB536700Block11232_11264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11232 screenB536700Boundary11264 screenB536700Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 11232 screenB536700Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows10240_10304 : List CellEndpoint := screenB536700Rows10240_10272++screenB536700Rows10272_10304
theorem screenB536700Block10240_10304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10240 screenB536700Boundary10304 screenB536700Rows10240_10304 :=
  screenB536700Block10240_10272.append screenB536700Block10272_10304

def screenB536700Rows10304_10368 : List CellEndpoint := screenB536700Rows10304_10336++screenB536700Rows10336_10368
theorem screenB536700Block10304_10368 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10304 screenB536700Boundary10368 screenB536700Rows10304_10368 :=
  screenB536700Block10304_10336.append screenB536700Block10336_10368

def screenB536700Rows10240_10368 : List CellEndpoint := screenB536700Rows10240_10304++screenB536700Rows10304_10368
theorem screenB536700Block10240_10368 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10240 screenB536700Boundary10368 screenB536700Rows10240_10368 :=
  screenB536700Block10240_10304.append screenB536700Block10304_10368

def screenB536700Rows10368_10432 : List CellEndpoint := screenB536700Rows10368_10400++screenB536700Rows10400_10432
theorem screenB536700Block10368_10432 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10368 screenB536700Boundary10432 screenB536700Rows10368_10432 :=
  screenB536700Block10368_10400.append screenB536700Block10400_10432

def screenB536700Rows10432_10496 : List CellEndpoint := screenB536700Rows10432_10464++screenB536700Rows10464_10496
theorem screenB536700Block10432_10496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10432 screenB536700Boundary10496 screenB536700Rows10432_10496 :=
  screenB536700Block10432_10464.append screenB536700Block10464_10496

def screenB536700Rows10368_10496 : List CellEndpoint := screenB536700Rows10368_10432++screenB536700Rows10432_10496
theorem screenB536700Block10368_10496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10368 screenB536700Boundary10496 screenB536700Rows10368_10496 :=
  screenB536700Block10368_10432.append screenB536700Block10432_10496

def screenB536700Rows10240_10496 : List CellEndpoint := screenB536700Rows10240_10368++screenB536700Rows10368_10496
theorem screenB536700Block10240_10496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10240 screenB536700Boundary10496 screenB536700Rows10240_10496 :=
  screenB536700Block10240_10368.append screenB536700Block10368_10496

def screenB536700Rows10496_10560 : List CellEndpoint := screenB536700Rows10496_10528++screenB536700Rows10528_10560
theorem screenB536700Block10496_10560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10496 screenB536700Boundary10560 screenB536700Rows10496_10560 :=
  screenB536700Block10496_10528.append screenB536700Block10528_10560

def screenB536700Rows10560_10624 : List CellEndpoint := screenB536700Rows10560_10592++screenB536700Rows10592_10624
theorem screenB536700Block10560_10624 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10560 screenB536700Boundary10624 screenB536700Rows10560_10624 :=
  screenB536700Block10560_10592.append screenB536700Block10592_10624

def screenB536700Rows10496_10624 : List CellEndpoint := screenB536700Rows10496_10560++screenB536700Rows10560_10624
theorem screenB536700Block10496_10624 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10496 screenB536700Boundary10624 screenB536700Rows10496_10624 :=
  screenB536700Block10496_10560.append screenB536700Block10560_10624

def screenB536700Rows10624_10688 : List CellEndpoint := screenB536700Rows10624_10656++screenB536700Rows10656_10688
theorem screenB536700Block10624_10688 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10624 screenB536700Boundary10688 screenB536700Rows10624_10688 :=
  screenB536700Block10624_10656.append screenB536700Block10656_10688

def screenB536700Rows10688_10752 : List CellEndpoint := screenB536700Rows10688_10720++screenB536700Rows10720_10752
theorem screenB536700Block10688_10752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10688 screenB536700Boundary10752 screenB536700Rows10688_10752 :=
  screenB536700Block10688_10720.append screenB536700Block10720_10752

def screenB536700Rows10624_10752 : List CellEndpoint := screenB536700Rows10624_10688++screenB536700Rows10688_10752
theorem screenB536700Block10624_10752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10624 screenB536700Boundary10752 screenB536700Rows10624_10752 :=
  screenB536700Block10624_10688.append screenB536700Block10688_10752

def screenB536700Rows10496_10752 : List CellEndpoint := screenB536700Rows10496_10624++screenB536700Rows10624_10752
theorem screenB536700Block10496_10752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10496 screenB536700Boundary10752 screenB536700Rows10496_10752 :=
  screenB536700Block10496_10624.append screenB536700Block10624_10752

def screenB536700Rows10240_10752 : List CellEndpoint := screenB536700Rows10240_10496++screenB536700Rows10496_10752
theorem screenB536700Block10240_10752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10240 screenB536700Boundary10752 screenB536700Rows10240_10752 :=
  screenB536700Block10240_10496.append screenB536700Block10496_10752

def screenB536700Rows10752_10816 : List CellEndpoint := screenB536700Rows10752_10784++screenB536700Rows10784_10816
theorem screenB536700Block10752_10816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10752 screenB536700Boundary10816 screenB536700Rows10752_10816 :=
  screenB536700Block10752_10784.append screenB536700Block10784_10816

def screenB536700Rows10816_10880 : List CellEndpoint := screenB536700Rows10816_10848++screenB536700Rows10848_10880
theorem screenB536700Block10816_10880 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10816 screenB536700Boundary10880 screenB536700Rows10816_10880 :=
  screenB536700Block10816_10848.append screenB536700Block10848_10880

def screenB536700Rows10752_10880 : List CellEndpoint := screenB536700Rows10752_10816++screenB536700Rows10816_10880
theorem screenB536700Block10752_10880 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10752 screenB536700Boundary10880 screenB536700Rows10752_10880 :=
  screenB536700Block10752_10816.append screenB536700Block10816_10880

def screenB536700Rows10880_10944 : List CellEndpoint := screenB536700Rows10880_10912++screenB536700Rows10912_10944
theorem screenB536700Block10880_10944 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10880 screenB536700Boundary10944 screenB536700Rows10880_10944 :=
  screenB536700Block10880_10912.append screenB536700Block10912_10944

def screenB536700Rows10944_11008 : List CellEndpoint := screenB536700Rows10944_10976++screenB536700Rows10976_11008
theorem screenB536700Block10944_11008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10944 screenB536700Boundary11008 screenB536700Rows10944_11008 :=
  screenB536700Block10944_10976.append screenB536700Block10976_11008

def screenB536700Rows10880_11008 : List CellEndpoint := screenB536700Rows10880_10944++screenB536700Rows10944_11008
theorem screenB536700Block10880_11008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10880 screenB536700Boundary11008 screenB536700Rows10880_11008 :=
  screenB536700Block10880_10944.append screenB536700Block10944_11008

def screenB536700Rows10752_11008 : List CellEndpoint := screenB536700Rows10752_10880++screenB536700Rows10880_11008
theorem screenB536700Block10752_11008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10752 screenB536700Boundary11008 screenB536700Rows10752_11008 :=
  screenB536700Block10752_10880.append screenB536700Block10880_11008

def screenB536700Rows11008_11072 : List CellEndpoint := screenB536700Rows11008_11040++screenB536700Rows11040_11072
theorem screenB536700Block11008_11072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11008 screenB536700Boundary11072 screenB536700Rows11008_11072 :=
  screenB536700Block11008_11040.append screenB536700Block11040_11072

def screenB536700Rows11072_11136 : List CellEndpoint := screenB536700Rows11072_11104++screenB536700Rows11104_11136
theorem screenB536700Block11072_11136 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11072 screenB536700Boundary11136 screenB536700Rows11072_11136 :=
  screenB536700Block11072_11104.append screenB536700Block11104_11136

def screenB536700Rows11008_11136 : List CellEndpoint := screenB536700Rows11008_11072++screenB536700Rows11072_11136
theorem screenB536700Block11008_11136 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11008 screenB536700Boundary11136 screenB536700Rows11008_11136 :=
  screenB536700Block11008_11072.append screenB536700Block11072_11136

def screenB536700Rows11136_11200 : List CellEndpoint := screenB536700Rows11136_11168++screenB536700Rows11168_11200
theorem screenB536700Block11136_11200 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11136 screenB536700Boundary11200 screenB536700Rows11136_11200 :=
  screenB536700Block11136_11168.append screenB536700Block11168_11200

def screenB536700Rows11200_11264 : List CellEndpoint := screenB536700Rows11200_11232++screenB536700Rows11232_11264
theorem screenB536700Block11200_11264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11200 screenB536700Boundary11264 screenB536700Rows11200_11264 :=
  screenB536700Block11200_11232.append screenB536700Block11232_11264

def screenB536700Rows11136_11264 : List CellEndpoint := screenB536700Rows11136_11200++screenB536700Rows11200_11264
theorem screenB536700Block11136_11264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11136 screenB536700Boundary11264 screenB536700Rows11136_11264 :=
  screenB536700Block11136_11200.append screenB536700Block11200_11264

def screenB536700Rows11008_11264 : List CellEndpoint := screenB536700Rows11008_11136++screenB536700Rows11136_11264
theorem screenB536700Block11008_11264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary11008 screenB536700Boundary11264 screenB536700Rows11008_11264 :=
  screenB536700Block11008_11136.append screenB536700Block11136_11264

def screenB536700Rows10752_11264 : List CellEndpoint := screenB536700Rows10752_11008++screenB536700Rows11008_11264
theorem screenB536700Block10752_11264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10752 screenB536700Boundary11264 screenB536700Rows10752_11264 :=
  screenB536700Block10752_11008.append screenB536700Block11008_11264

def screenB536700Rows10240_11264 : List CellEndpoint := screenB536700Rows10240_10752++screenB536700Rows10752_11264
theorem screenB536700Block10240_11264 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10240 screenB536700Boundary11264 screenB536700Rows10240_11264 :=
  screenB536700Block10240_10752.append screenB536700Block10752_11264

end V8.RealModel.ScreenGrid
