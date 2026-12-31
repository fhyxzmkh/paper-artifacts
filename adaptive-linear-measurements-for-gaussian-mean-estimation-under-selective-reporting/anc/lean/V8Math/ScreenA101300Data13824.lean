import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows13824_13856 : List CellEndpoint := [
  ⟨3068531,3394382⟩,
  ⟨3068485,3394343⟩,
  ⟨3068440,3394303⟩,
  ⟨3068394,3394263⟩,
  ⟨3068348,3394224⟩,
  ⟨3068302,3394184⟩,
  ⟨3068256,3394145⟩,
  ⟨3068210,3394105⟩,
  ⟨3068165,3394065⟩,
  ⟨3068119,3394026⟩,
  ⟨3068073,3393986⟩,
  ⟨3068027,3393947⟩,
  ⟨3067982,3393907⟩,
  ⟨3067936,3393868⟩,
  ⟨3067890,3393828⟩,
  ⟨3067844,3393788⟩,
  ⟨3067798,3393749⟩,
  ⟨3067753,3393709⟩,
  ⟨3067707,3393670⟩,
  ⟨3067661,3393630⟩,
  ⟨3067615,3393590⟩,
  ⟨3067569,3393551⟩,
  ⟨3067524,3393511⟩,
  ⟨3067478,3393472⟩,
  ⟨3067432,3393432⟩,
  ⟨3067386,3393393⟩,
  ⟨3067341,3393353⟩,
  ⟨3067295,3393314⟩,
  ⟨3067249,3393274⟩,
  ⟨3067203,3393234⟩,
  ⟨3067158,3393195⟩,
  ⟨3067112,3393155⟩
]

theorem screenA101300Block13824_13856 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13824 screenA101300Boundary13856 screenA101300Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13824 screenA101300Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13856_13888 : List CellEndpoint := [
  ⟨3067066,3393116⟩,
  ⟨3067020,3393076⟩,
  ⟨3066975,3393037⟩,
  ⟨3066929,3392997⟩,
  ⟨3066883,3392958⟩,
  ⟨3066837,3392918⟩,
  ⟨3066792,3392879⟩,
  ⟨3066746,3392839⟩,
  ⟨3066700,3392800⟩,
  ⟨3066654,3392760⟩,
  ⟨3066609,3392721⟩,
  ⟨3066563,3392681⟩,
  ⟨3066517,3392642⟩,
  ⟨3066472,3392602⟩,
  ⟨3066426,3392563⟩,
  ⟨3066380,3392523⟩,
  ⟨3066334,3392484⟩,
  ⟨3066289,3392444⟩,
  ⟨3066243,3392405⟩,
  ⟨3066197,3392365⟩,
  ⟨3066152,3392326⟩,
  ⟨3066106,3392286⟩,
  ⟨3066060,3392247⟩,
  ⟨3066014,3392207⟩,
  ⟨3065969,3392168⟩,
  ⟨3065923,3392128⟩,
  ⟨3065877,3392089⟩,
  ⟨3065832,3392049⟩,
  ⟨3065786,3392010⟩,
  ⟨3065740,3391970⟩,
  ⟨3065695,3391931⟩,
  ⟨3065649,3391891⟩
]

theorem screenA101300Block13856_13888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13856 screenA101300Boundary13888 screenA101300Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13856 screenA101300Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13888_13920 : List CellEndpoint := [
  ⟨3065603,3391852⟩,
  ⟨3065558,3391812⟩,
  ⟨3065512,3391773⟩,
  ⟨3065466,3391734⟩,
  ⟨3065421,3391694⟩,
  ⟨3065375,3391655⟩,
  ⟨3065329,3391615⟩,
  ⟨3065284,3391576⟩,
  ⟨3065238,3391536⟩,
  ⟨3065192,3391497⟩,
  ⟨3065147,3391457⟩,
  ⟨3065101,3391418⟩,
  ⟨3065055,3391379⟩,
  ⟨3065010,3391339⟩,
  ⟨3064964,3391300⟩,
  ⟨3064918,3391260⟩,
  ⟨3064873,3391221⟩,
  ⟨3064827,3391181⟩,
  ⟨3064781,3391142⟩,
  ⟨3064736,3391103⟩,
  ⟨3064690,3391063⟩,
  ⟨3064645,3391024⟩,
  ⟨3064599,3390984⟩,
  ⟨3064553,3390945⟩,
  ⟨3064508,3390906⟩,
  ⟨3064462,3390866⟩,
  ⟨3064416,3390827⟩,
  ⟨3064371,3390787⟩,
  ⟨3064325,3390748⟩,
  ⟨3064280,3390709⟩,
  ⟨3064234,3390669⟩,
  ⟨3064188,3390630⟩
]

theorem screenA101300Block13888_13920 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13888 screenA101300Boundary13920 screenA101300Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13888 screenA101300Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13920_13952 : List CellEndpoint := [
  ⟨3064143,3390590⟩,
  ⟨3064097,3390551⟩,
  ⟨3064052,3390512⟩,
  ⟨3064006,3390472⟩,
  ⟨3063960,3390433⟩,
  ⟨3063915,3390394⟩,
  ⟨3063869,3390354⟩,
  ⟨3063824,3390315⟩,
  ⟨3063778,3390275⟩,
  ⟨3063733,3390236⟩,
  ⟨3063687,3390197⟩,
  ⟨3063641,3390157⟩,
  ⟨3063596,3390118⟩,
  ⟨3063550,3390079⟩,
  ⟨3063505,3390039⟩,
  ⟨3063459,3390000⟩,
  ⟨3063414,3389961⟩,
  ⟨3063368,3389921⟩,
  ⟨3063322,3389882⟩,
  ⟨3063277,3389843⟩,
  ⟨3063231,3389803⟩,
  ⟨3063186,3389764⟩,
  ⟨3063140,3389725⟩,
  ⟨3063095,3389685⟩,
  ⟨3063049,3389646⟩,
  ⟨3063004,3389607⟩,
  ⟨3062958,3389567⟩,
  ⟨3062912,3389528⟩,
  ⟨3062867,3389489⟩,
  ⟨3062821,3389449⟩,
  ⟨3062776,3389410⟩,
  ⟨3062730,3389371⟩
]

theorem screenA101300Block13920_13952 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13920 screenA101300Boundary13952 screenA101300Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13920 screenA101300Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13952_13984 : List CellEndpoint := [
  ⟨3062685,3389331⟩,
  ⟨3062639,3389292⟩,
  ⟨3062594,3389253⟩,
  ⟨3062548,3389214⟩,
  ⟨3062503,3389174⟩,
  ⟨3062457,3389135⟩,
  ⟨3062412,3389096⟩,
  ⟨3062366,3389056⟩,
  ⟨3062321,3389017⟩,
  ⟨3062275,3388978⟩,
  ⟨3062230,3388939⟩,
  ⟨3062184,3388899⟩,
  ⟨3062139,3388860⟩,
  ⟨3062093,3388821⟩,
  ⟨3062048,3388781⟩,
  ⟨3062002,3388742⟩,
  ⟨3061957,3388703⟩,
  ⟨3061911,3388664⟩,
  ⟨3061866,3388624⟩,
  ⟨3061820,3388585⟩,
  ⟨3061775,3388546⟩,
  ⟨3061729,3388507⟩,
  ⟨3061684,3388467⟩,
  ⟨3061638,3388428⟩,
  ⟨3061593,3388389⟩,
  ⟨3061547,3388350⟩,
  ⟨3061502,3388310⟩,
  ⟨3061456,3388271⟩,
  ⟨3061411,3388232⟩,
  ⟨3061366,3388193⟩,
  ⟨3061320,3388153⟩,
  ⟨3061275,3388114⟩
]

theorem screenA101300Block13952_13984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13952 screenA101300Boundary13984 screenA101300Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13952 screenA101300Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13984_14016 : List CellEndpoint := [
  ⟨3061229,3388075⟩,
  ⟨3061184,3388036⟩,
  ⟨3061138,3387997⟩,
  ⟨3061093,3387957⟩,
  ⟨3061047,3387918⟩,
  ⟨3061002,3387879⟩,
  ⟨3060956,3387840⟩,
  ⟨3060911,3387800⟩,
  ⟨3060866,3387761⟩,
  ⟨3060820,3387722⟩,
  ⟨3060775,3387683⟩,
  ⟨3060729,3387644⟩,
  ⟨3060684,3387604⟩,
  ⟨3060638,3387565⟩,
  ⟨3060593,3387526⟩,
  ⟨3060548,3387487⟩,
  ⟨3060502,3387448⟩,
  ⟨3060457,3387408⟩,
  ⟨3060411,3387369⟩,
  ⟨3060366,3387330⟩,
  ⟨3060321,3387291⟩,
  ⟨3060275,3387252⟩,
  ⟨3060230,3387213⟩,
  ⟨3060184,3387173⟩,
  ⟨3060139,3387134⟩,
  ⟨3060094,3387095⟩,
  ⟨3060048,3387056⟩,
  ⟨3060003,3387017⟩,
  ⟨3059957,3386978⟩,
  ⟨3059912,3386938⟩,
  ⟨3059867,3386899⟩,
  ⟨3059821,3386860⟩
]

theorem screenA101300Block13984_14016 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13984 screenA101300Boundary14016 screenA101300Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13984 screenA101300Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14016_14048 : List CellEndpoint := [
  ⟨3059776,3386821⟩,
  ⟨3059731,3386782⟩,
  ⟨3059685,3386743⟩,
  ⟨3059640,3386704⟩,
  ⟨3059594,3386664⟩,
  ⟨3059549,3386625⟩,
  ⟨3059504,3386586⟩,
  ⟨3059458,3386547⟩,
  ⟨3059413,3386508⟩,
  ⟨3059368,3386469⟩,
  ⟨3059322,3386430⟩,
  ⟨3059277,3386390⟩,
  ⟨3059232,3386351⟩,
  ⟨3059186,3386312⟩,
  ⟨3059141,3386273⟩,
  ⟨3059096,3386234⟩,
  ⟨3059050,3386195⟩,
  ⟨3059005,3386156⟩,
  ⟨3058960,3386117⟩,
  ⟨3058914,3386078⟩,
  ⟨3058869,3386038⟩,
  ⟨3058824,3385999⟩,
  ⟨3058778,3385960⟩,
  ⟨3058733,3385921⟩,
  ⟨3058688,3385882⟩,
  ⟨3058642,3385843⟩,
  ⟨3058597,3385804⟩,
  ⟨3058552,3385765⟩,
  ⟨3058506,3385726⟩,
  ⟨3058461,3385687⟩,
  ⟨3058416,3385648⟩,
  ⟨3058370,3385608⟩
]

theorem screenA101300Block14016_14048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14016 screenA101300Boundary14048 screenA101300Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14016 screenA101300Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14048_14080 : List CellEndpoint := [
  ⟨3058325,3385569⟩,
  ⟨3058280,3385530⟩,
  ⟨3058234,3385491⟩,
  ⟨3058189,3385452⟩,
  ⟨3058144,3385413⟩,
  ⟨3058099,3385374⟩,
  ⟨3058053,3385335⟩,
  ⟨3058008,3385296⟩,
  ⟨3057963,3385257⟩,
  ⟨3057917,3385218⟩,
  ⟨3057872,3385179⟩,
  ⟨3057827,3385140⟩,
  ⟨3057781,3385101⟩,
  ⟨3057736,3385062⟩,
  ⟨3057691,3385023⟩,
  ⟨3057646,3384984⟩,
  ⟨3057600,3384945⟩,
  ⟨3057555,3384905⟩,
  ⟨3057510,3384866⟩,
  ⟨3057465,3384827⟩,
  ⟨3057419,3384788⟩,
  ⟨3057374,3384749⟩,
  ⟨3057329,3384710⟩,
  ⟨3057284,3384671⟩,
  ⟨3057238,3384632⟩,
  ⟨3057193,3384593⟩,
  ⟨3057148,3384554⟩,
  ⟨3057103,3384515⟩,
  ⟨3057057,3384476⟩,
  ⟨3057012,3384437⟩,
  ⟨3056967,3384398⟩,
  ⟨3056922,3384359⟩
]

theorem screenA101300Block14048_14080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14048 screenA101300Boundary14080 screenA101300Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14048 screenA101300Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14080_14112 : List CellEndpoint := [
  ⟨3056876,3384320⟩,
  ⟨3056831,3384281⟩,
  ⟨3056786,3384242⟩,
  ⟨3056741,3384203⟩,
  ⟨3056695,3384164⟩,
  ⟨3056650,3384125⟩,
  ⟨3056605,3384086⟩,
  ⟨3056560,3384047⟩,
  ⟨3056515,3384008⟩,
  ⟨3056469,3383969⟩,
  ⟨3056424,3383930⟩,
  ⟨3056379,3383891⟩,
  ⟨3056334,3383852⟩,
  ⟨3056289,3383813⟩,
  ⟨3056243,3383775⟩,
  ⟨3056198,3383736⟩,
  ⟨3056153,3383697⟩,
  ⟨3056108,3383658⟩,
  ⟨3056062,3383619⟩,
  ⟨3056017,3383580⟩,
  ⟨3055972,3383541⟩,
  ⟨3055927,3383502⟩,
  ⟨3055882,3383463⟩,
  ⟨3055837,3383424⟩,
  ⟨3055791,3383385⟩,
  ⟨3055746,3383346⟩,
  ⟨3055701,3383307⟩,
  ⟨3055656,3383268⟩,
  ⟨3055611,3383229⟩,
  ⟨3055566,3383190⟩,
  ⟨3055520,3383151⟩,
  ⟨3055475,3383112⟩
]

theorem screenA101300Block14080_14112 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14080 screenA101300Boundary14112 screenA101300Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14080 screenA101300Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14112_14144 : List CellEndpoint := [
  ⟨3055430,3383074⟩,
  ⟨3055385,3383035⟩,
  ⟨3055340,3382996⟩,
  ⟨3055295,3382957⟩,
  ⟨3055249,3382918⟩,
  ⟨3055204,3382879⟩,
  ⟨3055159,3382840⟩,
  ⟨3055114,3382801⟩,
  ⟨3055069,3382762⟩,
  ⟨3055024,3382723⟩,
  ⟨3054979,3382684⟩,
  ⟨3054933,3382646⟩,
  ⟨3054888,3382607⟩,
  ⟨3054843,3382568⟩,
  ⟨3054798,3382529⟩,
  ⟨3054753,3382490⟩,
  ⟨3054708,3382451⟩,
  ⟨3054663,3382412⟩,
  ⟨3054617,3382373⟩,
  ⟨3054572,3382334⟩,
  ⟨3054527,3382296⟩,
  ⟨3054482,3382257⟩,
  ⟨3054437,3382218⟩,
  ⟨3054392,3382179⟩,
  ⟨3054347,3382140⟩,
  ⟨3054302,3382101⟩,
  ⟨3054257,3382062⟩,
  ⟨3054212,3382024⟩,
  ⟨3054166,3381985⟩,
  ⟨3054121,3381946⟩,
  ⟨3054076,3381907⟩,
  ⟨3054031,3381868⟩
]

theorem screenA101300Block14112_14144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14112 screenA101300Boundary14144 screenA101300Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14112 screenA101300Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14144_14176 : List CellEndpoint := [
  ⟨3053986,3381829⟩,
  ⟨3053941,3381790⟩,
  ⟨3053896,3381752⟩,
  ⟨3053851,3381713⟩,
  ⟨3053806,3381674⟩,
  ⟨3053761,3381635⟩,
  ⟨3053716,3381596⟩,
  ⟨3053670,3381557⟩,
  ⟨3053625,3381519⟩,
  ⟨3053580,3381480⟩,
  ⟨3053535,3381441⟩,
  ⟨3053490,3381402⟩,
  ⟨3053445,3381363⟩,
  ⟨3053400,3381325⟩,
  ⟨3053355,3381286⟩,
  ⟨3053310,3381247⟩,
  ⟨3053265,3381208⟩,
  ⟨3053220,3381169⟩,
  ⟨3053175,3381130⟩,
  ⟨3053130,3381092⟩,
  ⟨3053085,3381053⟩,
  ⟨3053040,3381014⟩,
  ⟨3052995,3380975⟩,
  ⟨3052950,3380936⟩,
  ⟨3052905,3380898⟩,
  ⟨3052860,3380859⟩,
  ⟨3052815,3380820⟩,
  ⟨3052770,3380781⟩,
  ⟨3052725,3380743⟩,
  ⟨3052680,3380704⟩,
  ⟨3052634,3380665⟩,
  ⟨3052589,3380626⟩
]

theorem screenA101300Block14144_14176 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14144 screenA101300Boundary14176 screenA101300Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14144 screenA101300Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14176_14208 : List CellEndpoint := [
  ⟨3052544,3380587⟩,
  ⟨3052499,3380549⟩,
  ⟨3052454,3380510⟩,
  ⟨3052409,3380471⟩,
  ⟨3052364,3380432⟩,
  ⟨3052319,3380394⟩,
  ⟨3052274,3380355⟩,
  ⟨3052229,3380316⟩,
  ⟨3052184,3380277⟩,
  ⟨3052139,3380239⟩,
  ⟨3052094,3380200⟩,
  ⟨3052049,3380161⟩,
  ⟨3052004,3380122⟩,
  ⟨3051960,3380084⟩,
  ⟨3051915,3380045⟩,
  ⟨3051870,3380006⟩,
  ⟨3051825,3379967⟩,
  ⟨3051780,3379929⟩,
  ⟨3051735,3379890⟩,
  ⟨3051690,3379851⟩,
  ⟨3051645,3379813⟩,
  ⟨3051600,3379774⟩,
  ⟨3051555,3379735⟩,
  ⟨3051510,3379696⟩,
  ⟨3051465,3379658⟩,
  ⟨3051420,3379619⟩,
  ⟨3051375,3379580⟩,
  ⟨3051330,3379541⟩,
  ⟨3051285,3379503⟩,
  ⟨3051240,3379464⟩,
  ⟨3051195,3379425⟩,
  ⟨3051150,3379387⟩
]

theorem screenA101300Block14176_14208 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14176 screenA101300Boundary14208 screenA101300Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14176 screenA101300Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14208_14240 : List CellEndpoint := [
  ⟨3051105,3379348⟩,
  ⟨3051060,3379309⟩,
  ⟨3051015,3379271⟩,
  ⟨3050970,3379232⟩,
  ⟨3050925,3379193⟩,
  ⟨3050880,3379155⟩,
  ⟨3050835,3379116⟩,
  ⟨3050791,3379077⟩,
  ⟨3050746,3379038⟩,
  ⟨3050701,3379000⟩,
  ⟨3050656,3378961⟩,
  ⟨3050611,3378922⟩,
  ⟨3050566,3378884⟩,
  ⟨3050521,3378845⟩,
  ⟨3050476,3378806⟩,
  ⟨3050431,3378768⟩,
  ⟨3050386,3378729⟩,
  ⟨3050341,3378690⟩,
  ⟨3050296,3378652⟩,
  ⟨3050251,3378613⟩,
  ⟨3050207,3378575⟩,
  ⟨3050162,3378536⟩,
  ⟨3050117,3378497⟩,
  ⟨3050072,3378459⟩,
  ⟨3050027,3378420⟩,
  ⟨3049982,3378381⟩,
  ⟨3049937,3378343⟩,
  ⟨3049892,3378304⟩,
  ⟨3049847,3378265⟩,
  ⟨3049803,3378227⟩,
  ⟨3049758,3378188⟩,
  ⟨3049713,3378150⟩
]

theorem screenA101300Block14208_14240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14208 screenA101300Boundary14240 screenA101300Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14208 screenA101300Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14240_14272 : List CellEndpoint := [
  ⟨3049668,3378111⟩,
  ⟨3049623,3378072⟩,
  ⟨3049578,3378034⟩,
  ⟨3049533,3377995⟩,
  ⟨3049488,3377956⟩,
  ⟨3049444,3377918⟩,
  ⟨3049399,3377879⟩,
  ⟨3049354,3377841⟩,
  ⟨3049309,3377802⟩,
  ⟨3049264,3377763⟩,
  ⟨3049219,3377725⟩,
  ⟨3049174,3377686⟩,
  ⟨3049130,3377648⟩,
  ⟨3049085,3377609⟩,
  ⟨3049040,3377570⟩,
  ⟨3048995,3377532⟩,
  ⟨3048950,3377493⟩,
  ⟨3048905,3377455⟩,
  ⟨3048860,3377416⟩,
  ⟨3048816,3377378⟩,
  ⟨3048771,3377339⟩,
  ⟨3048726,3377300⟩,
  ⟨3048681,3377262⟩,
  ⟨3048636,3377223⟩,
  ⟨3048592,3377185⟩,
  ⟨3048547,3377146⟩,
  ⟨3048502,3377108⟩,
  ⟨3048457,3377069⟩,
  ⟨3048412,3377030⟩,
  ⟨3048367,3376992⟩,
  ⟨3048323,3376953⟩,
  ⟨3048278,3376915⟩
]

theorem screenA101300Block14240_14272 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14240 screenA101300Boundary14272 screenA101300Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14240 screenA101300Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14272_14304 : List CellEndpoint := [
  ⟨3048233,3376876⟩,
  ⟨3048188,3376838⟩,
  ⟨3048143,3376799⟩,
  ⟨3048099,3376761⟩,
  ⟨3048054,3376722⟩,
  ⟨3048009,3376684⟩,
  ⟨3047964,3376645⟩,
  ⟨3047919,3376606⟩,
  ⟨3047875,3376568⟩,
  ⟨3047830,3376529⟩,
  ⟨3047785,3376491⟩,
  ⟨3047740,3376452⟩,
  ⟨3047696,3376414⟩,
  ⟨3047651,3376375⟩,
  ⟨3047606,3376337⟩,
  ⟨3047561,3376298⟩,
  ⟨3047516,3376260⟩,
  ⟨3047472,3376221⟩,
  ⟨3047427,3376183⟩,
  ⟨3047382,3376144⟩,
  ⟨3047337,3376106⟩,
  ⟨3047293,3376067⟩,
  ⟨3047248,3376029⟩,
  ⟨3047203,3375990⟩,
  ⟨3047158,3375952⟩,
  ⟨3047114,3375913⟩,
  ⟨3047069,3375875⟩,
  ⟨3047024,3375836⟩,
  ⟨3046979,3375798⟩,
  ⟨3046935,3375759⟩,
  ⟨3046890,3375721⟩,
  ⟨3046845,3375682⟩
]

theorem screenA101300Block14272_14304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14272 screenA101300Boundary14304 screenA101300Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14272 screenA101300Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14304_14336 : List CellEndpoint := [
  ⟨3046801,3375644⟩,
  ⟨3046756,3375605⟩,
  ⟨3046711,3375567⟩,
  ⟨3046666,3375529⟩,
  ⟨3046622,3375490⟩,
  ⟨3046577,3375452⟩,
  ⟨3046532,3375413⟩,
  ⟨3046488,3375375⟩,
  ⟨3046443,3375336⟩,
  ⟨3046398,3375298⟩,
  ⟨3046353,3375259⟩,
  ⟨3046309,3375221⟩,
  ⟨3046264,3375182⟩,
  ⟨3046219,3375144⟩,
  ⟨3046175,3375106⟩,
  ⟨3046130,3375067⟩,
  ⟨3046085,3375029⟩,
  ⟨3046040,3374990⟩,
  ⟨3045996,3374952⟩,
  ⟨3045951,3374913⟩,
  ⟨3045906,3374875⟩,
  ⟨3045862,3374837⟩,
  ⟨3045817,3374798⟩,
  ⟨3045772,3374760⟩,
  ⟨3045728,3374721⟩,
  ⟨3045683,3374683⟩,
  ⟨3045638,3374644⟩,
  ⟨3045594,3374606⟩,
  ⟨3045549,3374568⟩,
  ⟨3045504,3374529⟩,
  ⟨3045460,3374491⟩,
  ⟨3045415,3374452⟩
]

theorem screenA101300Block14304_14336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14304 screenA101300Boundary14336 screenA101300Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14304 screenA101300Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13824_13888 : List CellEndpoint := screenA101300Rows13824_13856++screenA101300Rows13856_13888
theorem screenA101300Block13824_13888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13824 screenA101300Boundary13888 screenA101300Rows13824_13888 :=
  screenA101300Block13824_13856.append screenA101300Block13856_13888

def screenA101300Rows13888_13952 : List CellEndpoint := screenA101300Rows13888_13920++screenA101300Rows13920_13952
theorem screenA101300Block13888_13952 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13888 screenA101300Boundary13952 screenA101300Rows13888_13952 :=
  screenA101300Block13888_13920.append screenA101300Block13920_13952

def screenA101300Rows13824_13952 : List CellEndpoint := screenA101300Rows13824_13888++screenA101300Rows13888_13952
theorem screenA101300Block13824_13952 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13824 screenA101300Boundary13952 screenA101300Rows13824_13952 :=
  screenA101300Block13824_13888.append screenA101300Block13888_13952

def screenA101300Rows13952_14016 : List CellEndpoint := screenA101300Rows13952_13984++screenA101300Rows13984_14016
theorem screenA101300Block13952_14016 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13952 screenA101300Boundary14016 screenA101300Rows13952_14016 :=
  screenA101300Block13952_13984.append screenA101300Block13984_14016

def screenA101300Rows14016_14080 : List CellEndpoint := screenA101300Rows14016_14048++screenA101300Rows14048_14080
theorem screenA101300Block14016_14080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14016 screenA101300Boundary14080 screenA101300Rows14016_14080 :=
  screenA101300Block14016_14048.append screenA101300Block14048_14080

def screenA101300Rows13952_14080 : List CellEndpoint := screenA101300Rows13952_14016++screenA101300Rows14016_14080
theorem screenA101300Block13952_14080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13952 screenA101300Boundary14080 screenA101300Rows13952_14080 :=
  screenA101300Block13952_14016.append screenA101300Block14016_14080

def screenA101300Rows13824_14080 : List CellEndpoint := screenA101300Rows13824_13952++screenA101300Rows13952_14080
theorem screenA101300Block13824_14080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13824 screenA101300Boundary14080 screenA101300Rows13824_14080 :=
  screenA101300Block13824_13952.append screenA101300Block13952_14080

def screenA101300Rows14080_14144 : List CellEndpoint := screenA101300Rows14080_14112++screenA101300Rows14112_14144
theorem screenA101300Block14080_14144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14080 screenA101300Boundary14144 screenA101300Rows14080_14144 :=
  screenA101300Block14080_14112.append screenA101300Block14112_14144

def screenA101300Rows14144_14208 : List CellEndpoint := screenA101300Rows14144_14176++screenA101300Rows14176_14208
theorem screenA101300Block14144_14208 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14144 screenA101300Boundary14208 screenA101300Rows14144_14208 :=
  screenA101300Block14144_14176.append screenA101300Block14176_14208

def screenA101300Rows14080_14208 : List CellEndpoint := screenA101300Rows14080_14144++screenA101300Rows14144_14208
theorem screenA101300Block14080_14208 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14080 screenA101300Boundary14208 screenA101300Rows14080_14208 :=
  screenA101300Block14080_14144.append screenA101300Block14144_14208

def screenA101300Rows14208_14272 : List CellEndpoint := screenA101300Rows14208_14240++screenA101300Rows14240_14272
theorem screenA101300Block14208_14272 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14208 screenA101300Boundary14272 screenA101300Rows14208_14272 :=
  screenA101300Block14208_14240.append screenA101300Block14240_14272

def screenA101300Rows14272_14336 : List CellEndpoint := screenA101300Rows14272_14304++screenA101300Rows14304_14336
theorem screenA101300Block14272_14336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14272 screenA101300Boundary14336 screenA101300Rows14272_14336 :=
  screenA101300Block14272_14304.append screenA101300Block14304_14336

def screenA101300Rows14208_14336 : List CellEndpoint := screenA101300Rows14208_14272++screenA101300Rows14272_14336
theorem screenA101300Block14208_14336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14208 screenA101300Boundary14336 screenA101300Rows14208_14336 :=
  screenA101300Block14208_14272.append screenA101300Block14272_14336

def screenA101300Rows14080_14336 : List CellEndpoint := screenA101300Rows14080_14208++screenA101300Rows14208_14336
theorem screenA101300Block14080_14336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14080 screenA101300Boundary14336 screenA101300Rows14080_14336 :=
  screenA101300Block14080_14208.append screenA101300Block14208_14336

def screenA101300Rows13824_14336 : List CellEndpoint := screenA101300Rows13824_14080++screenA101300Rows14080_14336
theorem screenA101300Block13824_14336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13824 screenA101300Boundary14336 screenA101300Rows13824_14336 :=
  screenA101300Block13824_14080.append screenA101300Block14080_14336

end V8.RealModel.ScreenGrid
