import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows13824_13856 : List CellEndpoint := [
  ⟨3076852,3401582⟩,
  ⟨3076806,3401543⟩,
  ⟨3076760,3401503⟩,
  ⟨3076715,3401463⟩,
  ⟨3076669,3401424⟩,
  ⟨3076623,3401384⟩,
  ⟨3076578,3401345⟩,
  ⟨3076532,3401305⟩,
  ⟨3076486,3401266⟩,
  ⟨3076441,3401226⟩,
  ⟨3076395,3401187⟩,
  ⟨3076350,3401147⟩,
  ⟨3076304,3401108⟩,
  ⟨3076258,3401068⟩,
  ⟨3076213,3401029⟩,
  ⟨3076167,3400989⟩,
  ⟨3076121,3400950⟩,
  ⟨3076076,3400910⟩,
  ⟨3076030,3400871⟩,
  ⟨3075985,3400831⟩,
  ⟨3075939,3400792⟩,
  ⟨3075893,3400752⟩,
  ⟨3075848,3400713⟩,
  ⟨3075802,3400673⟩,
  ⟨3075757,3400634⟩,
  ⟨3075711,3400594⟩,
  ⟨3075665,3400555⟩,
  ⟨3075620,3400515⟩,
  ⟨3075574,3400476⟩,
  ⟨3075529,3400436⟩,
  ⟨3075483,3400397⟩,
  ⟨3075438,3400357⟩
]

theorem screenA104000Block13824_13856 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13824 screenA104000Boundary13856 screenA104000Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13824 screenA104000Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13856_13888 : List CellEndpoint := [
  ⟨3075392,3400318⟩,
  ⟨3075346,3400279⟩,
  ⟨3075301,3400239⟩,
  ⟨3075255,3400200⟩,
  ⟨3075210,3400160⟩,
  ⟨3075164,3400121⟩,
  ⟨3075119,3400081⟩,
  ⟨3075073,3400042⟩,
  ⟨3075027,3400002⟩,
  ⟨3074982,3399963⟩,
  ⟨3074936,3399923⟩,
  ⟨3074891,3399884⟩,
  ⟨3074845,3399845⟩,
  ⟨3074800,3399805⟩,
  ⟨3074754,3399766⟩,
  ⟨3074709,3399726⟩,
  ⟨3074663,3399687⟩,
  ⟨3074618,3399647⟩,
  ⟨3074572,3399608⟩,
  ⟨3074526,3399569⟩,
  ⟨3074481,3399529⟩,
  ⟨3074435,3399490⟩,
  ⟨3074390,3399450⟩,
  ⟨3074344,3399411⟩,
  ⟨3074299,3399372⟩,
  ⟨3074253,3399332⟩,
  ⟨3074208,3399293⟩,
  ⟨3074162,3399253⟩,
  ⟨3074117,3399214⟩,
  ⟨3074071,3399175⟩,
  ⟨3074026,3399135⟩,
  ⟨3073980,3399096⟩
]

theorem screenA104000Block13856_13888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13856 screenA104000Boundary13888 screenA104000Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13856 screenA104000Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13888_13920 : List CellEndpoint := [
  ⟨3073935,3399056⟩,
  ⟨3073889,3399017⟩,
  ⟨3073844,3398978⟩,
  ⟨3073798,3398938⟩,
  ⟨3073753,3398899⟩,
  ⟨3073707,3398859⟩,
  ⟨3073662,3398820⟩,
  ⟨3073616,3398781⟩,
  ⟨3073571,3398741⟩,
  ⟨3073525,3398702⟩,
  ⟨3073480,3398663⟩,
  ⟨3073435,3398623⟩,
  ⟨3073389,3398584⟩,
  ⟨3073344,3398545⟩,
  ⟨3073298,3398505⟩,
  ⟨3073253,3398466⟩,
  ⟨3073207,3398426⟩,
  ⟨3073162,3398387⟩,
  ⟨3073116,3398348⟩,
  ⟨3073071,3398308⟩,
  ⟨3073025,3398269⟩,
  ⟨3072980,3398230⟩,
  ⟨3072934,3398190⟩,
  ⟨3072889,3398151⟩,
  ⟨3072844,3398112⟩,
  ⟨3072798,3398072⟩,
  ⟨3072753,3398033⟩,
  ⟨3072707,3397994⟩,
  ⟨3072662,3397954⟩,
  ⟨3072616,3397915⟩,
  ⟨3072571,3397876⟩,
  ⟨3072526,3397837⟩
]

theorem screenA104000Block13888_13920 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13888 screenA104000Boundary13920 screenA104000Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13888 screenA104000Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13920_13952 : List CellEndpoint := [
  ⟨3072480,3397797⟩,
  ⟨3072435,3397758⟩,
  ⟨3072389,3397719⟩,
  ⟨3072344,3397679⟩,
  ⟨3072298,3397640⟩,
  ⟨3072253,3397601⟩,
  ⟨3072208,3397561⟩,
  ⟨3072162,3397522⟩,
  ⟨3072117,3397483⟩,
  ⟨3072071,3397444⟩,
  ⟨3072026,3397404⟩,
  ⟨3071980,3397365⟩,
  ⟨3071935,3397326⟩,
  ⟨3071890,3397286⟩,
  ⟨3071844,3397247⟩,
  ⟨3071799,3397208⟩,
  ⟨3071753,3397169⟩,
  ⟨3071708,3397129⟩,
  ⟨3071663,3397090⟩,
  ⟨3071617,3397051⟩,
  ⟨3071572,3397012⟩,
  ⟨3071527,3396972⟩,
  ⟨3071481,3396933⟩,
  ⟨3071436,3396894⟩,
  ⟨3071390,3396855⟩,
  ⟨3071345,3396815⟩,
  ⟨3071300,3396776⟩,
  ⟨3071254,3396737⟩,
  ⟨3071209,3396698⟩,
  ⟨3071164,3396658⟩,
  ⟨3071118,3396619⟩,
  ⟨3071073,3396580⟩
]

theorem screenA104000Block13920_13952 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13920 screenA104000Boundary13952 screenA104000Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13920 screenA104000Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13952_13984 : List CellEndpoint := [
  ⟨3071027,3396541⟩,
  ⟨3070982,3396501⟩,
  ⟨3070937,3396462⟩,
  ⟨3070891,3396423⟩,
  ⟨3070846,3396384⟩,
  ⟨3070801,3396344⟩,
  ⟨3070755,3396305⟩,
  ⟨3070710,3396266⟩,
  ⟨3070665,3396227⟩,
  ⟨3070619,3396188⟩,
  ⟨3070574,3396148⟩,
  ⟨3070529,3396109⟩,
  ⟨3070483,3396070⟩,
  ⟨3070438,3396031⟩,
  ⟨3070393,3395992⟩,
  ⟨3070347,3395952⟩,
  ⟨3070302,3395913⟩,
  ⟨3070257,3395874⟩,
  ⟨3070211,3395835⟩,
  ⟨3070166,3395796⟩,
  ⟨3070121,3395756⟩,
  ⟨3070076,3395717⟩,
  ⟨3070030,3395678⟩,
  ⟨3069985,3395639⟩,
  ⟨3069940,3395600⟩,
  ⟨3069894,3395561⟩,
  ⟨3069849,3395521⟩,
  ⟨3069804,3395482⟩,
  ⟨3069758,3395443⟩,
  ⟨3069713,3395404⟩,
  ⟨3069668,3395365⟩,
  ⟨3069623,3395326⟩
]

theorem screenA104000Block13952_13984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13952 screenA104000Boundary13984 screenA104000Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13952 screenA104000Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13984_14016 : List CellEndpoint := [
  ⟨3069577,3395286⟩,
  ⟨3069532,3395247⟩,
  ⟨3069487,3395208⟩,
  ⟨3069442,3395169⟩,
  ⟨3069396,3395130⟩,
  ⟨3069351,3395091⟩,
  ⟨3069306,3395052⟩,
  ⟨3069260,3395012⟩,
  ⟨3069215,3394973⟩,
  ⟨3069170,3394934⟩,
  ⟨3069125,3394895⟩,
  ⟨3069079,3394856⟩,
  ⟨3069034,3394817⟩,
  ⟨3068989,3394778⟩,
  ⟨3068944,3394739⟩,
  ⟨3068898,3394699⟩,
  ⟨3068853,3394660⟩,
  ⟨3068808,3394621⟩,
  ⟨3068763,3394582⟩,
  ⟨3068718,3394543⟩,
  ⟨3068672,3394504⟩,
  ⟨3068627,3394465⟩,
  ⟨3068582,3394426⟩,
  ⟨3068537,3394387⟩,
  ⟨3068491,3394347⟩,
  ⟨3068446,3394308⟩,
  ⟨3068401,3394269⟩,
  ⟨3068356,3394230⟩,
  ⟨3068311,3394191⟩,
  ⟨3068265,3394152⟩,
  ⟨3068220,3394113⟩,
  ⟨3068175,3394074⟩
]

theorem screenA104000Block13984_14016 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13984 screenA104000Boundary14016 screenA104000Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 13984 screenA104000Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14016_14048 : List CellEndpoint := [
  ⟨3068130,3394035⟩,
  ⟨3068085,3393996⟩,
  ⟨3068039,3393957⟩,
  ⟨3067994,3393918⟩,
  ⟨3067949,3393878⟩,
  ⟨3067904,3393839⟩,
  ⟨3067859,3393800⟩,
  ⟨3067813,3393761⟩,
  ⟨3067768,3393722⟩,
  ⟨3067723,3393683⟩,
  ⟨3067678,3393644⟩,
  ⟨3067633,3393605⟩,
  ⟨3067587,3393566⟩,
  ⟨3067542,3393527⟩,
  ⟨3067497,3393488⟩,
  ⟨3067452,3393449⟩,
  ⟨3067407,3393410⟩,
  ⟨3067362,3393371⟩,
  ⟨3067316,3393332⟩,
  ⟨3067271,3393293⟩,
  ⟨3067226,3393254⟩,
  ⟨3067181,3393215⟩,
  ⟨3067136,3393176⟩,
  ⟨3067091,3393137⟩,
  ⟨3067046,3393098⟩,
  ⟨3067000,3393059⟩,
  ⟨3066955,3393020⟩,
  ⟨3066910,3392981⟩,
  ⟨3066865,3392942⟩,
  ⟨3066820,3392903⟩,
  ⟨3066775,3392863⟩,
  ⟨3066730,3392824⟩
]

theorem screenA104000Block14016_14048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14016 screenA104000Boundary14048 screenA104000Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14016 screenA104000Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14048_14080 : List CellEndpoint := [
  ⟨3066684,3392785⟩,
  ⟨3066639,3392746⟩,
  ⟨3066594,3392707⟩,
  ⟨3066549,3392669⟩,
  ⟨3066504,3392630⟩,
  ⟨3066459,3392591⟩,
  ⟨3066414,3392552⟩,
  ⟨3066369,3392513⟩,
  ⟨3066323,3392474⟩,
  ⟨3066278,3392435⟩,
  ⟨3066233,3392396⟩,
  ⟨3066188,3392357⟩,
  ⟨3066143,3392318⟩,
  ⟨3066098,3392279⟩,
  ⟨3066053,3392240⟩,
  ⟨3066008,3392201⟩,
  ⟨3065963,3392162⟩,
  ⟨3065917,3392123⟩,
  ⟨3065872,3392084⟩,
  ⟨3065827,3392045⟩,
  ⟨3065782,3392006⟩,
  ⟨3065737,3391967⟩,
  ⟨3065692,3391928⟩,
  ⟨3065647,3391889⟩,
  ⟨3065602,3391850⟩,
  ⟨3065557,3391811⟩,
  ⟨3065512,3391772⟩,
  ⟨3065467,3391733⟩,
  ⟨3065422,3391694⟩,
  ⟨3065376,3391655⟩,
  ⟨3065331,3391617⟩,
  ⟨3065286,3391578⟩
]

theorem screenA104000Block14048_14080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14048 screenA104000Boundary14080 screenA104000Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14048 screenA104000Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14080_14112 : List CellEndpoint := [
  ⟨3065241,3391539⟩,
  ⟨3065196,3391500⟩,
  ⟨3065151,3391461⟩,
  ⟨3065106,3391422⟩,
  ⟨3065061,3391383⟩,
  ⟨3065016,3391344⟩,
  ⟨3064971,3391305⟩,
  ⟨3064926,3391266⟩,
  ⟨3064881,3391227⟩,
  ⟨3064836,3391188⟩,
  ⟨3064791,3391150⟩,
  ⟨3064746,3391111⟩,
  ⟨3064701,3391072⟩,
  ⟨3064656,3391033⟩,
  ⟨3064611,3390994⟩,
  ⟨3064566,3390955⟩,
  ⟨3064521,3390916⟩,
  ⟨3064476,3390877⟩,
  ⟨3064431,3390838⟩,
  ⟨3064386,3390800⟩,
  ⟨3064341,3390761⟩,
  ⟨3064295,3390722⟩,
  ⟨3064250,3390683⟩,
  ⟨3064205,3390644⟩,
  ⟨3064160,3390605⟩,
  ⟨3064115,3390566⟩,
  ⟨3064070,3390527⟩,
  ⟨3064025,3390489⟩,
  ⟨3063980,3390450⟩,
  ⟨3063935,3390411⟩,
  ⟨3063890,3390372⟩,
  ⟨3063845,3390333⟩
]

theorem screenA104000Block14080_14112 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14080 screenA104000Boundary14112 screenA104000Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14080 screenA104000Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14112_14144 : List CellEndpoint := [
  ⟨3063801,3390294⟩,
  ⟨3063756,3390255⟩,
  ⟨3063711,3390217⟩,
  ⟨3063666,3390178⟩,
  ⟨3063621,3390139⟩,
  ⟨3063576,3390100⟩,
  ⟨3063531,3390061⟩,
  ⟨3063486,3390022⟩,
  ⟨3063441,3389984⟩,
  ⟨3063396,3389945⟩,
  ⟨3063351,3389906⟩,
  ⟨3063306,3389867⟩,
  ⟨3063261,3389828⟩,
  ⟨3063216,3389789⟩,
  ⟨3063171,3389751⟩,
  ⟨3063126,3389712⟩,
  ⟨3063081,3389673⟩,
  ⟨3063036,3389634⟩,
  ⟨3062991,3389595⟩,
  ⟨3062946,3389557⟩,
  ⟨3062901,3389518⟩,
  ⟨3062856,3389479⟩,
  ⟨3062811,3389440⟩,
  ⟨3062766,3389401⟩,
  ⟨3062722,3389363⟩,
  ⟨3062677,3389324⟩,
  ⟨3062632,3389285⟩,
  ⟨3062587,3389246⟩,
  ⟨3062542,3389207⟩,
  ⟨3062497,3389169⟩,
  ⟨3062452,3389130⟩,
  ⟨3062407,3389091⟩
]

theorem screenA104000Block14112_14144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14112 screenA104000Boundary14144 screenA104000Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14112 screenA104000Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14144_14176 : List CellEndpoint := [
  ⟨3062362,3389052⟩,
  ⟨3062317,3389014⟩,
  ⟨3062272,3388975⟩,
  ⟨3062227,3388936⟩,
  ⟨3062182,3388897⟩,
  ⟨3062138,3388859⟩,
  ⟨3062093,3388820⟩,
  ⟨3062048,3388781⟩,
  ⟨3062003,3388742⟩,
  ⟨3061958,3388703⟩,
  ⟨3061913,3388665⟩,
  ⟨3061868,3388626⟩,
  ⟨3061823,3388587⟩,
  ⟨3061778,3388549⟩,
  ⟨3061734,3388510⟩,
  ⟨3061689,3388471⟩,
  ⟨3061644,3388432⟩,
  ⟨3061599,3388394⟩,
  ⟨3061554,3388355⟩,
  ⟨3061509,3388316⟩,
  ⟨3061464,3388277⟩,
  ⟨3061419,3388239⟩,
  ⟨3061375,3388200⟩,
  ⟨3061330,3388161⟩,
  ⟨3061285,3388122⟩,
  ⟨3061240,3388084⟩,
  ⟨3061195,3388045⟩,
  ⟨3061150,3388006⟩,
  ⟨3061105,3387968⟩,
  ⟨3061061,3387929⟩,
  ⟨3061016,3387890⟩,
  ⟨3060971,3387852⟩
]

theorem screenA104000Block14144_14176 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14144 screenA104000Boundary14176 screenA104000Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14144 screenA104000Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14176_14208 : List CellEndpoint := [
  ⟨3060926,3387813⟩,
  ⟨3060881,3387774⟩,
  ⟨3060836,3387735⟩,
  ⟨3060791,3387697⟩,
  ⟨3060747,3387658⟩,
  ⟨3060702,3387619⟩,
  ⟨3060657,3387581⟩,
  ⟨3060612,3387542⟩,
  ⟨3060567,3387503⟩,
  ⟨3060522,3387465⟩,
  ⟨3060478,3387426⟩,
  ⟨3060433,3387387⟩,
  ⟨3060388,3387349⟩,
  ⟨3060343,3387310⟩,
  ⟨3060298,3387271⟩,
  ⟨3060254,3387233⟩,
  ⟨3060209,3387194⟩,
  ⟨3060164,3387155⟩,
  ⟨3060119,3387117⟩,
  ⟨3060074,3387078⟩,
  ⟨3060030,3387039⟩,
  ⟨3059985,3387001⟩,
  ⟨3059940,3386962⟩,
  ⟨3059895,3386923⟩,
  ⟨3059850,3386885⟩,
  ⟨3059806,3386846⟩,
  ⟨3059761,3386807⟩,
  ⟨3059716,3386769⟩,
  ⟨3059671,3386730⟩,
  ⟨3059627,3386692⟩,
  ⟨3059582,3386653⟩,
  ⟨3059537,3386614⟩
]

theorem screenA104000Block14176_14208 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14176 screenA104000Boundary14208 screenA104000Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14176 screenA104000Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14208_14240 : List CellEndpoint := [
  ⟨3059492,3386576⟩,
  ⟨3059447,3386537⟩,
  ⟨3059403,3386498⟩,
  ⟨3059358,3386460⟩,
  ⟨3059313,3386421⟩,
  ⟨3059268,3386383⟩,
  ⟨3059224,3386344⟩,
  ⟨3059179,3386305⟩,
  ⟨3059134,3386267⟩,
  ⟨3059089,3386228⟩,
  ⟨3059045,3386190⟩,
  ⟨3059000,3386151⟩,
  ⟨3058955,3386112⟩,
  ⟨3058910,3386074⟩,
  ⟨3058866,3386035⟩,
  ⟨3058821,3385997⟩,
  ⟨3058776,3385958⟩,
  ⟨3058731,3385919⟩,
  ⟨3058687,3385881⟩,
  ⟨3058642,3385842⟩,
  ⟨3058597,3385804⟩,
  ⟨3058553,3385765⟩,
  ⟨3058508,3385727⟩,
  ⟨3058463,3385688⟩,
  ⟨3058418,3385649⟩,
  ⟨3058374,3385611⟩,
  ⟨3058329,3385572⟩,
  ⟨3058284,3385534⟩,
  ⟨3058240,3385495⟩,
  ⟨3058195,3385457⟩,
  ⟨3058150,3385418⟩,
  ⟨3058105,3385379⟩
]

theorem screenA104000Block14208_14240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14208 screenA104000Boundary14240 screenA104000Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14208 screenA104000Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14240_14272 : List CellEndpoint := [
  ⟨3058061,3385341⟩,
  ⟨3058016,3385302⟩,
  ⟨3057971,3385264⟩,
  ⟨3057927,3385225⟩,
  ⟨3057882,3385187⟩,
  ⟨3057837,3385148⟩,
  ⟨3057793,3385110⟩,
  ⟨3057748,3385071⟩,
  ⟨3057703,3385033⟩,
  ⟨3057658,3384994⟩,
  ⟨3057614,3384956⟩,
  ⟨3057569,3384917⟩,
  ⟨3057524,3384879⟩,
  ⟨3057480,3384840⟩,
  ⟨3057435,3384801⟩,
  ⟨3057390,3384763⟩,
  ⟨3057346,3384724⟩,
  ⟨3057301,3384686⟩,
  ⟨3057256,3384647⟩,
  ⟨3057212,3384609⟩,
  ⟨3057167,3384570⟩,
  ⟨3057122,3384532⟩,
  ⟨3057078,3384493⟩,
  ⟨3057033,3384455⟩,
  ⟨3056988,3384416⟩,
  ⟨3056944,3384378⟩,
  ⟨3056899,3384339⟩,
  ⟨3056855,3384301⟩,
  ⟨3056810,3384262⟩,
  ⟨3056765,3384224⟩,
  ⟨3056721,3384185⟩,
  ⟨3056676,3384147⟩
]

theorem screenA104000Block14240_14272 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14240 screenA104000Boundary14272 screenA104000Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14240 screenA104000Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14272_14304 : List CellEndpoint := [
  ⟨3056631,3384109⟩,
  ⟨3056587,3384070⟩,
  ⟨3056542,3384032⟩,
  ⟨3056497,3383993⟩,
  ⟨3056453,3383955⟩,
  ⟨3056408,3383916⟩,
  ⟨3056364,3383878⟩,
  ⟨3056319,3383839⟩,
  ⟨3056274,3383801⟩,
  ⟨3056230,3383762⟩,
  ⟨3056185,3383724⟩,
  ⟨3056141,3383685⟩,
  ⟨3056096,3383647⟩,
  ⟨3056051,3383609⟩,
  ⟨3056007,3383570⟩,
  ⟨3055962,3383532⟩,
  ⟨3055918,3383493⟩,
  ⟨3055873,3383455⟩,
  ⟨3055828,3383416⟩,
  ⟨3055784,3383378⟩,
  ⟨3055739,3383340⟩,
  ⟨3055695,3383301⟩,
  ⟨3055650,3383263⟩,
  ⟨3055605,3383224⟩,
  ⟨3055561,3383186⟩,
  ⟨3055516,3383147⟩,
  ⟨3055472,3383109⟩,
  ⟨3055427,3383071⟩,
  ⟨3055383,3383032⟩,
  ⟨3055338,3382994⟩,
  ⟨3055293,3382955⟩,
  ⟨3055249,3382917⟩
]

theorem screenA104000Block14272_14304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14272 screenA104000Boundary14304 screenA104000Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14272 screenA104000Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14304_14336 : List CellEndpoint := [
  ⟨3055204,3382879⟩,
  ⟨3055160,3382840⟩,
  ⟨3055115,3382802⟩,
  ⟨3055071,3382763⟩,
  ⟨3055026,3382725⟩,
  ⟨3054982,3382687⟩,
  ⟨3054937,3382648⟩,
  ⟨3054892,3382610⟩,
  ⟨3054848,3382571⟩,
  ⟨3054803,3382533⟩,
  ⟨3054759,3382495⟩,
  ⟨3054714,3382456⟩,
  ⟨3054670,3382418⟩,
  ⟨3054625,3382380⟩,
  ⟨3054581,3382341⟩,
  ⟨3054536,3382303⟩,
  ⟨3054492,3382264⟩,
  ⟨3054447,3382226⟩,
  ⟨3054403,3382188⟩,
  ⟨3054358,3382149⟩,
  ⟨3054314,3382111⟩,
  ⟨3054269,3382073⟩,
  ⟨3054225,3382034⟩,
  ⟨3054180,3381996⟩,
  ⟨3054136,3381958⟩,
  ⟨3054091,3381919⟩,
  ⟨3054047,3381881⟩,
  ⟨3054002,3381843⟩,
  ⟨3053958,3381804⟩,
  ⟨3053913,3381766⟩,
  ⟨3053869,3381728⟩,
  ⟨3053824,3381689⟩
]

theorem screenA104000Block14304_14336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14304 screenA104000Boundary14336 screenA104000Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14304 screenA104000Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows13824_13888 : List CellEndpoint := screenA104000Rows13824_13856++screenA104000Rows13856_13888
theorem screenA104000Block13824_13888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13824 screenA104000Boundary13888 screenA104000Rows13824_13888 :=
  screenA104000Block13824_13856.append screenA104000Block13856_13888

def screenA104000Rows13888_13952 : List CellEndpoint := screenA104000Rows13888_13920++screenA104000Rows13920_13952
theorem screenA104000Block13888_13952 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13888 screenA104000Boundary13952 screenA104000Rows13888_13952 :=
  screenA104000Block13888_13920.append screenA104000Block13920_13952

def screenA104000Rows13824_13952 : List CellEndpoint := screenA104000Rows13824_13888++screenA104000Rows13888_13952
theorem screenA104000Block13824_13952 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13824 screenA104000Boundary13952 screenA104000Rows13824_13952 :=
  screenA104000Block13824_13888.append screenA104000Block13888_13952

def screenA104000Rows13952_14016 : List CellEndpoint := screenA104000Rows13952_13984++screenA104000Rows13984_14016
theorem screenA104000Block13952_14016 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13952 screenA104000Boundary14016 screenA104000Rows13952_14016 :=
  screenA104000Block13952_13984.append screenA104000Block13984_14016

def screenA104000Rows14016_14080 : List CellEndpoint := screenA104000Rows14016_14048++screenA104000Rows14048_14080
theorem screenA104000Block14016_14080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14016 screenA104000Boundary14080 screenA104000Rows14016_14080 :=
  screenA104000Block14016_14048.append screenA104000Block14048_14080

def screenA104000Rows13952_14080 : List CellEndpoint := screenA104000Rows13952_14016++screenA104000Rows14016_14080
theorem screenA104000Block13952_14080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13952 screenA104000Boundary14080 screenA104000Rows13952_14080 :=
  screenA104000Block13952_14016.append screenA104000Block14016_14080

def screenA104000Rows13824_14080 : List CellEndpoint := screenA104000Rows13824_13952++screenA104000Rows13952_14080
theorem screenA104000Block13824_14080 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13824 screenA104000Boundary14080 screenA104000Rows13824_14080 :=
  screenA104000Block13824_13952.append screenA104000Block13952_14080

def screenA104000Rows14080_14144 : List CellEndpoint := screenA104000Rows14080_14112++screenA104000Rows14112_14144
theorem screenA104000Block14080_14144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14080 screenA104000Boundary14144 screenA104000Rows14080_14144 :=
  screenA104000Block14080_14112.append screenA104000Block14112_14144

def screenA104000Rows14144_14208 : List CellEndpoint := screenA104000Rows14144_14176++screenA104000Rows14176_14208
theorem screenA104000Block14144_14208 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14144 screenA104000Boundary14208 screenA104000Rows14144_14208 :=
  screenA104000Block14144_14176.append screenA104000Block14176_14208

def screenA104000Rows14080_14208 : List CellEndpoint := screenA104000Rows14080_14144++screenA104000Rows14144_14208
theorem screenA104000Block14080_14208 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14080 screenA104000Boundary14208 screenA104000Rows14080_14208 :=
  screenA104000Block14080_14144.append screenA104000Block14144_14208

def screenA104000Rows14208_14272 : List CellEndpoint := screenA104000Rows14208_14240++screenA104000Rows14240_14272
theorem screenA104000Block14208_14272 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14208 screenA104000Boundary14272 screenA104000Rows14208_14272 :=
  screenA104000Block14208_14240.append screenA104000Block14240_14272

def screenA104000Rows14272_14336 : List CellEndpoint := screenA104000Rows14272_14304++screenA104000Rows14304_14336
theorem screenA104000Block14272_14336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14272 screenA104000Boundary14336 screenA104000Rows14272_14336 :=
  screenA104000Block14272_14304.append screenA104000Block14304_14336

def screenA104000Rows14208_14336 : List CellEndpoint := screenA104000Rows14208_14272++screenA104000Rows14272_14336
theorem screenA104000Block14208_14336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14208 screenA104000Boundary14336 screenA104000Rows14208_14336 :=
  screenA104000Block14208_14272.append screenA104000Block14272_14336

def screenA104000Rows14080_14336 : List CellEndpoint := screenA104000Rows14080_14208++screenA104000Rows14208_14336
theorem screenA104000Block14080_14336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14080 screenA104000Boundary14336 screenA104000Rows14080_14336 :=
  screenA104000Block14080_14208.append screenA104000Block14208_14336

def screenA104000Rows13824_14336 : List CellEndpoint := screenA104000Rows13824_14080++screenA104000Rows14080_14336
theorem screenA104000Block13824_14336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13824 screenA104000Boundary14336 screenA104000Rows13824_14336 :=
  screenA104000Block13824_14080.append screenA104000Block14080_14336

end V8.RealModel.ScreenGrid
