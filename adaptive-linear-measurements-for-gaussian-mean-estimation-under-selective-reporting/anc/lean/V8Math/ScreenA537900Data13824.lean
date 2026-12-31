import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows13824_13856 : List CellEndpoint := [
  ⟨3567381,3851817⟩,
  ⟨3567341,3851781⟩,
  ⟨3567302,3851746⟩,
  ⟨3567262,3851711⟩,
  ⟨3567223,3851675⟩,
  ⟨3567183,3851640⟩,
  ⟨3567144,3851604⟩,
  ⟨3567104,3851569⟩,
  ⟨3567065,3851534⟩,
  ⟨3567025,3851498⟩,
  ⟨3566986,3851463⟩,
  ⟨3566946,3851427⟩,
  ⟨3566907,3851392⟩,
  ⟨3566867,3851357⟩,
  ⟨3566828,3851321⟩,
  ⟨3566788,3851286⟩,
  ⟨3566749,3851250⟩,
  ⟨3566710,3851215⟩,
  ⟨3566670,3851180⟩,
  ⟨3566631,3851144⟩,
  ⟨3566591,3851109⟩,
  ⟨3566552,3851074⟩,
  ⟨3566512,3851038⟩,
  ⟨3566473,3851003⟩,
  ⟨3566433,3850967⟩,
  ⟨3566394,3850932⟩,
  ⟨3566354,3850897⟩,
  ⟨3566315,3850861⟩,
  ⟨3566276,3850826⟩,
  ⟨3566236,3850791⟩,
  ⟨3566197,3850755⟩,
  ⟨3566157,3850720⟩
]

theorem screenA537900Block13824_13856 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13824 screenA537900Boundary13856 screenA537900Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13824 screenA537900Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13856_13888 : List CellEndpoint := [
  ⟨3566118,3850685⟩,
  ⟨3566078,3850649⟩,
  ⟨3566039,3850614⟩,
  ⟨3566000,3850579⟩,
  ⟨3565960,3850543⟩,
  ⟨3565921,3850508⟩,
  ⟨3565881,3850473⟩,
  ⟨3565842,3850437⟩,
  ⟨3565803,3850402⟩,
  ⟨3565763,3850367⟩,
  ⟨3565724,3850331⟩,
  ⟨3565684,3850296⟩,
  ⟨3565645,3850261⟩,
  ⟨3565606,3850225⟩,
  ⟨3565566,3850190⟩,
  ⟨3565527,3850155⟩,
  ⟨3565487,3850119⟩,
  ⟨3565448,3850084⟩,
  ⟨3565409,3850049⟩,
  ⟨3565369,3850013⟩,
  ⟨3565330,3849978⟩,
  ⟨3565290,3849943⟩,
  ⟨3565251,3849907⟩,
  ⟨3565212,3849872⟩,
  ⟨3565172,3849837⟩,
  ⟨3565133,3849802⟩,
  ⟨3565093,3849766⟩,
  ⟨3565054,3849731⟩,
  ⟨3565015,3849696⟩,
  ⟨3564975,3849660⟩,
  ⟨3564936,3849625⟩,
  ⟨3564897,3849590⟩
]

theorem screenA537900Block13856_13888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13856 screenA537900Boundary13888 screenA537900Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13856 screenA537900Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13888_13920 : List CellEndpoint := [
  ⟨3564857,3849555⟩,
  ⟨3564818,3849519⟩,
  ⟨3564779,3849484⟩,
  ⟨3564739,3849449⟩,
  ⟨3564700,3849414⟩,
  ⟨3564660,3849378⟩,
  ⟨3564621,3849343⟩,
  ⟨3564582,3849308⟩,
  ⟨3564542,3849272⟩,
  ⟨3564503,3849237⟩,
  ⟨3564464,3849202⟩,
  ⟨3564424,3849167⟩,
  ⟨3564385,3849131⟩,
  ⟨3564346,3849096⟩,
  ⟨3564306,3849061⟩,
  ⟨3564267,3849026⟩,
  ⟨3564228,3848991⟩,
  ⟨3564188,3848955⟩,
  ⟨3564149,3848920⟩,
  ⟨3564110,3848885⟩,
  ⟨3564071,3848850⟩,
  ⟨3564031,3848814⟩,
  ⟨3563992,3848779⟩,
  ⟨3563953,3848744⟩,
  ⟨3563913,3848709⟩,
  ⟨3563874,3848673⟩,
  ⟨3563835,3848638⟩,
  ⟨3563795,3848603⟩,
  ⟨3563756,3848568⟩,
  ⟨3563717,3848533⟩,
  ⟨3563678,3848497⟩,
  ⟨3563638,3848462⟩
]

theorem screenA537900Block13888_13920 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13888 screenA537900Boundary13920 screenA537900Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13888 screenA537900Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13920_13952 : List CellEndpoint := [
  ⟨3563599,3848427⟩,
  ⟨3563560,3848392⟩,
  ⟨3563520,3848357⟩,
  ⟨3563481,3848321⟩,
  ⟨3563442,3848286⟩,
  ⟨3563403,3848251⟩,
  ⟨3563363,3848216⟩,
  ⟨3563324,3848181⟩,
  ⟨3563285,3848145⟩,
  ⟨3563245,3848110⟩,
  ⟨3563206,3848075⟩,
  ⟨3563167,3848040⟩,
  ⟨3563128,3848005⟩,
  ⟨3563088,3847969⟩,
  ⟨3563049,3847934⟩,
  ⟨3563010,3847899⟩,
  ⟨3562971,3847864⟩,
  ⟨3562931,3847829⟩,
  ⟨3562892,3847794⟩,
  ⟨3562853,3847758⟩,
  ⟨3562814,3847723⟩,
  ⟨3562774,3847688⟩,
  ⟨3562735,3847653⟩,
  ⟨3562696,3847618⟩,
  ⟨3562657,3847583⟩,
  ⟨3562618,3847548⟩,
  ⟨3562578,3847512⟩,
  ⟨3562539,3847477⟩,
  ⟨3562500,3847442⟩,
  ⟨3562461,3847407⟩,
  ⟨3562421,3847372⟩,
  ⟨3562382,3847337⟩
]

theorem screenA537900Block13920_13952 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13920 screenA537900Boundary13952 screenA537900Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13920 screenA537900Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13952_13984 : List CellEndpoint := [
  ⟨3562343,3847302⟩,
  ⟨3562304,3847266⟩,
  ⟨3562265,3847231⟩,
  ⟨3562225,3847196⟩,
  ⟨3562186,3847161⟩,
  ⟨3562147,3847126⟩,
  ⟨3562108,3847091⟩,
  ⟨3562069,3847056⟩,
  ⟨3562029,3847021⟩,
  ⟨3561990,3846985⟩,
  ⟨3561951,3846950⟩,
  ⟨3561912,3846915⟩,
  ⟨3561873,3846880⟩,
  ⟨3561833,3846845⟩,
  ⟨3561794,3846810⟩,
  ⟨3561755,3846775⟩,
  ⟨3561716,3846740⟩,
  ⟨3561677,3846705⟩,
  ⟨3561638,3846670⟩,
  ⟨3561598,3846634⟩,
  ⟨3561559,3846599⟩,
  ⟨3561520,3846564⟩,
  ⟨3561481,3846529⟩,
  ⟨3561442,3846494⟩,
  ⟨3561402,3846459⟩,
  ⟨3561363,3846424⟩,
  ⟨3561324,3846389⟩,
  ⟨3561285,3846354⟩,
  ⟨3561246,3846319⟩,
  ⟨3561207,3846284⟩,
  ⟨3561168,3846249⟩,
  ⟨3561128,3846214⟩
]

theorem screenA537900Block13952_13984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13952 screenA537900Boundary13984 screenA537900Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13952 screenA537900Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13984_14016 : List CellEndpoint := [
  ⟨3561089,3846178⟩,
  ⟨3561050,3846143⟩,
  ⟨3561011,3846108⟩,
  ⟨3560972,3846073⟩,
  ⟨3560933,3846038⟩,
  ⟨3560894,3846003⟩,
  ⟨3560854,3845968⟩,
  ⟨3560815,3845933⟩,
  ⟨3560776,3845898⟩,
  ⟨3560737,3845863⟩,
  ⟨3560698,3845828⟩,
  ⟨3560659,3845793⟩,
  ⟨3560620,3845758⟩,
  ⟨3560581,3845723⟩,
  ⟨3560541,3845688⟩,
  ⟨3560502,3845653⟩,
  ⟨3560463,3845618⟩,
  ⟨3560424,3845583⟩,
  ⟨3560385,3845548⟩,
  ⟨3560346,3845513⟩,
  ⟨3560307,3845478⟩,
  ⟨3560268,3845443⟩,
  ⟨3560229,3845408⟩,
  ⟨3560190,3845373⟩,
  ⟨3560150,3845338⟩,
  ⟨3560111,3845303⟩,
  ⟨3560072,3845268⟩,
  ⟨3560033,3845233⟩,
  ⟨3559994,3845198⟩,
  ⟨3559955,3845163⟩,
  ⟨3559916,3845128⟩,
  ⟨3559877,3845093⟩
]

theorem screenA537900Block13984_14016 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13984 screenA537900Boundary14016 screenA537900Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 13984 screenA537900Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14016_14048 : List CellEndpoint := [
  ⟨3559838,3845058⟩,
  ⟨3559799,3845023⟩,
  ⟨3559760,3844988⟩,
  ⟨3559721,3844953⟩,
  ⟨3559682,3844918⟩,
  ⟨3559642,3844883⟩,
  ⟨3559603,3844848⟩,
  ⟨3559564,3844813⟩,
  ⟨3559525,3844778⟩,
  ⟨3559486,3844743⟩,
  ⟨3559447,3844708⟩,
  ⟨3559408,3844673⟩,
  ⟨3559369,3844638⟩,
  ⟨3559330,3844603⟩,
  ⟨3559291,3844568⟩,
  ⟨3559252,3844533⟩,
  ⟨3559213,3844498⟩,
  ⟨3559174,3844463⟩,
  ⟨3559135,3844428⟩,
  ⟨3559096,3844393⟩,
  ⟨3559057,3844358⟩,
  ⟨3559018,3844323⟩,
  ⟨3558979,3844288⟩,
  ⟨3558940,3844253⟩,
  ⟨3558901,3844219⟩,
  ⟨3558862,3844184⟩,
  ⟨3558823,3844149⟩,
  ⟨3558784,3844114⟩,
  ⟨3558744,3844079⟩,
  ⟨3558705,3844044⟩,
  ⟨3558666,3844009⟩,
  ⟨3558627,3843974⟩
]

theorem screenA537900Block14016_14048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14016 screenA537900Boundary14048 screenA537900Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14016 screenA537900Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14048_14080 : List CellEndpoint := [
  ⟨3558588,3843939⟩,
  ⟨3558549,3843904⟩,
  ⟨3558510,3843869⟩,
  ⟨3558471,3843834⟩,
  ⟨3558432,3843799⟩,
  ⟨3558393,3843765⟩,
  ⟨3558354,3843730⟩,
  ⟨3558315,3843695⟩,
  ⟨3558276,3843660⟩,
  ⟨3558237,3843625⟩,
  ⟨3558198,3843590⟩,
  ⟨3558159,3843555⟩,
  ⟨3558120,3843520⟩,
  ⟨3558082,3843485⟩,
  ⟨3558043,3843450⟩,
  ⟨3558004,3843416⟩,
  ⟨3557965,3843381⟩,
  ⟨3557926,3843346⟩,
  ⟨3557887,3843311⟩,
  ⟨3557848,3843276⟩,
  ⟨3557809,3843241⟩,
  ⟨3557770,3843206⟩,
  ⟨3557731,3843171⟩,
  ⟨3557692,3843137⟩,
  ⟨3557653,3843102⟩,
  ⟨3557614,3843067⟩,
  ⟨3557575,3843032⟩,
  ⟨3557536,3842997⟩,
  ⟨3557497,3842962⟩,
  ⟨3557458,3842927⟩,
  ⟨3557419,3842893⟩,
  ⟨3557380,3842858⟩
]

theorem screenA537900Block14048_14080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14048 screenA537900Boundary14080 screenA537900Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14048 screenA537900Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14080_14112 : List CellEndpoint := [
  ⟨3557341,3842823⟩,
  ⟨3557302,3842788⟩,
  ⟨3557263,3842753⟩,
  ⟨3557225,3842718⟩,
  ⟨3557186,3842683⟩,
  ⟨3557147,3842649⟩,
  ⟨3557108,3842614⟩,
  ⟨3557069,3842579⟩,
  ⟨3557030,3842544⟩,
  ⟨3556991,3842509⟩,
  ⟨3556952,3842474⟩,
  ⟨3556913,3842440⟩,
  ⟨3556874,3842405⟩,
  ⟨3556835,3842370⟩,
  ⟨3556796,3842335⟩,
  ⟨3556758,3842300⟩,
  ⟨3556719,3842265⟩,
  ⟨3556680,3842231⟩,
  ⟨3556641,3842196⟩,
  ⟨3556602,3842161⟩,
  ⟨3556563,3842126⟩,
  ⟨3556524,3842091⟩,
  ⟨3556485,3842057⟩,
  ⟨3556446,3842022⟩,
  ⟨3556407,3841987⟩,
  ⟨3556369,3841952⟩,
  ⟨3556330,3841917⟩,
  ⟨3556291,3841883⟩,
  ⟨3556252,3841848⟩,
  ⟨3556213,3841813⟩,
  ⟨3556174,3841778⟩,
  ⟨3556135,3841744⟩
]

theorem screenA537900Block14080_14112 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14080 screenA537900Boundary14112 screenA537900Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14080 screenA537900Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14112_14144 : List CellEndpoint := [
  ⟨3556096,3841709⟩,
  ⟨3556058,3841674⟩,
  ⟨3556019,3841639⟩,
  ⟨3555980,3841604⟩,
  ⟨3555941,3841570⟩,
  ⟨3555902,3841535⟩,
  ⟨3555863,3841500⟩,
  ⟨3555824,3841465⟩,
  ⟨3555786,3841431⟩,
  ⟨3555747,3841396⟩,
  ⟨3555708,3841361⟩,
  ⟨3555669,3841326⟩,
  ⟨3555630,3841292⟩,
  ⟨3555591,3841257⟩,
  ⟨3555552,3841222⟩,
  ⟨3555514,3841187⟩,
  ⟨3555475,3841153⟩,
  ⟨3555436,3841118⟩,
  ⟨3555397,3841083⟩,
  ⟨3555358,3841048⟩,
  ⟨3555319,3841014⟩,
  ⟨3555281,3840979⟩,
  ⟨3555242,3840944⟩,
  ⟨3555203,3840909⟩,
  ⟨3555164,3840875⟩,
  ⟨3555125,3840840⟩,
  ⟨3555087,3840805⟩,
  ⟨3555048,3840770⟩,
  ⟨3555009,3840736⟩,
  ⟨3554970,3840701⟩,
  ⟨3554931,3840666⟩,
  ⟨3554893,3840632⟩
]

theorem screenA537900Block14112_14144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14112 screenA537900Boundary14144 screenA537900Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14112 screenA537900Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14144_14176 : List CellEndpoint := [
  ⟨3554854,3840597⟩,
  ⟨3554815,3840562⟩,
  ⟨3554776,3840528⟩,
  ⟨3554737,3840493⟩,
  ⟨3554699,3840458⟩,
  ⟨3554660,3840423⟩,
  ⟨3554621,3840389⟩,
  ⟨3554582,3840354⟩,
  ⟨3554543,3840319⟩,
  ⟨3554505,3840285⟩,
  ⟨3554466,3840250⟩,
  ⟨3554427,3840215⟩,
  ⟨3554388,3840181⟩,
  ⟨3554350,3840146⟩,
  ⟨3554311,3840111⟩,
  ⟨3554272,3840077⟩,
  ⟨3554233,3840042⟩,
  ⟨3554194,3840007⟩,
  ⟨3554156,3839973⟩,
  ⟨3554117,3839938⟩,
  ⟨3554078,3839903⟩,
  ⟨3554039,3839868⟩,
  ⟨3554001,3839834⟩,
  ⟨3553962,3839799⟩,
  ⟨3553923,3839765⟩,
  ⟨3553884,3839730⟩,
  ⟨3553846,3839695⟩,
  ⟨3553807,3839661⟩,
  ⟨3553768,3839626⟩,
  ⟨3553730,3839591⟩,
  ⟨3553691,3839557⟩,
  ⟨3553652,3839522⟩
]

theorem screenA537900Block14144_14176 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14144 screenA537900Boundary14176 screenA537900Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14144 screenA537900Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14176_14208 : List CellEndpoint := [
  ⟨3553613,3839487⟩,
  ⟨3553575,3839453⟩,
  ⟨3553536,3839418⟩,
  ⟨3553497,3839383⟩,
  ⟨3553458,3839349⟩,
  ⟨3553420,3839314⟩,
  ⟨3553381,3839280⟩,
  ⟨3553342,3839245⟩,
  ⟨3553304,3839210⟩,
  ⟨3553265,3839176⟩,
  ⟨3553226,3839141⟩,
  ⟨3553187,3839106⟩,
  ⟨3553149,3839072⟩,
  ⟨3553110,3839037⟩,
  ⟨3553071,3839003⟩,
  ⟨3553033,3838968⟩,
  ⟨3552994,3838933⟩,
  ⟨3552955,3838899⟩,
  ⟨3552917,3838864⟩,
  ⟨3552878,3838830⟩,
  ⟨3552839,3838795⟩,
  ⟨3552800,3838760⟩,
  ⟨3552762,3838726⟩,
  ⟨3552723,3838691⟩,
  ⟨3552684,3838657⟩,
  ⟨3552646,3838622⟩,
  ⟨3552607,3838587⟩,
  ⟨3552568,3838553⟩,
  ⟨3552530,3838518⟩,
  ⟨3552491,3838484⟩,
  ⟨3552452,3838449⟩,
  ⟨3552414,3838415⟩
]

theorem screenA537900Block14176_14208 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14176 screenA537900Boundary14208 screenA537900Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14176 screenA537900Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14208_14240 : List CellEndpoint := [
  ⟨3552375,3838380⟩,
  ⟨3552336,3838345⟩,
  ⟨3552298,3838311⟩,
  ⟨3552259,3838276⟩,
  ⟨3552220,3838242⟩,
  ⟨3552182,3838207⟩,
  ⟨3552143,3838173⟩,
  ⟨3552104,3838138⟩,
  ⟨3552066,3838103⟩,
  ⟨3552027,3838069⟩,
  ⟨3551989,3838034⟩,
  ⟨3551950,3838000⟩,
  ⟨3551911,3837965⟩,
  ⟨3551873,3837931⟩,
  ⟨3551834,3837896⟩,
  ⟨3551795,3837862⟩,
  ⟨3551757,3837827⟩,
  ⟨3551718,3837793⟩,
  ⟨3551679,3837758⟩,
  ⟨3551641,3837723⟩,
  ⟨3551602,3837689⟩,
  ⟨3551564,3837654⟩,
  ⟨3551525,3837620⟩,
  ⟨3551486,3837585⟩,
  ⟨3551448,3837551⟩,
  ⟨3551409,3837516⟩,
  ⟨3551371,3837482⟩,
  ⟨3551332,3837447⟩,
  ⟨3551293,3837413⟩,
  ⟨3551255,3837378⟩,
  ⟨3551216,3837344⟩,
  ⟨3551177,3837309⟩
]

theorem screenA537900Block14208_14240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14208 screenA537900Boundary14240 screenA537900Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14208 screenA537900Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14240_14272 : List CellEndpoint := [
  ⟨3551139,3837275⟩,
  ⟨3551100,3837240⟩,
  ⟨3551062,3837206⟩,
  ⟨3551023,3837171⟩,
  ⟨3550985,3837137⟩,
  ⟨3550946,3837102⟩,
  ⟨3550907,3837068⟩,
  ⟨3550869,3837033⟩,
  ⟨3550830,3836999⟩,
  ⟨3550792,3836964⟩,
  ⟨3550753,3836930⟩,
  ⟨3550714,3836895⟩,
  ⟨3550676,3836861⟩,
  ⟨3550637,3836826⟩,
  ⟨3550599,3836792⟩,
  ⟨3550560,3836757⟩,
  ⟨3550522,3836723⟩,
  ⟨3550483,3836689⟩,
  ⟨3550444,3836654⟩,
  ⟨3550406,3836620⟩,
  ⟨3550367,3836585⟩,
  ⟨3550329,3836551⟩,
  ⟨3550290,3836516⟩,
  ⟨3550252,3836482⟩,
  ⟨3550213,3836447⟩,
  ⟨3550175,3836413⟩,
  ⟨3550136,3836378⟩,
  ⟨3550098,3836344⟩,
  ⟨3550059,3836310⟩,
  ⟨3550020,3836275⟩,
  ⟨3549982,3836241⟩,
  ⟨3549943,3836206⟩
]

theorem screenA537900Block14240_14272 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14240 screenA537900Boundary14272 screenA537900Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14240 screenA537900Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14272_14304 : List CellEndpoint := [
  ⟨3549905,3836172⟩,
  ⟨3549866,3836137⟩,
  ⟨3549828,3836103⟩,
  ⟨3549789,3836068⟩,
  ⟨3549751,3836034⟩,
  ⟨3549712,3836000⟩,
  ⟨3549674,3835965⟩,
  ⟨3549635,3835931⟩,
  ⟨3549597,3835896⟩,
  ⟨3549558,3835862⟩,
  ⟨3549520,3835828⟩,
  ⟨3549481,3835793⟩,
  ⟨3549443,3835759⟩,
  ⟨3549404,3835724⟩,
  ⟨3549366,3835690⟩,
  ⟨3549327,3835656⟩,
  ⟨3549289,3835621⟩,
  ⟨3549250,3835587⟩,
  ⟨3549212,3835552⟩,
  ⟨3549173,3835518⟩,
  ⟨3549135,3835484⟩,
  ⟨3549096,3835449⟩,
  ⟨3549058,3835415⟩,
  ⟨3549019,3835380⟩,
  ⟨3548981,3835346⟩,
  ⟨3548942,3835312⟩,
  ⟨3548904,3835277⟩,
  ⟨3548865,3835243⟩,
  ⟨3548827,3835208⟩,
  ⟨3548788,3835174⟩,
  ⟨3548750,3835140⟩,
  ⟨3548711,3835105⟩
]

theorem screenA537900Block14272_14304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14272 screenA537900Boundary14304 screenA537900Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14272 screenA537900Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14304_14336 : List CellEndpoint := [
  ⟨3548673,3835071⟩,
  ⟨3548635,3835037⟩,
  ⟨3548596,3835002⟩,
  ⟨3548558,3834968⟩,
  ⟨3548519,3834934⟩,
  ⟨3548481,3834899⟩,
  ⟨3548442,3834865⟩,
  ⟨3548404,3834830⟩,
  ⟨3548365,3834796⟩,
  ⟨3548327,3834762⟩,
  ⟨3548289,3834727⟩,
  ⟨3548250,3834693⟩,
  ⟨3548212,3834659⟩,
  ⟨3548173,3834624⟩,
  ⟨3548135,3834590⟩,
  ⟨3548096,3834556⟩,
  ⟨3548058,3834521⟩,
  ⟨3548020,3834487⟩,
  ⟨3547981,3834453⟩,
  ⟨3547943,3834418⟩,
  ⟨3547904,3834384⟩,
  ⟨3547866,3834350⟩,
  ⟨3547827,3834315⟩,
  ⟨3547789,3834281⟩,
  ⟨3547751,3834247⟩,
  ⟨3547712,3834213⟩,
  ⟨3547674,3834178⟩,
  ⟨3547635,3834144⟩,
  ⟨3547597,3834110⟩,
  ⟨3547559,3834075⟩,
  ⟨3547520,3834041⟩,
  ⟨3547482,3834007⟩
]

theorem screenA537900Block14304_14336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14304 screenA537900Boundary14336 screenA537900Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14304 screenA537900Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows13824_13888 : List CellEndpoint := screenA537900Rows13824_13856++screenA537900Rows13856_13888
theorem screenA537900Block13824_13888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13824 screenA537900Boundary13888 screenA537900Rows13824_13888 :=
  screenA537900Block13824_13856.append screenA537900Block13856_13888

def screenA537900Rows13888_13952 : List CellEndpoint := screenA537900Rows13888_13920++screenA537900Rows13920_13952
theorem screenA537900Block13888_13952 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13888 screenA537900Boundary13952 screenA537900Rows13888_13952 :=
  screenA537900Block13888_13920.append screenA537900Block13920_13952

def screenA537900Rows13824_13952 : List CellEndpoint := screenA537900Rows13824_13888++screenA537900Rows13888_13952
theorem screenA537900Block13824_13952 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13824 screenA537900Boundary13952 screenA537900Rows13824_13952 :=
  screenA537900Block13824_13888.append screenA537900Block13888_13952

def screenA537900Rows13952_14016 : List CellEndpoint := screenA537900Rows13952_13984++screenA537900Rows13984_14016
theorem screenA537900Block13952_14016 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13952 screenA537900Boundary14016 screenA537900Rows13952_14016 :=
  screenA537900Block13952_13984.append screenA537900Block13984_14016

def screenA537900Rows14016_14080 : List CellEndpoint := screenA537900Rows14016_14048++screenA537900Rows14048_14080
theorem screenA537900Block14016_14080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14016 screenA537900Boundary14080 screenA537900Rows14016_14080 :=
  screenA537900Block14016_14048.append screenA537900Block14048_14080

def screenA537900Rows13952_14080 : List CellEndpoint := screenA537900Rows13952_14016++screenA537900Rows14016_14080
theorem screenA537900Block13952_14080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13952 screenA537900Boundary14080 screenA537900Rows13952_14080 :=
  screenA537900Block13952_14016.append screenA537900Block14016_14080

def screenA537900Rows13824_14080 : List CellEndpoint := screenA537900Rows13824_13952++screenA537900Rows13952_14080
theorem screenA537900Block13824_14080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13824 screenA537900Boundary14080 screenA537900Rows13824_14080 :=
  screenA537900Block13824_13952.append screenA537900Block13952_14080

def screenA537900Rows14080_14144 : List CellEndpoint := screenA537900Rows14080_14112++screenA537900Rows14112_14144
theorem screenA537900Block14080_14144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14080 screenA537900Boundary14144 screenA537900Rows14080_14144 :=
  screenA537900Block14080_14112.append screenA537900Block14112_14144

def screenA537900Rows14144_14208 : List CellEndpoint := screenA537900Rows14144_14176++screenA537900Rows14176_14208
theorem screenA537900Block14144_14208 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14144 screenA537900Boundary14208 screenA537900Rows14144_14208 :=
  screenA537900Block14144_14176.append screenA537900Block14176_14208

def screenA537900Rows14080_14208 : List CellEndpoint := screenA537900Rows14080_14144++screenA537900Rows14144_14208
theorem screenA537900Block14080_14208 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14080 screenA537900Boundary14208 screenA537900Rows14080_14208 :=
  screenA537900Block14080_14144.append screenA537900Block14144_14208

def screenA537900Rows14208_14272 : List CellEndpoint := screenA537900Rows14208_14240++screenA537900Rows14240_14272
theorem screenA537900Block14208_14272 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14208 screenA537900Boundary14272 screenA537900Rows14208_14272 :=
  screenA537900Block14208_14240.append screenA537900Block14240_14272

def screenA537900Rows14272_14336 : List CellEndpoint := screenA537900Rows14272_14304++screenA537900Rows14304_14336
theorem screenA537900Block14272_14336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14272 screenA537900Boundary14336 screenA537900Rows14272_14336 :=
  screenA537900Block14272_14304.append screenA537900Block14304_14336

def screenA537900Rows14208_14336 : List CellEndpoint := screenA537900Rows14208_14272++screenA537900Rows14272_14336
theorem screenA537900Block14208_14336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14208 screenA537900Boundary14336 screenA537900Rows14208_14336 :=
  screenA537900Block14208_14272.append screenA537900Block14272_14336

def screenA537900Rows14080_14336 : List CellEndpoint := screenA537900Rows14080_14208++screenA537900Rows14208_14336
theorem screenA537900Block14080_14336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14080 screenA537900Boundary14336 screenA537900Rows14080_14336 :=
  screenA537900Block14080_14208.append screenA537900Block14208_14336

def screenA537900Rows13824_14336 : List CellEndpoint := screenA537900Rows13824_14080++screenA537900Rows14080_14336
theorem screenA537900Block13824_14336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13824 screenA537900Boundary14336 screenA537900Rows13824_14336 :=
  screenA537900Block13824_14080.append screenA537900Block14080_14336

end V8.RealModel.ScreenGrid
