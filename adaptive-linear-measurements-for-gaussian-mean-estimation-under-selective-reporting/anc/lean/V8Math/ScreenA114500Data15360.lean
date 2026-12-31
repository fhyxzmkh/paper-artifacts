import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows15360_15392 : List CellEndpoint := [
  ⟨3041264,3370883⟩,
  ⟨3041222,3370847⟩,
  ⟨3041180,3370811⟩,
  ⟨3041139,3370775⟩,
  ⟨3041097,3370740⟩,
  ⟨3041055,3370704⟩,
  ⟨3041013,3370668⟩,
  ⟨3040972,3370632⟩,
  ⟨3040930,3370596⟩,
  ⟨3040888,3370560⟩,
  ⟨3040846,3370524⟩,
  ⟨3040805,3370489⟩,
  ⟨3040763,3370453⟩,
  ⟨3040721,3370417⟩,
  ⟨3040679,3370381⟩,
  ⟨3040638,3370345⟩,
  ⟨3040596,3370309⟩,
  ⟨3040554,3370274⟩,
  ⟨3040513,3370238⟩,
  ⟨3040471,3370202⟩,
  ⟨3040429,3370166⟩,
  ⟨3040387,3370130⟩,
  ⟨3040346,3370094⟩,
  ⟨3040304,3370059⟩,
  ⟨3040262,3370023⟩,
  ⟨3040220,3369987⟩,
  ⟨3040179,3369951⟩,
  ⟨3040137,3369915⟩,
  ⟨3040095,3369879⟩,
  ⟨3040054,3369844⟩,
  ⟨3040012,3369808⟩,
  ⟨3039970,3369772⟩
]

theorem screenA114500Block15360_15392 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15360 screenA114500Boundary15392 screenA114500Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15360 screenA114500Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15392_15424 : List CellEndpoint := [
  ⟨3039928,3369736⟩,
  ⟨3039887,3369700⟩,
  ⟨3039845,3369665⟩,
  ⟨3039803,3369629⟩,
  ⟨3039762,3369593⟩,
  ⟨3039720,3369557⟩,
  ⟨3039678,3369521⟩,
  ⟨3039637,3369486⟩,
  ⟨3039595,3369450⟩,
  ⟨3039553,3369414⟩,
  ⟨3039512,3369378⟩,
  ⟨3039470,3369342⟩,
  ⟨3039428,3369307⟩,
  ⟨3039387,3369271⟩,
  ⟨3039345,3369235⟩,
  ⟨3039303,3369199⟩,
  ⟨3039261,3369163⟩,
  ⟨3039220,3369128⟩,
  ⟨3039178,3369092⟩,
  ⟨3039136,3369056⟩,
  ⟨3039095,3369020⟩,
  ⟨3039053,3368985⟩,
  ⟨3039011,3368949⟩,
  ⟨3038970,3368913⟩,
  ⟨3038928,3368877⟩,
  ⟨3038887,3368842⟩,
  ⟨3038845,3368806⟩,
  ⟨3038803,3368770⟩,
  ⟨3038762,3368734⟩,
  ⟨3038720,3368699⟩,
  ⟨3038678,3368663⟩,
  ⟨3038637,3368627⟩
]

theorem screenA114500Block15392_15424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15392 screenA114500Boundary15424 screenA114500Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15392 screenA114500Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15424_15456 : List CellEndpoint := [
  ⟨3038595,3368591⟩,
  ⟨3038553,3368556⟩,
  ⟨3038512,3368520⟩,
  ⟨3038470,3368484⟩,
  ⟨3038428,3368448⟩,
  ⟨3038387,3368413⟩,
  ⟨3038345,3368377⟩,
  ⟨3038304,3368341⟩,
  ⟨3038262,3368305⟩,
  ⟨3038220,3368270⟩,
  ⟨3038179,3368234⟩,
  ⟨3038137,3368198⟩,
  ⟨3038095,3368163⟩,
  ⟨3038054,3368127⟩,
  ⟨3038012,3368091⟩,
  ⟨3037971,3368055⟩,
  ⟨3037929,3368020⟩,
  ⟨3037887,3367984⟩,
  ⟨3037846,3367948⟩,
  ⟨3037804,3367913⟩,
  ⟨3037763,3367877⟩,
  ⟨3037721,3367841⟩,
  ⟨3037679,3367805⟩,
  ⟨3037638,3367770⟩,
  ⟨3037596,3367734⟩,
  ⟨3037555,3367698⟩,
  ⟨3037513,3367663⟩,
  ⟨3037471,3367627⟩,
  ⟨3037430,3367591⟩,
  ⟨3037388,3367556⟩,
  ⟨3037347,3367520⟩,
  ⟨3037305,3367484⟩
]

theorem screenA114500Block15424_15456 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15424 screenA114500Boundary15456 screenA114500Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15424 screenA114500Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15456_15488 : List CellEndpoint := [
  ⟨3037263,3367449⟩,
  ⟨3037222,3367413⟩,
  ⟨3037180,3367377⟩,
  ⟨3037139,3367342⟩,
  ⟨3037097,3367306⟩,
  ⟨3037055,3367270⟩,
  ⟨3037014,3367234⟩,
  ⟨3036972,3367199⟩,
  ⟨3036931,3367163⟩,
  ⟨3036889,3367127⟩,
  ⟨3036848,3367092⟩,
  ⟨3036806,3367056⟩,
  ⟨3036765,3367021⟩,
  ⟨3036723,3366985⟩,
  ⟨3036681,3366949⟩,
  ⟨3036640,3366914⟩,
  ⟨3036598,3366878⟩,
  ⟨3036557,3366842⟩,
  ⟨3036515,3366807⟩,
  ⟨3036474,3366771⟩,
  ⟨3036432,3366735⟩,
  ⟨3036391,3366700⟩,
  ⟨3036349,3366664⟩,
  ⟨3036307,3366628⟩,
  ⟨3036266,3366593⟩,
  ⟨3036224,3366557⟩,
  ⟨3036183,3366522⟩,
  ⟨3036141,3366486⟩,
  ⟨3036100,3366450⟩,
  ⟨3036058,3366415⟩,
  ⟨3036017,3366379⟩,
  ⟨3035975,3366343⟩
]

theorem screenA114500Block15456_15488 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15456 screenA114500Boundary15488 screenA114500Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15456 screenA114500Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15488_15520 : List CellEndpoint := [
  ⟨3035934,3366308⟩,
  ⟨3035892,3366272⟩,
  ⟨3035851,3366237⟩,
  ⟨3035809,3366201⟩,
  ⟨3035768,3366165⟩,
  ⟨3035726,3366130⟩,
  ⟨3035685,3366094⟩,
  ⟨3035643,3366058⟩,
  ⟨3035602,3366023⟩,
  ⟨3035560,3365987⟩,
  ⟨3035519,3365952⟩,
  ⟨3035477,3365916⟩,
  ⟨3035436,3365880⟩,
  ⟨3035394,3365845⟩,
  ⟨3035353,3365809⟩,
  ⟨3035311,3365774⟩,
  ⟨3035270,3365738⟩,
  ⟨3035228,3365703⟩,
  ⟨3035187,3365667⟩,
  ⟨3035145,3365631⟩,
  ⟨3035104,3365596⟩,
  ⟨3035062,3365560⟩,
  ⟨3035021,3365525⟩,
  ⟨3034979,3365489⟩,
  ⟨3034938,3365454⟩,
  ⟨3034896,3365418⟩,
  ⟨3034855,3365382⟩,
  ⟨3034813,3365347⟩,
  ⟨3034772,3365311⟩,
  ⟨3034730,3365276⟩,
  ⟨3034689,3365240⟩,
  ⟨3034647,3365205⟩
]

theorem screenA114500Block15488_15520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15488 screenA114500Boundary15520 screenA114500Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15488 screenA114500Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15520_15552 : List CellEndpoint := [
  ⟨3034606,3365169⟩,
  ⟨3034564,3365133⟩,
  ⟨3034523,3365098⟩,
  ⟨3034481,3365062⟩,
  ⟨3034440,3365027⟩,
  ⟨3034399,3364991⟩,
  ⟨3034357,3364956⟩,
  ⟨3034316,3364920⟩,
  ⟨3034274,3364885⟩,
  ⟨3034233,3364849⟩,
  ⟨3034191,3364814⟩,
  ⟨3034150,3364778⟩,
  ⟨3034108,3364743⟩,
  ⟨3034067,3364707⟩,
  ⟨3034026,3364671⟩,
  ⟨3033984,3364636⟩,
  ⟨3033943,3364600⟩,
  ⟨3033901,3364565⟩,
  ⟨3033860,3364529⟩,
  ⟨3033818,3364494⟩,
  ⟨3033777,3364458⟩,
  ⟨3033736,3364423⟩,
  ⟨3033694,3364387⟩,
  ⟨3033653,3364352⟩,
  ⟨3033611,3364316⟩,
  ⟨3033570,3364281⟩,
  ⟨3033528,3364245⟩,
  ⟨3033487,3364210⟩,
  ⟨3033446,3364174⟩,
  ⟨3033404,3364139⟩,
  ⟨3033363,3364103⟩,
  ⟨3033321,3364068⟩
]

theorem screenA114500Block15520_15552 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15520 screenA114500Boundary15552 screenA114500Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15520 screenA114500Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15552_15584 : List CellEndpoint := [
  ⟨3033280,3364032⟩,
  ⟨3033239,3363997⟩,
  ⟨3033197,3363961⟩,
  ⟨3033156,3363926⟩,
  ⟨3033114,3363890⟩,
  ⟨3033073,3363855⟩,
  ⟨3033032,3363819⟩,
  ⟨3032990,3363784⟩,
  ⟨3032949,3363748⟩,
  ⟨3032907,3363713⟩,
  ⟨3032866,3363677⟩,
  ⟨3032825,3363642⟩,
  ⟨3032783,3363607⟩,
  ⟨3032742,3363571⟩,
  ⟨3032701,3363536⟩,
  ⟨3032659,3363500⟩,
  ⟨3032618,3363465⟩,
  ⟨3032576,3363429⟩,
  ⟨3032535,3363394⟩,
  ⟨3032494,3363358⟩,
  ⟨3032452,3363323⟩,
  ⟨3032411,3363287⟩,
  ⟨3032370,3363252⟩,
  ⟨3032328,3363216⟩,
  ⟨3032287,3363181⟩,
  ⟨3032246,3363146⟩,
  ⟨3032204,3363110⟩,
  ⟨3032163,3363075⟩,
  ⟨3032122,3363039⟩,
  ⟨3032080,3363004⟩,
  ⟨3032039,3362968⟩,
  ⟨3031998,3362933⟩
]

theorem screenA114500Block15552_15584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15552 screenA114500Boundary15584 screenA114500Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15552 screenA114500Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15584_15616 : List CellEndpoint := [
  ⟨3031956,3362898⟩,
  ⟨3031915,3362862⟩,
  ⟨3031874,3362827⟩,
  ⟨3031832,3362791⟩,
  ⟨3031791,3362756⟩,
  ⟨3031750,3362720⟩,
  ⟨3031708,3362685⟩,
  ⟨3031667,3362650⟩,
  ⟨3031626,3362614⟩,
  ⟨3031584,3362579⟩,
  ⟨3031543,3362543⟩,
  ⟨3031502,3362508⟩,
  ⟨3031460,3362473⟩,
  ⟨3031419,3362437⟩,
  ⟨3031378,3362402⟩,
  ⟨3031336,3362366⟩,
  ⟨3031295,3362331⟩,
  ⟨3031254,3362296⟩,
  ⟨3031212,3362260⟩,
  ⟨3031171,3362225⟩,
  ⟨3031130,3362189⟩,
  ⟨3031088,3362154⟩,
  ⟨3031047,3362119⟩,
  ⟨3031006,3362083⟩,
  ⟨3030965,3362048⟩,
  ⟨3030923,3362012⟩,
  ⟨3030882,3361977⟩,
  ⟨3030841,3361942⟩,
  ⟨3030799,3361906⟩,
  ⟨3030758,3361871⟩,
  ⟨3030717,3361836⟩,
  ⟨3030675,3361800⟩
]

theorem screenA114500Block15584_15616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15584 screenA114500Boundary15616 screenA114500Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15584 screenA114500Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15616_15648 : List CellEndpoint := [
  ⟨3030634,3361765⟩,
  ⟨3030593,3361729⟩,
  ⟨3030552,3361694⟩,
  ⟨3030510,3361659⟩,
  ⟨3030469,3361623⟩,
  ⟨3030428,3361588⟩,
  ⟨3030386,3361553⟩,
  ⟨3030345,3361517⟩,
  ⟨3030304,3361482⟩,
  ⟨3030263,3361447⟩,
  ⟨3030221,3361411⟩,
  ⟨3030180,3361376⟩,
  ⟨3030139,3361341⟩,
  ⟨3030098,3361305⟩,
  ⟨3030056,3361270⟩,
  ⟨3030015,3361234⟩,
  ⟨3029974,3361199⟩,
  ⟨3029933,3361164⟩,
  ⟨3029891,3361128⟩,
  ⟨3029850,3361093⟩,
  ⟨3029809,3361058⟩,
  ⟨3029768,3361023⟩,
  ⟨3029726,3360987⟩,
  ⟨3029685,3360952⟩,
  ⟨3029644,3360917⟩,
  ⟨3029603,3360881⟩,
  ⟨3029561,3360846⟩,
  ⟨3029520,3360811⟩,
  ⟨3029479,3360775⟩,
  ⟨3029438,3360740⟩,
  ⟨3029396,3360705⟩,
  ⟨3029355,3360669⟩
]

theorem screenA114500Block15616_15648 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15616 screenA114500Boundary15648 screenA114500Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15616 screenA114500Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15648_15680 : List CellEndpoint := [
  ⟨3029314,3360634⟩,
  ⟨3029273,3360599⟩,
  ⟨3029231,3360563⟩,
  ⟨3029190,3360528⟩,
  ⟨3029149,3360493⟩,
  ⟨3029108,3360458⟩,
  ⟨3029067,3360422⟩,
  ⟨3029025,3360387⟩,
  ⟨3028984,3360352⟩,
  ⟨3028943,3360316⟩,
  ⟨3028902,3360281⟩,
  ⟨3028861,3360246⟩,
  ⟨3028819,3360211⟩,
  ⟨3028778,3360175⟩,
  ⟨3028737,3360140⟩,
  ⟨3028696,3360105⟩,
  ⟨3028654,3360069⟩,
  ⟨3028613,3360034⟩,
  ⟨3028572,3359999⟩,
  ⟨3028531,3359964⟩,
  ⟨3028490,3359928⟩,
  ⟨3028449,3359893⟩,
  ⟨3028407,3359858⟩,
  ⟨3028366,3359823⟩,
  ⟨3028325,3359787⟩,
  ⟨3028284,3359752⟩,
  ⟨3028243,3359717⟩,
  ⟨3028201,3359681⟩,
  ⟨3028160,3359646⟩,
  ⟨3028119,3359611⟩,
  ⟨3028078,3359576⟩,
  ⟨3028037,3359540⟩
]

theorem screenA114500Block15648_15680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15648 screenA114500Boundary15680 screenA114500Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15648 screenA114500Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15680_15712 : List CellEndpoint := [
  ⟨3027996,3359505⟩,
  ⟨3027954,3359470⟩,
  ⟨3027913,3359435⟩,
  ⟨3027872,3359400⟩,
  ⟨3027831,3359364⟩,
  ⟨3027790,3359329⟩,
  ⟨3027749,3359294⟩,
  ⟨3027707,3359259⟩,
  ⟨3027666,3359223⟩,
  ⟨3027625,3359188⟩,
  ⟨3027584,3359153⟩,
  ⟨3027543,3359118⟩,
  ⟨3027502,3359082⟩,
  ⟨3027461,3359047⟩,
  ⟨3027419,3359012⟩,
  ⟨3027378,3358977⟩,
  ⟨3027337,3358942⟩,
  ⟨3027296,3358906⟩,
  ⟨3027255,3358871⟩,
  ⟨3027214,3358836⟩,
  ⟨3027173,3358801⟩,
  ⟨3027132,3358766⟩,
  ⟨3027090,3358730⟩,
  ⟨3027049,3358695⟩,
  ⟨3027008,3358660⟩,
  ⟨3026967,3358625⟩,
  ⟨3026926,3358590⟩,
  ⟨3026885,3358554⟩,
  ⟨3026844,3358519⟩,
  ⟨3026803,3358484⟩,
  ⟨3026761,3358449⟩,
  ⟨3026720,3358414⟩
]

theorem screenA114500Block15680_15712 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15680 screenA114500Boundary15712 screenA114500Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15680 screenA114500Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15712_15744 : List CellEndpoint := [
  ⟨3026679,3358378⟩,
  ⟨3026638,3358343⟩,
  ⟨3026597,3358308⟩,
  ⟨3026556,3358273⟩,
  ⟨3026515,3358238⟩,
  ⟨3026474,3358203⟩,
  ⟨3026433,3358167⟩,
  ⟨3026392,3358132⟩,
  ⟨3026350,3358097⟩,
  ⟨3026309,3358062⟩,
  ⟨3026268,3358027⟩,
  ⟨3026227,3357992⟩,
  ⟨3026186,3357956⟩,
  ⟨3026145,3357921⟩,
  ⟨3026104,3357886⟩,
  ⟨3026063,3357851⟩,
  ⟨3026022,3357816⟩,
  ⟨3025981,3357781⟩,
  ⟨3025940,3357745⟩,
  ⟨3025899,3357710⟩,
  ⟨3025858,3357675⟩,
  ⟨3025816,3357640⟩,
  ⟨3025775,3357605⟩,
  ⟨3025734,3357570⟩,
  ⟨3025693,3357535⟩,
  ⟨3025652,3357499⟩,
  ⟨3025611,3357464⟩,
  ⟨3025570,3357429⟩,
  ⟨3025529,3357394⟩,
  ⟨3025488,3357359⟩,
  ⟨3025447,3357324⟩,
  ⟨3025406,3357289⟩
]

theorem screenA114500Block15712_15744 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15712 screenA114500Boundary15744 screenA114500Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15712 screenA114500Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15744_15776 : List CellEndpoint := [
  ⟨3025365,3357254⟩,
  ⟨3025324,3357218⟩,
  ⟨3025283,3357183⟩,
  ⟨3025242,3357148⟩,
  ⟨3025201,3357113⟩,
  ⟨3025160,3357078⟩,
  ⟨3025119,3357043⟩,
  ⟨3025078,3357008⟩,
  ⟨3025036,3356973⟩,
  ⟨3024995,3356938⟩,
  ⟨3024954,3356902⟩,
  ⟨3024913,3356867⟩,
  ⟨3024872,3356832⟩,
  ⟨3024831,3356797⟩,
  ⟨3024790,3356762⟩,
  ⟨3024749,3356727⟩,
  ⟨3024708,3356692⟩,
  ⟨3024667,3356657⟩,
  ⟨3024626,3356622⟩,
  ⟨3024585,3356587⟩,
  ⟨3024544,3356552⟩,
  ⟨3024503,3356516⟩,
  ⟨3024462,3356481⟩,
  ⟨3024421,3356446⟩,
  ⟨3024380,3356411⟩,
  ⟨3024339,3356376⟩,
  ⟨3024298,3356341⟩,
  ⟨3024257,3356306⟩,
  ⟨3024216,3356271⟩,
  ⟨3024175,3356236⟩,
  ⟨3024134,3356201⟩,
  ⟨3024093,3356166⟩
]

theorem screenA114500Block15744_15776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15744 screenA114500Boundary15776 screenA114500Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15744 screenA114500Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15776_15808 : List CellEndpoint := [
  ⟨3024052,3356131⟩,
  ⟨3024011,3356096⟩,
  ⟨3023970,3356061⟩,
  ⟨3023929,3356026⟩,
  ⟨3023888,3355990⟩,
  ⟨3023847,3355955⟩,
  ⟨3023806,3355920⟩,
  ⟨3023765,3355885⟩,
  ⟨3023724,3355850⟩,
  ⟨3023683,3355815⟩,
  ⟨3023642,3355780⟩,
  ⟨3023601,3355745⟩,
  ⟨3023560,3355710⟩,
  ⟨3023519,3355675⟩,
  ⟨3023478,3355640⟩,
  ⟨3023437,3355605⟩,
  ⟨3023396,3355570⟩,
  ⟨3023355,3355535⟩,
  ⟨3023315,3355500⟩,
  ⟨3023274,3355465⟩,
  ⟨3023233,3355430⟩,
  ⟨3023192,3355395⟩,
  ⟨3023151,3355360⟩,
  ⟨3023110,3355325⟩,
  ⟨3023069,3355290⟩,
  ⟨3023028,3355255⟩,
  ⟨3022987,3355220⟩,
  ⟨3022946,3355185⟩,
  ⟨3022905,3355150⟩,
  ⟨3022864,3355115⟩,
  ⟨3022823,3355080⟩,
  ⟨3022782,3355045⟩
]

theorem screenA114500Block15776_15808 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15776 screenA114500Boundary15808 screenA114500Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15776 screenA114500Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15808_15840 : List CellEndpoint := [
  ⟨3022741,3355010⟩,
  ⟨3022700,3354975⟩,
  ⟨3022659,3354940⟩,
  ⟨3022618,3354905⟩,
  ⟨3022578,3354870⟩,
  ⟨3022537,3354835⟩,
  ⟨3022496,3354800⟩,
  ⟨3022455,3354765⟩,
  ⟨3022414,3354730⟩,
  ⟨3022373,3354695⟩,
  ⟨3022332,3354660⟩,
  ⟨3022291,3354625⟩,
  ⟨3022250,3354590⟩,
  ⟨3022209,3354555⟩,
  ⟨3022168,3354520⟩,
  ⟨3022127,3354485⟩,
  ⟨3022087,3354450⟩,
  ⟨3022046,3354415⟩,
  ⟨3022005,3354380⟩,
  ⟨3021964,3354345⟩,
  ⟨3021923,3354310⟩,
  ⟨3021882,3354275⟩,
  ⟨3021841,3354240⟩,
  ⟨3021800,3354205⟩,
  ⟨3021759,3354170⟩,
  ⟨3021718,3354135⟩,
  ⟨3021678,3354100⟩,
  ⟨3021637,3354065⟩,
  ⟨3021596,3354031⟩,
  ⟨3021555,3353996⟩,
  ⟨3021514,3353961⟩,
  ⟨3021473,3353926⟩
]

theorem screenA114500Block15808_15840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15808 screenA114500Boundary15840 screenA114500Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15808 screenA114500Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15840_15872 : List CellEndpoint := [
  ⟨3021432,3353891⟩,
  ⟨3021391,3353856⟩,
  ⟨3021351,3353821⟩,
  ⟨3021310,3353786⟩,
  ⟨3021269,3353751⟩,
  ⟨3021228,3353716⟩,
  ⟨3021187,3353681⟩,
  ⟨3021146,3353646⟩,
  ⟨3021105,3353611⟩,
  ⟨3021064,3353576⟩,
  ⟨3021024,3353541⟩,
  ⟨3020983,3353507⟩,
  ⟨3020942,3353472⟩,
  ⟨3020901,3353437⟩,
  ⟨3020860,3353402⟩,
  ⟨3020819,3353367⟩,
  ⟨3020778,3353332⟩,
  ⟨3020738,3353297⟩,
  ⟨3020697,3353262⟩,
  ⟨3020656,3353227⟩,
  ⟨3020615,3353192⟩,
  ⟨3020574,3353157⟩,
  ⟨3020533,3353123⟩,
  ⟨3020493,3353088⟩,
  ⟨3020452,3353053⟩,
  ⟨3020411,3353018⟩,
  ⟨3020370,3352983⟩,
  ⟨3020329,3352948⟩,
  ⟨3020288,3352913⟩,
  ⟨3020248,3352878⟩,
  ⟨3020207,3352843⟩,
  ⟨3020166,3352809⟩
]

theorem screenA114500Block15840_15872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15840 screenA114500Boundary15872 screenA114500Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15840 screenA114500Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15360_15424 : List CellEndpoint := screenA114500Rows15360_15392++screenA114500Rows15392_15424
theorem screenA114500Block15360_15424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15360 screenA114500Boundary15424 screenA114500Rows15360_15424 :=
  screenA114500Block15360_15392.append screenA114500Block15392_15424

def screenA114500Rows15424_15488 : List CellEndpoint := screenA114500Rows15424_15456++screenA114500Rows15456_15488
theorem screenA114500Block15424_15488 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15424 screenA114500Boundary15488 screenA114500Rows15424_15488 :=
  screenA114500Block15424_15456.append screenA114500Block15456_15488

def screenA114500Rows15360_15488 : List CellEndpoint := screenA114500Rows15360_15424++screenA114500Rows15424_15488
theorem screenA114500Block15360_15488 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15360 screenA114500Boundary15488 screenA114500Rows15360_15488 :=
  screenA114500Block15360_15424.append screenA114500Block15424_15488

def screenA114500Rows15488_15552 : List CellEndpoint := screenA114500Rows15488_15520++screenA114500Rows15520_15552
theorem screenA114500Block15488_15552 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15488 screenA114500Boundary15552 screenA114500Rows15488_15552 :=
  screenA114500Block15488_15520.append screenA114500Block15520_15552

def screenA114500Rows15552_15616 : List CellEndpoint := screenA114500Rows15552_15584++screenA114500Rows15584_15616
theorem screenA114500Block15552_15616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15552 screenA114500Boundary15616 screenA114500Rows15552_15616 :=
  screenA114500Block15552_15584.append screenA114500Block15584_15616

def screenA114500Rows15488_15616 : List CellEndpoint := screenA114500Rows15488_15552++screenA114500Rows15552_15616
theorem screenA114500Block15488_15616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15488 screenA114500Boundary15616 screenA114500Rows15488_15616 :=
  screenA114500Block15488_15552.append screenA114500Block15552_15616

def screenA114500Rows15360_15616 : List CellEndpoint := screenA114500Rows15360_15488++screenA114500Rows15488_15616
theorem screenA114500Block15360_15616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15360 screenA114500Boundary15616 screenA114500Rows15360_15616 :=
  screenA114500Block15360_15488.append screenA114500Block15488_15616

def screenA114500Rows15616_15680 : List CellEndpoint := screenA114500Rows15616_15648++screenA114500Rows15648_15680
theorem screenA114500Block15616_15680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15616 screenA114500Boundary15680 screenA114500Rows15616_15680 :=
  screenA114500Block15616_15648.append screenA114500Block15648_15680

def screenA114500Rows15680_15744 : List CellEndpoint := screenA114500Rows15680_15712++screenA114500Rows15712_15744
theorem screenA114500Block15680_15744 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15680 screenA114500Boundary15744 screenA114500Rows15680_15744 :=
  screenA114500Block15680_15712.append screenA114500Block15712_15744

def screenA114500Rows15616_15744 : List CellEndpoint := screenA114500Rows15616_15680++screenA114500Rows15680_15744
theorem screenA114500Block15616_15744 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15616 screenA114500Boundary15744 screenA114500Rows15616_15744 :=
  screenA114500Block15616_15680.append screenA114500Block15680_15744

def screenA114500Rows15744_15808 : List CellEndpoint := screenA114500Rows15744_15776++screenA114500Rows15776_15808
theorem screenA114500Block15744_15808 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15744 screenA114500Boundary15808 screenA114500Rows15744_15808 :=
  screenA114500Block15744_15776.append screenA114500Block15776_15808

def screenA114500Rows15808_15872 : List CellEndpoint := screenA114500Rows15808_15840++screenA114500Rows15840_15872
theorem screenA114500Block15808_15872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15808 screenA114500Boundary15872 screenA114500Rows15808_15872 :=
  screenA114500Block15808_15840.append screenA114500Block15840_15872

def screenA114500Rows15744_15872 : List CellEndpoint := screenA114500Rows15744_15808++screenA114500Rows15808_15872
theorem screenA114500Block15744_15872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15744 screenA114500Boundary15872 screenA114500Rows15744_15872 :=
  screenA114500Block15744_15808.append screenA114500Block15808_15872

def screenA114500Rows15616_15872 : List CellEndpoint := screenA114500Rows15616_15744++screenA114500Rows15744_15872
theorem screenA114500Block15616_15872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15616 screenA114500Boundary15872 screenA114500Rows15616_15872 :=
  screenA114500Block15616_15744.append screenA114500Block15744_15872

def screenA114500Rows15360_15872 : List CellEndpoint := screenA114500Rows15360_15616++screenA114500Rows15616_15872
theorem screenA114500Block15360_15872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15360 screenA114500Boundary15872 screenA114500Rows15360_15872 :=
  screenA114500Block15360_15616.append screenA114500Block15616_15872

end V8.RealModel.ScreenGrid
