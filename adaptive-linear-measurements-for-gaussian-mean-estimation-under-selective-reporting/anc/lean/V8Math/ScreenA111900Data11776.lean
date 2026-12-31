import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows11776_11808 : List CellEndpoint := [
  ⟨3198364,3508276⟩,
  ⟨3198313,3508231⟩,
  ⟨3198263,3508186⟩,
  ⟨3198212,3508141⟩,
  ⟨3198161,3508096⟩,
  ⟨3198110,3508050⟩,
  ⟨3198060,3508005⟩,
  ⟨3198009,3507960⟩,
  ⟨3197958,3507915⟩,
  ⟨3197907,3507870⟩,
  ⟨3197857,3507825⟩,
  ⟨3197806,3507780⟩,
  ⟨3197755,3507734⟩,
  ⟨3197704,3507689⟩,
  ⟨3197653,3507644⟩,
  ⟨3197603,3507599⟩,
  ⟨3197552,3507554⟩,
  ⟨3197501,3507509⟩,
  ⟨3197450,3507464⟩,
  ⟨3197400,3507419⟩,
  ⟨3197349,3507373⟩,
  ⟨3197298,3507328⟩,
  ⟨3197248,3507283⟩,
  ⟨3197197,3507238⟩,
  ⟨3197146,3507193⟩,
  ⟨3197095,3507148⟩,
  ⟨3197045,3507103⟩,
  ⟨3196994,3507058⟩,
  ⟨3196943,3507013⟩,
  ⟨3196893,3506968⟩,
  ⟨3196842,3506922⟩,
  ⟨3196791,3506877⟩
]

theorem screenA111900Block11776_11808 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11776 screenA111900Boundary11808 screenA111900Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11776 screenA111900Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11808_11840 : List CellEndpoint := [
  ⟨3196740,3506832⟩,
  ⟨3196690,3506787⟩,
  ⟨3196639,3506742⟩,
  ⟨3196588,3506697⟩,
  ⟨3196538,3506652⟩,
  ⟨3196487,3506607⟩,
  ⟨3196436,3506562⟩,
  ⟨3196386,3506517⟩,
  ⟨3196335,3506472⟩,
  ⟨3196284,3506427⟩,
  ⟨3196234,3506382⟩,
  ⟨3196183,3506337⟩,
  ⟨3196132,3506292⟩,
  ⟨3196082,3506247⟩,
  ⟨3196031,3506202⟩,
  ⟨3195980,3506157⟩,
  ⟨3195930,3506112⟩,
  ⟨3195879,3506067⟩,
  ⟨3195829,3506022⟩,
  ⟨3195778,3505977⟩,
  ⟨3195727,3505932⟩,
  ⟨3195677,3505887⟩,
  ⟨3195626,3505842⟩,
  ⟨3195575,3505797⟩,
  ⟨3195525,3505752⟩,
  ⟨3195474,3505707⟩,
  ⟨3195424,3505662⟩,
  ⟨3195373,3505617⟩,
  ⟨3195322,3505572⟩,
  ⟨3195272,3505527⟩,
  ⟨3195221,3505482⟩,
  ⟨3195171,3505437⟩
]

theorem screenA111900Block11808_11840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11808 screenA111900Boundary11840 screenA111900Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11808 screenA111900Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11840_11872 : List CellEndpoint := [
  ⟨3195120,3505392⟩,
  ⟨3195069,3505347⟩,
  ⟨3195019,3505302⟩,
  ⟨3194968,3505257⟩,
  ⟨3194918,3505212⟩,
  ⟨3194867,3505167⟩,
  ⟨3194817,3505122⟩,
  ⟨3194766,3505077⟩,
  ⟨3194715,3505032⟩,
  ⟨3194665,3504987⟩,
  ⟨3194614,3504942⟩,
  ⟨3194564,3504897⟩,
  ⟨3194513,3504852⟩,
  ⟨3194463,3504807⟩,
  ⟨3194412,3504762⟩,
  ⟨3194362,3504718⟩,
  ⟨3194311,3504673⟩,
  ⟨3194260,3504628⟩,
  ⟨3194210,3504583⟩,
  ⟨3194159,3504538⟩,
  ⟨3194109,3504493⟩,
  ⟨3194058,3504448⟩,
  ⟨3194008,3504403⟩,
  ⟨3193957,3504358⟩,
  ⟨3193907,3504313⟩,
  ⟨3193856,3504269⟩,
  ⟨3193806,3504224⟩,
  ⟨3193755,3504179⟩,
  ⟨3193705,3504134⟩,
  ⟨3193654,3504089⟩,
  ⟨3193604,3504044⟩,
  ⟨3193553,3503999⟩
]

theorem screenA111900Block11840_11872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11840 screenA111900Boundary11872 screenA111900Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11840 screenA111900Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11872_11904 : List CellEndpoint := [
  ⟨3193503,3503954⟩,
  ⟨3193452,3503910⟩,
  ⟨3193402,3503865⟩,
  ⟨3193351,3503820⟩,
  ⟨3193301,3503775⟩,
  ⟨3193250,3503730⟩,
  ⟨3193200,3503685⟩,
  ⟨3193149,3503640⟩,
  ⟨3193099,3503596⟩,
  ⟨3193048,3503551⟩,
  ⟨3192998,3503506⟩,
  ⟨3192948,3503461⟩,
  ⟨3192897,3503416⟩,
  ⟨3192847,3503371⟩,
  ⟨3192796,3503327⟩,
  ⟨3192746,3503282⟩,
  ⟨3192695,3503237⟩,
  ⟨3192645,3503192⟩,
  ⟨3192594,3503147⟩,
  ⟨3192544,3503103⟩,
  ⟨3192494,3503058⟩,
  ⟨3192443,3503013⟩,
  ⟨3192393,3502968⟩,
  ⟨3192342,3502923⟩,
  ⟨3192292,3502879⟩,
  ⟨3192242,3502834⟩,
  ⟨3192191,3502789⟩,
  ⟨3192141,3502744⟩,
  ⟨3192090,3502700⟩,
  ⟨3192040,3502655⟩,
  ⟨3191990,3502610⟩,
  ⟨3191939,3502565⟩
]

theorem screenA111900Block11872_11904 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11872 screenA111900Boundary11904 screenA111900Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11872 screenA111900Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11904_11936 : List CellEndpoint := [
  ⟨3191889,3502520⟩,
  ⟨3191838,3502476⟩,
  ⟨3191788,3502431⟩,
  ⟨3191738,3502386⟩,
  ⟨3191687,3502341⟩,
  ⟨3191637,3502297⟩,
  ⟨3191587,3502252⟩,
  ⟨3191536,3502207⟩,
  ⟨3191486,3502163⟩,
  ⟨3191435,3502118⟩,
  ⟨3191385,3502073⟩,
  ⟨3191335,3502028⟩,
  ⟨3191284,3501984⟩,
  ⟨3191234,3501939⟩,
  ⟨3191184,3501894⟩,
  ⟨3191133,3501849⟩,
  ⟨3191083,3501805⟩,
  ⟨3191033,3501760⟩,
  ⟨3190982,3501715⟩,
  ⟨3190932,3501671⟩,
  ⟨3190882,3501626⟩,
  ⟨3190831,3501581⟩,
  ⟨3190781,3501537⟩,
  ⟨3190731,3501492⟩,
  ⟨3190680,3501447⟩,
  ⟨3190630,3501403⟩,
  ⟨3190580,3501358⟩,
  ⟨3190529,3501313⟩,
  ⟨3190479,3501269⟩,
  ⟨3190429,3501224⟩,
  ⟨3190379,3501179⟩,
  ⟨3190328,3501135⟩
]

theorem screenA111900Block11904_11936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11904 screenA111900Boundary11936 screenA111900Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11904 screenA111900Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11936_11968 : List CellEndpoint := [
  ⟨3190278,3501090⟩,
  ⟨3190228,3501045⟩,
  ⟨3190177,3501001⟩,
  ⟨3190127,3500956⟩,
  ⟨3190077,3500911⟩,
  ⟨3190027,3500867⟩,
  ⟨3189976,3500822⟩,
  ⟨3189926,3500777⟩,
  ⟨3189876,3500733⟩,
  ⟨3189825,3500688⟩,
  ⟨3189775,3500643⟩,
  ⟨3189725,3500599⟩,
  ⟨3189675,3500554⟩,
  ⟨3189624,3500510⟩,
  ⟨3189574,3500465⟩,
  ⟨3189524,3500420⟩,
  ⟨3189474,3500376⟩,
  ⟨3189423,3500331⟩,
  ⟨3189373,3500287⟩,
  ⟨3189323,3500242⟩,
  ⟨3189273,3500197⟩,
  ⟨3189223,3500153⟩,
  ⟨3189172,3500108⟩,
  ⟨3189122,3500064⟩,
  ⟨3189072,3500019⟩,
  ⟨3189022,3499975⟩,
  ⟨3188972,3499930⟩,
  ⟨3188921,3499885⟩,
  ⟨3188871,3499841⟩,
  ⟨3188821,3499796⟩,
  ⟨3188771,3499752⟩,
  ⟨3188721,3499707⟩
]

theorem screenA111900Block11936_11968 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11936 screenA111900Boundary11968 screenA111900Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11936 screenA111900Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11968_12000 : List CellEndpoint := [
  ⟨3188670,3499663⟩,
  ⟨3188620,3499618⟩,
  ⟨3188570,3499574⟩,
  ⟨3188520,3499529⟩,
  ⟨3188470,3499484⟩,
  ⟨3188419,3499440⟩,
  ⟨3188369,3499395⟩,
  ⟨3188319,3499351⟩,
  ⟨3188269,3499306⟩,
  ⟨3188219,3499262⟩,
  ⟨3188169,3499217⟩,
  ⟨3188118,3499173⟩,
  ⟨3188068,3499128⟩,
  ⟨3188018,3499084⟩,
  ⟨3187968,3499039⟩,
  ⟨3187918,3498995⟩,
  ⟨3187868,3498950⟩,
  ⟨3187818,3498906⟩,
  ⟨3187767,3498861⟩,
  ⟨3187717,3498817⟩,
  ⟨3187667,3498772⟩,
  ⟨3187617,3498728⟩,
  ⟨3187567,3498683⟩,
  ⟨3187517,3498639⟩,
  ⟨3187467,3498594⟩,
  ⟨3187417,3498550⟩,
  ⟨3187367,3498505⟩,
  ⟨3187316,3498461⟩,
  ⟨3187266,3498416⟩,
  ⟨3187216,3498372⟩,
  ⟨3187166,3498328⟩,
  ⟨3187116,3498283⟩
]

theorem screenA111900Block11968_12000 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11968 screenA111900Boundary12000 screenA111900Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11968 screenA111900Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12000_12032 : List CellEndpoint := [
  ⟨3187066,3498239⟩,
  ⟨3187016,3498194⟩,
  ⟨3186966,3498150⟩,
  ⟨3186916,3498105⟩,
  ⟨3186866,3498061⟩,
  ⟨3186816,3498016⟩,
  ⟨3186765,3497972⟩,
  ⟨3186715,3497928⟩,
  ⟨3186665,3497883⟩,
  ⟨3186615,3497839⟩,
  ⟨3186565,3497794⟩,
  ⟨3186515,3497750⟩,
  ⟨3186465,3497705⟩,
  ⟨3186415,3497661⟩,
  ⟨3186365,3497617⟩,
  ⟨3186315,3497572⟩,
  ⟨3186265,3497528⟩,
  ⟨3186215,3497483⟩,
  ⟨3186165,3497439⟩,
  ⟨3186115,3497395⟩,
  ⟨3186065,3497350⟩,
  ⟨3186015,3497306⟩,
  ⟨3185965,3497262⟩,
  ⟨3185915,3497217⟩,
  ⟨3185865,3497173⟩,
  ⟨3185815,3497128⟩,
  ⟨3185765,3497084⟩,
  ⟨3185715,3497040⟩,
  ⟨3185665,3496995⟩,
  ⟨3185615,3496951⟩,
  ⟨3185565,3496907⟩,
  ⟨3185515,3496862⟩
]

theorem screenA111900Block12000_12032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12000 screenA111900Boundary12032 screenA111900Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12000 screenA111900Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12032_12064 : List CellEndpoint := [
  ⟨3185465,3496818⟩,
  ⟨3185415,3496774⟩,
  ⟨3185365,3496729⟩,
  ⟨3185315,3496685⟩,
  ⟨3185265,3496641⟩,
  ⟨3185215,3496596⟩,
  ⟨3185165,3496552⟩,
  ⟨3185115,3496508⟩,
  ⟨3185065,3496463⟩,
  ⟨3185015,3496419⟩,
  ⟨3184965,3496375⟩,
  ⟨3184915,3496330⟩,
  ⟨3184865,3496286⟩,
  ⟨3184815,3496242⟩,
  ⟨3184765,3496197⟩,
  ⟨3184715,3496153⟩,
  ⟨3184665,3496109⟩,
  ⟨3184616,3496065⟩,
  ⟨3184566,3496020⟩,
  ⟨3184516,3495976⟩,
  ⟨3184466,3495932⟩,
  ⟨3184416,3495887⟩,
  ⟨3184366,3495843⟩,
  ⟨3184316,3495799⟩,
  ⟨3184266,3495755⟩,
  ⟨3184216,3495710⟩,
  ⟨3184166,3495666⟩,
  ⟨3184116,3495622⟩,
  ⟨3184066,3495578⟩,
  ⟨3184016,3495533⟩,
  ⟨3183967,3495489⟩,
  ⟨3183917,3495445⟩
]

theorem screenA111900Block12032_12064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12032 screenA111900Boundary12064 screenA111900Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12032 screenA111900Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12064_12096 : List CellEndpoint := [
  ⟨3183867,3495401⟩,
  ⟨3183817,3495356⟩,
  ⟨3183767,3495312⟩,
  ⟨3183717,3495268⟩,
  ⟨3183667,3495224⟩,
  ⟨3183617,3495179⟩,
  ⟨3183568,3495135⟩,
  ⟨3183518,3495091⟩,
  ⟨3183468,3495047⟩,
  ⟨3183418,3495002⟩,
  ⟨3183368,3494958⟩,
  ⟨3183318,3494914⟩,
  ⟨3183268,3494870⟩,
  ⟨3183218,3494826⟩,
  ⟨3183169,3494781⟩,
  ⟨3183119,3494737⟩,
  ⟨3183069,3494693⟩,
  ⟨3183019,3494649⟩,
  ⟨3182969,3494605⟩,
  ⟨3182919,3494560⟩,
  ⟨3182870,3494516⟩,
  ⟨3182820,3494472⟩,
  ⟨3182770,3494428⟩,
  ⟨3182720,3494384⟩,
  ⟨3182670,3494340⟩,
  ⟨3182620,3494295⟩,
  ⟨3182571,3494251⟩,
  ⟨3182521,3494207⟩,
  ⟨3182471,3494163⟩,
  ⟨3182421,3494119⟩,
  ⟨3182371,3494075⟩,
  ⟨3182322,3494031⟩
]

theorem screenA111900Block12064_12096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12064 screenA111900Boundary12096 screenA111900Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12064 screenA111900Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12096_12128 : List CellEndpoint := [
  ⟨3182272,3493986⟩,
  ⟨3182222,3493942⟩,
  ⟨3182172,3493898⟩,
  ⟨3182122,3493854⟩,
  ⟨3182073,3493810⟩,
  ⟨3182023,3493766⟩,
  ⟨3181973,3493722⟩,
  ⟨3181923,3493677⟩,
  ⟨3181874,3493633⟩,
  ⟨3181824,3493589⟩,
  ⟨3181774,3493545⟩,
  ⟨3181724,3493501⟩,
  ⟨3181674,3493457⟩,
  ⟨3181625,3493413⟩,
  ⟨3181575,3493369⟩,
  ⟨3181525,3493325⟩,
  ⟨3181475,3493280⟩,
  ⟨3181426,3493236⟩,
  ⟨3181376,3493192⟩,
  ⟨3181326,3493148⟩,
  ⟨3181277,3493104⟩,
  ⟨3181227,3493060⟩,
  ⟨3181177,3493016⟩,
  ⟨3181127,3492972⟩,
  ⟨3181078,3492928⟩,
  ⟨3181028,3492884⟩,
  ⟨3180978,3492840⟩,
  ⟨3180928,3492796⟩,
  ⟨3180879,3492752⟩,
  ⟨3180829,3492708⟩,
  ⟨3180779,3492664⟩,
  ⟨3180730,3492619⟩
]

theorem screenA111900Block12096_12128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12096 screenA111900Boundary12128 screenA111900Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12096 screenA111900Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12128_12160 : List CellEndpoint := [
  ⟨3180680,3492575⟩,
  ⟨3180630,3492531⟩,
  ⟨3180581,3492487⟩,
  ⟨3180531,3492443⟩,
  ⟨3180481,3492399⟩,
  ⟨3180432,3492355⟩,
  ⟨3180382,3492311⟩,
  ⟨3180332,3492267⟩,
  ⟨3180283,3492223⟩,
  ⟨3180233,3492179⟩,
  ⟨3180183,3492135⟩,
  ⟨3180134,3492091⟩,
  ⟨3180084,3492047⟩,
  ⟨3180034,3492003⟩,
  ⟨3179985,3491959⟩,
  ⟨3179935,3491915⟩,
  ⟨3179885,3491871⟩,
  ⟨3179836,3491827⟩,
  ⟨3179786,3491783⟩,
  ⟨3179736,3491739⟩,
  ⟨3179687,3491695⟩,
  ⟨3179637,3491651⟩,
  ⟨3179587,3491607⟩,
  ⟨3179538,3491563⟩,
  ⟨3179488,3491519⟩,
  ⟨3179439,3491475⟩,
  ⟨3179389,3491431⟩,
  ⟨3179339,3491387⟩,
  ⟨3179290,3491344⟩,
  ⟨3179240,3491300⟩,
  ⟨3179191,3491256⟩,
  ⟨3179141,3491212⟩
]

theorem screenA111900Block12128_12160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12128 screenA111900Boundary12160 screenA111900Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12128 screenA111900Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12160_12192 : List CellEndpoint := [
  ⟨3179091,3491168⟩,
  ⟨3179042,3491124⟩,
  ⟨3178992,3491080⟩,
  ⟨3178943,3491036⟩,
  ⟨3178893,3490992⟩,
  ⟨3178844,3490948⟩,
  ⟨3178794,3490904⟩,
  ⟨3178744,3490860⟩,
  ⟨3178695,3490816⟩,
  ⟨3178645,3490772⟩,
  ⟨3178596,3490728⟩,
  ⟨3178546,3490685⟩,
  ⟨3178497,3490641⟩,
  ⟨3178447,3490597⟩,
  ⟨3178397,3490553⟩,
  ⟨3178348,3490509⟩,
  ⟨3178298,3490465⟩,
  ⟨3178249,3490421⟩,
  ⟨3178199,3490377⟩,
  ⟨3178150,3490333⟩,
  ⟨3178100,3490290⟩,
  ⟨3178051,3490246⟩,
  ⟨3178001,3490202⟩,
  ⟨3177952,3490158⟩,
  ⟨3177902,3490114⟩,
  ⟨3177852,3490070⟩,
  ⟨3177803,3490026⟩,
  ⟨3177753,3489982⟩,
  ⟨3177704,3489939⟩,
  ⟨3177654,3489895⟩,
  ⟨3177605,3489851⟩,
  ⟨3177555,3489807⟩
]

theorem screenA111900Block12160_12192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12160 screenA111900Boundary12192 screenA111900Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12160 screenA111900Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12192_12224 : List CellEndpoint := [
  ⟨3177506,3489763⟩,
  ⟨3177456,3489719⟩,
  ⟨3177407,3489676⟩,
  ⟨3177357,3489632⟩,
  ⟨3177308,3489588⟩,
  ⟨3177258,3489544⟩,
  ⟨3177209,3489500⟩,
  ⟨3177159,3489456⟩,
  ⟨3177110,3489413⟩,
  ⟨3177060,3489369⟩,
  ⟨3177011,3489325⟩,
  ⟨3176961,3489281⟩,
  ⟨3176912,3489237⟩,
  ⟨3176863,3489194⟩,
  ⟨3176813,3489150⟩,
  ⟨3176764,3489106⟩,
  ⟨3176714,3489062⟩,
  ⟨3176665,3489018⟩,
  ⟨3176615,3488975⟩,
  ⟨3176566,3488931⟩,
  ⟨3176516,3488887⟩,
  ⟨3176467,3488843⟩,
  ⟨3176418,3488799⟩,
  ⟨3176368,3488756⟩,
  ⟨3176319,3488712⟩,
  ⟨3176269,3488668⟩,
  ⟨3176220,3488624⟩,
  ⟨3176170,3488581⟩,
  ⟨3176121,3488537⟩,
  ⟨3176072,3488493⟩,
  ⟨3176022,3488449⟩,
  ⟨3175973,3488406⟩
]

theorem screenA111900Block12192_12224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12192 screenA111900Boundary12224 screenA111900Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12192 screenA111900Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12224_12256 : List CellEndpoint := [
  ⟨3175923,3488362⟩,
  ⟨3175874,3488318⟩,
  ⟨3175825,3488274⟩,
  ⟨3175775,3488231⟩,
  ⟨3175726,3488187⟩,
  ⟨3175676,3488143⟩,
  ⟨3175627,3488099⟩,
  ⟨3175578,3488056⟩,
  ⟨3175528,3488012⟩,
  ⟨3175479,3487968⟩,
  ⟨3175429,3487925⟩,
  ⟨3175380,3487881⟩,
  ⟨3175331,3487837⟩,
  ⟨3175281,3487793⟩,
  ⟨3175232,3487750⟩,
  ⟨3175183,3487706⟩,
  ⟨3175133,3487662⟩,
  ⟨3175084,3487619⟩,
  ⟨3175034,3487575⟩,
  ⟨3174985,3487531⟩,
  ⟨3174936,3487488⟩,
  ⟨3174886,3487444⟩,
  ⟨3174837,3487400⟩,
  ⟨3174788,3487357⟩,
  ⟨3174738,3487313⟩,
  ⟨3174689,3487269⟩,
  ⟨3174640,3487226⟩,
  ⟨3174590,3487182⟩,
  ⟨3174541,3487138⟩,
  ⟨3174492,3487095⟩,
  ⟨3174442,3487051⟩,
  ⟨3174393,3487007⟩
]

theorem screenA111900Block12224_12256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12224 screenA111900Boundary12256 screenA111900Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12224 screenA111900Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows12256_12288 : List CellEndpoint := [
  ⟨3174344,3486964⟩,
  ⟨3174295,3486920⟩,
  ⟨3174245,3486876⟩,
  ⟨3174196,3486833⟩,
  ⟨3174147,3486789⟩,
  ⟨3174097,3486746⟩,
  ⟨3174048,3486702⟩,
  ⟨3173999,3486658⟩,
  ⟨3173949,3486615⟩,
  ⟨3173900,3486571⟩,
  ⟨3173851,3486527⟩,
  ⟨3173802,3486484⟩,
  ⟨3173752,3486440⟩,
  ⟨3173703,3486397⟩,
  ⟨3173654,3486353⟩,
  ⟨3173605,3486309⟩,
  ⟨3173555,3486266⟩,
  ⟨3173506,3486222⟩,
  ⟨3173457,3486179⟩,
  ⟨3173408,3486135⟩,
  ⟨3173358,3486091⟩,
  ⟨3173309,3486048⟩,
  ⟨3173260,3486004⟩,
  ⟨3173211,3485961⟩,
  ⟨3173161,3485917⟩,
  ⟨3173112,3485874⟩,
  ⟨3173063,3485830⟩,
  ⟨3173014,3485786⟩,
  ⟨3172964,3485743⟩,
  ⟨3172915,3485699⟩,
  ⟨3172866,3485656⟩,
  ⟨3172817,3485612⟩
]

theorem screenA111900Block12256_12288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12256 screenA111900Boundary12288 screenA111900Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 12256 screenA111900Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11776_11840 : List CellEndpoint := screenA111900Rows11776_11808++screenA111900Rows11808_11840
theorem screenA111900Block11776_11840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11776 screenA111900Boundary11840 screenA111900Rows11776_11840 :=
  screenA111900Block11776_11808.append screenA111900Block11808_11840

def screenA111900Rows11840_11904 : List CellEndpoint := screenA111900Rows11840_11872++screenA111900Rows11872_11904
theorem screenA111900Block11840_11904 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11840 screenA111900Boundary11904 screenA111900Rows11840_11904 :=
  screenA111900Block11840_11872.append screenA111900Block11872_11904

def screenA111900Rows11776_11904 : List CellEndpoint := screenA111900Rows11776_11840++screenA111900Rows11840_11904
theorem screenA111900Block11776_11904 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11776 screenA111900Boundary11904 screenA111900Rows11776_11904 :=
  screenA111900Block11776_11840.append screenA111900Block11840_11904

def screenA111900Rows11904_11968 : List CellEndpoint := screenA111900Rows11904_11936++screenA111900Rows11936_11968
theorem screenA111900Block11904_11968 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11904 screenA111900Boundary11968 screenA111900Rows11904_11968 :=
  screenA111900Block11904_11936.append screenA111900Block11936_11968

def screenA111900Rows11968_12032 : List CellEndpoint := screenA111900Rows11968_12000++screenA111900Rows12000_12032
theorem screenA111900Block11968_12032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11968 screenA111900Boundary12032 screenA111900Rows11968_12032 :=
  screenA111900Block11968_12000.append screenA111900Block12000_12032

def screenA111900Rows11904_12032 : List CellEndpoint := screenA111900Rows11904_11968++screenA111900Rows11968_12032
theorem screenA111900Block11904_12032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11904 screenA111900Boundary12032 screenA111900Rows11904_12032 :=
  screenA111900Block11904_11968.append screenA111900Block11968_12032

def screenA111900Rows11776_12032 : List CellEndpoint := screenA111900Rows11776_11904++screenA111900Rows11904_12032
theorem screenA111900Block11776_12032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11776 screenA111900Boundary12032 screenA111900Rows11776_12032 :=
  screenA111900Block11776_11904.append screenA111900Block11904_12032

def screenA111900Rows12032_12096 : List CellEndpoint := screenA111900Rows12032_12064++screenA111900Rows12064_12096
theorem screenA111900Block12032_12096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12032 screenA111900Boundary12096 screenA111900Rows12032_12096 :=
  screenA111900Block12032_12064.append screenA111900Block12064_12096

def screenA111900Rows12096_12160 : List CellEndpoint := screenA111900Rows12096_12128++screenA111900Rows12128_12160
theorem screenA111900Block12096_12160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12096 screenA111900Boundary12160 screenA111900Rows12096_12160 :=
  screenA111900Block12096_12128.append screenA111900Block12128_12160

def screenA111900Rows12032_12160 : List CellEndpoint := screenA111900Rows12032_12096++screenA111900Rows12096_12160
theorem screenA111900Block12032_12160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12032 screenA111900Boundary12160 screenA111900Rows12032_12160 :=
  screenA111900Block12032_12096.append screenA111900Block12096_12160

def screenA111900Rows12160_12224 : List CellEndpoint := screenA111900Rows12160_12192++screenA111900Rows12192_12224
theorem screenA111900Block12160_12224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12160 screenA111900Boundary12224 screenA111900Rows12160_12224 :=
  screenA111900Block12160_12192.append screenA111900Block12192_12224

def screenA111900Rows12224_12288 : List CellEndpoint := screenA111900Rows12224_12256++screenA111900Rows12256_12288
theorem screenA111900Block12224_12288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12224 screenA111900Boundary12288 screenA111900Rows12224_12288 :=
  screenA111900Block12224_12256.append screenA111900Block12256_12288

def screenA111900Rows12160_12288 : List CellEndpoint := screenA111900Rows12160_12224++screenA111900Rows12224_12288
theorem screenA111900Block12160_12288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12160 screenA111900Boundary12288 screenA111900Rows12160_12288 :=
  screenA111900Block12160_12224.append screenA111900Block12224_12288

def screenA111900Rows12032_12288 : List CellEndpoint := screenA111900Rows12032_12160++screenA111900Rows12160_12288
theorem screenA111900Block12032_12288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary12032 screenA111900Boundary12288 screenA111900Rows12032_12288 :=
  screenA111900Block12032_12160.append screenA111900Block12160_12288

def screenA111900Rows11776_12288 : List CellEndpoint := screenA111900Rows11776_12032++screenA111900Rows12032_12288
theorem screenA111900Block11776_12288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11776 screenA111900Boundary12288 screenA111900Rows11776_12288 :=
  screenA111900Block11776_12032.append screenA111900Block12032_12288

end V8.RealModel.ScreenGrid
