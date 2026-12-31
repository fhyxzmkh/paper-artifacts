import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows15872_15904 : List CellEndpoint := [
  ⟨2996276,3332458⟩,
  ⟨2996235,3332423⟩,
  ⟨2996193,3332388⟩,
  ⟨2996152,3332353⟩,
  ⟨2996111,3332318⟩,
  ⟨2996070,3332283⟩,
  ⟨2996028,3332248⟩,
  ⟨2995987,3332212⟩,
  ⟨2995946,3332177⟩,
  ⟨2995905,3332142⟩,
  ⟨2995863,3332107⟩,
  ⟨2995822,3332072⟩,
  ⟨2995781,3332037⟩,
  ⟨2995739,3332002⟩,
  ⟨2995698,3331967⟩,
  ⟨2995657,3331932⟩,
  ⟨2995616,3331897⟩,
  ⟨2995574,3331862⟩,
  ⟨2995533,3331827⟩,
  ⟨2995492,3331792⟩,
  ⟨2995451,3331757⟩,
  ⟨2995409,3331722⟩,
  ⟨2995368,3331687⟩,
  ⟨2995327,3331652⟩,
  ⟨2995286,3331617⟩,
  ⟨2995244,3331582⟩,
  ⟨2995203,3331547⟩,
  ⟨2995162,3331512⟩,
  ⟨2995121,3331477⟩,
  ⟨2995080,3331442⟩,
  ⟨2995038,3331407⟩,
  ⟨2994997,3331372⟩
]

theorem screenA106600Block15872_15904 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15872 screenA106600Boundary15904 screenA106600Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15872 screenA106600Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15904_15936 : List CellEndpoint := [
  ⟨2994956,3331337⟩,
  ⟨2994915,3331302⟩,
  ⟨2994873,3331267⟩,
  ⟨2994832,3331232⟩,
  ⟨2994791,3331197⟩,
  ⟨2994750,3331162⟩,
  ⟨2994708,3331127⟩,
  ⟨2994667,3331092⟩,
  ⟨2994626,3331057⟩,
  ⟨2994585,3331022⟩,
  ⟨2994544,3330987⟩,
  ⟨2994502,3330952⟩,
  ⟨2994461,3330917⟩,
  ⟨2994420,3330882⟩,
  ⟨2994379,3330847⟩,
  ⟨2994338,3330812⟩,
  ⟨2994296,3330777⟩,
  ⟨2994255,3330742⟩,
  ⟨2994214,3330707⟩,
  ⟨2994173,3330672⟩,
  ⟨2994132,3330637⟩,
  ⟨2994090,3330602⟩,
  ⟨2994049,3330567⟩,
  ⟨2994008,3330532⟩,
  ⟨2993967,3330497⟩,
  ⟨2993926,3330462⟩,
  ⟨2993885,3330427⟩,
  ⟨2993843,3330392⟩,
  ⟨2993802,3330357⟩,
  ⟨2993761,3330322⟩,
  ⟨2993720,3330288⟩,
  ⟨2993679,3330253⟩
]

theorem screenA106600Block15904_15936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15904 screenA106600Boundary15936 screenA106600Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15904 screenA106600Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15936_15968 : List CellEndpoint := [
  ⟨2993638,3330218⟩,
  ⟨2993596,3330183⟩,
  ⟨2993555,3330148⟩,
  ⟨2993514,3330113⟩,
  ⟨2993473,3330078⟩,
  ⟨2993432,3330043⟩,
  ⟨2993391,3330008⟩,
  ⟨2993349,3329973⟩,
  ⟨2993308,3329938⟩,
  ⟨2993267,3329903⟩,
  ⟨2993226,3329868⟩,
  ⟨2993185,3329833⟩,
  ⟨2993144,3329798⟩,
  ⟨2993103,3329764⟩,
  ⟨2993061,3329729⟩,
  ⟨2993020,3329694⟩,
  ⟨2992979,3329659⟩,
  ⟨2992938,3329624⟩,
  ⟨2992897,3329589⟩,
  ⟨2992856,3329554⟩,
  ⟨2992815,3329519⟩,
  ⟨2992773,3329484⟩,
  ⟨2992732,3329449⟩,
  ⟨2992691,3329414⟩,
  ⟨2992650,3329380⟩,
  ⟨2992609,3329345⟩,
  ⟨2992568,3329310⟩,
  ⟨2992527,3329275⟩,
  ⟨2992486,3329240⟩,
  ⟨2992444,3329205⟩,
  ⟨2992403,3329170⟩,
  ⟨2992362,3329135⟩
]

theorem screenA106600Block15936_15968 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15936 screenA106600Boundary15968 screenA106600Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15936 screenA106600Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15968_16000 : List CellEndpoint := [
  ⟨2992321,3329100⟩,
  ⟨2992280,3329066⟩,
  ⟨2992239,3329031⟩,
  ⟨2992198,3328996⟩,
  ⟨2992157,3328961⟩,
  ⟨2992116,3328926⟩,
  ⟨2992075,3328891⟩,
  ⟨2992033,3328856⟩,
  ⟨2991992,3328821⟩,
  ⟨2991951,3328787⟩,
  ⟨2991910,3328752⟩,
  ⟨2991869,3328717⟩,
  ⟨2991828,3328682⟩,
  ⟨2991787,3328647⟩,
  ⟨2991746,3328612⟩,
  ⟨2991705,3328577⟩,
  ⟨2991664,3328543⟩,
  ⟨2991622,3328508⟩,
  ⟨2991581,3328473⟩,
  ⟨2991540,3328438⟩,
  ⟨2991499,3328403⟩,
  ⟨2991458,3328368⟩,
  ⟨2991417,3328333⟩,
  ⟨2991376,3328299⟩,
  ⟨2991335,3328264⟩,
  ⟨2991294,3328229⟩,
  ⟨2991253,3328194⟩,
  ⟨2991212,3328159⟩,
  ⟨2991171,3328124⟩,
  ⟨2991130,3328090⟩,
  ⟨2991088,3328055⟩,
  ⟨2991047,3328020⟩
]

theorem screenA106600Block15968_16000 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15968 screenA106600Boundary16000 screenA106600Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 15968 screenA106600Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16000_16032 : List CellEndpoint := [
  ⟨2991006,3327985⟩,
  ⟨2990965,3327950⟩,
  ⟨2990924,3327915⟩,
  ⟨2990883,3327881⟩,
  ⟨2990842,3327846⟩,
  ⟨2990801,3327811⟩,
  ⟨2990760,3327776⟩,
  ⟨2990719,3327741⟩,
  ⟨2990678,3327707⟩,
  ⟨2990637,3327672⟩,
  ⟨2990596,3327637⟩,
  ⟨2990555,3327602⟩,
  ⟨2990514,3327567⟩,
  ⟨2990473,3327533⟩,
  ⟨2990432,3327498⟩,
  ⟨2990391,3327463⟩,
  ⟨2990350,3327428⟩,
  ⟨2990309,3327393⟩,
  ⟨2990268,3327359⟩,
  ⟨2990227,3327324⟩,
  ⟨2990186,3327289⟩,
  ⟨2990144,3327254⟩,
  ⟨2990103,3327219⟩,
  ⟨2990062,3327185⟩,
  ⟨2990021,3327150⟩,
  ⟨2989980,3327115⟩,
  ⟨2989939,3327080⟩,
  ⟨2989898,3327046⟩,
  ⟨2989857,3327011⟩,
  ⟨2989816,3326976⟩,
  ⟨2989775,3326941⟩,
  ⟨2989734,3326906⟩
]

theorem screenA106600Block16000_16032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16000 screenA106600Boundary16032 screenA106600Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16000 screenA106600Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16032_16064 : List CellEndpoint := [
  ⟨2989693,3326872⟩,
  ⟨2989652,3326837⟩,
  ⟨2989611,3326802⟩,
  ⟨2989570,3326767⟩,
  ⟨2989529,3326733⟩,
  ⟨2989488,3326698⟩,
  ⟨2989447,3326663⟩,
  ⟨2989406,3326628⟩,
  ⟨2989365,3326594⟩,
  ⟨2989324,3326559⟩,
  ⟨2989283,3326524⟩,
  ⟨2989242,3326489⟩,
  ⟨2989201,3326455⟩,
  ⟨2989161,3326420⟩,
  ⟨2989120,3326385⟩,
  ⟨2989079,3326350⟩,
  ⟨2989038,3326316⟩,
  ⟨2988997,3326281⟩,
  ⟨2988956,3326246⟩,
  ⟨2988915,3326212⟩,
  ⟨2988874,3326177⟩,
  ⟨2988833,3326142⟩,
  ⟨2988792,3326107⟩,
  ⟨2988751,3326073⟩,
  ⟨2988710,3326038⟩,
  ⟨2988669,3326003⟩,
  ⟨2988628,3325968⟩,
  ⟨2988587,3325934⟩,
  ⟨2988546,3325899⟩,
  ⟨2988505,3325864⟩,
  ⟨2988464,3325830⟩,
  ⟨2988423,3325795⟩
]

theorem screenA106600Block16032_16064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16032 screenA106600Boundary16064 screenA106600Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16032 screenA106600Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16064_16096 : List CellEndpoint := [
  ⟨2988382,3325760⟩,
  ⟨2988341,3325726⟩,
  ⟨2988300,3325691⟩,
  ⟨2988259,3325656⟩,
  ⟨2988218,3325621⟩,
  ⟨2988178,3325587⟩,
  ⟨2988137,3325552⟩,
  ⟨2988096,3325517⟩,
  ⟨2988055,3325483⟩,
  ⟨2988014,3325448⟩,
  ⟨2987973,3325413⟩,
  ⟨2987932,3325379⟩,
  ⟨2987891,3325344⟩,
  ⟨2987850,3325309⟩,
  ⟨2987809,3325275⟩,
  ⟨2987768,3325240⟩,
  ⟨2987727,3325205⟩,
  ⟨2987686,3325171⟩,
  ⟨2987646,3325136⟩,
  ⟨2987605,3325101⟩,
  ⟨2987564,3325066⟩,
  ⟨2987523,3325032⟩,
  ⟨2987482,3324997⟩,
  ⟨2987441,3324962⟩,
  ⟨2987400,3324928⟩,
  ⟨2987359,3324893⟩,
  ⟨2987318,3324859⟩,
  ⟨2987277,3324824⟩,
  ⟨2987237,3324789⟩,
  ⟨2987196,3324755⟩,
  ⟨2987155,3324720⟩,
  ⟨2987114,3324685⟩
]

theorem screenA106600Block16064_16096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16064 screenA106600Boundary16096 screenA106600Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16064 screenA106600Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16096_16128 : List CellEndpoint := [
  ⟨2987073,3324651⟩,
  ⟨2987032,3324616⟩,
  ⟨2986991,3324581⟩,
  ⟨2986950,3324547⟩,
  ⟨2986909,3324512⟩,
  ⟨2986869,3324477⟩,
  ⟨2986828,3324443⟩,
  ⟨2986787,3324408⟩,
  ⟨2986746,3324373⟩,
  ⟨2986705,3324339⟩,
  ⟨2986664,3324304⟩,
  ⟨2986623,3324270⟩,
  ⟨2986583,3324235⟩,
  ⟨2986542,3324200⟩,
  ⟨2986501,3324166⟩,
  ⟨2986460,3324131⟩,
  ⟨2986419,3324097⟩,
  ⟨2986378,3324062⟩,
  ⟨2986337,3324027⟩,
  ⟨2986296,3323993⟩,
  ⟨2986256,3323958⟩,
  ⟨2986215,3323923⟩,
  ⟨2986174,3323889⟩,
  ⟨2986133,3323854⟩,
  ⟨2986092,3323820⟩,
  ⟨2986051,3323785⟩,
  ⟨2986011,3323750⟩,
  ⟨2985970,3323716⟩,
  ⟨2985929,3323681⟩,
  ⟨2985888,3323647⟩,
  ⟨2985847,3323612⟩,
  ⟨2985806,3323577⟩
]

theorem screenA106600Block16096_16128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16096 screenA106600Boundary16128 screenA106600Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16096 screenA106600Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16128_16160 : List CellEndpoint := [
  ⟨2985766,3323543⟩,
  ⟨2985725,3323508⟩,
  ⟨2985684,3323474⟩,
  ⟨2985643,3323439⟩,
  ⟨2985602,3323405⟩,
  ⟨2985561,3323370⟩,
  ⟨2985521,3323335⟩,
  ⟨2985480,3323301⟩,
  ⟨2985439,3323266⟩,
  ⟨2985398,3323232⟩,
  ⟨2985357,3323197⟩,
  ⟨2985316,3323163⟩,
  ⟨2985276,3323128⟩,
  ⟨2985235,3323093⟩,
  ⟨2985194,3323059⟩,
  ⟨2985153,3323024⟩,
  ⟨2985112,3322990⟩,
  ⟨2985072,3322955⟩,
  ⟨2985031,3322921⟩,
  ⟨2984990,3322886⟩,
  ⟨2984949,3322851⟩,
  ⟨2984908,3322817⟩,
  ⟨2984868,3322782⟩,
  ⟨2984827,3322748⟩,
  ⟨2984786,3322713⟩,
  ⟨2984745,3322679⟩,
  ⟨2984704,3322644⟩,
  ⟨2984664,3322610⟩,
  ⟨2984623,3322575⟩,
  ⟨2984582,3322541⟩,
  ⟨2984541,3322506⟩,
  ⟨2984500,3322472⟩
]

theorem screenA106600Block16128_16160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16128 screenA106600Boundary16160 screenA106600Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16128 screenA106600Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16160_16192 : List CellEndpoint := [
  ⟨2984460,3322437⟩,
  ⟨2984419,3322402⟩,
  ⟨2984378,3322368⟩,
  ⟨2984337,3322333⟩,
  ⟨2984297,3322299⟩,
  ⟨2984256,3322264⟩,
  ⟨2984215,3322230⟩,
  ⟨2984174,3322195⟩,
  ⟨2984133,3322161⟩,
  ⟨2984093,3322126⟩,
  ⟨2984052,3322092⟩,
  ⟨2984011,3322057⟩,
  ⟨2983970,3322023⟩,
  ⟨2983930,3321988⟩,
  ⟨2983889,3321954⟩,
  ⟨2983848,3321919⟩,
  ⟨2983807,3321885⟩,
  ⟨2983767,3321850⟩,
  ⟨2983726,3321816⟩,
  ⟨2983685,3321781⟩,
  ⟨2983644,3321747⟩,
  ⟨2983604,3321712⟩,
  ⟨2983563,3321678⟩,
  ⟨2983522,3321643⟩,
  ⟨2983481,3321609⟩,
  ⟨2983441,3321574⟩,
  ⟨2983400,3321540⟩,
  ⟨2983359,3321505⟩,
  ⟨2983318,3321471⟩,
  ⟨2983278,3321436⟩,
  ⟨2983237,3321402⟩,
  ⟨2983196,3321367⟩
]

theorem screenA106600Block16160_16192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16160 screenA106600Boundary16192 screenA106600Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16160 screenA106600Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16192_16224 : List CellEndpoint := [
  ⟨2983156,3321333⟩,
  ⟨2983115,3321299⟩,
  ⟨2983074,3321264⟩,
  ⟨2983033,3321230⟩,
  ⟨2982993,3321195⟩,
  ⟨2982952,3321161⟩,
  ⟨2982911,3321126⟩,
  ⟨2982871,3321092⟩,
  ⟨2982830,3321057⟩,
  ⟨2982789,3321023⟩,
  ⟨2982748,3320988⟩,
  ⟨2982708,3320954⟩,
  ⟨2982667,3320920⟩,
  ⟨2982626,3320885⟩,
  ⟨2982586,3320851⟩,
  ⟨2982545,3320816⟩,
  ⟨2982504,3320782⟩,
  ⟨2982464,3320747⟩,
  ⟨2982423,3320713⟩,
  ⟨2982382,3320678⟩,
  ⟨2982341,3320644⟩,
  ⟨2982301,3320610⟩,
  ⟨2982260,3320575⟩,
  ⟨2982219,3320541⟩,
  ⟨2982179,3320506⟩,
  ⟨2982138,3320472⟩,
  ⟨2982097,3320437⟩,
  ⟨2982057,3320403⟩,
  ⟨2982016,3320369⟩,
  ⟨2981975,3320334⟩,
  ⟨2981935,3320300⟩,
  ⟨2981894,3320265⟩
]

theorem screenA106600Block16192_16224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16192 screenA106600Boundary16224 screenA106600Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16192 screenA106600Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16224_16256 : List CellEndpoint := [
  ⟨2981853,3320231⟩,
  ⟨2981813,3320196⟩,
  ⟨2981772,3320162⟩,
  ⟨2981731,3320128⟩,
  ⟨2981691,3320093⟩,
  ⟨2981650,3320059⟩,
  ⟨2981609,3320024⟩,
  ⟨2981569,3319990⟩,
  ⟨2981528,3319956⟩,
  ⟨2981487,3319921⟩,
  ⟨2981447,3319887⟩,
  ⟨2981406,3319852⟩,
  ⟨2981365,3319818⟩,
  ⟨2981325,3319784⟩,
  ⟨2981284,3319749⟩,
  ⟨2981244,3319715⟩,
  ⟨2981203,3319681⟩,
  ⟨2981162,3319646⟩,
  ⟨2981122,3319612⟩,
  ⟨2981081,3319577⟩,
  ⟨2981040,3319543⟩,
  ⟨2981000,3319509⟩,
  ⟨2980959,3319474⟩,
  ⟨2980918,3319440⟩,
  ⟨2980878,3319406⟩,
  ⟨2980837,3319371⟩,
  ⟨2980797,3319337⟩,
  ⟨2980756,3319302⟩,
  ⟨2980715,3319268⟩,
  ⟨2980675,3319234⟩,
  ⟨2980634,3319199⟩,
  ⟨2980594,3319165⟩
]

theorem screenA106600Block16224_16256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16224 screenA106600Boundary16256 screenA106600Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16224 screenA106600Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16256_16288 : List CellEndpoint := [
  ⟨2980553,3319131⟩,
  ⟨2980512,3319096⟩,
  ⟨2980472,3319062⟩,
  ⟨2980431,3319028⟩,
  ⟨2980390,3318993⟩,
  ⟨2980350,3318959⟩,
  ⟨2980309,3318925⟩,
  ⟨2980269,3318890⟩,
  ⟨2980228,3318856⟩,
  ⟨2980187,3318822⟩,
  ⟨2980147,3318787⟩,
  ⟨2980106,3318753⟩,
  ⟨2980066,3318718⟩,
  ⟨2980025,3318684⟩,
  ⟨2979985,3318650⟩,
  ⟨2979944,3318616⟩,
  ⟨2979903,3318581⟩,
  ⟨2979863,3318547⟩,
  ⟨2979822,3318513⟩,
  ⟨2979782,3318478⟩,
  ⟨2979741,3318444⟩,
  ⟨2979700,3318410⟩,
  ⟨2979660,3318375⟩,
  ⟨2979619,3318341⟩,
  ⟨2979579,3318307⟩,
  ⟨2979538,3318272⟩,
  ⟨2979498,3318238⟩,
  ⟨2979457,3318204⟩,
  ⟨2979416,3318169⟩,
  ⟨2979376,3318135⟩,
  ⟨2979335,3318101⟩,
  ⟨2979295,3318066⟩
]

theorem screenA106600Block16256_16288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16256 screenA106600Boundary16288 screenA106600Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16256 screenA106600Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16288_16320 : List CellEndpoint := [
  ⟨2979254,3318032⟩,
  ⟨2979214,3317998⟩,
  ⟨2979173,3317964⟩,
  ⟨2979133,3317929⟩,
  ⟨2979092,3317895⟩,
  ⟨2979051,3317861⟩,
  ⟨2979011,3317826⟩,
  ⟨2978970,3317792⟩,
  ⟨2978930,3317758⟩,
  ⟨2978889,3317724⟩,
  ⟨2978849,3317689⟩,
  ⟨2978808,3317655⟩,
  ⟨2978768,3317621⟩,
  ⟨2978727,3317586⟩,
  ⟨2978686,3317552⟩,
  ⟨2978646,3317518⟩,
  ⟨2978605,3317484⟩,
  ⟨2978565,3317449⟩,
  ⟨2978524,3317415⟩,
  ⟨2978484,3317381⟩,
  ⟨2978443,3317347⟩,
  ⟨2978403,3317312⟩,
  ⟨2978362,3317278⟩,
  ⟨2978322,3317244⟩,
  ⟨2978281,3317210⟩,
  ⟨2978241,3317175⟩,
  ⟨2978200,3317141⟩,
  ⟨2978160,3317107⟩,
  ⟨2978119,3317073⟩,
  ⟨2978079,3317038⟩,
  ⟨2978038,3317004⟩,
  ⟨2977998,3316970⟩
]

theorem screenA106600Block16288_16320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16288 screenA106600Boundary16320 screenA106600Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16288 screenA106600Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16320_16352 : List CellEndpoint := [
  ⟨2977957,3316936⟩,
  ⟨2977917,3316901⟩,
  ⟨2977876,3316867⟩,
  ⟨2977836,3316833⟩,
  ⟨2977795,3316799⟩,
  ⟨2977755,3316764⟩,
  ⟨2977714,3316730⟩,
  ⟨2977674,3316696⟩,
  ⟨2977633,3316662⟩,
  ⟨2977593,3316628⟩,
  ⟨2977552,3316593⟩,
  ⟨2977512,3316559⟩,
  ⟨2977471,3316525⟩,
  ⟨2977431,3316491⟩,
  ⟨2977390,3316456⟩,
  ⟨2977350,3316422⟩,
  ⟨2977309,3316388⟩,
  ⟨2977269,3316354⟩,
  ⟨2977228,3316320⟩,
  ⟨2977188,3316285⟩,
  ⟨2977147,3316251⟩,
  ⟨2977107,3316217⟩,
  ⟨2977066,3316183⟩,
  ⟨2977026,3316149⟩,
  ⟨2976985,3316114⟩,
  ⟨2976945,3316080⟩,
  ⟨2976905,3316046⟩,
  ⟨2976864,3316012⟩,
  ⟨2976824,3315978⟩,
  ⟨2976783,3315943⟩,
  ⟨2976743,3315909⟩,
  ⟨2976702,3315875⟩
]

theorem screenA106600Block16320_16352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16320 screenA106600Boundary16352 screenA106600Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16320 screenA106600Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows16352_16384 : List CellEndpoint := [
  ⟨2976662,3315841⟩,
  ⟨2976621,3315807⟩,
  ⟨2976581,3315772⟩,
  ⟨2976540,3315738⟩,
  ⟨2976500,3315704⟩,
  ⟨2976460,3315670⟩,
  ⟨2976419,3315636⟩,
  ⟨2976379,3315602⟩,
  ⟨2976338,3315567⟩,
  ⟨2976298,3315533⟩,
  ⟨2976257,3315499⟩,
  ⟨2976217,3315465⟩,
  ⟨2976176,3315431⟩,
  ⟨2976136,3315397⟩,
  ⟨2976096,3315362⟩,
  ⟨2976055,3315328⟩,
  ⟨2976015,3315294⟩,
  ⟨2975974,3315260⟩,
  ⟨2975934,3315226⟩,
  ⟨2975894,3315192⟩,
  ⟨2975853,3315158⟩,
  ⟨2975813,3315123⟩,
  ⟨2975772,3315089⟩,
  ⟨2975732,3315055⟩,
  ⟨2975691,3315021⟩,
  ⟨2975651,3314987⟩,
  ⟨2975611,3314953⟩,
  ⟨2975570,3314919⟩,
  ⟨2975530,3314884⟩,
  ⟨2975489,3314850⟩,
  ⟨2975449,3314816⟩,
  ⟨2975409,3314782⟩
]

theorem screenA106600Block16352_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16352 screenA106600Boundary16384 screenA106600Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 16352 screenA106600Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows15872_15936 : List CellEndpoint := screenA106600Rows15872_15904++screenA106600Rows15904_15936
theorem screenA106600Block15872_15936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15872 screenA106600Boundary15936 screenA106600Rows15872_15936 :=
  screenA106600Block15872_15904.append screenA106600Block15904_15936

def screenA106600Rows15936_16000 : List CellEndpoint := screenA106600Rows15936_15968++screenA106600Rows15968_16000
theorem screenA106600Block15936_16000 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15936 screenA106600Boundary16000 screenA106600Rows15936_16000 :=
  screenA106600Block15936_15968.append screenA106600Block15968_16000

def screenA106600Rows15872_16000 : List CellEndpoint := screenA106600Rows15872_15936++screenA106600Rows15936_16000
theorem screenA106600Block15872_16000 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15872 screenA106600Boundary16000 screenA106600Rows15872_16000 :=
  screenA106600Block15872_15936.append screenA106600Block15936_16000

def screenA106600Rows16000_16064 : List CellEndpoint := screenA106600Rows16000_16032++screenA106600Rows16032_16064
theorem screenA106600Block16000_16064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16000 screenA106600Boundary16064 screenA106600Rows16000_16064 :=
  screenA106600Block16000_16032.append screenA106600Block16032_16064

def screenA106600Rows16064_16128 : List CellEndpoint := screenA106600Rows16064_16096++screenA106600Rows16096_16128
theorem screenA106600Block16064_16128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16064 screenA106600Boundary16128 screenA106600Rows16064_16128 :=
  screenA106600Block16064_16096.append screenA106600Block16096_16128

def screenA106600Rows16000_16128 : List CellEndpoint := screenA106600Rows16000_16064++screenA106600Rows16064_16128
theorem screenA106600Block16000_16128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16000 screenA106600Boundary16128 screenA106600Rows16000_16128 :=
  screenA106600Block16000_16064.append screenA106600Block16064_16128

def screenA106600Rows15872_16128 : List CellEndpoint := screenA106600Rows15872_16000++screenA106600Rows16000_16128
theorem screenA106600Block15872_16128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15872 screenA106600Boundary16128 screenA106600Rows15872_16128 :=
  screenA106600Block15872_16000.append screenA106600Block16000_16128

def screenA106600Rows16128_16192 : List CellEndpoint := screenA106600Rows16128_16160++screenA106600Rows16160_16192
theorem screenA106600Block16128_16192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16128 screenA106600Boundary16192 screenA106600Rows16128_16192 :=
  screenA106600Block16128_16160.append screenA106600Block16160_16192

def screenA106600Rows16192_16256 : List CellEndpoint := screenA106600Rows16192_16224++screenA106600Rows16224_16256
theorem screenA106600Block16192_16256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16192 screenA106600Boundary16256 screenA106600Rows16192_16256 :=
  screenA106600Block16192_16224.append screenA106600Block16224_16256

def screenA106600Rows16128_16256 : List CellEndpoint := screenA106600Rows16128_16192++screenA106600Rows16192_16256
theorem screenA106600Block16128_16256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16128 screenA106600Boundary16256 screenA106600Rows16128_16256 :=
  screenA106600Block16128_16192.append screenA106600Block16192_16256

def screenA106600Rows16256_16320 : List CellEndpoint := screenA106600Rows16256_16288++screenA106600Rows16288_16320
theorem screenA106600Block16256_16320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16256 screenA106600Boundary16320 screenA106600Rows16256_16320 :=
  screenA106600Block16256_16288.append screenA106600Block16288_16320

def screenA106600Rows16320_16384 : List CellEndpoint := screenA106600Rows16320_16352++screenA106600Rows16352_16384
theorem screenA106600Block16320_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16320 screenA106600Boundary16384 screenA106600Rows16320_16384 :=
  screenA106600Block16320_16352.append screenA106600Block16352_16384

def screenA106600Rows16256_16384 : List CellEndpoint := screenA106600Rows16256_16320++screenA106600Rows16320_16384
theorem screenA106600Block16256_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16256 screenA106600Boundary16384 screenA106600Rows16256_16384 :=
  screenA106600Block16256_16320.append screenA106600Block16320_16384

def screenA106600Rows16128_16384 : List CellEndpoint := screenA106600Rows16128_16256++screenA106600Rows16256_16384
theorem screenA106600Block16128_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary16128 screenA106600Boundary16384 screenA106600Rows16128_16384 :=
  screenA106600Block16128_16256.append screenA106600Block16256_16384

def screenA106600Rows15872_16384 : List CellEndpoint := screenA106600Rows15872_16128++screenA106600Rows16128_16384
theorem screenA106600Block15872_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15872 screenA106600Boundary16384 screenA106600Rows15872_16384 :=
  screenA106600Block15872_16128.append screenA106600Block16128_16384

end V8.RealModel.ScreenGrid
