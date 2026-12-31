import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows12800_12832 : List CellEndpoint := [
  ⟨3116752,3436304⟩,
  ⟨3116704,3436262⟩,
  ⟨3116655,3436220⟩,
  ⟨3116607,3436177⟩,
  ⟨3116558,3436135⟩,
  ⟨3116510,3436093⟩,
  ⟨3116461,3436050⟩,
  ⟨3116413,3436008⟩,
  ⟨3116365,3435966⟩,
  ⟨3116316,3435923⟩,
  ⟨3116268,3435881⟩,
  ⟨3116219,3435839⟩,
  ⟨3116171,3435796⟩,
  ⟨3116123,3435754⟩,
  ⟨3116074,3435712⟩,
  ⟨3116026,3435670⟩,
  ⟨3115978,3435627⟩,
  ⟨3115929,3435585⟩,
  ⟨3115881,3435543⟩,
  ⟨3115832,3435500⟩,
  ⟨3115784,3435458⟩,
  ⟨3115736,3435416⟩,
  ⟨3115687,3435374⟩,
  ⟨3115639,3435331⟩,
  ⟨3115591,3435289⟩,
  ⟨3115542,3435247⟩,
  ⟨3115494,3435205⟩,
  ⟨3115446,3435162⟩,
  ⟨3115397,3435120⟩,
  ⟨3115349,3435078⟩,
  ⟨3115300,3435036⟩,
  ⟨3115252,3434993⟩
]

theorem screenA101300Block12800_12832 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12800 screenA101300Boundary12832 screenA101300Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12800 screenA101300Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12832_12864 : List CellEndpoint := [
  ⟨3115204,3434951⟩,
  ⟨3115155,3434909⟩,
  ⟨3115107,3434867⟩,
  ⟨3115059,3434824⟩,
  ⟨3115010,3434782⟩,
  ⟨3114962,3434740⟩,
  ⟨3114914,3434698⟩,
  ⟨3114866,3434656⟩,
  ⟨3114817,3434613⟩,
  ⟨3114769,3434571⟩,
  ⟨3114721,3434529⟩,
  ⟨3114672,3434487⟩,
  ⟨3114624,3434445⟩,
  ⟨3114576,3434402⟩,
  ⟨3114527,3434360⟩,
  ⟨3114479,3434318⟩,
  ⟨3114431,3434276⟩,
  ⟨3114382,3434234⟩,
  ⟨3114334,3434191⟩,
  ⟨3114286,3434149⟩,
  ⟨3114238,3434107⟩,
  ⟨3114189,3434065⟩,
  ⟨3114141,3434023⟩,
  ⟨3114093,3433980⟩,
  ⟨3114044,3433938⟩,
  ⟨3113996,3433896⟩,
  ⟨3113948,3433854⟩,
  ⟨3113900,3433812⟩,
  ⟨3113851,3433770⟩,
  ⟨3113803,3433727⟩,
  ⟨3113755,3433685⟩,
  ⟨3113707,3433643⟩
]

theorem screenA101300Block12832_12864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12832 screenA101300Boundary12864 screenA101300Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12832 screenA101300Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12864_12896 : List CellEndpoint := [
  ⟨3113658,3433601⟩,
  ⟨3113610,3433559⟩,
  ⟨3113562,3433517⟩,
  ⟨3113514,3433475⟩,
  ⟨3113465,3433432⟩,
  ⟨3113417,3433390⟩,
  ⟨3113369,3433348⟩,
  ⟨3113321,3433306⟩,
  ⟨3113273,3433264⟩,
  ⟨3113224,3433222⟩,
  ⟨3113176,3433180⟩,
  ⟨3113128,3433138⟩,
  ⟨3113080,3433095⟩,
  ⟨3113031,3433053⟩,
  ⟨3112983,3433011⟩,
  ⟨3112935,3432969⟩,
  ⟨3112887,3432927⟩,
  ⟨3112839,3432885⟩,
  ⟨3112790,3432843⟩,
  ⟨3112742,3432801⟩,
  ⟨3112694,3432759⟩,
  ⟨3112646,3432717⟩,
  ⟨3112598,3432674⟩,
  ⟨3112550,3432632⟩,
  ⟨3112501,3432590⟩,
  ⟨3112453,3432548⟩,
  ⟨3112405,3432506⟩,
  ⟨3112357,3432464⟩,
  ⟨3112309,3432422⟩,
  ⟨3112260,3432380⟩,
  ⟨3112212,3432338⟩,
  ⟨3112164,3432296⟩
]

theorem screenA101300Block12864_12896 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12864 screenA101300Boundary12896 screenA101300Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12864 screenA101300Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12896_12928 : List CellEndpoint := [
  ⟨3112116,3432254⟩,
  ⟨3112068,3432212⟩,
  ⟨3112020,3432170⟩,
  ⟨3111972,3432128⟩,
  ⟨3111923,3432086⟩,
  ⟨3111875,3432044⟩,
  ⟨3111827,3432001⟩,
  ⟨3111779,3431959⟩,
  ⟨3111731,3431917⟩,
  ⟨3111683,3431875⟩,
  ⟨3111635,3431833⟩,
  ⟨3111586,3431791⟩,
  ⟨3111538,3431749⟩,
  ⟨3111490,3431707⟩,
  ⟨3111442,3431665⟩,
  ⟨3111394,3431623⟩,
  ⟨3111346,3431581⟩,
  ⟨3111298,3431539⟩,
  ⟨3111250,3431497⟩,
  ⟨3111201,3431455⟩,
  ⟨3111153,3431413⟩,
  ⟨3111105,3431371⟩,
  ⟨3111057,3431329⟩,
  ⟨3111009,3431287⟩,
  ⟨3110961,3431245⟩,
  ⟨3110913,3431203⟩,
  ⟨3110865,3431161⟩,
  ⟨3110817,3431119⟩,
  ⟨3110769,3431077⟩,
  ⟨3110721,3431035⟩,
  ⟨3110672,3430993⟩,
  ⟨3110624,3430951⟩
]

theorem screenA101300Block12896_12928 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12896 screenA101300Boundary12928 screenA101300Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12896 screenA101300Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12928_12960 : List CellEndpoint := [
  ⟨3110576,3430909⟩,
  ⟨3110528,3430867⟩,
  ⟨3110480,3430825⟩,
  ⟨3110432,3430783⟩,
  ⟨3110384,3430742⟩,
  ⟨3110336,3430700⟩,
  ⟨3110288,3430658⟩,
  ⟨3110240,3430616⟩,
  ⟨3110192,3430574⟩,
  ⟨3110144,3430532⟩,
  ⟨3110096,3430490⟩,
  ⟨3110048,3430448⟩,
  ⟨3109999,3430406⟩,
  ⟨3109951,3430364⟩,
  ⟨3109903,3430322⟩,
  ⟨3109855,3430280⟩,
  ⟨3109807,3430238⟩,
  ⟨3109759,3430196⟩,
  ⟨3109711,3430154⟩,
  ⟨3109663,3430113⟩,
  ⟨3109615,3430071⟩,
  ⟨3109567,3430029⟩,
  ⟨3109519,3429987⟩,
  ⟨3109471,3429945⟩,
  ⟨3109423,3429903⟩,
  ⟨3109375,3429861⟩,
  ⟨3109327,3429819⟩,
  ⟨3109279,3429777⟩,
  ⟨3109231,3429735⟩,
  ⟨3109183,3429694⟩,
  ⟨3109135,3429652⟩,
  ⟨3109087,3429610⟩
]

theorem screenA101300Block12928_12960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12928 screenA101300Boundary12960 screenA101300Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12928 screenA101300Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12960_12992 : List CellEndpoint := [
  ⟨3109039,3429568⟩,
  ⟨3108991,3429526⟩,
  ⟨3108943,3429484⟩,
  ⟨3108895,3429442⟩,
  ⟨3108847,3429400⟩,
  ⟨3108799,3429359⟩,
  ⟨3108751,3429317⟩,
  ⟨3108703,3429275⟩,
  ⟨3108655,3429233⟩,
  ⟨3108607,3429191⟩,
  ⟨3108559,3429149⟩,
  ⟨3108511,3429107⟩,
  ⟨3108463,3429066⟩,
  ⟨3108415,3429024⟩,
  ⟨3108367,3428982⟩,
  ⟨3108319,3428940⟩,
  ⟨3108272,3428898⟩,
  ⟨3108224,3428856⟩,
  ⟨3108176,3428815⟩,
  ⟨3108128,3428773⟩,
  ⟨3108080,3428731⟩,
  ⟨3108032,3428689⟩,
  ⟨3107984,3428647⟩,
  ⟨3107936,3428605⟩,
  ⟨3107888,3428564⟩,
  ⟨3107840,3428522⟩,
  ⟨3107792,3428480⟩,
  ⟨3107744,3428438⟩,
  ⟨3107696,3428396⟩,
  ⟨3107648,3428355⟩,
  ⟨3107601,3428313⟩,
  ⟨3107553,3428271⟩
]

theorem screenA101300Block12960_12992 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12960 screenA101300Boundary12992 screenA101300Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12960 screenA101300Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12992_13024 : List CellEndpoint := [
  ⟨3107505,3428229⟩,
  ⟨3107457,3428187⟩,
  ⟨3107409,3428146⟩,
  ⟨3107361,3428104⟩,
  ⟨3107313,3428062⟩,
  ⟨3107265,3428020⟩,
  ⟨3107217,3427979⟩,
  ⟨3107169,3427937⟩,
  ⟨3107122,3427895⟩,
  ⟨3107074,3427853⟩,
  ⟨3107026,3427811⟩,
  ⟨3106978,3427770⟩,
  ⟨3106930,3427728⟩,
  ⟨3106882,3427686⟩,
  ⟨3106834,3427644⟩,
  ⟨3106787,3427603⟩,
  ⟨3106739,3427561⟩,
  ⟨3106691,3427519⟩,
  ⟨3106643,3427477⟩,
  ⟨3106595,3427436⟩,
  ⟨3106547,3427394⟩,
  ⟨3106499,3427352⟩,
  ⟨3106452,3427311⟩,
  ⟨3106404,3427269⟩,
  ⟨3106356,3427227⟩,
  ⟨3106308,3427185⟩,
  ⟨3106260,3427144⟩,
  ⟨3106212,3427102⟩,
  ⟨3106165,3427060⟩,
  ⟨3106117,3427018⟩,
  ⟨3106069,3426977⟩,
  ⟨3106021,3426935⟩
]

theorem screenA101300Block12992_13024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12992 screenA101300Boundary13024 screenA101300Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 12992 screenA101300Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13024_13056 : List CellEndpoint := [
  ⟨3105973,3426893⟩,
  ⟨3105925,3426852⟩,
  ⟨3105878,3426810⟩,
  ⟨3105830,3426768⟩,
  ⟨3105782,3426727⟩,
  ⟨3105734,3426685⟩,
  ⟨3105686,3426643⟩,
  ⟨3105639,3426602⟩,
  ⟨3105591,3426560⟩,
  ⟨3105543,3426518⟩,
  ⟨3105495,3426476⟩,
  ⟨3105447,3426435⟩,
  ⟨3105400,3426393⟩,
  ⟨3105352,3426351⟩,
  ⟨3105304,3426310⟩,
  ⟨3105256,3426268⟩,
  ⟨3105208,3426227⟩,
  ⟨3105161,3426185⟩,
  ⟨3105113,3426143⟩,
  ⟨3105065,3426102⟩,
  ⟨3105017,3426060⟩,
  ⟨3104970,3426018⟩,
  ⟨3104922,3425977⟩,
  ⟨3104874,3425935⟩,
  ⟨3104826,3425893⟩,
  ⟨3104779,3425852⟩,
  ⟨3104731,3425810⟩,
  ⟨3104683,3425768⟩,
  ⟨3104635,3425727⟩,
  ⟨3104588,3425685⟩,
  ⟨3104540,3425644⟩,
  ⟨3104492,3425602⟩
]

theorem screenA101300Block13024_13056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13024 screenA101300Boundary13056 screenA101300Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13024 screenA101300Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13056_13088 : List CellEndpoint := [
  ⟨3104444,3425560⟩,
  ⟨3104397,3425519⟩,
  ⟨3104349,3425477⟩,
  ⟨3104301,3425436⟩,
  ⟨3104253,3425394⟩,
  ⟨3104206,3425352⟩,
  ⟨3104158,3425311⟩,
  ⟨3104110,3425269⟩,
  ⟨3104063,3425228⟩,
  ⟨3104015,3425186⟩,
  ⟨3103967,3425144⟩,
  ⟨3103919,3425103⟩,
  ⟨3103872,3425061⟩,
  ⟨3103824,3425020⟩,
  ⟨3103776,3424978⟩,
  ⟨3103729,3424936⟩,
  ⟨3103681,3424895⟩,
  ⟨3103633,3424853⟩,
  ⟨3103586,3424812⟩,
  ⟨3103538,3424770⟩,
  ⟨3103490,3424729⟩,
  ⟨3103442,3424687⟩,
  ⟨3103395,3424646⟩,
  ⟨3103347,3424604⟩,
  ⟨3103299,3424562⟩,
  ⟨3103252,3424521⟩,
  ⟨3103204,3424479⟩,
  ⟨3103156,3424438⟩,
  ⟨3103109,3424396⟩,
  ⟨3103061,3424355⟩,
  ⟨3103013,3424313⟩,
  ⟨3102966,3424272⟩
]

theorem screenA101300Block13056_13088 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13056 screenA101300Boundary13088 screenA101300Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13056 screenA101300Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13088_13120 : List CellEndpoint := [
  ⟨3102918,3424230⟩,
  ⟨3102871,3424189⟩,
  ⟨3102823,3424147⟩,
  ⟨3102775,3424106⟩,
  ⟨3102728,3424064⟩,
  ⟨3102680,3424023⟩,
  ⟨3102632,3423981⟩,
  ⟨3102585,3423940⟩,
  ⟨3102537,3423898⟩,
  ⟨3102489,3423857⟩,
  ⟨3102442,3423815⟩,
  ⟨3102394,3423774⟩,
  ⟨3102347,3423732⟩,
  ⟨3102299,3423691⟩,
  ⟨3102251,3423649⟩,
  ⟨3102204,3423608⟩,
  ⟨3102156,3423566⟩,
  ⟨3102108,3423525⟩,
  ⟨3102061,3423483⟩,
  ⟨3102013,3423442⟩,
  ⟨3101966,3423400⟩,
  ⟨3101918,3423359⟩,
  ⟨3101870,3423317⟩,
  ⟨3101823,3423276⟩,
  ⟨3101775,3423234⟩,
  ⟨3101728,3423193⟩,
  ⟨3101680,3423151⟩,
  ⟨3101633,3423110⟩,
  ⟨3101585,3423069⟩,
  ⟨3101537,3423027⟩,
  ⟨3101490,3422986⟩,
  ⟨3101442,3422944⟩
]

theorem screenA101300Block13088_13120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13088 screenA101300Boundary13120 screenA101300Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13088 screenA101300Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13120_13152 : List CellEndpoint := [
  ⟨3101395,3422903⟩,
  ⟨3101347,3422861⟩,
  ⟨3101300,3422820⟩,
  ⟨3101252,3422778⟩,
  ⟨3101204,3422737⟩,
  ⟨3101157,3422696⟩,
  ⟨3101109,3422654⟩,
  ⟨3101062,3422613⟩,
  ⟨3101014,3422571⟩,
  ⟨3100967,3422530⟩,
  ⟨3100919,3422489⟩,
  ⟨3100872,3422447⟩,
  ⟨3100824,3422406⟩,
  ⟨3100777,3422364⟩,
  ⟨3100729,3422323⟩,
  ⟨3100681,3422281⟩,
  ⟨3100634,3422240⟩,
  ⟨3100586,3422199⟩,
  ⟨3100539,3422157⟩,
  ⟨3100491,3422116⟩,
  ⟨3100444,3422075⟩,
  ⟨3100396,3422033⟩,
  ⟨3100349,3421992⟩,
  ⟨3100301,3421950⟩,
  ⟨3100254,3421909⟩,
  ⟨3100206,3421868⟩,
  ⟨3100159,3421826⟩,
  ⟨3100111,3421785⟩,
  ⟨3100064,3421744⟩,
  ⟨3100016,3421702⟩,
  ⟨3099969,3421661⟩,
  ⟨3099921,3421619⟩
]

theorem screenA101300Block13120_13152 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13120 screenA101300Boundary13152 screenA101300Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13120 screenA101300Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13152_13184 : List CellEndpoint := [
  ⟨3099874,3421578⟩,
  ⟨3099826,3421537⟩,
  ⟨3099779,3421495⟩,
  ⟨3099731,3421454⟩,
  ⟨3099684,3421413⟩,
  ⟨3099636,3421371⟩,
  ⟨3099589,3421330⟩,
  ⟨3099541,3421289⟩,
  ⟨3099494,3421247⟩,
  ⟨3099446,3421206⟩,
  ⟨3099399,3421165⟩,
  ⟨3099352,3421123⟩,
  ⟨3099304,3421082⟩,
  ⟨3099257,3421041⟩,
  ⟨3099209,3420999⟩,
  ⟨3099162,3420958⟩,
  ⟨3099114,3420917⟩,
  ⟨3099067,3420876⟩,
  ⟨3099019,3420834⟩,
  ⟨3098972,3420793⟩,
  ⟨3098925,3420752⟩,
  ⟨3098877,3420710⟩,
  ⟨3098830,3420669⟩,
  ⟨3098782,3420628⟩,
  ⟨3098735,3420586⟩,
  ⟨3098687,3420545⟩,
  ⟨3098640,3420504⟩,
  ⟨3098593,3420463⟩,
  ⟨3098545,3420421⟩,
  ⟨3098498,3420380⟩,
  ⟨3098450,3420339⟩,
  ⟨3098403,3420298⟩
]

theorem screenA101300Block13152_13184 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13152 screenA101300Boundary13184 screenA101300Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13152 screenA101300Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13184_13216 : List CellEndpoint := [
  ⟨3098356,3420256⟩,
  ⟨3098308,3420215⟩,
  ⟨3098261,3420174⟩,
  ⟨3098213,3420133⟩,
  ⟨3098166,3420091⟩,
  ⟨3098119,3420050⟩,
  ⟨3098071,3420009⟩,
  ⟨3098024,3419968⟩,
  ⟨3097976,3419926⟩,
  ⟨3097929,3419885⟩,
  ⟨3097882,3419844⟩,
  ⟨3097834,3419803⟩,
  ⟨3097787,3419761⟩,
  ⟨3097740,3419720⟩,
  ⟨3097692,3419679⟩,
  ⟨3097645,3419638⟩,
  ⟨3097597,3419596⟩,
  ⟨3097550,3419555⟩,
  ⟨3097503,3419514⟩,
  ⟨3097455,3419473⟩,
  ⟨3097408,3419432⟩,
  ⟨3097361,3419390⟩,
  ⟨3097313,3419349⟩,
  ⟨3097266,3419308⟩,
  ⟨3097219,3419267⟩,
  ⟨3097171,3419226⟩,
  ⟨3097124,3419184⟩,
  ⟨3097077,3419143⟩,
  ⟨3097029,3419102⟩,
  ⟨3096982,3419061⟩,
  ⟨3096935,3419020⟩,
  ⟨3096887,3418978⟩
]

theorem screenA101300Block13184_13216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13184 screenA101300Boundary13216 screenA101300Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13184 screenA101300Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13216_13248 : List CellEndpoint := [
  ⟨3096840,3418937⟩,
  ⟨3096793,3418896⟩,
  ⟨3096745,3418855⟩,
  ⟨3096698,3418814⟩,
  ⟨3096651,3418773⟩,
  ⟨3096604,3418731⟩,
  ⟨3096556,3418690⟩,
  ⟨3096509,3418649⟩,
  ⟨3096462,3418608⟩,
  ⟨3096414,3418567⟩,
  ⟨3096367,3418526⟩,
  ⟨3096320,3418484⟩,
  ⟨3096273,3418443⟩,
  ⟨3096225,3418402⟩,
  ⟨3096178,3418361⟩,
  ⟨3096131,3418320⟩,
  ⟨3096083,3418279⟩,
  ⟨3096036,3418238⟩,
  ⟨3095989,3418196⟩,
  ⟨3095942,3418155⟩,
  ⟨3095894,3418114⟩,
  ⟨3095847,3418073⟩,
  ⟨3095800,3418032⟩,
  ⟨3095753,3417991⟩,
  ⟨3095705,3417950⟩,
  ⟨3095658,3417909⟩,
  ⟨3095611,3417867⟩,
  ⟨3095564,3417826⟩,
  ⟨3095516,3417785⟩,
  ⟨3095469,3417744⟩,
  ⟨3095422,3417703⟩,
  ⟨3095375,3417662⟩
]

theorem screenA101300Block13216_13248 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13216 screenA101300Boundary13248 screenA101300Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13216 screenA101300Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13248_13280 : List CellEndpoint := [
  ⟨3095327,3417621⟩,
  ⟨3095280,3417580⟩,
  ⟨3095233,3417539⟩,
  ⟨3095186,3417498⟩,
  ⟨3095138,3417457⟩,
  ⟨3095091,3417415⟩,
  ⟨3095044,3417374⟩,
  ⟨3094997,3417333⟩,
  ⟨3094949,3417292⟩,
  ⟨3094902,3417251⟩,
  ⟨3094855,3417210⟩,
  ⟨3094808,3417169⟩,
  ⟨3094761,3417128⟩,
  ⟨3094713,3417087⟩,
  ⟨3094666,3417046⟩,
  ⟨3094619,3417005⟩,
  ⟨3094572,3416964⟩,
  ⟨3094525,3416923⟩,
  ⟨3094477,3416882⟩,
  ⟨3094430,3416841⟩,
  ⟨3094383,3416800⟩,
  ⟨3094336,3416759⟩,
  ⟨3094289,3416717⟩,
  ⟨3094241,3416676⟩,
  ⟨3094194,3416635⟩,
  ⟨3094147,3416594⟩,
  ⟨3094100,3416553⟩,
  ⟨3094053,3416512⟩,
  ⟨3094006,3416471⟩,
  ⟨3093958,3416430⟩,
  ⟨3093911,3416389⟩,
  ⟨3093864,3416348⟩
]

theorem screenA101300Block13248_13280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13248 screenA101300Boundary13280 screenA101300Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13248 screenA101300Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows13280_13312 : List CellEndpoint := [
  ⟨3093817,3416307⟩,
  ⟨3093770,3416266⟩,
  ⟨3093723,3416225⟩,
  ⟨3093675,3416184⟩,
  ⟨3093628,3416143⟩,
  ⟨3093581,3416102⟩,
  ⟨3093534,3416061⟩,
  ⟨3093487,3416020⟩,
  ⟨3093440,3415979⟩,
  ⟨3093393,3415938⟩,
  ⟨3093345,3415897⟩,
  ⟨3093298,3415856⟩,
  ⟨3093251,3415815⟩,
  ⟨3093204,3415774⟩,
  ⟨3093157,3415733⟩,
  ⟨3093110,3415692⟩,
  ⟨3093063,3415651⟩,
  ⟨3093016,3415611⟩,
  ⟨3092968,3415570⟩,
  ⟨3092921,3415529⟩,
  ⟨3092874,3415488⟩,
  ⟨3092827,3415447⟩,
  ⟨3092780,3415406⟩,
  ⟨3092733,3415365⟩,
  ⟨3092686,3415324⟩,
  ⟨3092639,3415283⟩,
  ⟨3092592,3415242⟩,
  ⟨3092545,3415201⟩,
  ⟨3092497,3415160⟩,
  ⟨3092450,3415119⟩,
  ⟨3092403,3415078⟩,
  ⟨3092356,3415037⟩
]

theorem screenA101300Block13280_13312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13280 screenA101300Boundary13312 screenA101300Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 13280 screenA101300Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows12800_12864 : List CellEndpoint := screenA101300Rows12800_12832++screenA101300Rows12832_12864
theorem screenA101300Block12800_12864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12800 screenA101300Boundary12864 screenA101300Rows12800_12864 :=
  screenA101300Block12800_12832.append screenA101300Block12832_12864

def screenA101300Rows12864_12928 : List CellEndpoint := screenA101300Rows12864_12896++screenA101300Rows12896_12928
theorem screenA101300Block12864_12928 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12864 screenA101300Boundary12928 screenA101300Rows12864_12928 :=
  screenA101300Block12864_12896.append screenA101300Block12896_12928

def screenA101300Rows12800_12928 : List CellEndpoint := screenA101300Rows12800_12864++screenA101300Rows12864_12928
theorem screenA101300Block12800_12928 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12800 screenA101300Boundary12928 screenA101300Rows12800_12928 :=
  screenA101300Block12800_12864.append screenA101300Block12864_12928

def screenA101300Rows12928_12992 : List CellEndpoint := screenA101300Rows12928_12960++screenA101300Rows12960_12992
theorem screenA101300Block12928_12992 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12928 screenA101300Boundary12992 screenA101300Rows12928_12992 :=
  screenA101300Block12928_12960.append screenA101300Block12960_12992

def screenA101300Rows12992_13056 : List CellEndpoint := screenA101300Rows12992_13024++screenA101300Rows13024_13056
theorem screenA101300Block12992_13056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12992 screenA101300Boundary13056 screenA101300Rows12992_13056 :=
  screenA101300Block12992_13024.append screenA101300Block13024_13056

def screenA101300Rows12928_13056 : List CellEndpoint := screenA101300Rows12928_12992++screenA101300Rows12992_13056
theorem screenA101300Block12928_13056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12928 screenA101300Boundary13056 screenA101300Rows12928_13056 :=
  screenA101300Block12928_12992.append screenA101300Block12992_13056

def screenA101300Rows12800_13056 : List CellEndpoint := screenA101300Rows12800_12928++screenA101300Rows12928_13056
theorem screenA101300Block12800_13056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12800 screenA101300Boundary13056 screenA101300Rows12800_13056 :=
  screenA101300Block12800_12928.append screenA101300Block12928_13056

def screenA101300Rows13056_13120 : List CellEndpoint := screenA101300Rows13056_13088++screenA101300Rows13088_13120
theorem screenA101300Block13056_13120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13056 screenA101300Boundary13120 screenA101300Rows13056_13120 :=
  screenA101300Block13056_13088.append screenA101300Block13088_13120

def screenA101300Rows13120_13184 : List CellEndpoint := screenA101300Rows13120_13152++screenA101300Rows13152_13184
theorem screenA101300Block13120_13184 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13120 screenA101300Boundary13184 screenA101300Rows13120_13184 :=
  screenA101300Block13120_13152.append screenA101300Block13152_13184

def screenA101300Rows13056_13184 : List CellEndpoint := screenA101300Rows13056_13120++screenA101300Rows13120_13184
theorem screenA101300Block13056_13184 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13056 screenA101300Boundary13184 screenA101300Rows13056_13184 :=
  screenA101300Block13056_13120.append screenA101300Block13120_13184

def screenA101300Rows13184_13248 : List CellEndpoint := screenA101300Rows13184_13216++screenA101300Rows13216_13248
theorem screenA101300Block13184_13248 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13184 screenA101300Boundary13248 screenA101300Rows13184_13248 :=
  screenA101300Block13184_13216.append screenA101300Block13216_13248

def screenA101300Rows13248_13312 : List CellEndpoint := screenA101300Rows13248_13280++screenA101300Rows13280_13312
theorem screenA101300Block13248_13312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13248 screenA101300Boundary13312 screenA101300Rows13248_13312 :=
  screenA101300Block13248_13280.append screenA101300Block13280_13312

def screenA101300Rows13184_13312 : List CellEndpoint := screenA101300Rows13184_13248++screenA101300Rows13248_13312
theorem screenA101300Block13184_13312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13184 screenA101300Boundary13312 screenA101300Rows13184_13312 :=
  screenA101300Block13184_13248.append screenA101300Block13248_13312

def screenA101300Rows13056_13312 : List CellEndpoint := screenA101300Rows13056_13184++screenA101300Rows13184_13312
theorem screenA101300Block13056_13312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary13056 screenA101300Boundary13312 screenA101300Rows13056_13312 :=
  screenA101300Block13056_13184.append screenA101300Block13184_13312

def screenA101300Rows12800_13312 : List CellEndpoint := screenA101300Rows12800_13056++screenA101300Rows13056_13312
theorem screenA101300Block12800_13312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary12800 screenA101300Boundary13312 screenA101300Rows12800_13312 :=
  screenA101300Block12800_13056.append screenA101300Block13056_13312

end V8.RealModel.ScreenGrid
