import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows12800_12832 : List CellEndpoint := [
  ⟨3173577,3488343⟩,
  ⟨3173529,3488302⟩,
  ⟨3173482,3488260⟩,
  ⟨3173434,3488218⟩,
  ⟨3173387,3488176⟩,
  ⟨3173339,3488135⟩,
  ⟨3173291,3488093⟩,
  ⟨3173244,3488051⟩,
  ⟨3173196,3488009⟩,
  ⟨3173149,3487968⟩,
  ⟨3173101,3487926⟩,
  ⟨3173054,3487884⟩,
  ⟨3173006,3487842⟩,
  ⟨3172958,3487801⟩,
  ⟨3172911,3487759⟩,
  ⟨3172863,3487717⟩,
  ⟨3172816,3487675⟩,
  ⟨3172768,3487634⟩,
  ⟨3172721,3487592⟩,
  ⟨3172673,3487550⟩,
  ⟨3172625,3487509⟩,
  ⟨3172578,3487467⟩,
  ⟨3172530,3487425⟩,
  ⟨3172483,3487383⟩,
  ⟨3172435,3487342⟩,
  ⟨3172388,3487300⟩,
  ⟨3172340,3487258⟩,
  ⟨3172293,3487217⟩,
  ⟨3172245,3487175⟩,
  ⟨3172198,3487133⟩,
  ⟨3172150,3487091⟩,
  ⟨3172103,3487050⟩
]

theorem screenA121100Block12800_12832 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12800 screenA121100Boundary12832 screenA121100Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12800 screenA121100Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12832_12864 : List CellEndpoint := [
  ⟨3172055,3487008⟩,
  ⟨3172008,3486966⟩,
  ⟨3171960,3486925⟩,
  ⟨3171913,3486883⟩,
  ⟨3171865,3486841⟩,
  ⟨3171818,3486800⟩,
  ⟨3171770,3486758⟩,
  ⟨3171723,3486716⟩,
  ⟨3171675,3486675⟩,
  ⟨3171628,3486633⟩,
  ⟨3171580,3486591⟩,
  ⟨3171533,3486550⟩,
  ⟨3171485,3486508⟩,
  ⟨3171438,3486466⟩,
  ⟨3171390,3486425⟩,
  ⟨3171343,3486383⟩,
  ⟨3171295,3486342⟩,
  ⟨3171248,3486300⟩,
  ⟨3171200,3486258⟩,
  ⟨3171153,3486217⟩,
  ⟨3171105,3486175⟩,
  ⟨3171058,3486133⟩,
  ⟨3171010,3486092⟩,
  ⟨3170963,3486050⟩,
  ⟨3170915,3486009⟩,
  ⟨3170868,3485967⟩,
  ⟨3170821,3485925⟩,
  ⟨3170773,3485884⟩,
  ⟨3170726,3485842⟩,
  ⟨3170678,3485800⟩,
  ⟨3170631,3485759⟩,
  ⟨3170583,3485717⟩
]

theorem screenA121100Block12832_12864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12832 screenA121100Boundary12864 screenA121100Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12832 screenA121100Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12864_12896 : List CellEndpoint := [
  ⟨3170536,3485676⟩,
  ⟨3170488,3485634⟩,
  ⟨3170441,3485593⟩,
  ⟨3170394,3485551⟩,
  ⟨3170346,3485509⟩,
  ⟨3170299,3485468⟩,
  ⟨3170251,3485426⟩,
  ⟨3170204,3485385⟩,
  ⟨3170157,3485343⟩,
  ⟨3170109,3485301⟩,
  ⟨3170062,3485260⟩,
  ⟨3170014,3485218⟩,
  ⟨3169967,3485177⟩,
  ⟨3169920,3485135⟩,
  ⟨3169872,3485094⟩,
  ⟨3169825,3485052⟩,
  ⟨3169777,3485011⟩,
  ⟨3169730,3484969⟩,
  ⟨3169683,3484927⟩,
  ⟨3169635,3484886⟩,
  ⟨3169588,3484844⟩,
  ⟨3169540,3484803⟩,
  ⟨3169493,3484761⟩,
  ⟨3169446,3484720⟩,
  ⟨3169398,3484678⟩,
  ⟨3169351,3484637⟩,
  ⟨3169304,3484595⟩,
  ⟨3169256,3484554⟩,
  ⟨3169209,3484512⟩,
  ⟨3169162,3484471⟩,
  ⟨3169114,3484429⟩,
  ⟨3169067,3484388⟩
]

theorem screenA121100Block12864_12896 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12864 screenA121100Boundary12896 screenA121100Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12864 screenA121100Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12896_12928 : List CellEndpoint := [
  ⟨3169020,3484346⟩,
  ⟨3168972,3484305⟩,
  ⟨3168925,3484263⟩,
  ⟨3168878,3484222⟩,
  ⟨3168830,3484180⟩,
  ⟨3168783,3484139⟩,
  ⟨3168736,3484097⟩,
  ⟨3168688,3484056⟩,
  ⟨3168641,3484014⟩,
  ⟨3168594,3483973⟩,
  ⟨3168546,3483931⟩,
  ⟨3168499,3483890⟩,
  ⟨3168452,3483848⟩,
  ⟨3168404,3483807⟩,
  ⟨3168357,3483765⟩,
  ⟨3168310,3483724⟩,
  ⟨3168262,3483682⟩,
  ⟨3168215,3483641⟩,
  ⟨3168168,3483599⟩,
  ⟨3168121,3483558⟩,
  ⟨3168073,3483517⟩,
  ⟨3168026,3483475⟩,
  ⟨3167979,3483434⟩,
  ⟨3167931,3483392⟩,
  ⟨3167884,3483351⟩,
  ⟨3167837,3483309⟩,
  ⟨3167790,3483268⟩,
  ⟨3167742,3483227⟩,
  ⟨3167695,3483185⟩,
  ⟨3167648,3483144⟩,
  ⟨3167600,3483102⟩,
  ⟨3167553,3483061⟩
]

theorem screenA121100Block12896_12928 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12896 screenA121100Boundary12928 screenA121100Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12896 screenA121100Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12928_12960 : List CellEndpoint := [
  ⟨3167506,3483019⟩,
  ⟨3167459,3482978⟩,
  ⟨3167411,3482937⟩,
  ⟨3167364,3482895⟩,
  ⟨3167317,3482854⟩,
  ⟨3167270,3482812⟩,
  ⟨3167222,3482771⟩,
  ⟨3167175,3482730⟩,
  ⟨3167128,3482688⟩,
  ⟨3167081,3482647⟩,
  ⟨3167033,3482605⟩,
  ⟨3166986,3482564⟩,
  ⟨3166939,3482523⟩,
  ⟨3166892,3482481⟩,
  ⟨3166845,3482440⟩,
  ⟨3166797,3482398⟩,
  ⟨3166750,3482357⟩,
  ⟨3166703,3482316⟩,
  ⟨3166656,3482274⟩,
  ⟨3166608,3482233⟩,
  ⟨3166561,3482192⟩,
  ⟨3166514,3482150⟩,
  ⟨3166467,3482109⟩,
  ⟨3166420,3482068⟩,
  ⟨3166372,3482026⟩,
  ⟨3166325,3481985⟩,
  ⟨3166278,3481944⟩,
  ⟨3166231,3481902⟩,
  ⟨3166184,3481861⟩,
  ⟨3166136,3481820⟩,
  ⟨3166089,3481778⟩,
  ⟨3166042,3481737⟩
]

theorem screenA121100Block12928_12960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12928 screenA121100Boundary12960 screenA121100Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12928 screenA121100Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12960_12992 : List CellEndpoint := [
  ⟨3165995,3481696⟩,
  ⟨3165948,3481654⟩,
  ⟨3165901,3481613⟩,
  ⟨3165853,3481572⟩,
  ⟨3165806,3481530⟩,
  ⟨3165759,3481489⟩,
  ⟨3165712,3481448⟩,
  ⟨3165665,3481406⟩,
  ⟨3165618,3481365⟩,
  ⟨3165570,3481324⟩,
  ⟨3165523,3481282⟩,
  ⟨3165476,3481241⟩,
  ⟨3165429,3481200⟩,
  ⟨3165382,3481158⟩,
  ⟨3165335,3481117⟩,
  ⟨3165288,3481076⟩,
  ⟨3165240,3481035⟩,
  ⟨3165193,3480993⟩,
  ⟨3165146,3480952⟩,
  ⟨3165099,3480911⟩,
  ⟨3165052,3480870⟩,
  ⟨3165005,3480828⟩,
  ⟨3164958,3480787⟩,
  ⟨3164911,3480746⟩,
  ⟨3164863,3480704⟩,
  ⟨3164816,3480663⟩,
  ⟨3164769,3480622⟩,
  ⟨3164722,3480581⟩,
  ⟨3164675,3480539⟩,
  ⟨3164628,3480498⟩,
  ⟨3164581,3480457⟩,
  ⟨3164534,3480416⟩
]

theorem screenA121100Block12960_12992 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12960 screenA121100Boundary12992 screenA121100Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12960 screenA121100Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12992_13024 : List CellEndpoint := [
  ⟨3164487,3480374⟩,
  ⟨3164440,3480333⟩,
  ⟨3164392,3480292⟩,
  ⟨3164345,3480251⟩,
  ⟨3164298,3480210⟩,
  ⟨3164251,3480168⟩,
  ⟨3164204,3480127⟩,
  ⟨3164157,3480086⟩,
  ⟨3164110,3480045⟩,
  ⟨3164063,3480003⟩,
  ⟨3164016,3479962⟩,
  ⟨3163969,3479921⟩,
  ⟨3163922,3479880⟩,
  ⟨3163875,3479839⟩,
  ⟨3163828,3479797⟩,
  ⟨3163781,3479756⟩,
  ⟨3163734,3479715⟩,
  ⟨3163687,3479674⟩,
  ⟨3163639,3479633⟩,
  ⟨3163592,3479591⟩,
  ⟨3163545,3479550⟩,
  ⟨3163498,3479509⟩,
  ⟨3163451,3479468⟩,
  ⟨3163404,3479427⟩,
  ⟨3163357,3479386⟩,
  ⟨3163310,3479344⟩,
  ⟨3163263,3479303⟩,
  ⟨3163216,3479262⟩,
  ⟨3163169,3479221⟩,
  ⟨3163122,3479180⟩,
  ⟨3163075,3479139⟩,
  ⟨3163028,3479097⟩
]

theorem screenA121100Block12992_13024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12992 screenA121100Boundary13024 screenA121100Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12992 screenA121100Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13024_13056 : List CellEndpoint := [
  ⟨3162981,3479056⟩,
  ⟨3162934,3479015⟩,
  ⟨3162887,3478974⟩,
  ⟨3162840,3478933⟩,
  ⟨3162793,3478892⟩,
  ⟨3162746,3478850⟩,
  ⟨3162699,3478809⟩,
  ⟨3162652,3478768⟩,
  ⟨3162605,3478727⟩,
  ⟨3162558,3478686⟩,
  ⟨3162511,3478645⟩,
  ⟨3162464,3478604⟩,
  ⟨3162417,3478563⟩,
  ⟨3162370,3478521⟩,
  ⟨3162323,3478480⟩,
  ⟨3162277,3478439⟩,
  ⟨3162230,3478398⟩,
  ⟨3162183,3478357⟩,
  ⟨3162136,3478316⟩,
  ⟨3162089,3478275⟩,
  ⟨3162042,3478234⟩,
  ⟨3161995,3478193⟩,
  ⟨3161948,3478152⟩,
  ⟨3161901,3478110⟩,
  ⟨3161854,3478069⟩,
  ⟨3161807,3478028⟩,
  ⟨3161760,3477987⟩,
  ⟨3161713,3477946⟩,
  ⟨3161666,3477905⟩,
  ⟨3161619,3477864⟩,
  ⟨3161572,3477823⟩,
  ⟨3161525,3477782⟩
]

theorem screenA121100Block13024_13056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13024 screenA121100Boundary13056 screenA121100Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13024 screenA121100Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13056_13088 : List CellEndpoint := [
  ⟨3161479,3477741⟩,
  ⟨3161432,3477700⟩,
  ⟨3161385,3477659⟩,
  ⟨3161338,3477618⟩,
  ⟨3161291,3477577⟩,
  ⟨3161244,3477535⟩,
  ⟨3161197,3477494⟩,
  ⟨3161150,3477453⟩,
  ⟨3161103,3477412⟩,
  ⟨3161056,3477371⟩,
  ⟨3161009,3477330⟩,
  ⟨3160963,3477289⟩,
  ⟨3160916,3477248⟩,
  ⟨3160869,3477207⟩,
  ⟨3160822,3477166⟩,
  ⟨3160775,3477125⟩,
  ⟨3160728,3477084⟩,
  ⟨3160681,3477043⟩,
  ⟨3160634,3477002⟩,
  ⟨3160588,3476961⟩,
  ⟨3160541,3476920⟩,
  ⟨3160494,3476879⟩,
  ⟨3160447,3476838⟩,
  ⟨3160400,3476797⟩,
  ⟨3160353,3476756⟩,
  ⟨3160306,3476715⟩,
  ⟨3160259,3476674⟩,
  ⟨3160213,3476633⟩,
  ⟨3160166,3476592⟩,
  ⟨3160119,3476551⟩,
  ⟨3160072,3476510⟩,
  ⟨3160025,3476469⟩
]

theorem screenA121100Block13056_13088 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13056 screenA121100Boundary13088 screenA121100Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13056 screenA121100Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13088_13120 : List CellEndpoint := [
  ⟨3159978,3476428⟩,
  ⟨3159932,3476387⟩,
  ⟨3159885,3476346⟩,
  ⟨3159838,3476305⟩,
  ⟨3159791,3476264⟩,
  ⟨3159744,3476223⟩,
  ⟨3159697,3476182⟩,
  ⟨3159651,3476141⟩,
  ⟨3159604,3476100⟩,
  ⟨3159557,3476059⟩,
  ⟨3159510,3476018⟩,
  ⟨3159463,3475978⟩,
  ⟨3159416,3475937⟩,
  ⟨3159370,3475896⟩,
  ⟨3159323,3475855⟩,
  ⟨3159276,3475814⟩,
  ⟨3159229,3475773⟩,
  ⟨3159182,3475732⟩,
  ⟨3159136,3475691⟩,
  ⟨3159089,3475650⟩,
  ⟨3159042,3475609⟩,
  ⟨3158995,3475568⟩,
  ⟨3158949,3475527⟩,
  ⟨3158902,3475486⟩,
  ⟨3158855,3475445⟩,
  ⟨3158808,3475405⟩,
  ⟨3158761,3475364⟩,
  ⟨3158715,3475323⟩,
  ⟨3158668,3475282⟩,
  ⟨3158621,3475241⟩,
  ⟨3158574,3475200⟩,
  ⟨3158528,3475159⟩
]

theorem screenA121100Block13088_13120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13088 screenA121100Boundary13120 screenA121100Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13088 screenA121100Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13120_13152 : List CellEndpoint := [
  ⟨3158481,3475118⟩,
  ⟨3158434,3475077⟩,
  ⟨3158387,3475036⟩,
  ⟨3158341,3474996⟩,
  ⟨3158294,3474955⟩,
  ⟨3158247,3474914⟩,
  ⟨3158200,3474873⟩,
  ⟨3158154,3474832⟩,
  ⟨3158107,3474791⟩,
  ⟨3158060,3474750⟩,
  ⟨3158013,3474709⟩,
  ⟨3157967,3474669⟩,
  ⟨3157920,3474628⟩,
  ⟨3157873,3474587⟩,
  ⟨3157827,3474546⟩,
  ⟨3157780,3474505⟩,
  ⟨3157733,3474464⟩,
  ⟨3157686,3474423⟩,
  ⟨3157640,3474383⟩,
  ⟨3157593,3474342⟩,
  ⟨3157546,3474301⟩,
  ⟨3157500,3474260⟩,
  ⟨3157453,3474219⟩,
  ⟨3157406,3474178⟩,
  ⟨3157359,3474138⟩,
  ⟨3157313,3474097⟩,
  ⟨3157266,3474056⟩,
  ⟨3157219,3474015⟩,
  ⟨3157173,3473974⟩,
  ⟨3157126,3473933⟩,
  ⟨3157079,3473893⟩,
  ⟨3157033,3473852⟩
]

theorem screenA121100Block13120_13152 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13120 screenA121100Boundary13152 screenA121100Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13120 screenA121100Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13152_13184 : List CellEndpoint := [
  ⟨3156986,3473811⟩,
  ⟨3156939,3473770⟩,
  ⟨3156893,3473729⟩,
  ⟨3156846,3473689⟩,
  ⟨3156799,3473648⟩,
  ⟨3156753,3473607⟩,
  ⟨3156706,3473566⟩,
  ⟨3156659,3473525⟩,
  ⟨3156613,3473485⟩,
  ⟨3156566,3473444⟩,
  ⟨3156520,3473403⟩,
  ⟨3156473,3473362⟩,
  ⟨3156426,3473322⟩,
  ⟨3156380,3473281⟩,
  ⟨3156333,3473240⟩,
  ⟨3156286,3473199⟩,
  ⟨3156240,3473159⟩,
  ⟨3156193,3473118⟩,
  ⟨3156147,3473077⟩,
  ⟨3156100,3473036⟩,
  ⟨3156053,3472995⟩,
  ⟨3156007,3472955⟩,
  ⟨3155960,3472914⟩,
  ⟨3155913,3472873⟩,
  ⟨3155867,3472833⟩,
  ⟨3155820,3472792⟩,
  ⟨3155774,3472751⟩,
  ⟨3155727,3472710⟩,
  ⟨3155680,3472670⟩,
  ⟨3155634,3472629⟩,
  ⟨3155587,3472588⟩,
  ⟨3155541,3472547⟩
]

theorem screenA121100Block13152_13184 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13152 screenA121100Boundary13184 screenA121100Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13152 screenA121100Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13184_13216 : List CellEndpoint := [
  ⟨3155494,3472507⟩,
  ⟨3155447,3472466⟩,
  ⟨3155401,3472425⟩,
  ⟨3155354,3472385⟩,
  ⟨3155308,3472344⟩,
  ⟨3155261,3472303⟩,
  ⟨3155214,3472262⟩,
  ⟨3155168,3472222⟩,
  ⟨3155121,3472181⟩,
  ⟨3155075,3472140⟩,
  ⟨3155028,3472100⟩,
  ⟨3154982,3472059⟩,
  ⟨3154935,3472018⟩,
  ⟨3154889,3471978⟩,
  ⟨3154842,3471937⟩,
  ⟨3154795,3471896⟩,
  ⟨3154749,3471856⟩,
  ⟨3154702,3471815⟩,
  ⟨3154656,3471774⟩,
  ⟨3154609,3471733⟩,
  ⟨3154563,3471693⟩,
  ⟨3154516,3471652⟩,
  ⟨3154470,3471611⟩,
  ⟨3154423,3471571⟩,
  ⟨3154377,3471530⟩,
  ⟨3154330,3471490⟩,
  ⟨3154284,3471449⟩,
  ⟨3154237,3471408⟩,
  ⟨3154190,3471368⟩,
  ⟨3154144,3471327⟩,
  ⟨3154097,3471286⟩,
  ⟨3154051,3471246⟩
]

theorem screenA121100Block13184_13216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13184 screenA121100Boundary13216 screenA121100Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13184 screenA121100Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13216_13248 : List CellEndpoint := [
  ⟨3154004,3471205⟩,
  ⟨3153958,3471164⟩,
  ⟨3153911,3471124⟩,
  ⟨3153865,3471083⟩,
  ⟨3153818,3471042⟩,
  ⟨3153772,3471002⟩,
  ⟨3153725,3470961⟩,
  ⟨3153679,3470921⟩,
  ⟨3153632,3470880⟩,
  ⟨3153586,3470839⟩,
  ⟨3153540,3470799⟩,
  ⟨3153493,3470758⟩,
  ⟨3153447,3470718⟩,
  ⟨3153400,3470677⟩,
  ⟨3153354,3470636⟩,
  ⟨3153307,3470596⟩,
  ⟨3153261,3470555⟩,
  ⟨3153214,3470515⟩,
  ⟨3153168,3470474⟩,
  ⟨3153121,3470433⟩,
  ⟨3153075,3470393⟩,
  ⟨3153028,3470352⟩,
  ⟨3152982,3470312⟩,
  ⟨3152936,3470271⟩,
  ⟨3152889,3470231⟩,
  ⟨3152843,3470190⟩,
  ⟨3152796,3470149⟩,
  ⟨3152750,3470109⟩,
  ⟨3152703,3470068⟩,
  ⟨3152657,3470028⟩,
  ⟨3152610,3469987⟩,
  ⟨3152564,3469947⟩
]

theorem screenA121100Block13216_13248 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13216 screenA121100Boundary13248 screenA121100Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13216 screenA121100Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13248_13280 : List CellEndpoint := [
  ⟨3152518,3469906⟩,
  ⟨3152471,3469866⟩,
  ⟨3152425,3469825⟩,
  ⟨3152378,3469784⟩,
  ⟨3152332,3469744⟩,
  ⟨3152285,3469703⟩,
  ⟨3152239,3469663⟩,
  ⟨3152193,3469622⟩,
  ⟨3152146,3469582⟩,
  ⟨3152100,3469541⟩,
  ⟨3152053,3469501⟩,
  ⟨3152007,3469460⟩,
  ⟨3151961,3469420⟩,
  ⟨3151914,3469379⟩,
  ⟨3151868,3469339⟩,
  ⟨3151822,3469298⟩,
  ⟨3151775,3469258⟩,
  ⟨3151729,3469217⟩,
  ⟨3151682,3469177⟩,
  ⟨3151636,3469136⟩,
  ⟨3151590,3469096⟩,
  ⟨3151543,3469055⟩,
  ⟨3151497,3469015⟩,
  ⟨3151451,3468974⟩,
  ⟨3151404,3468934⟩,
  ⟨3151358,3468893⟩,
  ⟨3151311,3468853⟩,
  ⟨3151265,3468812⟩,
  ⟨3151219,3468772⟩,
  ⟨3151172,3468731⟩,
  ⟨3151126,3468691⟩,
  ⟨3151080,3468650⟩
]

theorem screenA121100Block13248_13280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13248 screenA121100Boundary13280 screenA121100Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13248 screenA121100Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows13280_13312 : List CellEndpoint := [
  ⟨3151033,3468610⟩,
  ⟨3150987,3468569⟩,
  ⟨3150941,3468529⟩,
  ⟨3150894,3468488⟩,
  ⟨3150848,3468448⟩,
  ⟨3150802,3468408⟩,
  ⟨3150755,3468367⟩,
  ⟨3150709,3468327⟩,
  ⟨3150663,3468286⟩,
  ⟨3150616,3468246⟩,
  ⟨3150570,3468205⟩,
  ⟨3150524,3468165⟩,
  ⟨3150477,3468124⟩,
  ⟨3150431,3468084⟩,
  ⟨3150385,3468044⟩,
  ⟨3150338,3468003⟩,
  ⟨3150292,3467963⟩,
  ⟨3150246,3467922⟩,
  ⟨3150200,3467882⟩,
  ⟨3150153,3467841⟩,
  ⟨3150107,3467801⟩,
  ⟨3150061,3467761⟩,
  ⟨3150014,3467720⟩,
  ⟨3149968,3467680⟩,
  ⟨3149922,3467639⟩,
  ⟨3149875,3467599⟩,
  ⟨3149829,3467559⟩,
  ⟨3149783,3467518⟩,
  ⟨3149737,3467478⟩,
  ⟨3149690,3467437⟩,
  ⟨3149644,3467397⟩,
  ⟨3149598,3467357⟩
]

theorem screenA121100Block13280_13312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13280 screenA121100Boundary13312 screenA121100Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 13280 screenA121100Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12800_12864 : List CellEndpoint := screenA121100Rows12800_12832++screenA121100Rows12832_12864
theorem screenA121100Block12800_12864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12800 screenA121100Boundary12864 screenA121100Rows12800_12864 :=
  screenA121100Block12800_12832.append screenA121100Block12832_12864

def screenA121100Rows12864_12928 : List CellEndpoint := screenA121100Rows12864_12896++screenA121100Rows12896_12928
theorem screenA121100Block12864_12928 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12864 screenA121100Boundary12928 screenA121100Rows12864_12928 :=
  screenA121100Block12864_12896.append screenA121100Block12896_12928

def screenA121100Rows12800_12928 : List CellEndpoint := screenA121100Rows12800_12864++screenA121100Rows12864_12928
theorem screenA121100Block12800_12928 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12800 screenA121100Boundary12928 screenA121100Rows12800_12928 :=
  screenA121100Block12800_12864.append screenA121100Block12864_12928

def screenA121100Rows12928_12992 : List CellEndpoint := screenA121100Rows12928_12960++screenA121100Rows12960_12992
theorem screenA121100Block12928_12992 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12928 screenA121100Boundary12992 screenA121100Rows12928_12992 :=
  screenA121100Block12928_12960.append screenA121100Block12960_12992

def screenA121100Rows12992_13056 : List CellEndpoint := screenA121100Rows12992_13024++screenA121100Rows13024_13056
theorem screenA121100Block12992_13056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12992 screenA121100Boundary13056 screenA121100Rows12992_13056 :=
  screenA121100Block12992_13024.append screenA121100Block13024_13056

def screenA121100Rows12928_13056 : List CellEndpoint := screenA121100Rows12928_12992++screenA121100Rows12992_13056
theorem screenA121100Block12928_13056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12928 screenA121100Boundary13056 screenA121100Rows12928_13056 :=
  screenA121100Block12928_12992.append screenA121100Block12992_13056

def screenA121100Rows12800_13056 : List CellEndpoint := screenA121100Rows12800_12928++screenA121100Rows12928_13056
theorem screenA121100Block12800_13056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12800 screenA121100Boundary13056 screenA121100Rows12800_13056 :=
  screenA121100Block12800_12928.append screenA121100Block12928_13056

def screenA121100Rows13056_13120 : List CellEndpoint := screenA121100Rows13056_13088++screenA121100Rows13088_13120
theorem screenA121100Block13056_13120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13056 screenA121100Boundary13120 screenA121100Rows13056_13120 :=
  screenA121100Block13056_13088.append screenA121100Block13088_13120

def screenA121100Rows13120_13184 : List CellEndpoint := screenA121100Rows13120_13152++screenA121100Rows13152_13184
theorem screenA121100Block13120_13184 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13120 screenA121100Boundary13184 screenA121100Rows13120_13184 :=
  screenA121100Block13120_13152.append screenA121100Block13152_13184

def screenA121100Rows13056_13184 : List CellEndpoint := screenA121100Rows13056_13120++screenA121100Rows13120_13184
theorem screenA121100Block13056_13184 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13056 screenA121100Boundary13184 screenA121100Rows13056_13184 :=
  screenA121100Block13056_13120.append screenA121100Block13120_13184

def screenA121100Rows13184_13248 : List CellEndpoint := screenA121100Rows13184_13216++screenA121100Rows13216_13248
theorem screenA121100Block13184_13248 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13184 screenA121100Boundary13248 screenA121100Rows13184_13248 :=
  screenA121100Block13184_13216.append screenA121100Block13216_13248

def screenA121100Rows13248_13312 : List CellEndpoint := screenA121100Rows13248_13280++screenA121100Rows13280_13312
theorem screenA121100Block13248_13312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13248 screenA121100Boundary13312 screenA121100Rows13248_13312 :=
  screenA121100Block13248_13280.append screenA121100Block13280_13312

def screenA121100Rows13184_13312 : List CellEndpoint := screenA121100Rows13184_13248++screenA121100Rows13248_13312
theorem screenA121100Block13184_13312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13184 screenA121100Boundary13312 screenA121100Rows13184_13312 :=
  screenA121100Block13184_13248.append screenA121100Block13248_13312

def screenA121100Rows13056_13312 : List CellEndpoint := screenA121100Rows13056_13184++screenA121100Rows13184_13312
theorem screenA121100Block13056_13312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13056 screenA121100Boundary13312 screenA121100Rows13056_13312 :=
  screenA121100Block13056_13184.append screenA121100Block13184_13312

def screenA121100Rows12800_13312 : List CellEndpoint := screenA121100Rows12800_13056++screenA121100Rows13056_13312
theorem screenA121100Block12800_13312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12800 screenA121100Boundary13312 screenA121100Rows12800_13312 :=
  screenA121100Block12800_13056.append screenA121100Block13056_13312

end V8.RealModel.ScreenGrid
