import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows12800_12832 : List CellEndpoint := [
  ⟨3196046,3508107⟩,
  ⟨3195999,3508065⟩,
  ⟨3195952,3508024⟩,
  ⟨3195905,3507982⟩,
  ⟨3195858,3507941⟩,
  ⟨3195811,3507899⟩,
  ⟨3195764,3507858⟩,
  ⟨3195716,3507816⟩,
  ⟨3195669,3507775⟩,
  ⟨3195622,3507733⟩,
  ⟨3195575,3507692⟩,
  ⟨3195528,3507650⟩,
  ⟨3195481,3507608⟩,
  ⟨3195434,3507567⟩,
  ⟨3195387,3507525⟩,
  ⟨3195339,3507484⟩,
  ⟨3195292,3507442⟩,
  ⟨3195245,3507401⟩,
  ⟨3195198,3507359⟩,
  ⟨3195151,3507318⟩,
  ⟨3195104,3507276⟩,
  ⟨3195057,3507235⟩,
  ⟨3195010,3507193⟩,
  ⟨3194963,3507152⟩,
  ⟨3194916,3507110⟩,
  ⟨3194869,3507069⟩,
  ⟨3194822,3507027⟩,
  ⟨3194774,3506986⟩,
  ⟨3194727,3506944⟩,
  ⟨3194680,3506903⟩,
  ⟨3194633,3506861⟩,
  ⟨3194586,3506820⟩
]

theorem screenA130300Block12800_12832 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12800 screenA130300Boundary12832 screenA130300Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12800 screenA130300Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12832_12864 : List CellEndpoint := [
  ⟨3194539,3506778⟩,
  ⟨3194492,3506737⟩,
  ⟨3194445,3506695⟩,
  ⟨3194398,3506654⟩,
  ⟨3194351,3506612⟩,
  ⟨3194304,3506571⟩,
  ⟨3194257,3506530⟩,
  ⟨3194210,3506488⟩,
  ⟨3194163,3506447⟩,
  ⟨3194116,3506405⟩,
  ⟨3194069,3506364⟩,
  ⟨3194022,3506322⟩,
  ⟨3193975,3506281⟩,
  ⟨3193928,3506239⟩,
  ⟨3193881,3506198⟩,
  ⟨3193834,3506157⟩,
  ⟨3193787,3506115⟩,
  ⟨3193740,3506074⟩,
  ⟨3193693,3506032⟩,
  ⟨3193646,3505991⟩,
  ⟨3193599,3505949⟩,
  ⟨3193552,3505908⟩,
  ⟨3193505,3505867⟩,
  ⟨3193458,3505825⟩,
  ⟨3193411,3505784⟩,
  ⟨3193364,3505742⟩,
  ⟨3193317,3505701⟩,
  ⟨3193270,3505660⟩,
  ⟨3193223,3505618⟩,
  ⟨3193176,3505577⟩,
  ⟨3193129,3505535⟩,
  ⟨3193082,3505494⟩
]

theorem screenA130300Block12832_12864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12832 screenA130300Boundary12864 screenA130300Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12832 screenA130300Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12864_12896 : List CellEndpoint := [
  ⟨3193035,3505453⟩,
  ⟨3192988,3505411⟩,
  ⟨3192941,3505370⟩,
  ⟨3192894,3505328⟩,
  ⟨3192847,3505287⟩,
  ⟨3192800,3505246⟩,
  ⟨3192753,3505204⟩,
  ⟨3192706,3505163⟩,
  ⟨3192659,3505122⟩,
  ⟨3192612,3505080⟩,
  ⟨3192565,3505039⟩,
  ⟨3192519,3504997⟩,
  ⟨3192472,3504956⟩,
  ⟨3192425,3504915⟩,
  ⟨3192378,3504873⟩,
  ⟨3192331,3504832⟩,
  ⟨3192284,3504791⟩,
  ⟨3192237,3504749⟩,
  ⟨3192190,3504708⟩,
  ⟨3192143,3504667⟩,
  ⟨3192096,3504625⟩,
  ⟨3192049,3504584⟩,
  ⟨3192002,3504543⟩,
  ⟨3191955,3504501⟩,
  ⟨3191909,3504460⟩,
  ⟨3191862,3504419⟩,
  ⟨3191815,3504377⟩,
  ⟨3191768,3504336⟩,
  ⟨3191721,3504295⟩,
  ⟨3191674,3504253⟩,
  ⟨3191627,3504212⟩,
  ⟨3191580,3504171⟩
]

theorem screenA130300Block12864_12896 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12864 screenA130300Boundary12896 screenA130300Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12864 screenA130300Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12896_12928 : List CellEndpoint := [
  ⟨3191533,3504130⟩,
  ⟨3191487,3504088⟩,
  ⟨3191440,3504047⟩,
  ⟨3191393,3504006⟩,
  ⟨3191346,3503964⟩,
  ⟨3191299,3503923⟩,
  ⟨3191252,3503882⟩,
  ⟨3191205,3503841⟩,
  ⟨3191159,3503799⟩,
  ⟨3191112,3503758⟩,
  ⟨3191065,3503717⟩,
  ⟨3191018,3503675⟩,
  ⟨3190971,3503634⟩,
  ⟨3190924,3503593⟩,
  ⟨3190877,3503552⟩,
  ⟨3190831,3503510⟩,
  ⟨3190784,3503469⟩,
  ⟨3190737,3503428⟩,
  ⟨3190690,3503387⟩,
  ⟨3190643,3503345⟩,
  ⟨3190596,3503304⟩,
  ⟨3190550,3503263⟩,
  ⟨3190503,3503222⟩,
  ⟨3190456,3503180⟩,
  ⟨3190409,3503139⟩,
  ⟨3190362,3503098⟩,
  ⟨3190315,3503057⟩,
  ⟨3190269,3503016⟩,
  ⟨3190222,3502974⟩,
  ⟨3190175,3502933⟩,
  ⟨3190128,3502892⟩,
  ⟨3190081,3502851⟩
]

theorem screenA130300Block12896_12928 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12896 screenA130300Boundary12928 screenA130300Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12896 screenA130300Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12928_12960 : List CellEndpoint := [
  ⟨3190035,3502809⟩,
  ⟨3189988,3502768⟩,
  ⟨3189941,3502727⟩,
  ⟨3189894,3502686⟩,
  ⟨3189847,3502645⟩,
  ⟨3189801,3502603⟩,
  ⟨3189754,3502562⟩,
  ⟨3189707,3502521⟩,
  ⟨3189660,3502480⟩,
  ⟨3189613,3502439⟩,
  ⟨3189567,3502397⟩,
  ⟨3189520,3502356⟩,
  ⟨3189473,3502315⟩,
  ⟨3189426,3502274⟩,
  ⟨3189380,3502233⟩,
  ⟨3189333,3502192⟩,
  ⟨3189286,3502150⟩,
  ⟨3189239,3502109⟩,
  ⟨3189193,3502068⟩,
  ⟨3189146,3502027⟩,
  ⟨3189099,3501986⟩,
  ⟨3189052,3501945⟩,
  ⟨3189006,3501904⟩,
  ⟨3188959,3501862⟩,
  ⟨3188912,3501821⟩,
  ⟨3188865,3501780⟩,
  ⟨3188819,3501739⟩,
  ⟨3188772,3501698⟩,
  ⟨3188725,3501657⟩,
  ⟨3188679,3501616⟩,
  ⟨3188632,3501574⟩,
  ⟨3188585,3501533⟩
]

theorem screenA130300Block12928_12960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12928 screenA130300Boundary12960 screenA130300Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12928 screenA130300Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12960_12992 : List CellEndpoint := [
  ⟨3188538,3501492⟩,
  ⟨3188492,3501451⟩,
  ⟨3188445,3501410⟩,
  ⟨3188398,3501369⟩,
  ⟨3188352,3501328⟩,
  ⟨3188305,3501287⟩,
  ⟨3188258,3501245⟩,
  ⟨3188212,3501204⟩,
  ⟨3188165,3501163⟩,
  ⟨3188118,3501122⟩,
  ⟨3188071,3501081⟩,
  ⟨3188025,3501040⟩,
  ⟨3187978,3500999⟩,
  ⟨3187931,3500958⟩,
  ⟨3187885,3500917⟩,
  ⟨3187838,3500876⟩,
  ⟨3187791,3500835⟩,
  ⟨3187745,3500793⟩,
  ⟨3187698,3500752⟩,
  ⟨3187651,3500711⟩,
  ⟨3187605,3500670⟩,
  ⟨3187558,3500629⟩,
  ⟨3187511,3500588⟩,
  ⟨3187465,3500547⟩,
  ⟨3187418,3500506⟩,
  ⟨3187372,3500465⟩,
  ⟨3187325,3500424⟩,
  ⟨3187278,3500383⟩,
  ⟨3187232,3500342⟩,
  ⟨3187185,3500301⟩,
  ⟨3187138,3500260⟩,
  ⟨3187092,3500219⟩
]

theorem screenA130300Block12960_12992 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12960 screenA130300Boundary12992 screenA130300Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12960 screenA130300Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12992_13024 : List CellEndpoint := [
  ⟨3187045,3500178⟩,
  ⟨3186998,3500137⟩,
  ⟨3186952,3500096⟩,
  ⟨3186905,3500055⟩,
  ⟨3186859,3500014⟩,
  ⟨3186812,3499973⟩,
  ⟨3186765,3499932⟩,
  ⟨3186719,3499890⟩,
  ⟨3186672,3499849⟩,
  ⟨3186626,3499808⟩,
  ⟨3186579,3499767⟩,
  ⟨3186532,3499726⟩,
  ⟨3186486,3499685⟩,
  ⟨3186439,3499644⟩,
  ⟨3186393,3499603⟩,
  ⟨3186346,3499562⟩,
  ⟨3186299,3499521⟩,
  ⟨3186253,3499480⟩,
  ⟨3186206,3499439⟩,
  ⟨3186160,3499399⟩,
  ⟨3186113,3499358⟩,
  ⟨3186067,3499317⟩,
  ⟨3186020,3499276⟩,
  ⟨3185974,3499235⟩,
  ⟨3185927,3499194⟩,
  ⟨3185880,3499153⟩,
  ⟨3185834,3499112⟩,
  ⟨3185787,3499071⟩,
  ⟨3185741,3499030⟩,
  ⟨3185694,3498989⟩,
  ⟨3185648,3498948⟩,
  ⟨3185601,3498907⟩
]

theorem screenA130300Block12992_13024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12992 screenA130300Boundary13024 screenA130300Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12992 screenA130300Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13024_13056 : List CellEndpoint := [
  ⟨3185555,3498866⟩,
  ⟨3185508,3498825⟩,
  ⟨3185461,3498784⟩,
  ⟨3185415,3498743⟩,
  ⟨3185368,3498702⟩,
  ⟨3185322,3498661⟩,
  ⟨3185275,3498620⟩,
  ⟨3185229,3498579⟩,
  ⟨3185182,3498538⟩,
  ⟨3185136,3498498⟩,
  ⟨3185089,3498457⟩,
  ⟨3185043,3498416⟩,
  ⟨3184996,3498375⟩,
  ⟨3184950,3498334⟩,
  ⟨3184903,3498293⟩,
  ⟨3184857,3498252⟩,
  ⟨3184810,3498211⟩,
  ⟨3184764,3498170⟩,
  ⟨3184717,3498129⟩,
  ⟨3184671,3498088⟩,
  ⟨3184624,3498048⟩,
  ⟨3184578,3498007⟩,
  ⟨3184531,3497966⟩,
  ⟨3184485,3497925⟩,
  ⟨3184438,3497884⟩,
  ⟨3184392,3497843⟩,
  ⟨3184345,3497802⟩,
  ⟨3184299,3497761⟩,
  ⟨3184252,3497721⟩,
  ⟨3184206,3497680⟩,
  ⟨3184159,3497639⟩,
  ⟨3184113,3497598⟩
]

theorem screenA130300Block13024_13056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13024 screenA130300Boundary13056 screenA130300Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13024 screenA130300Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13056_13088 : List CellEndpoint := [
  ⟨3184067,3497557⟩,
  ⟨3184020,3497516⟩,
  ⟨3183974,3497475⟩,
  ⟨3183927,3497435⟩,
  ⟨3183881,3497394⟩,
  ⟨3183834,3497353⟩,
  ⟨3183788,3497312⟩,
  ⟨3183741,3497271⟩,
  ⟨3183695,3497230⟩,
  ⟨3183649,3497189⟩,
  ⟨3183602,3497149⟩,
  ⟨3183556,3497108⟩,
  ⟨3183509,3497067⟩,
  ⟨3183463,3497026⟩,
  ⟨3183416,3496985⟩,
  ⟨3183370,3496944⟩,
  ⟨3183324,3496904⟩,
  ⟨3183277,3496863⟩,
  ⟨3183231,3496822⟩,
  ⟨3183184,3496781⟩,
  ⟨3183138,3496740⟩,
  ⟨3183091,3496700⟩,
  ⟨3183045,3496659⟩,
  ⟨3182999,3496618⟩,
  ⟨3182952,3496577⟩,
  ⟨3182906,3496536⟩,
  ⟨3182859,3496496⟩,
  ⟨3182813,3496455⟩,
  ⟨3182767,3496414⟩,
  ⟨3182720,3496373⟩,
  ⟨3182674,3496333⟩,
  ⟨3182628,3496292⟩
]

theorem screenA130300Block13056_13088 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13056 screenA130300Boundary13088 screenA130300Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13056 screenA130300Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13088_13120 : List CellEndpoint := [
  ⟨3182581,3496251⟩,
  ⟨3182535,3496210⟩,
  ⟨3182488,3496169⟩,
  ⟨3182442,3496129⟩,
  ⟨3182396,3496088⟩,
  ⟨3182349,3496047⟩,
  ⟨3182303,3496006⟩,
  ⟨3182257,3495966⟩,
  ⟨3182210,3495925⟩,
  ⟨3182164,3495884⟩,
  ⟨3182118,3495843⟩,
  ⟨3182071,3495803⟩,
  ⟨3182025,3495762⟩,
  ⟨3181979,3495721⟩,
  ⟨3181932,3495680⟩,
  ⟨3181886,3495640⟩,
  ⟨3181840,3495599⟩,
  ⟨3181793,3495558⟩,
  ⟨3181747,3495517⟩,
  ⟨3181701,3495477⟩,
  ⟨3181654,3495436⟩,
  ⟨3181608,3495395⟩,
  ⟨3181562,3495355⟩,
  ⟨3181515,3495314⟩,
  ⟨3181469,3495273⟩,
  ⟨3181423,3495232⟩,
  ⟨3181376,3495192⟩,
  ⟨3181330,3495151⟩,
  ⟨3181284,3495110⟩,
  ⟨3181237,3495070⟩,
  ⟨3181191,3495029⟩,
  ⟨3181145,3494988⟩
]

theorem screenA130300Block13088_13120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13088 screenA130300Boundary13120 screenA130300Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13088 screenA130300Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13120_13152 : List CellEndpoint := [
  ⟨3181099,3494948⟩,
  ⟨3181052,3494907⟩,
  ⟨3181006,3494866⟩,
  ⟨3180960,3494826⟩,
  ⟨3180913,3494785⟩,
  ⟨3180867,3494744⟩,
  ⟨3180821,3494704⟩,
  ⟨3180775,3494663⟩,
  ⟨3180728,3494622⟩,
  ⟨3180682,3494582⟩,
  ⟨3180636,3494541⟩,
  ⟨3180590,3494500⟩,
  ⟨3180543,3494460⟩,
  ⟨3180497,3494419⟩,
  ⟨3180451,3494378⟩,
  ⟨3180405,3494338⟩,
  ⟨3180358,3494297⟩,
  ⟨3180312,3494256⟩,
  ⟨3180266,3494216⟩,
  ⟨3180220,3494175⟩,
  ⟨3180173,3494134⟩,
  ⟨3180127,3494094⟩,
  ⟨3180081,3494053⟩,
  ⟨3180035,3494013⟩,
  ⟨3179988,3493972⟩,
  ⟨3179942,3493931⟩,
  ⟨3179896,3493891⟩,
  ⟨3179850,3493850⟩,
  ⟨3179803,3493809⟩,
  ⟨3179757,3493769⟩,
  ⟨3179711,3493728⟩,
  ⟨3179665,3493688⟩
]

theorem screenA130300Block13120_13152 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13120 screenA130300Boundary13152 screenA130300Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13120 screenA130300Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13152_13184 : List CellEndpoint := [
  ⟨3179619,3493647⟩,
  ⟨3179572,3493606⟩,
  ⟨3179526,3493566⟩,
  ⟨3179480,3493525⟩,
  ⟨3179434,3493485⟩,
  ⟨3179388,3493444⟩,
  ⟨3179341,3493403⟩,
  ⟨3179295,3493363⟩,
  ⟨3179249,3493322⟩,
  ⟨3179203,3493282⟩,
  ⟨3179157,3493241⟩,
  ⟨3179111,3493201⟩,
  ⟨3179064,3493160⟩,
  ⟨3179018,3493119⟩,
  ⟨3178972,3493079⟩,
  ⟨3178926,3493038⟩,
  ⟨3178880,3492998⟩,
  ⟨3178833,3492957⟩,
  ⟨3178787,3492917⟩,
  ⟨3178741,3492876⟩,
  ⟨3178695,3492835⟩,
  ⟨3178649,3492795⟩,
  ⟨3178603,3492754⟩,
  ⟨3178557,3492714⟩,
  ⟨3178510,3492673⟩,
  ⟨3178464,3492633⟩,
  ⟨3178418,3492592⟩,
  ⟨3178372,3492552⟩,
  ⟨3178326,3492511⟩,
  ⟨3178280,3492471⟩,
  ⟨3178234,3492430⟩,
  ⟨3178187,3492390⟩
]

theorem screenA130300Block13152_13184 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13152 screenA130300Boundary13184 screenA130300Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13152 screenA130300Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13184_13216 : List CellEndpoint := [
  ⟨3178141,3492349⟩,
  ⟨3178095,3492309⟩,
  ⟨3178049,3492268⟩,
  ⟨3178003,3492228⟩,
  ⟨3177957,3492187⟩,
  ⟨3177911,3492147⟩,
  ⟨3177865,3492106⟩,
  ⟨3177818,3492066⟩,
  ⟨3177772,3492025⟩,
  ⟨3177726,3491985⟩,
  ⟨3177680,3491944⟩,
  ⟨3177634,3491904⟩,
  ⟨3177588,3491863⟩,
  ⟨3177542,3491823⟩,
  ⟨3177496,3491782⟩,
  ⟨3177450,3491742⟩,
  ⟨3177404,3491701⟩,
  ⟨3177358,3491661⟩,
  ⟨3177311,3491620⟩,
  ⟨3177265,3491580⟩,
  ⟨3177219,3491539⟩,
  ⟨3177173,3491499⟩,
  ⟨3177127,3491458⟩,
  ⟨3177081,3491418⟩,
  ⟨3177035,3491377⟩,
  ⟨3176989,3491337⟩,
  ⟨3176943,3491297⟩,
  ⟨3176897,3491256⟩,
  ⟨3176851,3491216⟩,
  ⟨3176805,3491175⟩,
  ⟨3176759,3491135⟩,
  ⟨3176713,3491094⟩
]

theorem screenA130300Block13184_13216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13184 screenA130300Boundary13216 screenA130300Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13184 screenA130300Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13216_13248 : List CellEndpoint := [
  ⟨3176667,3491054⟩,
  ⟨3176621,3491014⟩,
  ⟨3176575,3490973⟩,
  ⟨3176529,3490933⟩,
  ⟨3176482,3490892⟩,
  ⟨3176436,3490852⟩,
  ⟨3176390,3490811⟩,
  ⟨3176344,3490771⟩,
  ⟨3176298,3490731⟩,
  ⟨3176252,3490690⟩,
  ⟨3176206,3490650⟩,
  ⟨3176160,3490609⟩,
  ⟨3176114,3490569⟩,
  ⟨3176068,3490529⟩,
  ⟨3176022,3490488⟩,
  ⟨3175976,3490448⟩,
  ⟨3175930,3490407⟩,
  ⟨3175884,3490367⟩,
  ⟨3175838,3490327⟩,
  ⟨3175792,3490286⟩,
  ⟨3175746,3490246⟩,
  ⟨3175700,3490205⟩,
  ⟨3175654,3490165⟩,
  ⟨3175608,3490125⟩,
  ⟨3175562,3490084⟩,
  ⟨3175516,3490044⟩,
  ⟨3175470,3490004⟩,
  ⟨3175424,3489963⟩,
  ⟨3175378,3489923⟩,
  ⟨3175332,3489883⟩,
  ⟨3175286,3489842⟩,
  ⟨3175240,3489802⟩
]

theorem screenA130300Block13216_13248 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13216 screenA130300Boundary13248 screenA130300Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13216 screenA130300Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13248_13280 : List CellEndpoint := [
  ⟨3175195,3489762⟩,
  ⟨3175149,3489721⟩,
  ⟨3175103,3489681⟩,
  ⟨3175057,3489640⟩,
  ⟨3175011,3489600⟩,
  ⟨3174965,3489560⟩,
  ⟨3174919,3489519⟩,
  ⟨3174873,3489479⟩,
  ⟨3174827,3489439⟩,
  ⟨3174781,3489399⟩,
  ⟨3174735,3489358⟩,
  ⟨3174689,3489318⟩,
  ⟨3174643,3489278⟩,
  ⟨3174597,3489237⟩,
  ⟨3174551,3489197⟩,
  ⟨3174505,3489157⟩,
  ⟨3174459,3489116⟩,
  ⟨3174414,3489076⟩,
  ⟨3174368,3489036⟩,
  ⟨3174322,3488995⟩,
  ⟨3174276,3488955⟩,
  ⟨3174230,3488915⟩,
  ⟨3174184,3488875⟩,
  ⟨3174138,3488834⟩,
  ⟨3174092,3488794⟩,
  ⟨3174046,3488754⟩,
  ⟨3174000,3488713⟩,
  ⟨3173954,3488673⟩,
  ⟨3173909,3488633⟩,
  ⟨3173863,3488593⟩,
  ⟨3173817,3488552⟩,
  ⟨3173771,3488512⟩
]

theorem screenA130300Block13248_13280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13248 screenA130300Boundary13280 screenA130300Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13248 screenA130300Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13280_13312 : List CellEndpoint := [
  ⟨3173725,3488472⟩,
  ⟨3173679,3488432⟩,
  ⟨3173633,3488391⟩,
  ⟨3173587,3488351⟩,
  ⟨3173542,3488311⟩,
  ⟨3173496,3488270⟩,
  ⟨3173450,3488230⟩,
  ⟨3173404,3488190⟩,
  ⟨3173358,3488150⟩,
  ⟨3173312,3488110⟩,
  ⟨3173266,3488069⟩,
  ⟨3173221,3488029⟩,
  ⟨3173175,3487989⟩,
  ⟨3173129,3487949⟩,
  ⟨3173083,3487908⟩,
  ⟨3173037,3487868⟩,
  ⟨3172991,3487828⟩,
  ⟨3172945,3487788⟩,
  ⟨3172900,3487747⟩,
  ⟨3172854,3487707⟩,
  ⟨3172808,3487667⟩,
  ⟨3172762,3487627⟩,
  ⟨3172716,3487587⟩,
  ⟨3172670,3487546⟩,
  ⟨3172625,3487506⟩,
  ⟨3172579,3487466⟩,
  ⟨3172533,3487426⟩,
  ⟨3172487,3487386⟩,
  ⟨3172441,3487345⟩,
  ⟨3172396,3487305⟩,
  ⟨3172350,3487265⟩,
  ⟨3172304,3487225⟩
]

theorem screenA130300Block13280_13312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13280 screenA130300Boundary13312 screenA130300Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13280 screenA130300Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12800_12864 : List CellEndpoint := screenA130300Rows12800_12832++screenA130300Rows12832_12864
theorem screenA130300Block12800_12864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12800 screenA130300Boundary12864 screenA130300Rows12800_12864 :=
  screenA130300Block12800_12832.append screenA130300Block12832_12864

def screenA130300Rows12864_12928 : List CellEndpoint := screenA130300Rows12864_12896++screenA130300Rows12896_12928
theorem screenA130300Block12864_12928 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12864 screenA130300Boundary12928 screenA130300Rows12864_12928 :=
  screenA130300Block12864_12896.append screenA130300Block12896_12928

def screenA130300Rows12800_12928 : List CellEndpoint := screenA130300Rows12800_12864++screenA130300Rows12864_12928
theorem screenA130300Block12800_12928 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12800 screenA130300Boundary12928 screenA130300Rows12800_12928 :=
  screenA130300Block12800_12864.append screenA130300Block12864_12928

def screenA130300Rows12928_12992 : List CellEndpoint := screenA130300Rows12928_12960++screenA130300Rows12960_12992
theorem screenA130300Block12928_12992 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12928 screenA130300Boundary12992 screenA130300Rows12928_12992 :=
  screenA130300Block12928_12960.append screenA130300Block12960_12992

def screenA130300Rows12992_13056 : List CellEndpoint := screenA130300Rows12992_13024++screenA130300Rows13024_13056
theorem screenA130300Block12992_13056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12992 screenA130300Boundary13056 screenA130300Rows12992_13056 :=
  screenA130300Block12992_13024.append screenA130300Block13024_13056

def screenA130300Rows12928_13056 : List CellEndpoint := screenA130300Rows12928_12992++screenA130300Rows12992_13056
theorem screenA130300Block12928_13056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12928 screenA130300Boundary13056 screenA130300Rows12928_13056 :=
  screenA130300Block12928_12992.append screenA130300Block12992_13056

def screenA130300Rows12800_13056 : List CellEndpoint := screenA130300Rows12800_12928++screenA130300Rows12928_13056
theorem screenA130300Block12800_13056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12800 screenA130300Boundary13056 screenA130300Rows12800_13056 :=
  screenA130300Block12800_12928.append screenA130300Block12928_13056

def screenA130300Rows13056_13120 : List CellEndpoint := screenA130300Rows13056_13088++screenA130300Rows13088_13120
theorem screenA130300Block13056_13120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13056 screenA130300Boundary13120 screenA130300Rows13056_13120 :=
  screenA130300Block13056_13088.append screenA130300Block13088_13120

def screenA130300Rows13120_13184 : List CellEndpoint := screenA130300Rows13120_13152++screenA130300Rows13152_13184
theorem screenA130300Block13120_13184 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13120 screenA130300Boundary13184 screenA130300Rows13120_13184 :=
  screenA130300Block13120_13152.append screenA130300Block13152_13184

def screenA130300Rows13056_13184 : List CellEndpoint := screenA130300Rows13056_13120++screenA130300Rows13120_13184
theorem screenA130300Block13056_13184 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13056 screenA130300Boundary13184 screenA130300Rows13056_13184 :=
  screenA130300Block13056_13120.append screenA130300Block13120_13184

def screenA130300Rows13184_13248 : List CellEndpoint := screenA130300Rows13184_13216++screenA130300Rows13216_13248
theorem screenA130300Block13184_13248 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13184 screenA130300Boundary13248 screenA130300Rows13184_13248 :=
  screenA130300Block13184_13216.append screenA130300Block13216_13248

def screenA130300Rows13248_13312 : List CellEndpoint := screenA130300Rows13248_13280++screenA130300Rows13280_13312
theorem screenA130300Block13248_13312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13248 screenA130300Boundary13312 screenA130300Rows13248_13312 :=
  screenA130300Block13248_13280.append screenA130300Block13280_13312

def screenA130300Rows13184_13312 : List CellEndpoint := screenA130300Rows13184_13248++screenA130300Rows13248_13312
theorem screenA130300Block13184_13312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13184 screenA130300Boundary13312 screenA130300Rows13184_13312 :=
  screenA130300Block13184_13248.append screenA130300Block13248_13312

def screenA130300Rows13056_13312 : List CellEndpoint := screenA130300Rows13056_13184++screenA130300Rows13184_13312
theorem screenA130300Block13056_13312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13056 screenA130300Boundary13312 screenA130300Rows13056_13312 :=
  screenA130300Block13056_13184.append screenA130300Block13184_13312

def screenA130300Rows12800_13312 : List CellEndpoint := screenA130300Rows12800_13056++screenA130300Rows13056_13312
theorem screenA130300Block12800_13312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12800 screenA130300Boundary13312 screenA130300Rows12800_13312 :=
  screenA130300Block12800_13056.append screenA130300Block13056_13312

end V8.RealModel.ScreenGrid
