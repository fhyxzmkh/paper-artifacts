import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows14848_14880 : List CellEndpoint := [
  ⟨3198350,3512370⟩,
  ⟨3198309,3512334⟩,
  ⟨3198268,3512298⟩,
  ⟨3198227,3512262⟩,
  ⟨3198186,3512227⟩,
  ⟨3198145,3512191⟩,
  ⟨3198104,3512155⟩,
  ⟨3198063,3512119⟩,
  ⟨3198023,3512083⟩,
  ⟨3197982,3512048⟩,
  ⟨3197941,3512012⟩,
  ⟨3197900,3511976⟩,
  ⟨3197859,3511940⟩,
  ⟨3197818,3511905⟩,
  ⟨3197777,3511869⟩,
  ⟨3197736,3511833⟩,
  ⟨3197695,3511797⟩,
  ⟨3197654,3511762⟩,
  ⟨3197614,3511726⟩,
  ⟨3197573,3511690⟩,
  ⟨3197532,3511654⟩,
  ⟨3197491,3511619⟩,
  ⟨3197450,3511583⟩,
  ⟨3197409,3511547⟩,
  ⟨3197368,3511511⟩,
  ⟨3197327,3511476⟩,
  ⟨3197287,3511440⟩,
  ⟨3197246,3511404⟩,
  ⟨3197205,3511368⟩,
  ⟨3197164,3511333⟩,
  ⟨3197123,3511297⟩,
  ⟨3197082,3511261⟩
]

theorem screenA175400Block14848_14880 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14848 screenA175400Boundary14880 screenA175400Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14848 screenA175400Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14880_14912 : List CellEndpoint := [
  ⟨3197041,3511225⟩,
  ⟨3197001,3511190⟩,
  ⟨3196960,3511154⟩,
  ⟨3196919,3511118⟩,
  ⟨3196878,3511083⟩,
  ⟨3196837,3511047⟩,
  ⟨3196796,3511011⟩,
  ⟨3196755,3510975⟩,
  ⟨3196715,3510940⟩,
  ⟨3196674,3510904⟩,
  ⟨3196633,3510868⟩,
  ⟨3196592,3510833⟩,
  ⟨3196551,3510797⟩,
  ⟨3196510,3510761⟩,
  ⟨3196470,3510725⟩,
  ⟨3196429,3510690⟩,
  ⟨3196388,3510654⟩,
  ⟨3196347,3510618⟩,
  ⟨3196306,3510583⟩,
  ⟨3196266,3510547⟩,
  ⟨3196225,3510511⟩,
  ⟨3196184,3510476⟩,
  ⟨3196143,3510440⟩,
  ⟨3196102,3510404⟩,
  ⟨3196061,3510369⟩,
  ⟨3196021,3510333⟩,
  ⟨3195980,3510297⟩,
  ⟨3195939,3510262⟩,
  ⟨3195898,3510226⟩,
  ⟨3195857,3510190⟩,
  ⟨3195817,3510155⟩,
  ⟨3195776,3510119⟩
]

theorem screenA175400Block14880_14912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14880 screenA175400Boundary14912 screenA175400Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14880 screenA175400Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14912_14944 : List CellEndpoint := [
  ⟨3195735,3510083⟩,
  ⟨3195694,3510048⟩,
  ⟨3195653,3510012⟩,
  ⟨3195613,3509976⟩,
  ⟨3195572,3509941⟩,
  ⟨3195531,3509905⟩,
  ⟨3195490,3509869⟩,
  ⟨3195450,3509834⟩,
  ⟨3195409,3509798⟩,
  ⟨3195368,3509762⟩,
  ⟨3195327,3509727⟩,
  ⟨3195286,3509691⟩,
  ⟨3195246,3509655⟩,
  ⟨3195205,3509620⟩,
  ⟨3195164,3509584⟩,
  ⟨3195123,3509548⟩,
  ⟨3195083,3509513⟩,
  ⟨3195042,3509477⟩,
  ⟨3195001,3509442⟩,
  ⟨3194960,3509406⟩,
  ⟨3194920,3509370⟩,
  ⟨3194879,3509335⟩,
  ⟨3194838,3509299⟩,
  ⟨3194797,3509264⟩,
  ⟨3194757,3509228⟩,
  ⟨3194716,3509192⟩,
  ⟨3194675,3509157⟩,
  ⟨3194634,3509121⟩,
  ⟨3194594,3509085⟩,
  ⟨3194553,3509050⟩,
  ⟨3194512,3509014⟩,
  ⟨3194471,3508979⟩
]

theorem screenA175400Block14912_14944 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14912 screenA175400Boundary14944 screenA175400Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14912 screenA175400Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14944_14976 : List CellEndpoint := [
  ⟨3194431,3508943⟩,
  ⟨3194390,3508907⟩,
  ⟨3194349,3508872⟩,
  ⟨3194308,3508836⟩,
  ⟨3194268,3508801⟩,
  ⟨3194227,3508765⟩,
  ⟨3194186,3508730⟩,
  ⟨3194145,3508694⟩,
  ⟨3194105,3508658⟩,
  ⟨3194064,3508623⟩,
  ⟨3194023,3508587⟩,
  ⟨3193983,3508552⟩,
  ⟨3193942,3508516⟩,
  ⟨3193901,3508480⟩,
  ⟨3193860,3508445⟩,
  ⟨3193820,3508409⟩,
  ⟨3193779,3508374⟩,
  ⟨3193738,3508338⟩,
  ⟨3193698,3508303⟩,
  ⟨3193657,3508267⟩,
  ⟨3193616,3508232⟩,
  ⟨3193576,3508196⟩,
  ⟨3193535,3508160⟩,
  ⟨3193494,3508125⟩,
  ⟨3193454,3508089⟩,
  ⟨3193413,3508054⟩,
  ⟨3193372,3508018⟩,
  ⟨3193332,3507983⟩,
  ⟨3193291,3507947⟩,
  ⟨3193250,3507912⟩,
  ⟨3193209,3507876⟩,
  ⟨3193169,3507841⟩
]

theorem screenA175400Block14944_14976 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14944 screenA175400Boundary14976 screenA175400Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14944 screenA175400Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14976_15008 : List CellEndpoint := [
  ⟨3193128,3507805⟩,
  ⟨3193087,3507770⟩,
  ⟨3193047,3507734⟩,
  ⟨3193006,3507698⟩,
  ⟨3192965,3507663⟩,
  ⟨3192925,3507627⟩,
  ⟨3192884,3507592⟩,
  ⟨3192844,3507556⟩,
  ⟨3192803,3507521⟩,
  ⟨3192762,3507485⟩,
  ⟨3192722,3507450⟩,
  ⟨3192681,3507414⟩,
  ⟨3192640,3507379⟩,
  ⟨3192600,3507343⟩,
  ⟨3192559,3507308⟩,
  ⟨3192518,3507272⟩,
  ⟨3192478,3507237⟩,
  ⟨3192437,3507201⟩,
  ⟨3192396,3507166⟩,
  ⟨3192356,3507130⟩,
  ⟨3192315,3507095⟩,
  ⟨3192275,3507059⟩,
  ⟨3192234,3507024⟩,
  ⟨3192193,3506988⟩,
  ⟨3192153,3506953⟩,
  ⟨3192112,3506917⟩,
  ⟨3192071,3506882⟩,
  ⟨3192031,3506847⟩,
  ⟨3191990,3506811⟩,
  ⟨3191950,3506776⟩,
  ⟨3191909,3506740⟩,
  ⟨3191868,3506705⟩
]

theorem screenA175400Block14976_15008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14976 screenA175400Boundary15008 screenA175400Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 14976 screenA175400Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15008_15040 : List CellEndpoint := [
  ⟨3191828,3506669⟩,
  ⟨3191787,3506634⟩,
  ⟨3191747,3506598⟩,
  ⟨3191706,3506563⟩,
  ⟨3191665,3506527⟩,
  ⟨3191625,3506492⟩,
  ⟨3191584,3506456⟩,
  ⟨3191544,3506421⟩,
  ⟨3191503,3506386⟩,
  ⟨3191462,3506350⟩,
  ⟨3191422,3506315⟩,
  ⟨3191381,3506279⟩,
  ⟨3191341,3506244⟩,
  ⟨3191300,3506208⟩,
  ⟨3191260,3506173⟩,
  ⟨3191219,3506137⟩,
  ⟨3191178,3506102⟩,
  ⟨3191138,3506067⟩,
  ⟨3191097,3506031⟩,
  ⟨3191057,3505996⟩,
  ⟨3191016,3505960⟩,
  ⟨3190976,3505925⟩,
  ⟨3190935,3505889⟩,
  ⟨3190894,3505854⟩,
  ⟨3190854,3505819⟩,
  ⟨3190813,3505783⟩,
  ⟨3190773,3505748⟩,
  ⟨3190732,3505712⟩,
  ⟨3190692,3505677⟩,
  ⟨3190651,3505642⟩,
  ⟨3190611,3505606⟩,
  ⟨3190570,3505571⟩
]

theorem screenA175400Block15008_15040 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15008 screenA175400Boundary15040 screenA175400Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15008 screenA175400Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15040_15072 : List CellEndpoint := [
  ⟨3190529,3505535⟩,
  ⟨3190489,3505500⟩,
  ⟨3190448,3505465⟩,
  ⟨3190408,3505429⟩,
  ⟨3190367,3505394⟩,
  ⟨3190327,3505358⟩,
  ⟨3190286,3505323⟩,
  ⟨3190246,3505288⟩,
  ⟨3190205,3505252⟩,
  ⟨3190165,3505217⟩,
  ⟨3190124,3505181⟩,
  ⟨3190084,3505146⟩,
  ⟨3190043,3505111⟩,
  ⟨3190003,3505075⟩,
  ⟨3189962,3505040⟩,
  ⟨3189922,3505005⟩,
  ⟨3189881,3504969⟩,
  ⟨3189841,3504934⟩,
  ⟨3189800,3504899⟩,
  ⟨3189760,3504863⟩,
  ⟨3189719,3504828⟩,
  ⟨3189679,3504792⟩,
  ⟨3189638,3504757⟩,
  ⟨3189598,3504722⟩,
  ⟨3189557,3504686⟩,
  ⟨3189517,3504651⟩,
  ⟨3189476,3504616⟩,
  ⟨3189436,3504580⟩,
  ⟨3189395,3504545⟩,
  ⟨3189355,3504510⟩,
  ⟨3189314,3504474⟩,
  ⟨3189274,3504439⟩
]

theorem screenA175400Block15040_15072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15040 screenA175400Boundary15072 screenA175400Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15040 screenA175400Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15072_15104 : List CellEndpoint := [
  ⟨3189233,3504404⟩,
  ⟨3189193,3504368⟩,
  ⟨3189152,3504333⟩,
  ⟨3189112,3504298⟩,
  ⟨3189071,3504262⟩,
  ⟨3189031,3504227⟩,
  ⟨3188990,3504192⟩,
  ⟨3188950,3504156⟩,
  ⟨3188910,3504121⟩,
  ⟨3188869,3504086⟩,
  ⟨3188829,3504050⟩,
  ⟨3188788,3504015⟩,
  ⟨3188748,3503980⟩,
  ⟨3188707,3503944⟩,
  ⟨3188667,3503909⟩,
  ⟨3188626,3503874⟩,
  ⟨3188586,3503839⟩,
  ⟨3188545,3503803⟩,
  ⟨3188505,3503768⟩,
  ⟨3188465,3503733⟩,
  ⟨3188424,3503697⟩,
  ⟨3188384,3503662⟩,
  ⟨3188343,3503627⟩,
  ⟨3188303,3503592⟩,
  ⟨3188262,3503556⟩,
  ⟨3188222,3503521⟩,
  ⟨3188182,3503486⟩,
  ⟨3188141,3503450⟩,
  ⟨3188101,3503415⟩,
  ⟨3188060,3503380⟩,
  ⟨3188020,3503345⟩,
  ⟨3187979,3503309⟩
]

theorem screenA175400Block15072_15104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15072 screenA175400Boundary15104 screenA175400Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15072 screenA175400Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15104_15136 : List CellEndpoint := [
  ⟨3187939,3503274⟩,
  ⟨3187899,3503239⟩,
  ⟨3187858,3503203⟩,
  ⟨3187818,3503168⟩,
  ⟨3187777,3503133⟩,
  ⟨3187737,3503098⟩,
  ⟨3187697,3503062⟩,
  ⟨3187656,3503027⟩,
  ⟨3187616,3502992⟩,
  ⟨3187575,3502957⟩,
  ⟨3187535,3502921⟩,
  ⟨3187495,3502886⟩,
  ⟨3187454,3502851⟩,
  ⟨3187414,3502816⟩,
  ⟨3187373,3502780⟩,
  ⟨3187333,3502745⟩,
  ⟨3187293,3502710⟩,
  ⟨3187252,3502675⟩,
  ⟨3187212,3502640⟩,
  ⟨3187171,3502604⟩,
  ⟨3187131,3502569⟩,
  ⟨3187091,3502534⟩,
  ⟨3187050,3502499⟩,
  ⟨3187010,3502463⟩,
  ⟨3186970,3502428⟩,
  ⟨3186929,3502393⟩,
  ⟨3186889,3502358⟩,
  ⟨3186848,3502323⟩,
  ⟨3186808,3502287⟩,
  ⟨3186768,3502252⟩,
  ⟨3186727,3502217⟩,
  ⟨3186687,3502182⟩
]

theorem screenA175400Block15104_15136 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15104 screenA175400Boundary15136 screenA175400Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15104 screenA175400Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15136_15168 : List CellEndpoint := [
  ⟨3186647,3502146⟩,
  ⟨3186606,3502111⟩,
  ⟨3186566,3502076⟩,
  ⟨3186526,3502041⟩,
  ⟨3186485,3502006⟩,
  ⟨3186445,3501970⟩,
  ⟨3186405,3501935⟩,
  ⟨3186364,3501900⟩,
  ⟨3186324,3501865⟩,
  ⟨3186284,3501830⟩,
  ⟨3186243,3501795⟩,
  ⟨3186203,3501759⟩,
  ⟨3186163,3501724⟩,
  ⟨3186122,3501689⟩,
  ⟨3186082,3501654⟩,
  ⟨3186042,3501619⟩,
  ⟨3186001,3501583⟩,
  ⟨3185961,3501548⟩,
  ⟨3185921,3501513⟩,
  ⟨3185880,3501478⟩,
  ⟨3185840,3501443⟩,
  ⟨3185800,3501408⟩,
  ⟨3185759,3501372⟩,
  ⟨3185719,3501337⟩,
  ⟨3185679,3501302⟩,
  ⟨3185638,3501267⟩,
  ⟨3185598,3501232⟩,
  ⟨3185558,3501197⟩,
  ⟨3185517,3501162⟩,
  ⟨3185477,3501126⟩,
  ⟨3185437,3501091⟩,
  ⟨3185397,3501056⟩
]

theorem screenA175400Block15136_15168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15136 screenA175400Boundary15168 screenA175400Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15136 screenA175400Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15168_15200 : List CellEndpoint := [
  ⟨3185356,3501021⟩,
  ⟨3185316,3500986⟩,
  ⟨3185276,3500951⟩,
  ⟨3185235,3500916⟩,
  ⟨3185195,3500880⟩,
  ⟨3185155,3500845⟩,
  ⟨3185115,3500810⟩,
  ⟨3185074,3500775⟩,
  ⟨3185034,3500740⟩,
  ⟨3184994,3500705⟩,
  ⟨3184953,3500670⟩,
  ⟨3184913,3500635⟩,
  ⟨3184873,3500599⟩,
  ⟨3184833,3500564⟩,
  ⟨3184792,3500529⟩,
  ⟨3184752,3500494⟩,
  ⟨3184712,3500459⟩,
  ⟨3184672,3500424⟩,
  ⟨3184631,3500389⟩,
  ⟨3184591,3500354⟩,
  ⟨3184551,3500319⟩,
  ⟨3184511,3500283⟩,
  ⟨3184470,3500248⟩,
  ⟨3184430,3500213⟩,
  ⟨3184390,3500178⟩,
  ⟨3184350,3500143⟩,
  ⟨3184309,3500108⟩,
  ⟨3184269,3500073⟩,
  ⟨3184229,3500038⟩,
  ⟨3184189,3500003⟩,
  ⟨3184148,3499968⟩,
  ⟨3184108,3499933⟩
]

theorem screenA175400Block15168_15200 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15168 screenA175400Boundary15200 screenA175400Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15168 screenA175400Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15200_15232 : List CellEndpoint := [
  ⟨3184068,3499898⟩,
  ⟨3184028,3499862⟩,
  ⟨3183988,3499827⟩,
  ⟨3183947,3499792⟩,
  ⟨3183907,3499757⟩,
  ⟨3183867,3499722⟩,
  ⟨3183827,3499687⟩,
  ⟨3183786,3499652⟩,
  ⟨3183746,3499617⟩,
  ⟨3183706,3499582⟩,
  ⟨3183666,3499547⟩,
  ⟨3183626,3499512⟩,
  ⟨3183585,3499477⟩,
  ⟨3183545,3499442⟩,
  ⟨3183505,3499407⟩,
  ⟨3183465,3499372⟩,
  ⟨3183425,3499337⟩,
  ⟨3183384,3499302⟩,
  ⟨3183344,3499266⟩,
  ⟨3183304,3499231⟩,
  ⟨3183264,3499196⟩,
  ⟨3183224,3499161⟩,
  ⟨3183183,3499126⟩,
  ⟨3183143,3499091⟩,
  ⟨3183103,3499056⟩,
  ⟨3183063,3499021⟩,
  ⟨3183023,3498986⟩,
  ⟨3182983,3498951⟩,
  ⟨3182942,3498916⟩,
  ⟨3182902,3498881⟩,
  ⟨3182862,3498846⟩,
  ⟨3182822,3498811⟩
]

theorem screenA175400Block15200_15232 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15200 screenA175400Boundary15232 screenA175400Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15200 screenA175400Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15232_15264 : List CellEndpoint := [
  ⟨3182782,3498776⟩,
  ⟨3182741,3498741⟩,
  ⟨3182701,3498706⟩,
  ⟨3182661,3498671⟩,
  ⟨3182621,3498636⟩,
  ⟨3182581,3498601⟩,
  ⟨3182541,3498566⟩,
  ⟨3182501,3498531⟩,
  ⟨3182460,3498496⟩,
  ⟨3182420,3498461⟩,
  ⟨3182380,3498426⟩,
  ⟨3182340,3498391⟩,
  ⟨3182300,3498356⟩,
  ⟨3182260,3498321⟩,
  ⟨3182220,3498286⟩,
  ⟨3182179,3498251⟩,
  ⟨3182139,3498216⟩,
  ⟨3182099,3498181⟩,
  ⟨3182059,3498146⟩,
  ⟨3182019,3498111⟩,
  ⟨3181979,3498076⟩,
  ⟨3181939,3498041⟩,
  ⟨3181898,3498006⟩,
  ⟨3181858,3497971⟩,
  ⟨3181818,3497936⟩,
  ⟨3181778,3497901⟩,
  ⟨3181738,3497866⟩,
  ⟨3181698,3497832⟩,
  ⟨3181658,3497797⟩,
  ⟨3181618,3497762⟩,
  ⟨3181578,3497727⟩,
  ⟨3181537,3497692⟩
]

theorem screenA175400Block15232_15264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15232 screenA175400Boundary15264 screenA175400Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15232 screenA175400Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15264_15296 : List CellEndpoint := [
  ⟨3181497,3497657⟩,
  ⟨3181457,3497622⟩,
  ⟨3181417,3497587⟩,
  ⟨3181377,3497552⟩,
  ⟨3181337,3497517⟩,
  ⟨3181297,3497482⟩,
  ⟨3181257,3497447⟩,
  ⟨3181217,3497412⟩,
  ⟨3181177,3497377⟩,
  ⟨3181136,3497342⟩,
  ⟨3181096,3497307⟩,
  ⟨3181056,3497272⟩,
  ⟨3181016,3497238⟩,
  ⟨3180976,3497203⟩,
  ⟨3180936,3497168⟩,
  ⟨3180896,3497133⟩,
  ⟨3180856,3497098⟩,
  ⟨3180816,3497063⟩,
  ⟨3180776,3497028⟩,
  ⟨3180736,3496993⟩,
  ⟨3180696,3496958⟩,
  ⟨3180656,3496923⟩,
  ⟨3180615,3496888⟩,
  ⟨3180575,3496853⟩,
  ⟨3180535,3496819⟩,
  ⟨3180495,3496784⟩,
  ⟨3180455,3496749⟩,
  ⟨3180415,3496714⟩,
  ⟨3180375,3496679⟩,
  ⟨3180335,3496644⟩,
  ⟨3180295,3496609⟩,
  ⟨3180255,3496574⟩
]

theorem screenA175400Block15264_15296 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15264 screenA175400Boundary15296 screenA175400Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15264 screenA175400Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15296_15328 : List CellEndpoint := [
  ⟨3180215,3496539⟩,
  ⟨3180175,3496505⟩,
  ⟨3180135,3496470⟩,
  ⟨3180095,3496435⟩,
  ⟨3180055,3496400⟩,
  ⟨3180015,3496365⟩,
  ⟨3179975,3496330⟩,
  ⟨3179935,3496295⟩,
  ⟨3179895,3496260⟩,
  ⟨3179855,3496226⟩,
  ⟨3179815,3496191⟩,
  ⟨3179775,3496156⟩,
  ⟨3179735,3496121⟩,
  ⟨3179694,3496086⟩,
  ⟨3179654,3496051⟩,
  ⟨3179614,3496016⟩,
  ⟨3179574,3495982⟩,
  ⟨3179534,3495947⟩,
  ⟨3179494,3495912⟩,
  ⟨3179454,3495877⟩,
  ⟨3179414,3495842⟩,
  ⟨3179374,3495807⟩,
  ⟨3179334,3495772⟩,
  ⟨3179294,3495738⟩,
  ⟨3179254,3495703⟩,
  ⟨3179214,3495668⟩,
  ⟨3179174,3495633⟩,
  ⟨3179134,3495598⟩,
  ⟨3179094,3495563⟩,
  ⟨3179054,3495529⟩,
  ⟨3179014,3495494⟩,
  ⟨3178974,3495459⟩
]

theorem screenA175400Block15296_15328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15296 screenA175400Boundary15328 screenA175400Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15296 screenA175400Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15328_15360 : List CellEndpoint := [
  ⟨3178934,3495424⟩,
  ⟨3178894,3495389⟩,
  ⟨3178854,3495354⟩,
  ⟨3178814,3495320⟩,
  ⟨3178775,3495285⟩,
  ⟨3178735,3495250⟩,
  ⟨3178695,3495215⟩,
  ⟨3178655,3495180⟩,
  ⟨3178615,3495146⟩,
  ⟨3178575,3495111⟩,
  ⟨3178535,3495076⟩,
  ⟨3178495,3495041⟩,
  ⟨3178455,3495006⟩,
  ⟨3178415,3494972⟩,
  ⟨3178375,3494937⟩,
  ⟨3178335,3494902⟩,
  ⟨3178295,3494867⟩,
  ⟨3178255,3494832⟩,
  ⟨3178215,3494798⟩,
  ⟨3178175,3494763⟩,
  ⟨3178135,3494728⟩,
  ⟨3178095,3494693⟩,
  ⟨3178055,3494659⟩,
  ⟨3178015,3494624⟩,
  ⟨3177975,3494589⟩,
  ⟨3177935,3494554⟩,
  ⟨3177895,3494519⟩,
  ⟨3177856,3494485⟩,
  ⟨3177816,3494450⟩,
  ⟨3177776,3494415⟩,
  ⟨3177736,3494380⟩,
  ⟨3177696,3494346⟩
]

theorem screenA175400Block15328_15360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15328 screenA175400Boundary15360 screenA175400Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15328 screenA175400Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows14848_14912 : List CellEndpoint := screenA175400Rows14848_14880++screenA175400Rows14880_14912
theorem screenA175400Block14848_14912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14848 screenA175400Boundary14912 screenA175400Rows14848_14912 :=
  screenA175400Block14848_14880.append screenA175400Block14880_14912

def screenA175400Rows14912_14976 : List CellEndpoint := screenA175400Rows14912_14944++screenA175400Rows14944_14976
theorem screenA175400Block14912_14976 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14912 screenA175400Boundary14976 screenA175400Rows14912_14976 :=
  screenA175400Block14912_14944.append screenA175400Block14944_14976

def screenA175400Rows14848_14976 : List CellEndpoint := screenA175400Rows14848_14912++screenA175400Rows14912_14976
theorem screenA175400Block14848_14976 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14848 screenA175400Boundary14976 screenA175400Rows14848_14976 :=
  screenA175400Block14848_14912.append screenA175400Block14912_14976

def screenA175400Rows14976_15040 : List CellEndpoint := screenA175400Rows14976_15008++screenA175400Rows15008_15040
theorem screenA175400Block14976_15040 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14976 screenA175400Boundary15040 screenA175400Rows14976_15040 :=
  screenA175400Block14976_15008.append screenA175400Block15008_15040

def screenA175400Rows15040_15104 : List CellEndpoint := screenA175400Rows15040_15072++screenA175400Rows15072_15104
theorem screenA175400Block15040_15104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15040 screenA175400Boundary15104 screenA175400Rows15040_15104 :=
  screenA175400Block15040_15072.append screenA175400Block15072_15104

def screenA175400Rows14976_15104 : List CellEndpoint := screenA175400Rows14976_15040++screenA175400Rows15040_15104
theorem screenA175400Block14976_15104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14976 screenA175400Boundary15104 screenA175400Rows14976_15104 :=
  screenA175400Block14976_15040.append screenA175400Block15040_15104

def screenA175400Rows14848_15104 : List CellEndpoint := screenA175400Rows14848_14976++screenA175400Rows14976_15104
theorem screenA175400Block14848_15104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14848 screenA175400Boundary15104 screenA175400Rows14848_15104 :=
  screenA175400Block14848_14976.append screenA175400Block14976_15104

def screenA175400Rows15104_15168 : List CellEndpoint := screenA175400Rows15104_15136++screenA175400Rows15136_15168
theorem screenA175400Block15104_15168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15104 screenA175400Boundary15168 screenA175400Rows15104_15168 :=
  screenA175400Block15104_15136.append screenA175400Block15136_15168

def screenA175400Rows15168_15232 : List CellEndpoint := screenA175400Rows15168_15200++screenA175400Rows15200_15232
theorem screenA175400Block15168_15232 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15168 screenA175400Boundary15232 screenA175400Rows15168_15232 :=
  screenA175400Block15168_15200.append screenA175400Block15200_15232

def screenA175400Rows15104_15232 : List CellEndpoint := screenA175400Rows15104_15168++screenA175400Rows15168_15232
theorem screenA175400Block15104_15232 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15104 screenA175400Boundary15232 screenA175400Rows15104_15232 :=
  screenA175400Block15104_15168.append screenA175400Block15168_15232

def screenA175400Rows15232_15296 : List CellEndpoint := screenA175400Rows15232_15264++screenA175400Rows15264_15296
theorem screenA175400Block15232_15296 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15232 screenA175400Boundary15296 screenA175400Rows15232_15296 :=
  screenA175400Block15232_15264.append screenA175400Block15264_15296

def screenA175400Rows15296_15360 : List CellEndpoint := screenA175400Rows15296_15328++screenA175400Rows15328_15360
theorem screenA175400Block15296_15360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15296 screenA175400Boundary15360 screenA175400Rows15296_15360 :=
  screenA175400Block15296_15328.append screenA175400Block15328_15360

def screenA175400Rows15232_15360 : List CellEndpoint := screenA175400Rows15232_15296++screenA175400Rows15296_15360
theorem screenA175400Block15232_15360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15232 screenA175400Boundary15360 screenA175400Rows15232_15360 :=
  screenA175400Block15232_15296.append screenA175400Block15296_15360

def screenA175400Rows15104_15360 : List CellEndpoint := screenA175400Rows15104_15232++screenA175400Rows15232_15360
theorem screenA175400Block15104_15360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15104 screenA175400Boundary15360 screenA175400Rows15104_15360 :=
  screenA175400Block15104_15232.append screenA175400Block15232_15360

def screenA175400Rows14848_15360 : List CellEndpoint := screenA175400Rows14848_15104++screenA175400Rows15104_15360
theorem screenA175400Block14848_15360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14848 screenA175400Boundary15360 screenA175400Rows14848_15360 :=
  screenA175400Block14848_15104.append screenA175400Block15104_15360

end V8.RealModel.ScreenGrid
