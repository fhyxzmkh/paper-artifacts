import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows10752_10784 : List CellEndpoint := [
  ⟨3485918,3772382⟩,
  ⟨3485868,3772336⟩,
  ⟨3485817,3772290⟩,
  ⟨3485766,3772243⟩,
  ⟨3485715,3772197⟩,
  ⟨3485664,3772151⟩,
  ⟨3485613,3772104⟩,
  ⟨3485562,3772058⟩,
  ⟨3485511,3772011⟩,
  ⟨3485460,3771965⟩,
  ⟨3485409,3771919⟩,
  ⟨3485358,3771872⟩,
  ⟨3485307,3771826⟩,
  ⟨3485257,3771780⟩,
  ⟨3485206,3771733⟩,
  ⟨3485155,3771687⟩,
  ⟨3485104,3771641⟩,
  ⟨3485053,3771594⟩,
  ⟨3485002,3771548⟩,
  ⟨3484951,3771502⟩,
  ⟨3484900,3771455⟩,
  ⟨3484850,3771409⟩,
  ⟨3484799,3771363⟩,
  ⟨3484748,3771316⟩,
  ⟨3484697,3771270⟩,
  ⟨3484646,3771224⟩,
  ⟨3484595,3771177⟩,
  ⟨3484544,3771131⟩,
  ⟨3484494,3771085⟩,
  ⟨3484443,3771039⟩,
  ⟨3484392,3770992⟩,
  ⟨3484341,3770946⟩
]

theorem screenA247400Block10752_10784 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10752 screenA247400Boundary10784 screenA247400Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10752 screenA247400Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10784_10816 : List CellEndpoint := [
  ⟨3484290,3770900⟩,
  ⟨3484239,3770853⟩,
  ⟨3484189,3770807⟩,
  ⟨3484138,3770761⟩,
  ⟨3484087,3770715⟩,
  ⟨3484036,3770668⟩,
  ⟨3483985,3770622⟩,
  ⟨3483935,3770576⟩,
  ⟨3483884,3770530⟩,
  ⟨3483833,3770483⟩,
  ⟨3483782,3770437⟩,
  ⟨3483732,3770391⟩,
  ⟨3483681,3770345⟩,
  ⟨3483630,3770298⟩,
  ⟨3483579,3770252⟩,
  ⟨3483528,3770206⟩,
  ⟨3483478,3770160⟩,
  ⟨3483427,3770114⟩,
  ⟨3483376,3770067⟩,
  ⟨3483325,3770021⟩,
  ⟨3483275,3769975⟩,
  ⟨3483224,3769929⟩,
  ⟨3483173,3769883⟩,
  ⟨3483122,3769836⟩,
  ⟨3483072,3769790⟩,
  ⟨3483021,3769744⟩,
  ⟨3482970,3769698⟩,
  ⟨3482920,3769652⟩,
  ⟨3482869,3769605⟩,
  ⟨3482818,3769559⟩,
  ⟨3482767,3769513⟩,
  ⟨3482717,3769467⟩
]

theorem screenA247400Block10784_10816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10784 screenA247400Boundary10816 screenA247400Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10784 screenA247400Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10816_10848 : List CellEndpoint := [
  ⟨3482666,3769421⟩,
  ⟨3482615,3769375⟩,
  ⟨3482565,3769329⟩,
  ⟨3482514,3769282⟩,
  ⟨3482463,3769236⟩,
  ⟨3482413,3769190⟩,
  ⟨3482362,3769144⟩,
  ⟨3482311,3769098⟩,
  ⟨3482260,3769052⟩,
  ⟨3482210,3769006⟩,
  ⟨3482159,3768959⟩,
  ⟨3482109,3768913⟩,
  ⟨3482058,3768867⟩,
  ⟨3482007,3768821⟩,
  ⟨3481957,3768775⟩,
  ⟨3481906,3768729⟩,
  ⟨3481855,3768683⟩,
  ⟨3481805,3768637⟩,
  ⟨3481754,3768591⟩,
  ⟨3481703,3768545⟩,
  ⟨3481653,3768498⟩,
  ⟨3481602,3768452⟩,
  ⟨3481551,3768406⟩,
  ⟨3481501,3768360⟩,
  ⟨3481450,3768314⟩,
  ⟨3481400,3768268⟩,
  ⟨3481349,3768222⟩,
  ⟨3481298,3768176⟩,
  ⟨3481248,3768130⟩,
  ⟨3481197,3768084⟩,
  ⟨3481147,3768038⟩,
  ⟨3481096,3767992⟩
]

theorem screenA247400Block10816_10848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10816 screenA247400Boundary10848 screenA247400Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10816 screenA247400Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10848_10880 : List CellEndpoint := [
  ⟨3481045,3767946⟩,
  ⟨3480995,3767900⟩,
  ⟨3480944,3767854⟩,
  ⟨3480894,3767808⟩,
  ⟨3480843,3767762⟩,
  ⟨3480792,3767716⟩,
  ⟨3480742,3767670⟩,
  ⟨3480691,3767624⟩,
  ⟨3480641,3767578⟩,
  ⟨3480590,3767532⟩,
  ⟨3480540,3767486⟩,
  ⟨3480489,3767440⟩,
  ⟨3480439,3767394⟩,
  ⟨3480388,3767348⟩,
  ⟨3480337,3767302⟩,
  ⟨3480287,3767256⟩,
  ⟨3480236,3767210⟩,
  ⟨3480186,3767164⟩,
  ⟨3480135,3767118⟩,
  ⟨3480085,3767072⟩,
  ⟨3480034,3767026⟩,
  ⟨3479984,3766980⟩,
  ⟨3479933,3766934⟩,
  ⟨3479883,3766888⟩,
  ⟨3479832,3766842⟩,
  ⟨3479782,3766796⟩,
  ⟨3479731,3766750⟩,
  ⟨3479681,3766704⟩,
  ⟨3479630,3766658⟩,
  ⟨3479580,3766612⟩,
  ⟨3479529,3766566⟩,
  ⟨3479479,3766520⟩
]

theorem screenA247400Block10848_10880 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10848 screenA247400Boundary10880 screenA247400Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10848 screenA247400Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10880_10912 : List CellEndpoint := [
  ⟨3479428,3766475⟩,
  ⟨3479378,3766429⟩,
  ⟨3479327,3766383⟩,
  ⟨3479277,3766337⟩,
  ⟨3479227,3766291⟩,
  ⟨3479176,3766245⟩,
  ⟨3479126,3766199⟩,
  ⟨3479075,3766153⟩,
  ⟨3479025,3766107⟩,
  ⟨3478974,3766061⟩,
  ⟨3478924,3766016⟩,
  ⟨3478873,3765970⟩,
  ⟨3478823,3765924⟩,
  ⟨3478773,3765878⟩,
  ⟨3478722,3765832⟩,
  ⟨3478672,3765786⟩,
  ⟨3478621,3765740⟩,
  ⟨3478571,3765695⟩,
  ⟨3478521,3765649⟩,
  ⟨3478470,3765603⟩,
  ⟨3478420,3765557⟩,
  ⟨3478369,3765511⟩,
  ⟨3478319,3765465⟩,
  ⟨3478269,3765419⟩,
  ⟨3478218,3765374⟩,
  ⟨3478168,3765328⟩,
  ⟨3478117,3765282⟩,
  ⟨3478067,3765236⟩,
  ⟨3478017,3765190⟩,
  ⟨3477966,3765145⟩,
  ⟨3477916,3765099⟩,
  ⟨3477866,3765053⟩
]

theorem screenA247400Block10880_10912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10880 screenA247400Boundary10912 screenA247400Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10880 screenA247400Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10912_10944 : List CellEndpoint := [
  ⟨3477815,3765007⟩,
  ⟨3477765,3764961⟩,
  ⟨3477715,3764916⟩,
  ⟨3477664,3764870⟩,
  ⟨3477614,3764824⟩,
  ⟨3477564,3764778⟩,
  ⟨3477513,3764732⟩,
  ⟨3477463,3764687⟩,
  ⟨3477413,3764641⟩,
  ⟨3477362,3764595⟩,
  ⟨3477312,3764549⟩,
  ⟨3477262,3764504⟩,
  ⟨3477211,3764458⟩,
  ⟨3477161,3764412⟩,
  ⟨3477111,3764366⟩,
  ⟨3477060,3764321⟩,
  ⟨3477010,3764275⟩,
  ⟨3476960,3764229⟩,
  ⟨3476910,3764183⟩,
  ⟨3476859,3764138⟩,
  ⟨3476809,3764092⟩,
  ⟨3476759,3764046⟩,
  ⟨3476708,3764000⟩,
  ⟨3476658,3763955⟩,
  ⟨3476608,3763909⟩,
  ⟨3476558,3763863⟩,
  ⟨3476507,3763818⟩,
  ⟨3476457,3763772⟩,
  ⟨3476407,3763726⟩,
  ⟨3476357,3763681⟩,
  ⟨3476306,3763635⟩,
  ⟨3476256,3763589⟩
]

theorem screenA247400Block10912_10944 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10912 screenA247400Boundary10944 screenA247400Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10912 screenA247400Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10944_10976 : List CellEndpoint := [
  ⟨3476206,3763544⟩,
  ⟨3476156,3763498⟩,
  ⟨3476106,3763452⟩,
  ⟨3476055,3763407⟩,
  ⟨3476005,3763361⟩,
  ⟨3475955,3763315⟩,
  ⟨3475905,3763270⟩,
  ⟨3475854,3763224⟩,
  ⟨3475804,3763178⟩,
  ⟨3475754,3763133⟩,
  ⟨3475704,3763087⟩,
  ⟨3475654,3763041⟩,
  ⟨3475603,3762996⟩,
  ⟨3475553,3762950⟩,
  ⟨3475503,3762904⟩,
  ⟨3475453,3762859⟩,
  ⟨3475403,3762813⟩,
  ⟨3475352,3762768⟩,
  ⟨3475302,3762722⟩,
  ⟨3475252,3762676⟩,
  ⟨3475202,3762631⟩,
  ⟨3475152,3762585⟩,
  ⟨3475102,3762539⟩,
  ⟨3475051,3762494⟩,
  ⟨3475001,3762448⟩,
  ⟨3474951,3762403⟩,
  ⟨3474901,3762357⟩,
  ⟨3474851,3762312⟩,
  ⟨3474801,3762266⟩,
  ⟨3474751,3762220⟩,
  ⟨3474700,3762175⟩,
  ⟨3474650,3762129⟩
]

theorem screenA247400Block10944_10976 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10944 screenA247400Boundary10976 screenA247400Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10944 screenA247400Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10976_11008 : List CellEndpoint := [
  ⟨3474600,3762084⟩,
  ⟨3474550,3762038⟩,
  ⟨3474500,3761993⟩,
  ⟨3474450,3761947⟩,
  ⟨3474400,3761901⟩,
  ⟨3474350,3761856⟩,
  ⟨3474299,3761810⟩,
  ⟨3474249,3761765⟩,
  ⟨3474199,3761719⟩,
  ⟨3474149,3761674⟩,
  ⟨3474099,3761628⟩,
  ⟨3474049,3761583⟩,
  ⟨3473999,3761537⟩,
  ⟨3473949,3761492⟩,
  ⟨3473899,3761446⟩,
  ⟨3473849,3761401⟩,
  ⟨3473799,3761355⟩,
  ⟨3473749,3761310⟩,
  ⟨3473698,3761264⟩,
  ⟨3473648,3761219⟩,
  ⟨3473598,3761173⟩,
  ⟨3473548,3761128⟩,
  ⟨3473498,3761082⟩,
  ⟨3473448,3761037⟩,
  ⟨3473398,3760991⟩,
  ⟨3473348,3760946⟩,
  ⟨3473298,3760900⟩,
  ⟨3473248,3760855⟩,
  ⟨3473198,3760809⟩,
  ⟨3473148,3760764⟩,
  ⟨3473098,3760718⟩,
  ⟨3473048,3760673⟩
]

theorem screenA247400Block10976_11008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10976 screenA247400Boundary11008 screenA247400Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 10976 screenA247400Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11008_11040 : List CellEndpoint := [
  ⟨3472998,3760628⟩,
  ⟨3472948,3760582⟩,
  ⟨3472898,3760537⟩,
  ⟨3472848,3760491⟩,
  ⟨3472798,3760446⟩,
  ⟨3472748,3760400⟩,
  ⟨3472698,3760355⟩,
  ⟨3472648,3760310⟩,
  ⟨3472598,3760264⟩,
  ⟨3472548,3760219⟩,
  ⟨3472498,3760173⟩,
  ⟨3472448,3760128⟩,
  ⟨3472398,3760082⟩,
  ⟨3472348,3760037⟩,
  ⟨3472298,3759992⟩,
  ⟨3472248,3759946⟩,
  ⟨3472198,3759901⟩,
  ⟨3472148,3759856⟩,
  ⟨3472099,3759810⟩,
  ⟨3472049,3759765⟩,
  ⟨3471999,3759719⟩,
  ⟨3471949,3759674⟩,
  ⟨3471899,3759629⟩,
  ⟨3471849,3759583⟩,
  ⟨3471799,3759538⟩,
  ⟨3471749,3759493⟩,
  ⟨3471699,3759447⟩,
  ⟨3471649,3759402⟩,
  ⟨3471599,3759357⟩,
  ⟨3471549,3759311⟩,
  ⟨3471500,3759266⟩,
  ⟨3471450,3759221⟩
]

theorem screenA247400Block11008_11040 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11008 screenA247400Boundary11040 screenA247400Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11008 screenA247400Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11040_11072 : List CellEndpoint := [
  ⟨3471400,3759175⟩,
  ⟨3471350,3759130⟩,
  ⟨3471300,3759085⟩,
  ⟨3471250,3759039⟩,
  ⟨3471200,3758994⟩,
  ⟨3471150,3758949⟩,
  ⟨3471100,3758903⟩,
  ⟨3471051,3758858⟩,
  ⟨3471001,3758813⟩,
  ⟨3470951,3758767⟩,
  ⟨3470901,3758722⟩,
  ⟨3470851,3758677⟩,
  ⟨3470801,3758632⟩,
  ⟨3470751,3758586⟩,
  ⟨3470702,3758541⟩,
  ⟨3470652,3758496⟩,
  ⟨3470602,3758450⟩,
  ⟨3470552,3758405⟩,
  ⟨3470502,3758360⟩,
  ⟨3470452,3758315⟩,
  ⟨3470403,3758269⟩,
  ⟨3470353,3758224⟩,
  ⟨3470303,3758179⟩,
  ⟨3470253,3758134⟩,
  ⟨3470203,3758088⟩,
  ⟨3470153,3758043⟩,
  ⟨3470104,3757998⟩,
  ⟨3470054,3757953⟩,
  ⟨3470004,3757907⟩,
  ⟨3469954,3757862⟩,
  ⟨3469904,3757817⟩,
  ⟨3469855,3757772⟩
]

theorem screenA247400Block11040_11072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11040 screenA247400Boundary11072 screenA247400Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11040 screenA247400Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11072_11104 : List CellEndpoint := [
  ⟨3469805,3757727⟩,
  ⟨3469755,3757681⟩,
  ⟨3469705,3757636⟩,
  ⟨3469655,3757591⟩,
  ⟨3469606,3757546⟩,
  ⟨3469556,3757500⟩,
  ⟨3469506,3757455⟩,
  ⟨3469456,3757410⟩,
  ⟨3469407,3757365⟩,
  ⟨3469357,3757320⟩,
  ⟨3469307,3757275⟩,
  ⟨3469257,3757229⟩,
  ⟨3469208,3757184⟩,
  ⟨3469158,3757139⟩,
  ⟨3469108,3757094⟩,
  ⟨3469058,3757049⟩,
  ⟨3469009,3757004⟩,
  ⟨3468959,3756958⟩,
  ⟨3468909,3756913⟩,
  ⟨3468860,3756868⟩,
  ⟨3468810,3756823⟩,
  ⟨3468760,3756778⟩,
  ⟨3468710,3756733⟩,
  ⟨3468661,3756688⟩,
  ⟨3468611,3756642⟩,
  ⟨3468561,3756597⟩,
  ⟨3468512,3756552⟩,
  ⟨3468462,3756507⟩,
  ⟨3468412,3756462⟩,
  ⟨3468363,3756417⟩,
  ⟨3468313,3756372⟩,
  ⟨3468263,3756327⟩
]

theorem screenA247400Block11072_11104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11072 screenA247400Boundary11104 screenA247400Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11072 screenA247400Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11104_11136 : List CellEndpoint := [
  ⟨3468214,3756282⟩,
  ⟨3468164,3756236⟩,
  ⟨3468114,3756191⟩,
  ⟨3468065,3756146⟩,
  ⟨3468015,3756101⟩,
  ⟨3467965,3756056⟩,
  ⟨3467916,3756011⟩,
  ⟨3467866,3755966⟩,
  ⟨3467816,3755921⟩,
  ⟨3467767,3755876⟩,
  ⟨3467717,3755831⟩,
  ⟨3467667,3755786⟩,
  ⟨3467618,3755741⟩,
  ⟨3467568,3755696⟩,
  ⟨3467519,3755651⟩,
  ⟨3467469,3755605⟩,
  ⟨3467419,3755560⟩,
  ⟨3467370,3755515⟩,
  ⟨3467320,3755470⟩,
  ⟨3467271,3755425⟩,
  ⟨3467221,3755380⟩,
  ⟨3467171,3755335⟩,
  ⟨3467122,3755290⟩,
  ⟨3467072,3755245⟩,
  ⟨3467023,3755200⟩,
  ⟨3466973,3755155⟩,
  ⟨3466923,3755110⟩,
  ⟨3466874,3755065⟩,
  ⟨3466824,3755020⟩,
  ⟨3466775,3754975⟩,
  ⟨3466725,3754930⟩,
  ⟨3466676,3754885⟩
]

theorem screenA247400Block11104_11136 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11104 screenA247400Boundary11136 screenA247400Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11104 screenA247400Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11136_11168 : List CellEndpoint := [
  ⟨3466626,3754840⟩,
  ⟨3466577,3754795⟩,
  ⟨3466527,3754750⟩,
  ⟨3466477,3754705⟩,
  ⟨3466428,3754660⟩,
  ⟨3466378,3754615⟩,
  ⟨3466329,3754570⟩,
  ⟨3466279,3754525⟩,
  ⟨3466230,3754480⟩,
  ⟨3466180,3754435⟩,
  ⟨3466131,3754391⟩,
  ⟨3466081,3754346⟩,
  ⟨3466032,3754301⟩,
  ⟨3465982,3754256⟩,
  ⟨3465933,3754211⟩,
  ⟨3465883,3754166⟩,
  ⟨3465834,3754121⟩,
  ⟨3465784,3754076⟩,
  ⟨3465735,3754031⟩,
  ⟨3465685,3753986⟩,
  ⟨3465636,3753941⟩,
  ⟨3465586,3753896⟩,
  ⟨3465537,3753851⟩,
  ⟨3465487,3753807⟩,
  ⟨3465438,3753762⟩,
  ⟨3465388,3753717⟩,
  ⟨3465339,3753672⟩,
  ⟨3465289,3753627⟩,
  ⟨3465240,3753582⟩,
  ⟨3465190,3753537⟩,
  ⟨3465141,3753492⟩,
  ⟨3465091,3753447⟩
]

theorem screenA247400Block11136_11168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11136 screenA247400Boundary11168 screenA247400Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11136 screenA247400Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11168_11200 : List CellEndpoint := [
  ⟨3465042,3753403⟩,
  ⟨3464993,3753358⟩,
  ⟨3464943,3753313⟩,
  ⟨3464894,3753268⟩,
  ⟨3464844,3753223⟩,
  ⟨3464795,3753178⟩,
  ⟨3464745,3753133⟩,
  ⟨3464696,3753089⟩,
  ⟨3464647,3753044⟩,
  ⟨3464597,3752999⟩,
  ⟨3464548,3752954⟩,
  ⟨3464498,3752909⟩,
  ⟨3464449,3752864⟩,
  ⟨3464399,3752820⟩,
  ⟨3464350,3752775⟩,
  ⟨3464301,3752730⟩,
  ⟨3464251,3752685⟩,
  ⟨3464202,3752640⟩,
  ⟨3464152,3752595⟩,
  ⟨3464103,3752551⟩,
  ⟨3464054,3752506⟩,
  ⟨3464004,3752461⟩,
  ⟨3463955,3752416⟩,
  ⟨3463906,3752371⟩,
  ⟨3463856,3752327⟩,
  ⟨3463807,3752282⟩,
  ⟨3463757,3752237⟩,
  ⟨3463708,3752192⟩,
  ⟨3463659,3752148⟩,
  ⟨3463609,3752103⟩,
  ⟨3463560,3752058⟩,
  ⟨3463511,3752013⟩
]

theorem screenA247400Block11168_11200 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11168 screenA247400Boundary11200 screenA247400Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11168 screenA247400Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11200_11232 : List CellEndpoint := [
  ⟨3463461,3751968⟩,
  ⟨3463412,3751924⟩,
  ⟨3463363,3751879⟩,
  ⟨3463313,3751834⟩,
  ⟨3463264,3751789⟩,
  ⟨3463215,3751745⟩,
  ⟨3463165,3751700⟩,
  ⟨3463116,3751655⟩,
  ⟨3463067,3751611⟩,
  ⟨3463017,3751566⟩,
  ⟨3462968,3751521⟩,
  ⟨3462919,3751476⟩,
  ⟨3462870,3751432⟩,
  ⟨3462820,3751387⟩,
  ⟨3462771,3751342⟩,
  ⟨3462722,3751297⟩,
  ⟨3462672,3751253⟩,
  ⟨3462623,3751208⟩,
  ⟨3462574,3751163⟩,
  ⟨3462525,3751119⟩,
  ⟨3462475,3751074⟩,
  ⟨3462426,3751029⟩,
  ⟨3462377,3750985⟩,
  ⟨3462328,3750940⟩,
  ⟨3462278,3750895⟩,
  ⟨3462229,3750851⟩,
  ⟨3462180,3750806⟩,
  ⟨3462131,3750761⟩,
  ⟨3462081,3750717⟩,
  ⟨3462032,3750672⟩,
  ⟨3461983,3750627⟩,
  ⟨3461934,3750583⟩
]

theorem screenA247400Block11200_11232 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11200 screenA247400Boundary11232 screenA247400Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11200 screenA247400Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows11232_11264 : List CellEndpoint := [
  ⟨3461884,3750538⟩,
  ⟨3461835,3750493⟩,
  ⟨3461786,3750449⟩,
  ⟨3461737,3750404⟩,
  ⟨3461688,3750359⟩,
  ⟨3461638,3750315⟩,
  ⟨3461589,3750270⟩,
  ⟨3461540,3750226⟩,
  ⟨3461491,3750181⟩,
  ⟨3461442,3750136⟩,
  ⟨3461392,3750092⟩,
  ⟨3461343,3750047⟩,
  ⟨3461294,3750003⟩,
  ⟨3461245,3749958⟩,
  ⟨3461196,3749913⟩,
  ⟨3461147,3749869⟩,
  ⟨3461097,3749824⟩,
  ⟨3461048,3749780⟩,
  ⟨3460999,3749735⟩,
  ⟨3460950,3749690⟩,
  ⟨3460901,3749646⟩,
  ⟨3460852,3749601⟩,
  ⟨3460802,3749557⟩,
  ⟨3460753,3749512⟩,
  ⟨3460704,3749468⟩,
  ⟨3460655,3749423⟩,
  ⟨3460606,3749378⟩,
  ⟨3460557,3749334⟩,
  ⟨3460508,3749289⟩,
  ⟨3460458,3749245⟩,
  ⟨3460409,3749200⟩,
  ⟨3460360,3749156⟩
]

theorem screenA247400Block11232_11264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11232 screenA247400Boundary11264 screenA247400Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 11232 screenA247400Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows10752_10816 : List CellEndpoint := screenA247400Rows10752_10784++screenA247400Rows10784_10816
theorem screenA247400Block10752_10816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10752 screenA247400Boundary10816 screenA247400Rows10752_10816 :=
  screenA247400Block10752_10784.append screenA247400Block10784_10816

def screenA247400Rows10816_10880 : List CellEndpoint := screenA247400Rows10816_10848++screenA247400Rows10848_10880
theorem screenA247400Block10816_10880 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10816 screenA247400Boundary10880 screenA247400Rows10816_10880 :=
  screenA247400Block10816_10848.append screenA247400Block10848_10880

def screenA247400Rows10752_10880 : List CellEndpoint := screenA247400Rows10752_10816++screenA247400Rows10816_10880
theorem screenA247400Block10752_10880 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10752 screenA247400Boundary10880 screenA247400Rows10752_10880 :=
  screenA247400Block10752_10816.append screenA247400Block10816_10880

def screenA247400Rows10880_10944 : List CellEndpoint := screenA247400Rows10880_10912++screenA247400Rows10912_10944
theorem screenA247400Block10880_10944 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10880 screenA247400Boundary10944 screenA247400Rows10880_10944 :=
  screenA247400Block10880_10912.append screenA247400Block10912_10944

def screenA247400Rows10944_11008 : List CellEndpoint := screenA247400Rows10944_10976++screenA247400Rows10976_11008
theorem screenA247400Block10944_11008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10944 screenA247400Boundary11008 screenA247400Rows10944_11008 :=
  screenA247400Block10944_10976.append screenA247400Block10976_11008

def screenA247400Rows10880_11008 : List CellEndpoint := screenA247400Rows10880_10944++screenA247400Rows10944_11008
theorem screenA247400Block10880_11008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10880 screenA247400Boundary11008 screenA247400Rows10880_11008 :=
  screenA247400Block10880_10944.append screenA247400Block10944_11008

def screenA247400Rows10752_11008 : List CellEndpoint := screenA247400Rows10752_10880++screenA247400Rows10880_11008
theorem screenA247400Block10752_11008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10752 screenA247400Boundary11008 screenA247400Rows10752_11008 :=
  screenA247400Block10752_10880.append screenA247400Block10880_11008

def screenA247400Rows11008_11072 : List CellEndpoint := screenA247400Rows11008_11040++screenA247400Rows11040_11072
theorem screenA247400Block11008_11072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11008 screenA247400Boundary11072 screenA247400Rows11008_11072 :=
  screenA247400Block11008_11040.append screenA247400Block11040_11072

def screenA247400Rows11072_11136 : List CellEndpoint := screenA247400Rows11072_11104++screenA247400Rows11104_11136
theorem screenA247400Block11072_11136 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11072 screenA247400Boundary11136 screenA247400Rows11072_11136 :=
  screenA247400Block11072_11104.append screenA247400Block11104_11136

def screenA247400Rows11008_11136 : List CellEndpoint := screenA247400Rows11008_11072++screenA247400Rows11072_11136
theorem screenA247400Block11008_11136 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11008 screenA247400Boundary11136 screenA247400Rows11008_11136 :=
  screenA247400Block11008_11072.append screenA247400Block11072_11136

def screenA247400Rows11136_11200 : List CellEndpoint := screenA247400Rows11136_11168++screenA247400Rows11168_11200
theorem screenA247400Block11136_11200 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11136 screenA247400Boundary11200 screenA247400Rows11136_11200 :=
  screenA247400Block11136_11168.append screenA247400Block11168_11200

def screenA247400Rows11200_11264 : List CellEndpoint := screenA247400Rows11200_11232++screenA247400Rows11232_11264
theorem screenA247400Block11200_11264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11200 screenA247400Boundary11264 screenA247400Rows11200_11264 :=
  screenA247400Block11200_11232.append screenA247400Block11232_11264

def screenA247400Rows11136_11264 : List CellEndpoint := screenA247400Rows11136_11200++screenA247400Rows11200_11264
theorem screenA247400Block11136_11264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11136 screenA247400Boundary11264 screenA247400Rows11136_11264 :=
  screenA247400Block11136_11200.append screenA247400Block11200_11264

def screenA247400Rows11008_11264 : List CellEndpoint := screenA247400Rows11008_11136++screenA247400Rows11136_11264
theorem screenA247400Block11008_11264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11008 screenA247400Boundary11264 screenA247400Rows11008_11264 :=
  screenA247400Block11008_11136.append screenA247400Block11136_11264

def screenA247400Rows10752_11264 : List CellEndpoint := screenA247400Rows10752_11008++screenA247400Rows11008_11264
theorem screenA247400Block10752_11264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10752 screenA247400Boundary11264 screenA247400Rows10752_11264 :=
  screenA247400Block10752_11008.append screenA247400Block11008_11264

end V8.RealModel.ScreenGrid
