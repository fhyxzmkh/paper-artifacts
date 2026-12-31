import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows11264_11296 : List CellEndpoint := [
  ⟨3678569,3952576⟩,
  ⟨3678523,3952534⟩,
  ⟨3678477,3952491⟩,
  ⟨3678430,3952449⟩,
  ⟨3678384,3952406⟩,
  ⟨3678337,3952364⟩,
  ⟨3678291,3952321⟩,
  ⟨3678245,3952279⟩,
  ⟨3678198,3952236⟩,
  ⟨3678152,3952194⟩,
  ⟨3678106,3952152⟩,
  ⟨3678059,3952109⟩,
  ⟨3678013,3952067⟩,
  ⟨3677967,3952024⟩,
  ⟨3677920,3951982⟩,
  ⟨3677874,3951939⟩,
  ⟨3677827,3951897⟩,
  ⟨3677781,3951855⟩,
  ⟨3677735,3951812⟩,
  ⟨3677688,3951770⟩,
  ⟨3677642,3951727⟩,
  ⟨3677596,3951685⟩,
  ⟨3677549,3951643⟩,
  ⟨3677503,3951600⟩,
  ⟨3677457,3951558⟩,
  ⟨3677410,3951515⟩,
  ⟨3677364,3951473⟩,
  ⟨3677318,3951431⟩,
  ⟨3677272,3951388⟩,
  ⟨3677225,3951346⟩,
  ⟨3677179,3951303⟩,
  ⟨3677133,3951261⟩
]

theorem screenB541500Block11264_11296 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11264 screenB541500Boundary11296 screenB541500Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11264 screenB541500Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11296_11328 : List CellEndpoint := [
  ⟨3677086,3951219⟩,
  ⟨3677040,3951176⟩,
  ⟨3676994,3951134⟩,
  ⟨3676948,3951092⟩,
  ⟨3676901,3951049⟩,
  ⟨3676855,3951007⟩,
  ⟨3676809,3950965⟩,
  ⟨3676762,3950922⟩,
  ⟨3676716,3950880⟩,
  ⟨3676670,3950838⟩,
  ⟨3676624,3950795⟩,
  ⟨3676577,3950753⟩,
  ⟨3676531,3950711⟩,
  ⟨3676485,3950668⟩,
  ⟨3676439,3950626⟩,
  ⟨3676392,3950584⟩,
  ⟨3676346,3950541⟩,
  ⟨3676300,3950499⟩,
  ⟨3676254,3950457⟩,
  ⟨3676207,3950414⟩,
  ⟨3676161,3950372⟩,
  ⟨3676115,3950330⟩,
  ⟨3676069,3950287⟩,
  ⟨3676023,3950245⟩,
  ⟨3675976,3950203⟩,
  ⟨3675930,3950161⟩,
  ⟨3675884,3950118⟩,
  ⟨3675838,3950076⟩,
  ⟨3675792,3950034⟩,
  ⟨3675745,3949992⟩,
  ⟨3675699,3949949⟩,
  ⟨3675653,3949907⟩
]

theorem screenB541500Block11296_11328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11296 screenB541500Boundary11328 screenB541500Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11296 screenB541500Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11328_11360 : List CellEndpoint := [
  ⟨3675607,3949865⟩,
  ⟨3675561,3949822⟩,
  ⟨3675514,3949780⟩,
  ⟨3675468,3949738⟩,
  ⟨3675422,3949696⟩,
  ⟨3675376,3949653⟩,
  ⟨3675330,3949611⟩,
  ⟨3675283,3949569⟩,
  ⟨3675237,3949527⟩,
  ⟨3675191,3949485⟩,
  ⟨3675145,3949442⟩,
  ⟨3675099,3949400⟩,
  ⟨3675053,3949358⟩,
  ⟨3675007,3949316⟩,
  ⟨3674960,3949273⟩,
  ⟨3674914,3949231⟩,
  ⟨3674868,3949189⟩,
  ⟨3674822,3949147⟩,
  ⟨3674776,3949105⟩,
  ⟨3674730,3949062⟩,
  ⟨3674684,3949020⟩,
  ⟨3674637,3948978⟩,
  ⟨3674591,3948936⟩,
  ⟨3674545,3948894⟩,
  ⟨3674499,3948851⟩,
  ⟨3674453,3948809⟩,
  ⟨3674407,3948767⟩,
  ⟨3674361,3948725⟩,
  ⟨3674315,3948683⟩,
  ⟨3674269,3948641⟩,
  ⟨3674222,3948598⟩,
  ⟨3674176,3948556⟩
]

theorem screenB541500Block11328_11360 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11328 screenB541500Boundary11360 screenB541500Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11328 screenB541500Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11360_11392 : List CellEndpoint := [
  ⟨3674130,3948514⟩,
  ⟨3674084,3948472⟩,
  ⟨3674038,3948430⟩,
  ⟨3673992,3948388⟩,
  ⟨3673946,3948346⟩,
  ⟨3673900,3948303⟩,
  ⟨3673854,3948261⟩,
  ⟨3673808,3948219⟩,
  ⟨3673762,3948177⟩,
  ⟨3673716,3948135⟩,
  ⟨3673670,3948093⟩,
  ⟨3673624,3948051⟩,
  ⟨3673577,3948009⟩,
  ⟨3673531,3947966⟩,
  ⟨3673485,3947924⟩,
  ⟨3673439,3947882⟩,
  ⟨3673393,3947840⟩,
  ⟨3673347,3947798⟩,
  ⟨3673301,3947756⟩,
  ⟨3673255,3947714⟩,
  ⟨3673209,3947672⟩,
  ⟨3673163,3947630⟩,
  ⟨3673117,3947588⟩,
  ⟨3673071,3947545⟩,
  ⟨3673025,3947503⟩,
  ⟨3672979,3947461⟩,
  ⟨3672933,3947419⟩,
  ⟨3672887,3947377⟩,
  ⟨3672841,3947335⟩,
  ⟨3672795,3947293⟩,
  ⟨3672749,3947251⟩,
  ⟨3672703,3947209⟩
]

theorem screenB541500Block11360_11392 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11360 screenB541500Boundary11392 screenB541500Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11360 screenB541500Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11392_11424 : List CellEndpoint := [
  ⟨3672657,3947167⟩,
  ⟨3672611,3947125⟩,
  ⟨3672565,3947083⟩,
  ⟨3672519,3947041⟩,
  ⟨3672473,3946999⟩,
  ⟨3672427,3946957⟩,
  ⟨3672381,3946915⟩,
  ⟨3672336,3946873⟩,
  ⟨3672290,3946831⟩,
  ⟨3672244,3946789⟩,
  ⟨3672198,3946747⟩,
  ⟨3672152,3946705⟩,
  ⟨3672106,3946663⟩,
  ⟨3672060,3946621⟩,
  ⟨3672014,3946579⟩,
  ⟨3671968,3946537⟩,
  ⟨3671922,3946495⟩,
  ⟨3671876,3946453⟩,
  ⟨3671830,3946411⟩,
  ⟨3671784,3946369⟩,
  ⟨3671738,3946327⟩,
  ⟨3671692,3946285⟩,
  ⟨3671647,3946243⟩,
  ⟨3671601,3946201⟩,
  ⟨3671555,3946159⟩,
  ⟨3671509,3946117⟩,
  ⟨3671463,3946075⟩,
  ⟨3671417,3946033⟩,
  ⟨3671371,3945991⟩,
  ⟨3671325,3945949⟩,
  ⟨3671279,3945907⟩,
  ⟨3671233,3945865⟩
]

theorem screenB541500Block11392_11424 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11392 screenB541500Boundary11424 screenB541500Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11392 screenB541500Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11424_11456 : List CellEndpoint := [
  ⟨3671188,3945823⟩,
  ⟨3671142,3945781⟩,
  ⟨3671096,3945739⟩,
  ⟨3671050,3945697⟩,
  ⟨3671004,3945655⟩,
  ⟨3670958,3945613⟩,
  ⟨3670912,3945571⟩,
  ⟨3670867,3945530⟩,
  ⟨3670821,3945488⟩,
  ⟨3670775,3945446⟩,
  ⟨3670729,3945404⟩,
  ⟨3670683,3945362⟩,
  ⟨3670637,3945320⟩,
  ⟨3670591,3945278⟩,
  ⟨3670546,3945236⟩,
  ⟨3670500,3945194⟩,
  ⟨3670454,3945152⟩,
  ⟨3670408,3945110⟩,
  ⟨3670362,3945069⟩,
  ⟨3670316,3945027⟩,
  ⟨3670271,3944985⟩,
  ⟨3670225,3944943⟩,
  ⟨3670179,3944901⟩,
  ⟨3670133,3944859⟩,
  ⟨3670087,3944817⟩,
  ⟨3670042,3944775⟩,
  ⟨3669996,3944734⟩,
  ⟨3669950,3944692⟩,
  ⟨3669904,3944650⟩,
  ⟨3669858,3944608⟩,
  ⟨3669813,3944566⟩,
  ⟨3669767,3944524⟩
]

theorem screenB541500Block11424_11456 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11424 screenB541500Boundary11456 screenB541500Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11424 screenB541500Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11456_11488 : List CellEndpoint := [
  ⟨3669721,3944483⟩,
  ⟨3669675,3944441⟩,
  ⟨3669630,3944399⟩,
  ⟨3669584,3944357⟩,
  ⟨3669538,3944315⟩,
  ⟨3669492,3944273⟩,
  ⟨3669446,3944232⟩,
  ⟨3669401,3944190⟩,
  ⟨3669355,3944148⟩,
  ⟨3669309,3944106⟩,
  ⟨3669263,3944064⟩,
  ⟨3669218,3944022⟩,
  ⟨3669172,3943981⟩,
  ⟨3669126,3943939⟩,
  ⟨3669080,3943897⟩,
  ⟨3669035,3943855⟩,
  ⟨3668989,3943814⟩,
  ⟨3668943,3943772⟩,
  ⟨3668898,3943730⟩,
  ⟨3668852,3943688⟩,
  ⟨3668806,3943646⟩,
  ⟨3668760,3943605⟩,
  ⟨3668715,3943563⟩,
  ⟨3668669,3943521⟩,
  ⟨3668623,3943479⟩,
  ⟨3668578,3943438⟩,
  ⟨3668532,3943396⟩,
  ⟨3668486,3943354⟩,
  ⟨3668441,3943312⟩,
  ⟨3668395,3943271⟩,
  ⟨3668349,3943229⟩,
  ⟨3668304,3943187⟩
]

theorem screenB541500Block11456_11488 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11456 screenB541500Boundary11488 screenB541500Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11456 screenB541500Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11488_11520 : List CellEndpoint := [
  ⟨3668258,3943145⟩,
  ⟨3668212,3943104⟩,
  ⟨3668167,3943062⟩,
  ⟨3668121,3943020⟩,
  ⟨3668075,3942978⟩,
  ⟨3668030,3942937⟩,
  ⟨3667984,3942895⟩,
  ⟨3667938,3942853⟩,
  ⟨3667893,3942812⟩,
  ⟨3667847,3942770⟩,
  ⟨3667801,3942728⟩,
  ⟨3667756,3942686⟩,
  ⟨3667710,3942645⟩,
  ⟨3667664,3942603⟩,
  ⟨3667619,3942561⟩,
  ⟨3667573,3942520⟩,
  ⟨3667528,3942478⟩,
  ⟨3667482,3942436⟩,
  ⟨3667436,3942395⟩,
  ⟨3667391,3942353⟩,
  ⟨3667345,3942311⟩,
  ⟨3667299,3942270⟩,
  ⟨3667254,3942228⟩,
  ⟨3667208,3942186⟩,
  ⟨3667163,3942145⟩,
  ⟨3667117,3942103⟩,
  ⟨3667071,3942061⟩,
  ⟨3667026,3942020⟩,
  ⟨3666980,3941978⟩,
  ⟨3666935,3941936⟩,
  ⟨3666889,3941895⟩,
  ⟨3666844,3941853⟩
]

theorem screenB541500Block11488_11520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11488 screenB541500Boundary11520 screenB541500Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11488 screenB541500Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11520_11552 : List CellEndpoint := [
  ⟨3666798,3941811⟩,
  ⟨3666752,3941770⟩,
  ⟨3666707,3941728⟩,
  ⟨3666661,3941687⟩,
  ⟨3666616,3941645⟩,
  ⟨3666570,3941603⟩,
  ⟨3666525,3941562⟩,
  ⟨3666479,3941520⟩,
  ⟨3666434,3941479⟩,
  ⟨3666388,3941437⟩,
  ⟨3666342,3941395⟩,
  ⟨3666297,3941354⟩,
  ⟨3666251,3941312⟩,
  ⟨3666206,3941271⟩,
  ⟨3666160,3941229⟩,
  ⟨3666115,3941187⟩,
  ⟨3666069,3941146⟩,
  ⟨3666024,3941104⟩,
  ⟨3665978,3941063⟩,
  ⟨3665933,3941021⟩,
  ⟨3665887,3940979⟩,
  ⟨3665842,3940938⟩,
  ⟨3665796,3940896⟩,
  ⟨3665751,3940855⟩,
  ⟨3665705,3940813⟩,
  ⟨3665660,3940772⟩,
  ⟨3665614,3940730⟩,
  ⟨3665569,3940689⟩,
  ⟨3665523,3940647⟩,
  ⟨3665478,3940606⟩,
  ⟨3665432,3940564⟩,
  ⟨3665387,3940522⟩
]

theorem screenB541500Block11520_11552 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11520 screenB541500Boundary11552 screenB541500Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11520 screenB541500Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11552_11584 : List CellEndpoint := [
  ⟨3665341,3940481⟩,
  ⟨3665296,3940439⟩,
  ⟨3665250,3940398⟩,
  ⟨3665205,3940356⟩,
  ⟨3665159,3940315⟩,
  ⟨3665114,3940273⟩,
  ⟨3665069,3940232⟩,
  ⟨3665023,3940190⟩,
  ⟨3664978,3940149⟩,
  ⟨3664932,3940107⟩,
  ⟨3664887,3940066⟩,
  ⟨3664841,3940024⟩,
  ⟨3664796,3939983⟩,
  ⟨3664750,3939941⟩,
  ⟨3664705,3939900⟩,
  ⟨3664660,3939858⟩,
  ⟨3664614,3939817⟩,
  ⟨3664569,3939775⟩,
  ⟨3664523,3939734⟩,
  ⟨3664478,3939692⟩,
  ⟨3664432,3939651⟩,
  ⟨3664387,3939609⟩,
  ⟨3664342,3939568⟩,
  ⟨3664296,3939527⟩,
  ⟨3664251,3939485⟩,
  ⟨3664205,3939444⟩,
  ⟨3664160,3939402⟩,
  ⟨3664115,3939361⟩,
  ⟨3664069,3939319⟩,
  ⟨3664024,3939278⟩,
  ⟨3663978,3939236⟩,
  ⟨3663933,3939195⟩
]

theorem screenB541500Block11552_11584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11552 screenB541500Boundary11584 screenB541500Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11552 screenB541500Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11584_11616 : List CellEndpoint := [
  ⟨3663888,3939154⟩,
  ⟨3663842,3939112⟩,
  ⟨3663797,3939071⟩,
  ⟨3663752,3939029⟩,
  ⟨3663706,3938988⟩,
  ⟨3663661,3938947⟩,
  ⟨3663615,3938905⟩,
  ⟨3663570,3938864⟩,
  ⟨3663525,3938822⟩,
  ⟨3663479,3938781⟩,
  ⟨3663434,3938740⟩,
  ⟨3663389,3938698⟩,
  ⟨3663343,3938657⟩,
  ⟨3663298,3938615⟩,
  ⟨3663253,3938574⟩,
  ⟨3663207,3938533⟩,
  ⟨3663162,3938491⟩,
  ⟨3663117,3938450⟩,
  ⟨3663071,3938408⟩,
  ⟨3663026,3938367⟩,
  ⟨3662981,3938326⟩,
  ⟨3662935,3938284⟩,
  ⟨3662890,3938243⟩,
  ⟨3662845,3938202⟩,
  ⟨3662800,3938160⟩,
  ⟨3662754,3938119⟩,
  ⟨3662709,3938078⟩,
  ⟨3662664,3938036⟩,
  ⟨3662618,3937995⟩,
  ⟨3662573,3937954⟩,
  ⟨3662528,3937912⟩,
  ⟨3662483,3937871⟩
]

theorem screenB541500Block11584_11616 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11584 screenB541500Boundary11616 screenB541500Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11584 screenB541500Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11616_11648 : List CellEndpoint := [
  ⟨3662437,3937830⟩,
  ⟨3662392,3937788⟩,
  ⟨3662347,3937747⟩,
  ⟨3662302,3937706⟩,
  ⟨3662256,3937664⟩,
  ⟨3662211,3937623⟩,
  ⟨3662166,3937582⟩,
  ⟨3662121,3937540⟩,
  ⟨3662075,3937499⟩,
  ⟨3662030,3937458⟩,
  ⟨3661985,3937416⟩,
  ⟨3661940,3937375⟩,
  ⟨3661894,3937334⟩,
  ⟨3661849,3937293⟩,
  ⟨3661804,3937251⟩,
  ⟨3661759,3937210⟩,
  ⟨3661713,3937169⟩,
  ⟨3661668,3937128⟩,
  ⟨3661623,3937086⟩,
  ⟨3661578,3937045⟩,
  ⟨3661533,3937004⟩,
  ⟨3661487,3936962⟩,
  ⟨3661442,3936921⟩,
  ⟨3661397,3936880⟩,
  ⟨3661352,3936839⟩,
  ⟨3661307,3936797⟩,
  ⟨3661261,3936756⟩,
  ⟨3661216,3936715⟩,
  ⟨3661171,3936674⟩,
  ⟨3661126,3936632⟩,
  ⟨3661081,3936591⟩,
  ⟨3661036,3936550⟩
]

theorem screenB541500Block11616_11648 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11616 screenB541500Boundary11648 screenB541500Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11616 screenB541500Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11648_11680 : List CellEndpoint := [
  ⟨3660990,3936509⟩,
  ⟨3660945,3936468⟩,
  ⟨3660900,3936426⟩,
  ⟨3660855,3936385⟩,
  ⟨3660810,3936344⟩,
  ⟨3660765,3936303⟩,
  ⟨3660719,3936262⟩,
  ⟨3660674,3936220⟩,
  ⟨3660629,3936179⟩,
  ⟨3660584,3936138⟩,
  ⟨3660539,3936097⟩,
  ⟨3660494,3936056⟩,
  ⟨3660449,3936014⟩,
  ⟨3660403,3935973⟩,
  ⟨3660358,3935932⟩,
  ⟨3660313,3935891⟩,
  ⟨3660268,3935850⟩,
  ⟨3660223,3935808⟩,
  ⟨3660178,3935767⟩,
  ⟨3660133,3935726⟩,
  ⟨3660088,3935685⟩,
  ⟨3660042,3935644⟩,
  ⟨3659997,3935603⟩,
  ⟨3659952,3935561⟩,
  ⟨3659907,3935520⟩,
  ⟨3659862,3935479⟩,
  ⟨3659817,3935438⟩,
  ⟨3659772,3935397⟩,
  ⟨3659727,3935356⟩,
  ⟨3659682,3935315⟩,
  ⟨3659637,3935273⟩,
  ⟨3659592,3935232⟩
]

theorem screenB541500Block11648_11680 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11648 screenB541500Boundary11680 screenB541500Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11648 screenB541500Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11680_11712 : List CellEndpoint := [
  ⟨3659546,3935191⟩,
  ⟨3659501,3935150⟩,
  ⟨3659456,3935109⟩,
  ⟨3659411,3935068⟩,
  ⟨3659366,3935027⟩,
  ⟨3659321,3934986⟩,
  ⟨3659276,3934945⟩,
  ⟨3659231,3934903⟩,
  ⟨3659186,3934862⟩,
  ⟨3659141,3934821⟩,
  ⟨3659096,3934780⟩,
  ⟨3659051,3934739⟩,
  ⟨3659006,3934698⟩,
  ⟨3658961,3934657⟩,
  ⟨3658916,3934616⟩,
  ⟨3658871,3934575⟩,
  ⟨3658826,3934534⟩,
  ⟨3658781,3934493⟩,
  ⟨3658736,3934452⟩,
  ⟨3658690,3934410⟩,
  ⟨3658645,3934369⟩,
  ⟨3658600,3934328⟩,
  ⟨3658555,3934287⟩,
  ⟨3658510,3934246⟩,
  ⟨3658465,3934205⟩,
  ⟨3658420,3934164⟩,
  ⟨3658375,3934123⟩,
  ⟨3658330,3934082⟩,
  ⟨3658285,3934041⟩,
  ⟨3658240,3934000⟩,
  ⟨3658195,3933959⟩,
  ⟨3658150,3933918⟩
]

theorem screenB541500Block11680_11712 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11680 screenB541500Boundary11712 screenB541500Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11680 screenB541500Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11712_11744 : List CellEndpoint := [
  ⟨3658105,3933877⟩,
  ⟨3658060,3933836⟩,
  ⟨3658015,3933795⟩,
  ⟨3657971,3933754⟩,
  ⟨3657926,3933713⟩,
  ⟨3657881,3933672⟩,
  ⟨3657836,3933631⟩,
  ⟨3657791,3933590⟩,
  ⟨3657746,3933549⟩,
  ⟨3657701,3933508⟩,
  ⟨3657656,3933467⟩,
  ⟨3657611,3933426⟩,
  ⟨3657566,3933385⟩,
  ⟨3657521,3933344⟩,
  ⟨3657476,3933303⟩,
  ⟨3657431,3933262⟩,
  ⟨3657386,3933221⟩,
  ⟨3657341,3933180⟩,
  ⟨3657296,3933139⟩,
  ⟨3657251,3933098⟩,
  ⟨3657206,3933057⟩,
  ⟨3657162,3933016⟩,
  ⟨3657117,3932975⟩,
  ⟨3657072,3932934⟩,
  ⟨3657027,3932893⟩,
  ⟨3656982,3932852⟩,
  ⟨3656937,3932811⟩,
  ⟨3656892,3932770⟩,
  ⟨3656847,3932729⟩,
  ⟨3656802,3932689⟩,
  ⟨3656757,3932648⟩,
  ⟨3656713,3932607⟩
]

theorem screenB541500Block11712_11744 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11712 screenB541500Boundary11744 screenB541500Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11712 screenB541500Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11744_11776 : List CellEndpoint := [
  ⟨3656668,3932566⟩,
  ⟨3656623,3932525⟩,
  ⟨3656578,3932484⟩,
  ⟨3656533,3932443⟩,
  ⟨3656488,3932402⟩,
  ⟨3656443,3932361⟩,
  ⟨3656398,3932320⟩,
  ⟨3656354,3932279⟩,
  ⟨3656309,3932238⟩,
  ⟨3656264,3932198⟩,
  ⟨3656219,3932157⟩,
  ⟨3656174,3932116⟩,
  ⟨3656129,3932075⟩,
  ⟨3656085,3932034⟩,
  ⟨3656040,3931993⟩,
  ⟨3655995,3931952⟩,
  ⟨3655950,3931911⟩,
  ⟨3655905,3931870⟩,
  ⟨3655860,3931830⟩,
  ⟨3655816,3931789⟩,
  ⟨3655771,3931748⟩,
  ⟨3655726,3931707⟩,
  ⟨3655681,3931666⟩,
  ⟨3655636,3931625⟩,
  ⟨3655592,3931584⟩,
  ⟨3655547,3931544⟩,
  ⟨3655502,3931503⟩,
  ⟨3655457,3931462⟩,
  ⟨3655412,3931421⟩,
  ⟨3655368,3931380⟩,
  ⟨3655323,3931339⟩,
  ⟨3655278,3931299⟩
]

theorem screenB541500Block11744_11776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11744 screenB541500Boundary11776 screenB541500Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11744 screenB541500Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11776_11808 : List CellEndpoint := [
  ⟨3655233,3931258⟩,
  ⟨3655188,3931217⟩,
  ⟨3655144,3931176⟩,
  ⟨3655099,3931135⟩,
  ⟨3655054,3931094⟩,
  ⟨3655009,3931054⟩,
  ⟨3654965,3931013⟩,
  ⟨3654920,3930972⟩,
  ⟨3654875,3930931⟩,
  ⟨3654830,3930890⟩,
  ⟨3654786,3930850⟩,
  ⟨3654741,3930809⟩,
  ⟨3654696,3930768⟩,
  ⟨3654651,3930727⟩,
  ⟨3654607,3930686⟩,
  ⟨3654562,3930646⟩,
  ⟨3654517,3930605⟩,
  ⟨3654472,3930564⟩,
  ⟨3654428,3930523⟩,
  ⟨3654383,3930483⟩,
  ⟨3654338,3930442⟩,
  ⟨3654293,3930401⟩,
  ⟨3654249,3930360⟩,
  ⟨3654204,3930320⟩,
  ⟨3654159,3930279⟩,
  ⟨3654115,3930238⟩,
  ⟨3654070,3930197⟩,
  ⟨3654025,3930157⟩,
  ⟨3653981,3930116⟩,
  ⟨3653936,3930075⟩,
  ⟨3653891,3930034⟩,
  ⟨3653847,3929994⟩
]

theorem screenB541500Block11776_11808 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11776 screenB541500Boundary11808 screenB541500Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11776 screenB541500Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11808_11840 : List CellEndpoint := [
  ⟨3653802,3929953⟩,
  ⟨3653757,3929912⟩,
  ⟨3653712,3929871⟩,
  ⟨3653668,3929831⟩,
  ⟨3653623,3929790⟩,
  ⟨3653578,3929749⟩,
  ⟨3653534,3929709⟩,
  ⟨3653489,3929668⟩,
  ⟨3653445,3929627⟩,
  ⟨3653400,3929586⟩,
  ⟨3653355,3929546⟩,
  ⟨3653311,3929505⟩,
  ⟨3653266,3929464⟩,
  ⟨3653221,3929424⟩,
  ⟨3653177,3929383⟩,
  ⟨3653132,3929342⟩,
  ⟨3653087,3929302⟩,
  ⟨3653043,3929261⟩,
  ⟨3652998,3929220⟩,
  ⟨3652953,3929180⟩,
  ⟨3652909,3929139⟩,
  ⟨3652864,3929098⟩,
  ⟨3652819,3929058⟩,
  ⟨3652775,3929017⟩,
  ⟨3652730,3928976⟩,
  ⟨3652686,3928936⟩,
  ⟨3652641,3928895⟩,
  ⟨3652596,3928854⟩,
  ⟨3652552,3928814⟩,
  ⟨3652507,3928773⟩,
  ⟨3652463,3928732⟩,
  ⟨3652418,3928692⟩
]

theorem screenB541500Block11808_11840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11808 screenB541500Boundary11840 screenB541500Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11808 screenB541500Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11840_11872 : List CellEndpoint := [
  ⟨3652373,3928651⟩,
  ⟨3652329,3928611⟩,
  ⟨3652284,3928570⟩,
  ⟨3652240,3928529⟩,
  ⟨3652195,3928489⟩,
  ⟨3652150,3928448⟩,
  ⟨3652106,3928408⟩,
  ⟨3652061,3928367⟩,
  ⟨3652017,3928326⟩,
  ⟨3651972,3928286⟩,
  ⟨3651928,3928245⟩,
  ⟨3651883,3928204⟩,
  ⟨3651838,3928164⟩,
  ⟨3651794,3928123⟩,
  ⟨3651749,3928083⟩,
  ⟨3651705,3928042⟩,
  ⟨3651660,3928002⟩,
  ⟨3651616,3927961⟩,
  ⟨3651571,3927920⟩,
  ⟨3651527,3927880⟩,
  ⟨3651482,3927839⟩,
  ⟨3651438,3927799⟩,
  ⟨3651393,3927758⟩,
  ⟨3651349,3927718⟩,
  ⟨3651304,3927677⟩,
  ⟨3651259,3927636⟩,
  ⟨3651215,3927596⟩,
  ⟨3651170,3927555⟩,
  ⟨3651126,3927515⟩,
  ⟨3651081,3927474⟩,
  ⟨3651037,3927434⟩,
  ⟨3650992,3927393⟩
]

theorem screenB541500Block11840_11872 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11840 screenB541500Boundary11872 screenB541500Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11840 screenB541500Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11872_11904 : List CellEndpoint := [
  ⟨3650948,3927353⟩,
  ⟨3650903,3927312⟩,
  ⟨3650859,3927272⟩,
  ⟨3650814,3927231⟩,
  ⟨3650770,3927191⟩,
  ⟨3650725,3927150⟩,
  ⟨3650681,3927110⟩,
  ⟨3650637,3927069⟩,
  ⟨3650592,3927029⟩,
  ⟨3650548,3926988⟩,
  ⟨3650503,3926948⟩,
  ⟨3650459,3926907⟩,
  ⟨3650414,3926867⟩,
  ⟨3650370,3926826⟩,
  ⟨3650325,3926786⟩,
  ⟨3650281,3926745⟩,
  ⟨3650236,3926705⟩,
  ⟨3650192,3926664⟩,
  ⟨3650147,3926624⟩,
  ⟨3650103,3926583⟩,
  ⟨3650059,3926543⟩,
  ⟨3650014,3926502⟩,
  ⟨3649970,3926462⟩,
  ⟨3649925,3926421⟩,
  ⟨3649881,3926381⟩,
  ⟨3649836,3926340⟩,
  ⟨3649792,3926300⟩,
  ⟨3649748,3926259⟩,
  ⟨3649703,3926219⟩,
  ⟨3649659,3926179⟩,
  ⟨3649614,3926138⟩,
  ⟨3649570,3926098⟩
]

theorem screenB541500Block11872_11904 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11872 screenB541500Boundary11904 screenB541500Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11872 screenB541500Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11904_11936 : List CellEndpoint := [
  ⟨3649526,3926057⟩,
  ⟨3649481,3926017⟩,
  ⟨3649437,3925976⟩,
  ⟨3649392,3925936⟩,
  ⟨3649348,3925896⟩,
  ⟨3649304,3925855⟩,
  ⟨3649259,3925815⟩,
  ⟨3649215,3925774⟩,
  ⟨3649170,3925734⟩,
  ⟨3649126,3925693⟩,
  ⟨3649082,3925653⟩,
  ⟨3649037,3925613⟩,
  ⟨3648993,3925572⟩,
  ⟨3648949,3925532⟩,
  ⟨3648904,3925491⟩,
  ⟨3648860,3925451⟩,
  ⟨3648816,3925411⟩,
  ⟨3648771,3925370⟩,
  ⟨3648727,3925330⟩,
  ⟨3648683,3925290⟩,
  ⟨3648638,3925249⟩,
  ⟨3648594,3925209⟩,
  ⟨3648550,3925168⟩,
  ⟨3648505,3925128⟩,
  ⟨3648461,3925088⟩,
  ⟨3648417,3925047⟩,
  ⟨3648372,3925007⟩,
  ⟨3648328,3924967⟩,
  ⟨3648284,3924926⟩,
  ⟨3648239,3924886⟩,
  ⟨3648195,3924846⟩,
  ⟨3648151,3924805⟩
]

theorem screenB541500Block11904_11936 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11904 screenB541500Boundary11936 screenB541500Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11904 screenB541500Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11936_11968 : List CellEndpoint := [
  ⟨3648106,3924765⟩,
  ⟨3648062,3924725⟩,
  ⟨3648018,3924684⟩,
  ⟨3647974,3924644⟩,
  ⟨3647929,3924604⟩,
  ⟨3647885,3924563⟩,
  ⟨3647841,3924523⟩,
  ⟨3647796,3924483⟩,
  ⟨3647752,3924442⟩,
  ⟨3647708,3924402⟩,
  ⟨3647664,3924362⟩,
  ⟨3647619,3924321⟩,
  ⟨3647575,3924281⟩,
  ⟨3647531,3924241⟩,
  ⟨3647486,3924200⟩,
  ⟨3647442,3924160⟩,
  ⟨3647398,3924120⟩,
  ⟨3647354,3924080⟩,
  ⟨3647309,3924039⟩,
  ⟨3647265,3923999⟩,
  ⟨3647221,3923959⟩,
  ⟨3647177,3923918⟩,
  ⟨3647132,3923878⟩,
  ⟨3647088,3923838⟩,
  ⟨3647044,3923798⟩,
  ⟨3647000,3923757⟩,
  ⟨3646956,3923717⟩,
  ⟨3646911,3923677⟩,
  ⟨3646867,3923637⟩,
  ⟨3646823,3923596⟩,
  ⟨3646779,3923556⟩,
  ⟨3646734,3923516⟩
]

theorem screenB541500Block11936_11968 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11936 screenB541500Boundary11968 screenB541500Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11936 screenB541500Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11968_12000 : List CellEndpoint := [
  ⟨3646690,3923476⟩,
  ⟨3646646,3923435⟩,
  ⟨3646602,3923395⟩,
  ⟨3646558,3923355⟩,
  ⟨3646513,3923315⟩,
  ⟨3646469,3923274⟩,
  ⟨3646425,3923234⟩,
  ⟨3646381,3923194⟩,
  ⟨3646337,3923154⟩,
  ⟨3646292,3923114⟩,
  ⟨3646248,3923073⟩,
  ⟨3646204,3923033⟩,
  ⟨3646160,3922993⟩,
  ⟨3646116,3922953⟩,
  ⟨3646072,3922913⟩,
  ⟨3646027,3922872⟩,
  ⟨3645983,3922832⟩,
  ⟨3645939,3922792⟩,
  ⟨3645895,3922752⟩,
  ⟨3645851,3922712⟩,
  ⟨3645807,3922671⟩,
  ⟨3645762,3922631⟩,
  ⟨3645718,3922591⟩,
  ⟨3645674,3922551⟩,
  ⟨3645630,3922511⟩,
  ⟨3645586,3922470⟩,
  ⟨3645542,3922430⟩,
  ⟨3645498,3922390⟩,
  ⟨3645453,3922350⟩,
  ⟨3645409,3922310⟩,
  ⟨3645365,3922270⟩,
  ⟨3645321,3922230⟩
]

theorem screenB541500Block11968_12000 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11968 screenB541500Boundary12000 screenB541500Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 11968 screenB541500Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12000_12032 : List CellEndpoint := [
  ⟨3645277,3922189⟩,
  ⟨3645233,3922149⟩,
  ⟨3645189,3922109⟩,
  ⟨3645145,3922069⟩,
  ⟨3645100,3922029⟩,
  ⟨3645056,3921989⟩,
  ⟨3645012,3921949⟩,
  ⟨3644968,3921908⟩,
  ⟨3644924,3921868⟩,
  ⟨3644880,3921828⟩,
  ⟨3644836,3921788⟩,
  ⟨3644792,3921748⟩,
  ⟨3644748,3921708⟩,
  ⟨3644704,3921668⟩,
  ⟨3644659,3921628⟩,
  ⟨3644615,3921588⟩,
  ⟨3644571,3921547⟩,
  ⟨3644527,3921507⟩,
  ⟨3644483,3921467⟩,
  ⟨3644439,3921427⟩,
  ⟨3644395,3921387⟩,
  ⟨3644351,3921347⟩,
  ⟨3644307,3921307⟩,
  ⟨3644263,3921267⟩,
  ⟨3644219,3921227⟩,
  ⟨3644175,3921187⟩,
  ⟨3644131,3921147⟩,
  ⟨3644087,3921107⟩,
  ⟨3644043,3921066⟩,
  ⟨3643999,3921026⟩,
  ⟨3643955,3920986⟩,
  ⟨3643911,3920946⟩
]

theorem screenB541500Block12000_12032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12000 screenB541500Boundary12032 screenB541500Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12000 screenB541500Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12032_12064 : List CellEndpoint := [
  ⟨3643867,3920906⟩,
  ⟨3643823,3920866⟩,
  ⟨3643778,3920826⟩,
  ⟨3643734,3920786⟩,
  ⟨3643690,3920746⟩,
  ⟨3643646,3920706⟩,
  ⟨3643602,3920666⟩,
  ⟨3643558,3920626⟩,
  ⟨3643514,3920586⟩,
  ⟨3643470,3920546⟩,
  ⟨3643426,3920506⟩,
  ⟨3643382,3920466⟩,
  ⟨3643338,3920426⟩,
  ⟨3643294,3920386⟩,
  ⟨3643250,3920346⟩,
  ⟨3643207,3920306⟩,
  ⟨3643163,3920266⟩,
  ⟨3643119,3920226⟩,
  ⟨3643075,3920186⟩,
  ⟨3643031,3920146⟩,
  ⟨3642987,3920106⟩,
  ⟨3642943,3920066⟩,
  ⟨3642899,3920026⟩,
  ⟨3642855,3919986⟩,
  ⟨3642811,3919946⟩,
  ⟨3642767,3919906⟩,
  ⟨3642723,3919866⟩,
  ⟨3642679,3919826⟩,
  ⟨3642635,3919786⟩,
  ⟨3642591,3919746⟩,
  ⟨3642547,3919706⟩,
  ⟨3642503,3919666⟩
]

theorem screenB541500Block12032_12064 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12032 screenB541500Boundary12064 screenB541500Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12032 screenB541500Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12064_12096 : List CellEndpoint := [
  ⟨3642459,3919626⟩,
  ⟨3642415,3919586⟩,
  ⟨3642371,3919546⟩,
  ⟨3642328,3919506⟩,
  ⟨3642284,3919466⟩,
  ⟨3642240,3919426⟩,
  ⟨3642196,3919386⟩,
  ⟨3642152,3919346⟩,
  ⟨3642108,3919307⟩,
  ⟨3642064,3919267⟩,
  ⟨3642020,3919227⟩,
  ⟨3641976,3919187⟩,
  ⟨3641932,3919147⟩,
  ⟨3641888,3919107⟩,
  ⟨3641845,3919067⟩,
  ⟨3641801,3919027⟩,
  ⟨3641757,3918987⟩,
  ⟨3641713,3918947⟩,
  ⟨3641669,3918907⟩,
  ⟨3641625,3918867⟩,
  ⟨3641581,3918828⟩,
  ⟨3641537,3918788⟩,
  ⟨3641494,3918748⟩,
  ⟨3641450,3918708⟩,
  ⟨3641406,3918668⟩,
  ⟨3641362,3918628⟩,
  ⟨3641318,3918588⟩,
  ⟨3641274,3918548⟩,
  ⟨3641230,3918508⟩,
  ⟨3641187,3918469⟩,
  ⟨3641143,3918429⟩,
  ⟨3641099,3918389⟩
]

theorem screenB541500Block12064_12096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12064 screenB541500Boundary12096 screenB541500Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12064 screenB541500Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12096_12128 : List CellEndpoint := [
  ⟨3641055,3918349⟩,
  ⟨3641011,3918309⟩,
  ⟨3640967,3918269⟩,
  ⟨3640924,3918229⟩,
  ⟨3640880,3918190⟩,
  ⟨3640836,3918150⟩,
  ⟨3640792,3918110⟩,
  ⟨3640748,3918070⟩,
  ⟨3640704,3918030⟩,
  ⟨3640661,3917990⟩,
  ⟨3640617,3917951⟩,
  ⟨3640573,3917911⟩,
  ⟨3640529,3917871⟩,
  ⟨3640485,3917831⟩,
  ⟨3640442,3917791⟩,
  ⟨3640398,3917751⟩,
  ⟨3640354,3917712⟩,
  ⟨3640310,3917672⟩,
  ⟨3640266,3917632⟩,
  ⟨3640223,3917592⟩,
  ⟨3640179,3917552⟩,
  ⟨3640135,3917513⟩,
  ⟨3640091,3917473⟩,
  ⟨3640047,3917433⟩,
  ⟨3640004,3917393⟩,
  ⟨3639960,3917353⟩,
  ⟨3639916,3917314⟩,
  ⟨3639872,3917274⟩,
  ⟨3639829,3917234⟩,
  ⟨3639785,3917194⟩,
  ⟨3639741,3917154⟩,
  ⟨3639697,3917115⟩
]

theorem screenB541500Block12096_12128 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12096 screenB541500Boundary12128 screenB541500Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12096 screenB541500Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12128_12160 : List CellEndpoint := [
  ⟨3639654,3917075⟩,
  ⟨3639610,3917035⟩,
  ⟨3639566,3916995⟩,
  ⟨3639522,3916956⟩,
  ⟨3639479,3916916⟩,
  ⟨3639435,3916876⟩,
  ⟨3639391,3916836⟩,
  ⟨3639347,3916797⟩,
  ⟨3639304,3916757⟩,
  ⟨3639260,3916717⟩,
  ⟨3639216,3916677⟩,
  ⟨3639173,3916638⟩,
  ⟨3639129,3916598⟩,
  ⟨3639085,3916558⟩,
  ⟨3639041,3916518⟩,
  ⟨3638998,3916479⟩,
  ⟨3638954,3916439⟩,
  ⟨3638910,3916399⟩,
  ⟨3638867,3916360⟩,
  ⟨3638823,3916320⟩,
  ⟨3638779,3916280⟩,
  ⟨3638736,3916240⟩,
  ⟨3638692,3916201⟩,
  ⟨3638648,3916161⟩,
  ⟨3638604,3916121⟩,
  ⟨3638561,3916082⟩,
  ⟨3638517,3916042⟩,
  ⟨3638473,3916002⟩,
  ⟨3638430,3915962⟩,
  ⟨3638386,3915923⟩,
  ⟨3638342,3915883⟩,
  ⟨3638299,3915843⟩
]

theorem screenB541500Block12128_12160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12128 screenB541500Boundary12160 screenB541500Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12128 screenB541500Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12160_12192 : List CellEndpoint := [
  ⟨3638255,3915804⟩,
  ⟨3638211,3915764⟩,
  ⟨3638168,3915724⟩,
  ⟨3638124,3915685⟩,
  ⟨3638080,3915645⟩,
  ⟨3638037,3915605⟩,
  ⟨3637993,3915566⟩,
  ⟨3637950,3915526⟩,
  ⟨3637906,3915486⟩,
  ⟨3637862,3915447⟩,
  ⟨3637819,3915407⟩,
  ⟨3637775,3915367⟩,
  ⟨3637731,3915328⟩,
  ⟨3637688,3915288⟩,
  ⟨3637644,3915249⟩,
  ⟨3637601,3915209⟩,
  ⟨3637557,3915169⟩,
  ⟨3637513,3915130⟩,
  ⟨3637470,3915090⟩,
  ⟨3637426,3915050⟩,
  ⟨3637383,3915011⟩,
  ⟨3637339,3914971⟩,
  ⟨3637295,3914932⟩,
  ⟨3637252,3914892⟩,
  ⟨3637208,3914852⟩,
  ⟨3637165,3914813⟩,
  ⟨3637121,3914773⟩,
  ⟨3637077,3914734⟩,
  ⟨3637034,3914694⟩,
  ⟨3636990,3914654⟩,
  ⟨3636947,3914615⟩,
  ⟨3636903,3914575⟩
]

theorem screenB541500Block12160_12192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12160 screenB541500Boundary12192 screenB541500Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12160 screenB541500Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12192_12224 : List CellEndpoint := [
  ⟨3636860,3914536⟩,
  ⟨3636816,3914496⟩,
  ⟨3636772,3914456⟩,
  ⟨3636729,3914417⟩,
  ⟨3636685,3914377⟩,
  ⟨3636642,3914338⟩,
  ⟨3636598,3914298⟩,
  ⟨3636555,3914259⟩,
  ⟨3636511,3914219⟩,
  ⟨3636468,3914179⟩,
  ⟨3636424,3914140⟩,
  ⟨3636380,3914100⟩,
  ⟨3636337,3914061⟩,
  ⟨3636293,3914021⟩,
  ⟨3636250,3913982⟩,
  ⟨3636206,3913942⟩,
  ⟨3636163,3913903⟩,
  ⟨3636119,3913863⟩,
  ⟨3636076,3913824⟩,
  ⟨3636032,3913784⟩,
  ⟨3635989,3913745⟩,
  ⟨3635945,3913705⟩,
  ⟨3635902,3913665⟩,
  ⟨3635858,3913626⟩,
  ⟨3635815,3913586⟩,
  ⟨3635771,3913547⟩,
  ⟨3635728,3913507⟩,
  ⟨3635684,3913468⟩,
  ⟨3635641,3913428⟩,
  ⟨3635597,3913389⟩,
  ⟨3635554,3913349⟩,
  ⟨3635510,3913310⟩
]

theorem screenB541500Block12192_12224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12192 screenB541500Boundary12224 screenB541500Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12192 screenB541500Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12224_12256 : List CellEndpoint := [
  ⟨3635467,3913270⟩,
  ⟨3635423,3913231⟩,
  ⟨3635380,3913191⟩,
  ⟨3635336,3913152⟩,
  ⟨3635293,3913112⟩,
  ⟨3635250,3913073⟩,
  ⟨3635206,3913034⟩,
  ⟨3635163,3912994⟩,
  ⟨3635119,3912955⟩,
  ⟨3635076,3912915⟩,
  ⟨3635032,3912876⟩,
  ⟨3634989,3912836⟩,
  ⟨3634945,3912797⟩,
  ⟨3634902,3912757⟩,
  ⟨3634858,3912718⟩,
  ⟨3634815,3912678⟩,
  ⟨3634772,3912639⟩,
  ⟨3634728,3912599⟩,
  ⟨3634685,3912560⟩,
  ⟨3634641,3912521⟩,
  ⟨3634598,3912481⟩,
  ⟨3634554,3912442⟩,
  ⟨3634511,3912402⟩,
  ⟨3634468,3912363⟩,
  ⟨3634424,3912323⟩,
  ⟨3634381,3912284⟩,
  ⟨3634337,3912245⟩,
  ⟨3634294,3912205⟩,
  ⟨3634251,3912166⟩,
  ⟨3634207,3912126⟩,
  ⟨3634164,3912087⟩,
  ⟨3634120,3912048⟩
]

theorem screenB541500Block12224_12256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12224 screenB541500Boundary12256 screenB541500Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12224 screenB541500Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows12256_12288 : List CellEndpoint := [
  ⟨3634077,3912008⟩,
  ⟨3634034,3911969⟩,
  ⟨3633990,3911929⟩,
  ⟨3633947,3911890⟩,
  ⟨3633903,3911851⟩,
  ⟨3633860,3911811⟩,
  ⟨3633817,3911772⟩,
  ⟨3633773,3911732⟩,
  ⟨3633730,3911693⟩,
  ⟨3633687,3911654⟩,
  ⟨3633643,3911614⟩,
  ⟨3633600,3911575⟩,
  ⟨3633557,3911536⟩,
  ⟨3633513,3911496⟩,
  ⟨3633470,3911457⟩,
  ⟨3633427,3911417⟩,
  ⟨3633383,3911378⟩,
  ⟨3633340,3911339⟩,
  ⟨3633297,3911299⟩,
  ⟨3633253,3911260⟩,
  ⟨3633210,3911221⟩,
  ⟨3633167,3911181⟩,
  ⟨3633123,3911142⟩,
  ⟨3633080,3911103⟩,
  ⟨3633037,3911063⟩,
  ⟨3632993,3911024⟩,
  ⟨3632950,3910985⟩,
  ⟨3632907,3910945⟩,
  ⟨3632863,3910906⟩,
  ⟨3632820,3910867⟩,
  ⟨3632777,3910827⟩,
  ⟨3632733,3910788⟩
]

theorem screenB541500Block12256_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12256 screenB541500Boundary12288 screenB541500Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 12256 screenB541500Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows11264_11328 : List CellEndpoint := screenB541500Rows11264_11296++screenB541500Rows11296_11328
theorem screenB541500Block11264_11328 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11264 screenB541500Boundary11328 screenB541500Rows11264_11328 :=
  screenB541500Block11264_11296.append screenB541500Block11296_11328

def screenB541500Rows11328_11392 : List CellEndpoint := screenB541500Rows11328_11360++screenB541500Rows11360_11392
theorem screenB541500Block11328_11392 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11328 screenB541500Boundary11392 screenB541500Rows11328_11392 :=
  screenB541500Block11328_11360.append screenB541500Block11360_11392

def screenB541500Rows11264_11392 : List CellEndpoint := screenB541500Rows11264_11328++screenB541500Rows11328_11392
theorem screenB541500Block11264_11392 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11264 screenB541500Boundary11392 screenB541500Rows11264_11392 :=
  screenB541500Block11264_11328.append screenB541500Block11328_11392

def screenB541500Rows11392_11456 : List CellEndpoint := screenB541500Rows11392_11424++screenB541500Rows11424_11456
theorem screenB541500Block11392_11456 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11392 screenB541500Boundary11456 screenB541500Rows11392_11456 :=
  screenB541500Block11392_11424.append screenB541500Block11424_11456

def screenB541500Rows11456_11520 : List CellEndpoint := screenB541500Rows11456_11488++screenB541500Rows11488_11520
theorem screenB541500Block11456_11520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11456 screenB541500Boundary11520 screenB541500Rows11456_11520 :=
  screenB541500Block11456_11488.append screenB541500Block11488_11520

def screenB541500Rows11392_11520 : List CellEndpoint := screenB541500Rows11392_11456++screenB541500Rows11456_11520
theorem screenB541500Block11392_11520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11392 screenB541500Boundary11520 screenB541500Rows11392_11520 :=
  screenB541500Block11392_11456.append screenB541500Block11456_11520

def screenB541500Rows11264_11520 : List CellEndpoint := screenB541500Rows11264_11392++screenB541500Rows11392_11520
theorem screenB541500Block11264_11520 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11264 screenB541500Boundary11520 screenB541500Rows11264_11520 :=
  screenB541500Block11264_11392.append screenB541500Block11392_11520

def screenB541500Rows11520_11584 : List CellEndpoint := screenB541500Rows11520_11552++screenB541500Rows11552_11584
theorem screenB541500Block11520_11584 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11520 screenB541500Boundary11584 screenB541500Rows11520_11584 :=
  screenB541500Block11520_11552.append screenB541500Block11552_11584

def screenB541500Rows11584_11648 : List CellEndpoint := screenB541500Rows11584_11616++screenB541500Rows11616_11648
theorem screenB541500Block11584_11648 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11584 screenB541500Boundary11648 screenB541500Rows11584_11648 :=
  screenB541500Block11584_11616.append screenB541500Block11616_11648

def screenB541500Rows11520_11648 : List CellEndpoint := screenB541500Rows11520_11584++screenB541500Rows11584_11648
theorem screenB541500Block11520_11648 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11520 screenB541500Boundary11648 screenB541500Rows11520_11648 :=
  screenB541500Block11520_11584.append screenB541500Block11584_11648

def screenB541500Rows11648_11712 : List CellEndpoint := screenB541500Rows11648_11680++screenB541500Rows11680_11712
theorem screenB541500Block11648_11712 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11648 screenB541500Boundary11712 screenB541500Rows11648_11712 :=
  screenB541500Block11648_11680.append screenB541500Block11680_11712

def screenB541500Rows11712_11776 : List CellEndpoint := screenB541500Rows11712_11744++screenB541500Rows11744_11776
theorem screenB541500Block11712_11776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11712 screenB541500Boundary11776 screenB541500Rows11712_11776 :=
  screenB541500Block11712_11744.append screenB541500Block11744_11776

def screenB541500Rows11648_11776 : List CellEndpoint := screenB541500Rows11648_11712++screenB541500Rows11712_11776
theorem screenB541500Block11648_11776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11648 screenB541500Boundary11776 screenB541500Rows11648_11776 :=
  screenB541500Block11648_11712.append screenB541500Block11712_11776

def screenB541500Rows11520_11776 : List CellEndpoint := screenB541500Rows11520_11648++screenB541500Rows11648_11776
theorem screenB541500Block11520_11776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11520 screenB541500Boundary11776 screenB541500Rows11520_11776 :=
  screenB541500Block11520_11648.append screenB541500Block11648_11776

def screenB541500Rows11264_11776 : List CellEndpoint := screenB541500Rows11264_11520++screenB541500Rows11520_11776
theorem screenB541500Block11264_11776 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11264 screenB541500Boundary11776 screenB541500Rows11264_11776 :=
  screenB541500Block11264_11520.append screenB541500Block11520_11776

def screenB541500Rows11776_11840 : List CellEndpoint := screenB541500Rows11776_11808++screenB541500Rows11808_11840
theorem screenB541500Block11776_11840 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11776 screenB541500Boundary11840 screenB541500Rows11776_11840 :=
  screenB541500Block11776_11808.append screenB541500Block11808_11840

def screenB541500Rows11840_11904 : List CellEndpoint := screenB541500Rows11840_11872++screenB541500Rows11872_11904
theorem screenB541500Block11840_11904 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11840 screenB541500Boundary11904 screenB541500Rows11840_11904 :=
  screenB541500Block11840_11872.append screenB541500Block11872_11904

def screenB541500Rows11776_11904 : List CellEndpoint := screenB541500Rows11776_11840++screenB541500Rows11840_11904
theorem screenB541500Block11776_11904 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11776 screenB541500Boundary11904 screenB541500Rows11776_11904 :=
  screenB541500Block11776_11840.append screenB541500Block11840_11904

def screenB541500Rows11904_11968 : List CellEndpoint := screenB541500Rows11904_11936++screenB541500Rows11936_11968
theorem screenB541500Block11904_11968 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11904 screenB541500Boundary11968 screenB541500Rows11904_11968 :=
  screenB541500Block11904_11936.append screenB541500Block11936_11968

def screenB541500Rows11968_12032 : List CellEndpoint := screenB541500Rows11968_12000++screenB541500Rows12000_12032
theorem screenB541500Block11968_12032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11968 screenB541500Boundary12032 screenB541500Rows11968_12032 :=
  screenB541500Block11968_12000.append screenB541500Block12000_12032

def screenB541500Rows11904_12032 : List CellEndpoint := screenB541500Rows11904_11968++screenB541500Rows11968_12032
theorem screenB541500Block11904_12032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11904 screenB541500Boundary12032 screenB541500Rows11904_12032 :=
  screenB541500Block11904_11968.append screenB541500Block11968_12032

def screenB541500Rows11776_12032 : List CellEndpoint := screenB541500Rows11776_11904++screenB541500Rows11904_12032
theorem screenB541500Block11776_12032 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11776 screenB541500Boundary12032 screenB541500Rows11776_12032 :=
  screenB541500Block11776_11904.append screenB541500Block11904_12032

def screenB541500Rows12032_12096 : List CellEndpoint := screenB541500Rows12032_12064++screenB541500Rows12064_12096
theorem screenB541500Block12032_12096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12032 screenB541500Boundary12096 screenB541500Rows12032_12096 :=
  screenB541500Block12032_12064.append screenB541500Block12064_12096

def screenB541500Rows12096_12160 : List CellEndpoint := screenB541500Rows12096_12128++screenB541500Rows12128_12160
theorem screenB541500Block12096_12160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12096 screenB541500Boundary12160 screenB541500Rows12096_12160 :=
  screenB541500Block12096_12128.append screenB541500Block12128_12160

def screenB541500Rows12032_12160 : List CellEndpoint := screenB541500Rows12032_12096++screenB541500Rows12096_12160
theorem screenB541500Block12032_12160 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12032 screenB541500Boundary12160 screenB541500Rows12032_12160 :=
  screenB541500Block12032_12096.append screenB541500Block12096_12160

def screenB541500Rows12160_12224 : List CellEndpoint := screenB541500Rows12160_12192++screenB541500Rows12192_12224
theorem screenB541500Block12160_12224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12160 screenB541500Boundary12224 screenB541500Rows12160_12224 :=
  screenB541500Block12160_12192.append screenB541500Block12192_12224

def screenB541500Rows12224_12288 : List CellEndpoint := screenB541500Rows12224_12256++screenB541500Rows12256_12288
theorem screenB541500Block12224_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12224 screenB541500Boundary12288 screenB541500Rows12224_12288 :=
  screenB541500Block12224_12256.append screenB541500Block12256_12288

def screenB541500Rows12160_12288 : List CellEndpoint := screenB541500Rows12160_12224++screenB541500Rows12224_12288
theorem screenB541500Block12160_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12160 screenB541500Boundary12288 screenB541500Rows12160_12288 :=
  screenB541500Block12160_12224.append screenB541500Block12224_12288

def screenB541500Rows12032_12288 : List CellEndpoint := screenB541500Rows12032_12160++screenB541500Rows12160_12288
theorem screenB541500Block12032_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12032 screenB541500Boundary12288 screenB541500Rows12032_12288 :=
  screenB541500Block12032_12160.append screenB541500Block12160_12288

def screenB541500Rows11776_12288 : List CellEndpoint := screenB541500Rows11776_12032++screenB541500Rows12032_12288
theorem screenB541500Block11776_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11776 screenB541500Boundary12288 screenB541500Rows11776_12288 :=
  screenB541500Block11776_12032.append screenB541500Block12032_12288

def screenB541500Rows11264_12288 : List CellEndpoint := screenB541500Rows11264_11776++screenB541500Rows11776_12288
theorem screenB541500Block11264_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary11264 screenB541500Boundary12288 screenB541500Rows11264_12288 :=
  screenB541500Block11264_11776.append screenB541500Block11776_12288

end V8.RealModel.ScreenGrid
