import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows10752_10784 : List CellEndpoint := [
  ⟨3732390,4002067⟩,
  ⟨3732343,4002023⟩,
  ⟨3732295,4001979⟩,
  ⟨3732248,4001935⟩,
  ⟨3732200,4001891⟩,
  ⟨3732152,4001847⟩,
  ⟨3732105,4001803⟩,
  ⟨3732057,4001759⟩,
  ⟨3732010,4001715⟩,
  ⟨3731962,4001671⟩,
  ⟨3731914,4001627⟩,
  ⟨3731867,4001584⟩,
  ⟨3731819,4001540⟩,
  ⟨3731772,4001496⟩,
  ⟨3731724,4001452⟩,
  ⟨3731676,4001408⟩,
  ⟨3731629,4001364⟩,
  ⟨3731581,4001320⟩,
  ⟨3731534,4001276⟩,
  ⟨3731486,4001232⟩,
  ⟨3731438,4001188⟩,
  ⟨3731391,4001144⟩,
  ⟨3731343,4001100⟩,
  ⟨3731296,4001056⟩,
  ⟨3731248,4001012⟩,
  ⟨3731201,4000968⟩,
  ⟨3731153,4000925⟩,
  ⟨3731106,4000881⟩,
  ⟨3731058,4000837⟩,
  ⟨3731010,4000793⟩,
  ⟨3730963,4000749⟩,
  ⟨3730915,4000705⟩
]

theorem screenA606900Block10752_10784 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10752 screenA606900Boundary10784 screenA606900Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10752 screenA606900Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10784_10816 : List CellEndpoint := [
  ⟨3730868,4000661⟩,
  ⟨3730820,4000617⟩,
  ⟨3730773,4000573⟩,
  ⟨3730725,4000530⟩,
  ⟨3730678,4000486⟩,
  ⟨3730630,4000442⟩,
  ⟨3730583,4000398⟩,
  ⟨3730535,4000354⟩,
  ⟨3730488,4000310⟩,
  ⟨3730440,4000266⟩,
  ⟨3730393,4000223⟩,
  ⟨3730345,4000179⟩,
  ⟨3730298,4000135⟩,
  ⟨3730250,4000091⟩,
  ⟨3730203,4000047⟩,
  ⟨3730155,4000003⟩,
  ⟨3730108,3999960⟩,
  ⟨3730060,3999916⟩,
  ⟨3730013,3999872⟩,
  ⟨3729966,3999828⟩,
  ⟨3729918,3999784⟩,
  ⟨3729871,3999740⟩,
  ⟨3729823,3999697⟩,
  ⟨3729776,3999653⟩,
  ⟨3729728,3999609⟩,
  ⟨3729681,3999565⟩,
  ⟨3729633,3999521⟩,
  ⟨3729586,3999478⟩,
  ⟨3729539,3999434⟩,
  ⟨3729491,3999390⟩,
  ⟨3729444,3999346⟩,
  ⟨3729396,3999303⟩
]

theorem screenA606900Block10784_10816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10784 screenA606900Boundary10816 screenA606900Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10784 screenA606900Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10816_10848 : List CellEndpoint := [
  ⟨3729349,3999259⟩,
  ⟨3729302,3999215⟩,
  ⟨3729254,3999171⟩,
  ⟨3729207,3999127⟩,
  ⟨3729159,3999084⟩,
  ⟨3729112,3999040⟩,
  ⟨3729065,3998996⟩,
  ⟨3729017,3998952⟩,
  ⟨3728970,3998909⟩,
  ⟨3728922,3998865⟩,
  ⟨3728875,3998821⟩,
  ⟨3728828,3998778⟩,
  ⟨3728780,3998734⟩,
  ⟨3728733,3998690⟩,
  ⟨3728685,3998646⟩,
  ⟨3728638,3998603⟩,
  ⟨3728591,3998559⟩,
  ⟨3728543,3998515⟩,
  ⟨3728496,3998472⟩,
  ⟨3728449,3998428⟩,
  ⟨3728401,3998384⟩,
  ⟨3728354,3998340⟩,
  ⟨3728307,3998297⟩,
  ⟨3728259,3998253⟩,
  ⟨3728212,3998209⟩,
  ⟨3728165,3998166⟩,
  ⟨3728117,3998122⟩,
  ⟨3728070,3998078⟩,
  ⟨3728023,3998035⟩,
  ⟨3727976,3997991⟩,
  ⟨3727928,3997947⟩,
  ⟨3727881,3997904⟩
]

theorem screenA606900Block10816_10848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10816 screenA606900Boundary10848 screenA606900Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10816 screenA606900Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10848_10880 : List CellEndpoint := [
  ⟨3727834,3997860⟩,
  ⟨3727786,3997816⟩,
  ⟨3727739,3997773⟩,
  ⟨3727692,3997729⟩,
  ⟨3727644,3997685⟩,
  ⟨3727597,3997642⟩,
  ⟨3727550,3997598⟩,
  ⟨3727503,3997555⟩,
  ⟨3727455,3997511⟩,
  ⟨3727408,3997467⟩,
  ⟨3727361,3997424⟩,
  ⟨3727314,3997380⟩,
  ⟨3727266,3997337⟩,
  ⟨3727219,3997293⟩,
  ⟨3727172,3997249⟩,
  ⟨3727125,3997206⟩,
  ⟨3727077,3997162⟩,
  ⟨3727030,3997119⟩,
  ⟨3726983,3997075⟩,
  ⟨3726936,3997031⟩,
  ⟨3726888,3996988⟩,
  ⟨3726841,3996944⟩,
  ⟨3726794,3996901⟩,
  ⟨3726747,3996857⟩,
  ⟨3726700,3996813⟩,
  ⟨3726652,3996770⟩,
  ⟨3726605,3996726⟩,
  ⟨3726558,3996683⟩,
  ⟨3726511,3996639⟩,
  ⟨3726464,3996596⟩,
  ⟨3726416,3996552⟩,
  ⟨3726369,3996509⟩
]

theorem screenA606900Block10848_10880 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10848 screenA606900Boundary10880 screenA606900Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10848 screenA606900Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10880_10912 : List CellEndpoint := [
  ⟨3726322,3996465⟩,
  ⟨3726275,3996422⟩,
  ⟨3726228,3996378⟩,
  ⟨3726181,3996334⟩,
  ⟨3726133,3996291⟩,
  ⟨3726086,3996247⟩,
  ⟨3726039,3996204⟩,
  ⟨3725992,3996160⟩,
  ⟨3725945,3996117⟩,
  ⟨3725898,3996073⟩,
  ⟨3725850,3996030⟩,
  ⟨3725803,3995986⟩,
  ⟨3725756,3995943⟩,
  ⟨3725709,3995899⟩,
  ⟨3725662,3995856⟩,
  ⟨3725615,3995812⟩,
  ⟨3725568,3995769⟩,
  ⟨3725520,3995725⟩,
  ⟨3725473,3995682⟩,
  ⟨3725426,3995638⟩,
  ⟨3725379,3995595⟩,
  ⟨3725332,3995552⟩,
  ⟨3725285,3995508⟩,
  ⟨3725238,3995465⟩,
  ⟨3725191,3995421⟩,
  ⟨3725144,3995378⟩,
  ⟨3725097,3995334⟩,
  ⟨3725049,3995291⟩,
  ⟨3725002,3995247⟩,
  ⟨3724955,3995204⟩,
  ⟨3724908,3995161⟩,
  ⟨3724861,3995117⟩
]

theorem screenA606900Block10880_10912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10880 screenA606900Boundary10912 screenA606900Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10880 screenA606900Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10912_10944 : List CellEndpoint := [
  ⟨3724814,3995074⟩,
  ⟨3724767,3995030⟩,
  ⟨3724720,3994987⟩,
  ⟨3724673,3994943⟩,
  ⟨3724626,3994900⟩,
  ⟨3724579,3994857⟩,
  ⟨3724532,3994813⟩,
  ⟨3724485,3994770⟩,
  ⟨3724438,3994726⟩,
  ⟨3724391,3994683⟩,
  ⟨3724344,3994640⟩,
  ⟨3724296,3994596⟩,
  ⟨3724249,3994553⟩,
  ⟨3724202,3994509⟩,
  ⟨3724155,3994466⟩,
  ⟨3724108,3994423⟩,
  ⟨3724061,3994379⟩,
  ⟨3724014,3994336⟩,
  ⟨3723967,3994293⟩,
  ⟨3723920,3994249⟩,
  ⟨3723873,3994206⟩,
  ⟨3723826,3994163⟩,
  ⟨3723779,3994119⟩,
  ⟨3723732,3994076⟩,
  ⟨3723685,3994033⟩,
  ⟨3723638,3993989⟩,
  ⟨3723591,3993946⟩,
  ⟨3723544,3993903⟩,
  ⟨3723497,3993859⟩,
  ⟨3723451,3993816⟩,
  ⟨3723404,3993773⟩,
  ⟨3723357,3993729⟩
]

theorem screenA606900Block10912_10944 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10912 screenA606900Boundary10944 screenA606900Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10912 screenA606900Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10944_10976 : List CellEndpoint := [
  ⟨3723310,3993686⟩,
  ⟨3723263,3993643⟩,
  ⟨3723216,3993599⟩,
  ⟨3723169,3993556⟩,
  ⟨3723122,3993513⟩,
  ⟨3723075,3993469⟩,
  ⟨3723028,3993426⟩,
  ⟨3722981,3993383⟩,
  ⟨3722934,3993340⟩,
  ⟨3722887,3993296⟩,
  ⟨3722840,3993253⟩,
  ⟨3722793,3993210⟩,
  ⟨3722746,3993167⟩,
  ⟨3722699,3993123⟩,
  ⟨3722653,3993080⟩,
  ⟨3722606,3993037⟩,
  ⟨3722559,3992993⟩,
  ⟨3722512,3992950⟩,
  ⟨3722465,3992907⟩,
  ⟨3722418,3992864⟩,
  ⟨3722371,3992820⟩,
  ⟨3722324,3992777⟩,
  ⟨3722277,3992734⟩,
  ⟨3722230,3992691⟩,
  ⟨3722184,3992648⟩,
  ⟨3722137,3992604⟩,
  ⟨3722090,3992561⟩,
  ⟨3722043,3992518⟩,
  ⟨3721996,3992475⟩,
  ⟨3721949,3992431⟩,
  ⟨3721902,3992388⟩,
  ⟨3721856,3992345⟩
]

theorem screenA606900Block10944_10976 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10944 screenA606900Boundary10976 screenA606900Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10944 screenA606900Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10976_11008 : List CellEndpoint := [
  ⟨3721809,3992302⟩,
  ⟨3721762,3992259⟩,
  ⟨3721715,3992215⟩,
  ⟨3721668,3992172⟩,
  ⟨3721621,3992129⟩,
  ⟨3721575,3992086⟩,
  ⟨3721528,3992043⟩,
  ⟨3721481,3992000⟩,
  ⟨3721434,3991956⟩,
  ⟨3721387,3991913⟩,
  ⟨3721340,3991870⟩,
  ⟨3721294,3991827⟩,
  ⟨3721247,3991784⟩,
  ⟨3721200,3991741⟩,
  ⟨3721153,3991697⟩,
  ⟨3721106,3991654⟩,
  ⟨3721060,3991611⟩,
  ⟨3721013,3991568⟩,
  ⟨3720966,3991525⟩,
  ⟨3720919,3991482⟩,
  ⟨3720872,3991439⟩,
  ⟨3720826,3991396⟩,
  ⟨3720779,3991352⟩,
  ⟨3720732,3991309⟩,
  ⟨3720685,3991266⟩,
  ⟨3720639,3991223⟩,
  ⟨3720592,3991180⟩,
  ⟨3720545,3991137⟩,
  ⟨3720498,3991094⟩,
  ⟨3720452,3991051⟩,
  ⟨3720405,3991008⟩,
  ⟨3720358,3990964⟩
]

theorem screenA606900Block10976_11008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10976 screenA606900Boundary11008 screenA606900Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10976 screenA606900Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11008_11040 : List CellEndpoint := [
  ⟨3720311,3990921⟩,
  ⟨3720265,3990878⟩,
  ⟨3720218,3990835⟩,
  ⟨3720171,3990792⟩,
  ⟨3720124,3990749⟩,
  ⟨3720078,3990706⟩,
  ⟨3720031,3990663⟩,
  ⟨3719984,3990620⟩,
  ⟨3719938,3990577⟩,
  ⟨3719891,3990534⟩,
  ⟨3719844,3990491⟩,
  ⟨3719797,3990448⟩,
  ⟨3719751,3990405⟩,
  ⟨3719704,3990362⟩,
  ⟨3719657,3990319⟩,
  ⟨3719611,3990275⟩,
  ⟨3719564,3990232⟩,
  ⟨3719517,3990189⟩,
  ⟨3719471,3990146⟩,
  ⟨3719424,3990103⟩,
  ⟨3719377,3990060⟩,
  ⟨3719331,3990017⟩,
  ⟨3719284,3989974⟩,
  ⟨3719237,3989931⟩,
  ⟨3719191,3989888⟩,
  ⟨3719144,3989845⟩,
  ⟨3719097,3989802⟩,
  ⟨3719051,3989759⟩,
  ⟨3719004,3989716⟩,
  ⟨3718957,3989673⟩,
  ⟨3718911,3989630⟩,
  ⟨3718864,3989587⟩
]

theorem screenA606900Block11008_11040 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11008 screenA606900Boundary11040 screenA606900Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11008 screenA606900Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11040_11072 : List CellEndpoint := [
  ⟨3718818,3989544⟩,
  ⟨3718771,3989501⟩,
  ⟨3718724,3989459⟩,
  ⟨3718678,3989416⟩,
  ⟨3718631,3989373⟩,
  ⟨3718584,3989330⟩,
  ⟨3718538,3989287⟩,
  ⟨3718491,3989244⟩,
  ⟨3718445,3989201⟩,
  ⟨3718398,3989158⟩,
  ⟨3718351,3989115⟩,
  ⟨3718305,3989072⟩,
  ⟨3718258,3989029⟩,
  ⟨3718212,3988986⟩,
  ⟨3718165,3988943⟩,
  ⟨3718119,3988900⟩,
  ⟨3718072,3988857⟩,
  ⟨3718025,3988814⟩,
  ⟨3717979,3988771⟩,
  ⟨3717932,3988729⟩,
  ⟨3717886,3988686⟩,
  ⟨3717839,3988643⟩,
  ⟨3717793,3988600⟩,
  ⟨3717746,3988557⟩,
  ⟨3717700,3988514⟩,
  ⟨3717653,3988471⟩,
  ⟨3717606,3988428⟩,
  ⟨3717560,3988385⟩,
  ⟨3717513,3988343⟩,
  ⟨3717467,3988300⟩,
  ⟨3717420,3988257⟩,
  ⟨3717374,3988214⟩
]

theorem screenA606900Block11040_11072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11040 screenA606900Boundary11072 screenA606900Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11040 screenA606900Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11072_11104 : List CellEndpoint := [
  ⟨3717327,3988171⟩,
  ⟨3717281,3988128⟩,
  ⟨3717234,3988085⟩,
  ⟨3717188,3988043⟩,
  ⟨3717141,3988000⟩,
  ⟨3717095,3987957⟩,
  ⟨3717048,3987914⟩,
  ⟨3717002,3987871⟩,
  ⟨3716955,3987828⟩,
  ⟨3716909,3987785⟩,
  ⟨3716862,3987743⟩,
  ⟨3716816,3987700⟩,
  ⟨3716769,3987657⟩,
  ⟨3716723,3987614⟩,
  ⟨3716676,3987571⟩,
  ⟨3716630,3987529⟩,
  ⟨3716583,3987486⟩,
  ⟨3716537,3987443⟩,
  ⟨3716491,3987400⟩,
  ⟨3716444,3987357⟩,
  ⟨3716398,3987315⟩,
  ⟨3716351,3987272⟩,
  ⟨3716305,3987229⟩,
  ⟨3716258,3987186⟩,
  ⟨3716212,3987143⟩,
  ⟨3716165,3987101⟩,
  ⟨3716119,3987058⟩,
  ⟨3716073,3987015⟩,
  ⟨3716026,3986972⟩,
  ⟨3715980,3986930⟩,
  ⟨3715933,3986887⟩,
  ⟨3715887,3986844⟩
]

theorem screenA606900Block11072_11104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11072 screenA606900Boundary11104 screenA606900Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11072 screenA606900Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11104_11136 : List CellEndpoint := [
  ⟨3715840,3986801⟩,
  ⟨3715794,3986759⟩,
  ⟨3715748,3986716⟩,
  ⟨3715701,3986673⟩,
  ⟨3715655,3986630⟩,
  ⟨3715608,3986588⟩,
  ⟨3715562,3986545⟩,
  ⟨3715516,3986502⟩,
  ⟨3715469,3986459⟩,
  ⟨3715423,3986417⟩,
  ⟨3715376,3986374⟩,
  ⟨3715330,3986331⟩,
  ⟨3715284,3986288⟩,
  ⟨3715237,3986246⟩,
  ⟨3715191,3986203⟩,
  ⟨3715145,3986160⟩,
  ⟨3715098,3986118⟩,
  ⟨3715052,3986075⟩,
  ⟨3715006,3986032⟩,
  ⟨3714959,3985990⟩,
  ⟨3714913,3985947⟩,
  ⟨3714867,3985904⟩,
  ⟨3714820,3985862⟩,
  ⟨3714774,3985819⟩,
  ⟨3714728,3985776⟩,
  ⟨3714681,3985734⟩,
  ⟨3714635,3985691⟩,
  ⟨3714589,3985648⟩,
  ⟨3714542,3985606⟩,
  ⟨3714496,3985563⟩,
  ⟨3714450,3985520⟩,
  ⟨3714403,3985478⟩
]

theorem screenA606900Block11104_11136 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11104 screenA606900Boundary11136 screenA606900Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11104 screenA606900Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11136_11168 : List CellEndpoint := [
  ⟨3714357,3985435⟩,
  ⟨3714311,3985392⟩,
  ⟨3714264,3985350⟩,
  ⟨3714218,3985307⟩,
  ⟨3714172,3985264⟩,
  ⟨3714126,3985222⟩,
  ⟨3714079,3985179⟩,
  ⟨3714033,3985137⟩,
  ⟨3713987,3985094⟩,
  ⟨3713940,3985051⟩,
  ⟨3713894,3985009⟩,
  ⟨3713848,3984966⟩,
  ⟨3713802,3984923⟩,
  ⟨3713755,3984881⟩,
  ⟨3713709,3984838⟩,
  ⟨3713663,3984796⟩,
  ⟨3713617,3984753⟩,
  ⟨3713570,3984711⟩,
  ⟨3713524,3984668⟩,
  ⟨3713478,3984625⟩,
  ⟨3713432,3984583⟩,
  ⟨3713385,3984540⟩,
  ⟨3713339,3984498⟩,
  ⟨3713293,3984455⟩,
  ⟨3713247,3984413⟩,
  ⟨3713201,3984370⟩,
  ⟨3713154,3984327⟩,
  ⟨3713108,3984285⟩,
  ⟨3713062,3984242⟩,
  ⟨3713016,3984200⟩,
  ⟨3712969,3984157⟩,
  ⟨3712923,3984115⟩
]

theorem screenA606900Block11136_11168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11136 screenA606900Boundary11168 screenA606900Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11136 screenA606900Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11168_11200 : List CellEndpoint := [
  ⟨3712877,3984072⟩,
  ⟨3712831,3984030⟩,
  ⟨3712785,3983987⟩,
  ⟨3712739,3983945⟩,
  ⟨3712692,3983902⟩,
  ⟨3712646,3983860⟩,
  ⟨3712600,3983817⟩,
  ⟨3712554,3983774⟩,
  ⟨3712508,3983732⟩,
  ⟨3712462,3983689⟩,
  ⟨3712415,3983647⟩,
  ⟨3712369,3983604⟩,
  ⟨3712323,3983562⟩,
  ⟨3712277,3983519⟩,
  ⟨3712231,3983477⟩,
  ⟨3712185,3983435⟩,
  ⟨3712138,3983392⟩,
  ⟨3712092,3983350⟩,
  ⟨3712046,3983307⟩,
  ⟨3712000,3983265⟩,
  ⟨3711954,3983222⟩,
  ⟨3711908,3983180⟩,
  ⟨3711862,3983137⟩,
  ⟨3711816,3983095⟩,
  ⟨3711770,3983052⟩,
  ⟨3711723,3983010⟩,
  ⟨3711677,3982967⟩,
  ⟨3711631,3982925⟩,
  ⟨3711585,3982883⟩,
  ⟨3711539,3982840⟩,
  ⟨3711493,3982798⟩,
  ⟨3711447,3982755⟩
]

theorem screenA606900Block11168_11200 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11168 screenA606900Boundary11200 screenA606900Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11168 screenA606900Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11200_11232 : List CellEndpoint := [
  ⟨3711401,3982713⟩,
  ⟨3711355,3982670⟩,
  ⟨3711309,3982628⟩,
  ⟨3711263,3982586⟩,
  ⟨3711216,3982543⟩,
  ⟨3711170,3982501⟩,
  ⟨3711124,3982458⟩,
  ⟨3711078,3982416⟩,
  ⟨3711032,3982374⟩,
  ⟨3710986,3982331⟩,
  ⟨3710940,3982289⟩,
  ⟨3710894,3982246⟩,
  ⟨3710848,3982204⟩,
  ⟨3710802,3982162⟩,
  ⟨3710756,3982119⟩,
  ⟨3710710,3982077⟩,
  ⟨3710664,3982034⟩,
  ⟨3710618,3981992⟩,
  ⟨3710572,3981950⟩,
  ⟨3710526,3981907⟩,
  ⟨3710480,3981865⟩,
  ⟨3710434,3981823⟩,
  ⟨3710388,3981780⟩,
  ⟨3710342,3981738⟩,
  ⟨3710296,3981696⟩,
  ⟨3710250,3981653⟩,
  ⟨3710204,3981611⟩,
  ⟨3710158,3981569⟩,
  ⟨3710112,3981526⟩,
  ⟨3710066,3981484⟩,
  ⟨3710020,3981442⟩,
  ⟨3709974,3981399⟩
]

theorem screenA606900Block11200_11232 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11200 screenA606900Boundary11232 screenA606900Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11200 screenA606900Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11232_11264 : List CellEndpoint := [
  ⟨3709928,3981357⟩,
  ⟨3709882,3981315⟩,
  ⟨3709836,3981272⟩,
  ⟨3709790,3981230⟩,
  ⟨3709744,3981188⟩,
  ⟨3709698,3981145⟩,
  ⟨3709652,3981103⟩,
  ⟨3709606,3981061⟩,
  ⟨3709560,3981019⟩,
  ⟨3709514,3980976⟩,
  ⟨3709468,3980934⟩,
  ⟨3709422,3980892⟩,
  ⟨3709376,3980849⟩,
  ⟨3709330,3980807⟩,
  ⟨3709284,3980765⟩,
  ⟨3709238,3980723⟩,
  ⟨3709192,3980680⟩,
  ⟨3709146,3980638⟩,
  ⟨3709100,3980596⟩,
  ⟨3709054,3980554⟩,
  ⟨3709009,3980511⟩,
  ⟨3708963,3980469⟩,
  ⟨3708917,3980427⟩,
  ⟨3708871,3980385⟩,
  ⟨3708825,3980342⟩,
  ⟨3708779,3980300⟩,
  ⟨3708733,3980258⟩,
  ⟨3708687,3980216⟩,
  ⟨3708641,3980173⟩,
  ⟨3708595,3980131⟩,
  ⟨3708550,3980089⟩,
  ⟨3708504,3980047⟩
]

theorem screenA606900Block11232_11264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11232 screenA606900Boundary11264 screenA606900Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11232 screenA606900Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10752_10816 : List CellEndpoint := screenA606900Rows10752_10784++screenA606900Rows10784_10816
theorem screenA606900Block10752_10816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10752 screenA606900Boundary10816 screenA606900Rows10752_10816 :=
  screenA606900Block10752_10784.append screenA606900Block10784_10816

def screenA606900Rows10816_10880 : List CellEndpoint := screenA606900Rows10816_10848++screenA606900Rows10848_10880
theorem screenA606900Block10816_10880 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10816 screenA606900Boundary10880 screenA606900Rows10816_10880 :=
  screenA606900Block10816_10848.append screenA606900Block10848_10880

def screenA606900Rows10752_10880 : List CellEndpoint := screenA606900Rows10752_10816++screenA606900Rows10816_10880
theorem screenA606900Block10752_10880 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10752 screenA606900Boundary10880 screenA606900Rows10752_10880 :=
  screenA606900Block10752_10816.append screenA606900Block10816_10880

def screenA606900Rows10880_10944 : List CellEndpoint := screenA606900Rows10880_10912++screenA606900Rows10912_10944
theorem screenA606900Block10880_10944 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10880 screenA606900Boundary10944 screenA606900Rows10880_10944 :=
  screenA606900Block10880_10912.append screenA606900Block10912_10944

def screenA606900Rows10944_11008 : List CellEndpoint := screenA606900Rows10944_10976++screenA606900Rows10976_11008
theorem screenA606900Block10944_11008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10944 screenA606900Boundary11008 screenA606900Rows10944_11008 :=
  screenA606900Block10944_10976.append screenA606900Block10976_11008

def screenA606900Rows10880_11008 : List CellEndpoint := screenA606900Rows10880_10944++screenA606900Rows10944_11008
theorem screenA606900Block10880_11008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10880 screenA606900Boundary11008 screenA606900Rows10880_11008 :=
  screenA606900Block10880_10944.append screenA606900Block10944_11008

def screenA606900Rows10752_11008 : List CellEndpoint := screenA606900Rows10752_10880++screenA606900Rows10880_11008
theorem screenA606900Block10752_11008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10752 screenA606900Boundary11008 screenA606900Rows10752_11008 :=
  screenA606900Block10752_10880.append screenA606900Block10880_11008

def screenA606900Rows11008_11072 : List CellEndpoint := screenA606900Rows11008_11040++screenA606900Rows11040_11072
theorem screenA606900Block11008_11072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11008 screenA606900Boundary11072 screenA606900Rows11008_11072 :=
  screenA606900Block11008_11040.append screenA606900Block11040_11072

def screenA606900Rows11072_11136 : List CellEndpoint := screenA606900Rows11072_11104++screenA606900Rows11104_11136
theorem screenA606900Block11072_11136 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11072 screenA606900Boundary11136 screenA606900Rows11072_11136 :=
  screenA606900Block11072_11104.append screenA606900Block11104_11136

def screenA606900Rows11008_11136 : List CellEndpoint := screenA606900Rows11008_11072++screenA606900Rows11072_11136
theorem screenA606900Block11008_11136 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11008 screenA606900Boundary11136 screenA606900Rows11008_11136 :=
  screenA606900Block11008_11072.append screenA606900Block11072_11136

def screenA606900Rows11136_11200 : List CellEndpoint := screenA606900Rows11136_11168++screenA606900Rows11168_11200
theorem screenA606900Block11136_11200 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11136 screenA606900Boundary11200 screenA606900Rows11136_11200 :=
  screenA606900Block11136_11168.append screenA606900Block11168_11200

def screenA606900Rows11200_11264 : List CellEndpoint := screenA606900Rows11200_11232++screenA606900Rows11232_11264
theorem screenA606900Block11200_11264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11200 screenA606900Boundary11264 screenA606900Rows11200_11264 :=
  screenA606900Block11200_11232.append screenA606900Block11232_11264

def screenA606900Rows11136_11264 : List CellEndpoint := screenA606900Rows11136_11200++screenA606900Rows11200_11264
theorem screenA606900Block11136_11264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11136 screenA606900Boundary11264 screenA606900Rows11136_11264 :=
  screenA606900Block11136_11200.append screenA606900Block11200_11264

def screenA606900Rows11008_11264 : List CellEndpoint := screenA606900Rows11008_11136++screenA606900Rows11136_11264
theorem screenA606900Block11008_11264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11008 screenA606900Boundary11264 screenA606900Rows11008_11264 :=
  screenA606900Block11008_11136.append screenA606900Block11136_11264

def screenA606900Rows10752_11264 : List CellEndpoint := screenA606900Rows10752_11008++screenA606900Rows11008_11264
theorem screenA606900Block10752_11264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10752 screenA606900Boundary11264 screenA606900Rows10752_11264 :=
  screenA606900Block10752_11008.append screenA606900Block11008_11264

end V8.RealModel.ScreenGrid
