import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows10752_10784 : List CellEndpoint := [
  ⟨3670696,3944344⟩,
  ⟨3670647,3944299⟩,
  ⟨3670599,3944255⟩,
  ⟨3670550,3944210⟩,
  ⟨3670502,3944165⟩,
  ⟨3670454,3944121⟩,
  ⟨3670405,3944076⟩,
  ⟨3670357,3944032⟩,
  ⟨3670308,3943987⟩,
  ⟨3670260,3943943⟩,
  ⟨3670212,3943898⟩,
  ⟨3670163,3943854⟩,
  ⟨3670115,3943809⟩,
  ⟨3670067,3943764⟩,
  ⟨3670018,3943720⟩,
  ⟨3669970,3943675⟩,
  ⟨3669921,3943631⟩,
  ⟨3669873,3943586⟩,
  ⟨3669825,3943542⟩,
  ⟨3669776,3943497⟩,
  ⟨3669728,3943453⟩,
  ⟨3669680,3943408⟩,
  ⟨3669631,3943364⟩,
  ⟨3669583,3943319⟩,
  ⟨3669535,3943275⟩,
  ⟨3669486,3943230⟩,
  ⟨3669438,3943186⟩,
  ⟨3669390,3943141⟩,
  ⟨3669341,3943097⟩,
  ⟨3669293,3943052⟩,
  ⟨3669245,3943008⟩,
  ⟨3669196,3942963⟩
]

theorem screenA482200Block10752_10784 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10752 screenA482200Boundary10784 screenA482200Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10752 screenA482200Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10784_10816 : List CellEndpoint := [
  ⟨3669148,3942919⟩,
  ⟨3669100,3942875⟩,
  ⟨3669051,3942830⟩,
  ⟨3669003,3942786⟩,
  ⟨3668955,3942741⟩,
  ⟨3668906,3942697⟩,
  ⟨3668858,3942652⟩,
  ⟨3668810,3942608⟩,
  ⟨3668762,3942563⟩,
  ⟨3668713,3942519⟩,
  ⟨3668665,3942475⟩,
  ⟨3668617,3942430⟩,
  ⟨3668569,3942386⟩,
  ⟨3668520,3942341⟩,
  ⟨3668472,3942297⟩,
  ⟨3668424,3942252⟩,
  ⟨3668376,3942208⟩,
  ⟨3668327,3942164⟩,
  ⟨3668279,3942119⟩,
  ⟨3668231,3942075⟩,
  ⟨3668183,3942031⟩,
  ⟨3668134,3941986⟩,
  ⟨3668086,3941942⟩,
  ⟨3668038,3941897⟩,
  ⟨3667990,3941853⟩,
  ⟨3667941,3941809⟩,
  ⟨3667893,3941764⟩,
  ⟨3667845,3941720⟩,
  ⟨3667797,3941676⟩,
  ⟨3667749,3941631⟩,
  ⟨3667700,3941587⟩,
  ⟨3667652,3941542⟩
]

theorem screenA482200Block10784_10816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10784 screenA482200Boundary10816 screenA482200Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10784 screenA482200Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10816_10848 : List CellEndpoint := [
  ⟨3667604,3941498⟩,
  ⟨3667556,3941454⟩,
  ⟨3667508,3941409⟩,
  ⟨3667459,3941365⟩,
  ⟨3667411,3941321⟩,
  ⟨3667363,3941276⟩,
  ⟨3667315,3941232⟩,
  ⟨3667267,3941188⟩,
  ⟨3667219,3941143⟩,
  ⟨3667170,3941099⟩,
  ⟨3667122,3941055⟩,
  ⟨3667074,3941011⟩,
  ⟨3667026,3940966⟩,
  ⟨3666978,3940922⟩,
  ⟨3666930,3940878⟩,
  ⟨3666882,3940833⟩,
  ⟨3666833,3940789⟩,
  ⟨3666785,3940745⟩,
  ⟨3666737,3940700⟩,
  ⟨3666689,3940656⟩,
  ⟨3666641,3940612⟩,
  ⟨3666593,3940568⟩,
  ⟨3666545,3940523⟩,
  ⟨3666496,3940479⟩,
  ⟨3666448,3940435⟩,
  ⟨3666400,3940391⟩,
  ⟨3666352,3940346⟩,
  ⟨3666304,3940302⟩,
  ⟨3666256,3940258⟩,
  ⟨3666208,3940214⟩,
  ⟨3666160,3940169⟩,
  ⟨3666112,3940125⟩
]

theorem screenA482200Block10816_10848 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10816 screenA482200Boundary10848 screenA482200Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10816 screenA482200Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10848_10880 : List CellEndpoint := [
  ⟨3666064,3940081⟩,
  ⟨3666016,3940037⟩,
  ⟨3665967,3939992⟩,
  ⟨3665919,3939948⟩,
  ⟨3665871,3939904⟩,
  ⟨3665823,3939860⟩,
  ⟨3665775,3939816⟩,
  ⟨3665727,3939771⟩,
  ⟨3665679,3939727⟩,
  ⟨3665631,3939683⟩,
  ⟨3665583,3939639⟩,
  ⟨3665535,3939595⟩,
  ⟨3665487,3939550⟩,
  ⟨3665439,3939506⟩,
  ⟨3665391,3939462⟩,
  ⟨3665343,3939418⟩,
  ⟨3665295,3939374⟩,
  ⟨3665247,3939330⟩,
  ⟨3665199,3939285⟩,
  ⟨3665151,3939241⟩,
  ⟨3665103,3939197⟩,
  ⟨3665055,3939153⟩,
  ⟨3665007,3939109⟩,
  ⟨3664959,3939065⟩,
  ⟨3664911,3939021⟩,
  ⟨3664863,3938976⟩,
  ⟨3664815,3938932⟩,
  ⟨3664767,3938888⟩,
  ⟨3664719,3938844⟩,
  ⟨3664671,3938800⟩,
  ⟨3664623,3938756⟩,
  ⟨3664575,3938712⟩
]

theorem screenA482200Block10848_10880 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10848 screenA482200Boundary10880 screenA482200Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10848 screenA482200Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10880_10912 : List CellEndpoint := [
  ⟨3664527,3938667⟩,
  ⟨3664479,3938623⟩,
  ⟨3664431,3938579⟩,
  ⟨3664383,3938535⟩,
  ⟨3664335,3938491⟩,
  ⟨3664287,3938447⟩,
  ⟨3664239,3938403⟩,
  ⟨3664191,3938359⟩,
  ⟨3664143,3938315⟩,
  ⟨3664095,3938271⟩,
  ⟨3664047,3938227⟩,
  ⟨3663999,3938182⟩,
  ⟨3663951,3938138⟩,
  ⟨3663904,3938094⟩,
  ⟨3663856,3938050⟩,
  ⟨3663808,3938006⟩,
  ⟨3663760,3937962⟩,
  ⟨3663712,3937918⟩,
  ⟨3663664,3937874⟩,
  ⟨3663616,3937830⟩,
  ⟨3663568,3937786⟩,
  ⟨3663520,3937742⟩,
  ⟨3663472,3937698⟩,
  ⟨3663425,3937654⟩,
  ⟨3663377,3937610⟩,
  ⟨3663329,3937566⟩,
  ⟨3663281,3937522⟩,
  ⟨3663233,3937478⟩,
  ⟨3663185,3937434⟩,
  ⟨3663137,3937390⟩,
  ⟨3663089,3937346⟩,
  ⟨3663042,3937302⟩
]

theorem screenA482200Block10880_10912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10880 screenA482200Boundary10912 screenA482200Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10880 screenA482200Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10912_10944 : List CellEndpoint := [
  ⟨3662994,3937258⟩,
  ⟨3662946,3937214⟩,
  ⟨3662898,3937170⟩,
  ⟨3662850,3937126⟩,
  ⟨3662802,3937082⟩,
  ⟨3662754,3937038⟩,
  ⟨3662707,3936994⟩,
  ⟨3662659,3936950⟩,
  ⟨3662611,3936906⟩,
  ⟨3662563,3936862⟩,
  ⟨3662515,3936818⟩,
  ⟨3662468,3936774⟩,
  ⟨3662420,3936730⟩,
  ⟨3662372,3936686⟩,
  ⟨3662324,3936642⟩,
  ⟨3662276,3936598⟩,
  ⟨3662229,3936554⟩,
  ⟨3662181,3936510⟩,
  ⟨3662133,3936466⟩,
  ⟨3662085,3936422⟩,
  ⟨3662037,3936379⟩,
  ⟨3661990,3936335⟩,
  ⟨3661942,3936291⟩,
  ⟨3661894,3936247⟩,
  ⟨3661846,3936203⟩,
  ⟨3661799,3936159⟩,
  ⟨3661751,3936115⟩,
  ⟨3661703,3936071⟩,
  ⟨3661655,3936027⟩,
  ⟨3661608,3935983⟩,
  ⟨3661560,3935939⟩,
  ⟨3661512,3935896⟩
]

theorem screenA482200Block10912_10944 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10912 screenA482200Boundary10944 screenA482200Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10912 screenA482200Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10944_10976 : List CellEndpoint := [
  ⟨3661464,3935852⟩,
  ⟨3661417,3935808⟩,
  ⟨3661369,3935764⟩,
  ⟨3661321,3935720⟩,
  ⟨3661273,3935676⟩,
  ⟨3661226,3935632⟩,
  ⟨3661178,3935588⟩,
  ⟨3661130,3935545⟩,
  ⟨3661083,3935501⟩,
  ⟨3661035,3935457⟩,
  ⟨3660987,3935413⟩,
  ⟨3660939,3935369⟩,
  ⟨3660892,3935325⟩,
  ⟨3660844,3935281⟩,
  ⟨3660796,3935238⟩,
  ⟨3660749,3935194⟩,
  ⟨3660701,3935150⟩,
  ⟨3660653,3935106⟩,
  ⟨3660606,3935062⟩,
  ⟨3660558,3935019⟩,
  ⟨3660510,3934975⟩,
  ⟨3660463,3934931⟩,
  ⟨3660415,3934887⟩,
  ⟨3660367,3934843⟩,
  ⟨3660320,3934800⟩,
  ⟨3660272,3934756⟩,
  ⟨3660224,3934712⟩,
  ⟨3660177,3934668⟩,
  ⟨3660129,3934624⟩,
  ⟨3660081,3934581⟩,
  ⟨3660034,3934537⟩,
  ⟨3659986,3934493⟩
]

theorem screenA482200Block10944_10976 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10944 screenA482200Boundary10976 screenA482200Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10944 screenA482200Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10976_11008 : List CellEndpoint := [
  ⟨3659938,3934449⟩,
  ⟨3659891,3934405⟩,
  ⟨3659843,3934362⟩,
  ⟨3659795,3934318⟩,
  ⟨3659748,3934274⟩,
  ⟨3659700,3934230⟩,
  ⟨3659653,3934187⟩,
  ⟨3659605,3934143⟩,
  ⟨3659557,3934099⟩,
  ⟨3659510,3934055⟩,
  ⟨3659462,3934012⟩,
  ⟨3659415,3933968⟩,
  ⟨3659367,3933924⟩,
  ⟨3659319,3933881⟩,
  ⟨3659272,3933837⟩,
  ⟨3659224,3933793⟩,
  ⟨3659177,3933749⟩,
  ⟨3659129,3933706⟩,
  ⟨3659082,3933662⟩,
  ⟨3659034,3933618⟩,
  ⟨3658986,3933575⟩,
  ⟨3658939,3933531⟩,
  ⟨3658891,3933487⟩,
  ⟨3658844,3933444⟩,
  ⟨3658796,3933400⟩,
  ⟨3658749,3933356⟩,
  ⟨3658701,3933312⟩,
  ⟨3658654,3933269⟩,
  ⟨3658606,3933225⟩,
  ⟨3658559,3933181⟩,
  ⟨3658511,3933138⟩,
  ⟨3658463,3933094⟩
]

theorem screenA482200Block10976_11008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10976 screenA482200Boundary11008 screenA482200Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 10976 screenA482200Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11008_11040 : List CellEndpoint := [
  ⟨3658416,3933050⟩,
  ⟨3658368,3933007⟩,
  ⟨3658321,3932963⟩,
  ⟨3658273,3932920⟩,
  ⟨3658226,3932876⟩,
  ⟨3658178,3932832⟩,
  ⟨3658131,3932789⟩,
  ⟨3658083,3932745⟩,
  ⟨3658036,3932701⟩,
  ⟨3657988,3932658⟩,
  ⟨3657941,3932614⟩,
  ⟨3657893,3932570⟩,
  ⟨3657846,3932527⟩,
  ⟨3657799,3932483⟩,
  ⟨3657751,3932440⟩,
  ⟨3657704,3932396⟩,
  ⟨3657656,3932352⟩,
  ⟨3657609,3932309⟩,
  ⟨3657561,3932265⟩,
  ⟨3657514,3932222⟩,
  ⟨3657466,3932178⟩,
  ⟨3657419,3932134⟩,
  ⟨3657371,3932091⟩,
  ⟨3657324,3932047⟩,
  ⟨3657277,3932004⟩,
  ⟨3657229,3931960⟩,
  ⟨3657182,3931917⟩,
  ⟨3657134,3931873⟩,
  ⟨3657087,3931829⟩,
  ⟨3657039,3931786⟩,
  ⟨3656992,3931742⟩,
  ⟨3656945,3931699⟩
]

theorem screenA482200Block11008_11040 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11008 screenA482200Boundary11040 screenA482200Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11008 screenA482200Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11040_11072 : List CellEndpoint := [
  ⟨3656897,3931655⟩,
  ⟨3656850,3931612⟩,
  ⟨3656802,3931568⟩,
  ⟨3656755,3931525⟩,
  ⟨3656708,3931481⟩,
  ⟨3656660,3931438⟩,
  ⟨3656613,3931394⟩,
  ⟨3656566,3931351⟩,
  ⟨3656518,3931307⟩,
  ⟨3656471,3931264⟩,
  ⟨3656423,3931220⟩,
  ⟨3656376,3931177⟩,
  ⟨3656329,3931133⟩,
  ⟨3656281,3931090⟩,
  ⟨3656234,3931046⟩,
  ⟨3656187,3931003⟩,
  ⟨3656139,3930959⟩,
  ⟨3656092,3930916⟩,
  ⟨3656045,3930872⟩,
  ⟨3655997,3930829⟩,
  ⟨3655950,3930785⟩,
  ⟨3655903,3930742⟩,
  ⟨3655855,3930698⟩,
  ⟨3655808,3930655⟩,
  ⟨3655761,3930611⟩,
  ⟨3655713,3930568⟩,
  ⟨3655666,3930524⟩,
  ⟨3655619,3930481⟩,
  ⟨3655571,3930437⟩,
  ⟨3655524,3930394⟩,
  ⟨3655477,3930351⟩,
  ⟨3655429,3930307⟩
]

theorem screenA482200Block11040_11072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11040 screenA482200Boundary11072 screenA482200Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11040 screenA482200Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11072_11104 : List CellEndpoint := [
  ⟨3655382,3930264⟩,
  ⟨3655335,3930220⟩,
  ⟨3655288,3930177⟩,
  ⟨3655240,3930133⟩,
  ⟨3655193,3930090⟩,
  ⟨3655146,3930047⟩,
  ⟨3655098,3930003⟩,
  ⟨3655051,3929960⟩,
  ⟨3655004,3929916⟩,
  ⟨3654957,3929873⟩,
  ⟨3654909,3929830⟩,
  ⟨3654862,3929786⟩,
  ⟨3654815,3929743⟩,
  ⟨3654768,3929699⟩,
  ⟨3654720,3929656⟩,
  ⟨3654673,3929613⟩,
  ⟨3654626,3929569⟩,
  ⟨3654579,3929526⟩,
  ⟨3654531,3929483⟩,
  ⟨3654484,3929439⟩,
  ⟨3654437,3929396⟩,
  ⟨3654390,3929352⟩,
  ⟨3654342,3929309⟩,
  ⟨3654295,3929266⟩,
  ⟨3654248,3929222⟩,
  ⟨3654201,3929179⟩,
  ⟨3654154,3929136⟩,
  ⟨3654106,3929092⟩,
  ⟨3654059,3929049⟩,
  ⟨3654012,3929006⟩,
  ⟨3653965,3928962⟩,
  ⟨3653917,3928919⟩
]

theorem screenA482200Block11072_11104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11072 screenA482200Boundary11104 screenA482200Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11072 screenA482200Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11104_11136 : List CellEndpoint := [
  ⟨3653870,3928876⟩,
  ⟨3653823,3928832⟩,
  ⟨3653776,3928789⟩,
  ⟨3653729,3928746⟩,
  ⟨3653682,3928702⟩,
  ⟨3653634,3928659⟩,
  ⟨3653587,3928616⟩,
  ⟨3653540,3928573⟩,
  ⟨3653493,3928529⟩,
  ⟨3653446,3928486⟩,
  ⟨3653399,3928443⟩,
  ⟨3653351,3928399⟩,
  ⟨3653304,3928356⟩,
  ⟨3653257,3928313⟩,
  ⟨3653210,3928270⟩,
  ⟨3653163,3928226⟩,
  ⟨3653116,3928183⟩,
  ⟨3653068,3928140⟩,
  ⟨3653021,3928097⟩,
  ⟨3652974,3928053⟩,
  ⟨3652927,3928010⟩,
  ⟨3652880,3927967⟩,
  ⟨3652833,3927924⟩,
  ⟨3652786,3927880⟩,
  ⟨3652739,3927837⟩,
  ⟨3652692,3927794⟩,
  ⟨3652644,3927751⟩,
  ⟨3652597,3927707⟩,
  ⟨3652550,3927664⟩,
  ⟨3652503,3927621⟩,
  ⟨3652456,3927578⟩,
  ⟨3652409,3927534⟩
]

theorem screenA482200Block11104_11136 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11104 screenA482200Boundary11136 screenA482200Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11104 screenA482200Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11136_11168 : List CellEndpoint := [
  ⟨3652362,3927491⟩,
  ⟨3652315,3927448⟩,
  ⟨3652268,3927405⟩,
  ⟨3652221,3927362⟩,
  ⟨3652174,3927318⟩,
  ⟨3652127,3927275⟩,
  ⟨3652079,3927232⟩,
  ⟨3652032,3927189⟩,
  ⟨3651985,3927146⟩,
  ⟨3651938,3927103⟩,
  ⟨3651891,3927059⟩,
  ⟨3651844,3927016⟩,
  ⟨3651797,3926973⟩,
  ⟨3651750,3926930⟩,
  ⟨3651703,3926887⟩,
  ⟨3651656,3926844⟩,
  ⟨3651609,3926800⟩,
  ⟨3651562,3926757⟩,
  ⟨3651515,3926714⟩,
  ⟨3651468,3926671⟩,
  ⟨3651421,3926628⟩,
  ⟨3651374,3926585⟩,
  ⟨3651327,3926542⟩,
  ⟨3651280,3926498⟩,
  ⟨3651233,3926455⟩,
  ⟨3651186,3926412⟩,
  ⟨3651139,3926369⟩,
  ⟨3651092,3926326⟩,
  ⟨3651045,3926283⟩,
  ⟨3650998,3926240⟩,
  ⟨3650951,3926197⟩,
  ⟨3650904,3926153⟩
]

theorem screenA482200Block11136_11168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11136 screenA482200Boundary11168 screenA482200Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11136 screenA482200Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11168_11200 : List CellEndpoint := [
  ⟨3650857,3926110⟩,
  ⟨3650810,3926067⟩,
  ⟨3650763,3926024⟩,
  ⟨3650716,3925981⟩,
  ⟨3650669,3925938⟩,
  ⟨3650622,3925895⟩,
  ⟨3650575,3925852⟩,
  ⟨3650528,3925809⟩,
  ⟨3650481,3925766⟩,
  ⟨3650435,3925723⟩,
  ⟨3650388,3925680⟩,
  ⟨3650341,3925636⟩,
  ⟨3650294,3925593⟩,
  ⟨3650247,3925550⟩,
  ⟨3650200,3925507⟩,
  ⟨3650153,3925464⟩,
  ⟨3650106,3925421⟩,
  ⟨3650059,3925378⟩,
  ⟨3650012,3925335⟩,
  ⟨3649965,3925292⟩,
  ⟨3649918,3925249⟩,
  ⟨3649872,3925206⟩,
  ⟨3649825,3925163⟩,
  ⟨3649778,3925120⟩,
  ⟨3649731,3925077⟩,
  ⟨3649684,3925034⟩,
  ⟨3649637,3924991⟩,
  ⟨3649590,3924948⟩,
  ⟨3649543,3924905⟩,
  ⟨3649497,3924862⟩,
  ⟨3649450,3924819⟩,
  ⟨3649403,3924776⟩
]

theorem screenA482200Block11168_11200 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11168 screenA482200Boundary11200 screenA482200Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11168 screenA482200Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11200_11232 : List CellEndpoint := [
  ⟨3649356,3924733⟩,
  ⟨3649309,3924690⟩,
  ⟨3649262,3924647⟩,
  ⟨3649215,3924604⟩,
  ⟨3649169,3924561⟩,
  ⟨3649122,3924518⟩,
  ⟨3649075,3924475⟩,
  ⟨3649028,3924432⟩,
  ⟨3648981,3924389⟩,
  ⟨3648934,3924346⟩,
  ⟨3648887,3924303⟩,
  ⟨3648841,3924260⟩,
  ⟨3648794,3924217⟩,
  ⟨3648747,3924174⟩,
  ⟨3648700,3924131⟩,
  ⟨3648653,3924089⟩,
  ⟨3648607,3924046⟩,
  ⟨3648560,3924003⟩,
  ⟨3648513,3923960⟩,
  ⟨3648466,3923917⟩,
  ⟨3648419,3923874⟩,
  ⟨3648373,3923831⟩,
  ⟨3648326,3923788⟩,
  ⟨3648279,3923745⟩,
  ⟨3648232,3923702⟩,
  ⟨3648185,3923659⟩,
  ⟨3648139,3923616⟩,
  ⟨3648092,3923574⟩,
  ⟨3648045,3923531⟩,
  ⟨3647998,3923488⟩,
  ⟨3647952,3923445⟩,
  ⟨3647905,3923402⟩
]

theorem screenA482200Block11200_11232 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11200 screenA482200Boundary11232 screenA482200Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11200 screenA482200Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11232_11264 : List CellEndpoint := [
  ⟨3647858,3923359⟩,
  ⟨3647811,3923316⟩,
  ⟨3647765,3923273⟩,
  ⟨3647718,3923230⟩,
  ⟨3647671,3923188⟩,
  ⟨3647624,3923145⟩,
  ⟨3647578,3923102⟩,
  ⟨3647531,3923059⟩,
  ⟨3647484,3923016⟩,
  ⟨3647437,3922973⟩,
  ⟨3647391,3922930⟩,
  ⟨3647344,3922888⟩,
  ⟨3647297,3922845⟩,
  ⟨3647250,3922802⟩,
  ⟨3647204,3922759⟩,
  ⟨3647157,3922716⟩,
  ⟨3647110,3922673⟩,
  ⟨3647064,3922631⟩,
  ⟨3647017,3922588⟩,
  ⟨3646970,3922545⟩,
  ⟨3646923,3922502⟩,
  ⟨3646877,3922459⟩,
  ⟨3646830,3922417⟩,
  ⟨3646783,3922374⟩,
  ⟨3646737,3922331⟩,
  ⟨3646690,3922288⟩,
  ⟨3646643,3922245⟩,
  ⟨3646597,3922203⟩,
  ⟨3646550,3922160⟩,
  ⟨3646503,3922117⟩,
  ⟨3646457,3922074⟩,
  ⟨3646410,3922031⟩
]

theorem screenA482200Block11232_11264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11232 screenA482200Boundary11264 screenA482200Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11232 screenA482200Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows10752_10816 : List CellEndpoint := screenA482200Rows10752_10784++screenA482200Rows10784_10816
theorem screenA482200Block10752_10816 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10752 screenA482200Boundary10816 screenA482200Rows10752_10816 :=
  screenA482200Block10752_10784.append screenA482200Block10784_10816

def screenA482200Rows10816_10880 : List CellEndpoint := screenA482200Rows10816_10848++screenA482200Rows10848_10880
theorem screenA482200Block10816_10880 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10816 screenA482200Boundary10880 screenA482200Rows10816_10880 :=
  screenA482200Block10816_10848.append screenA482200Block10848_10880

def screenA482200Rows10752_10880 : List CellEndpoint := screenA482200Rows10752_10816++screenA482200Rows10816_10880
theorem screenA482200Block10752_10880 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10752 screenA482200Boundary10880 screenA482200Rows10752_10880 :=
  screenA482200Block10752_10816.append screenA482200Block10816_10880

def screenA482200Rows10880_10944 : List CellEndpoint := screenA482200Rows10880_10912++screenA482200Rows10912_10944
theorem screenA482200Block10880_10944 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10880 screenA482200Boundary10944 screenA482200Rows10880_10944 :=
  screenA482200Block10880_10912.append screenA482200Block10912_10944

def screenA482200Rows10944_11008 : List CellEndpoint := screenA482200Rows10944_10976++screenA482200Rows10976_11008
theorem screenA482200Block10944_11008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10944 screenA482200Boundary11008 screenA482200Rows10944_11008 :=
  screenA482200Block10944_10976.append screenA482200Block10976_11008

def screenA482200Rows10880_11008 : List CellEndpoint := screenA482200Rows10880_10944++screenA482200Rows10944_11008
theorem screenA482200Block10880_11008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10880 screenA482200Boundary11008 screenA482200Rows10880_11008 :=
  screenA482200Block10880_10944.append screenA482200Block10944_11008

def screenA482200Rows10752_11008 : List CellEndpoint := screenA482200Rows10752_10880++screenA482200Rows10880_11008
theorem screenA482200Block10752_11008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10752 screenA482200Boundary11008 screenA482200Rows10752_11008 :=
  screenA482200Block10752_10880.append screenA482200Block10880_11008

def screenA482200Rows11008_11072 : List CellEndpoint := screenA482200Rows11008_11040++screenA482200Rows11040_11072
theorem screenA482200Block11008_11072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11008 screenA482200Boundary11072 screenA482200Rows11008_11072 :=
  screenA482200Block11008_11040.append screenA482200Block11040_11072

def screenA482200Rows11072_11136 : List CellEndpoint := screenA482200Rows11072_11104++screenA482200Rows11104_11136
theorem screenA482200Block11072_11136 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11072 screenA482200Boundary11136 screenA482200Rows11072_11136 :=
  screenA482200Block11072_11104.append screenA482200Block11104_11136

def screenA482200Rows11008_11136 : List CellEndpoint := screenA482200Rows11008_11072++screenA482200Rows11072_11136
theorem screenA482200Block11008_11136 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11008 screenA482200Boundary11136 screenA482200Rows11008_11136 :=
  screenA482200Block11008_11072.append screenA482200Block11072_11136

def screenA482200Rows11136_11200 : List CellEndpoint := screenA482200Rows11136_11168++screenA482200Rows11168_11200
theorem screenA482200Block11136_11200 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11136 screenA482200Boundary11200 screenA482200Rows11136_11200 :=
  screenA482200Block11136_11168.append screenA482200Block11168_11200

def screenA482200Rows11200_11264 : List CellEndpoint := screenA482200Rows11200_11232++screenA482200Rows11232_11264
theorem screenA482200Block11200_11264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11200 screenA482200Boundary11264 screenA482200Rows11200_11264 :=
  screenA482200Block11200_11232.append screenA482200Block11232_11264

def screenA482200Rows11136_11264 : List CellEndpoint := screenA482200Rows11136_11200++screenA482200Rows11200_11264
theorem screenA482200Block11136_11264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11136 screenA482200Boundary11264 screenA482200Rows11136_11264 :=
  screenA482200Block11136_11200.append screenA482200Block11200_11264

def screenA482200Rows11008_11264 : List CellEndpoint := screenA482200Rows11008_11136++screenA482200Rows11136_11264
theorem screenA482200Block11008_11264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11008 screenA482200Boundary11264 screenA482200Rows11008_11264 :=
  screenA482200Block11008_11136.append screenA482200Block11136_11264

def screenA482200Rows10752_11264 : List CellEndpoint := screenA482200Rows10752_11008++screenA482200Rows11008_11264
theorem screenA482200Block10752_11264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10752 screenA482200Boundary11264 screenA482200Rows10752_11264 :=
  screenA482200Block10752_11008.append screenA482200Block11008_11264

end V8.RealModel.ScreenGrid
