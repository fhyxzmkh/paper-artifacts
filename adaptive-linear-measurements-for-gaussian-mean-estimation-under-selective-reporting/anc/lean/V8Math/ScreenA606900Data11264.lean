import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows11264_11296 : List CellEndpoint := [
  ⟨3708458,3980005⟩,
  ⟨3708412,3979962⟩,
  ⟨3708366,3979920⟩,
  ⟨3708320,3979878⟩,
  ⟨3708274,3979836⟩,
  ⟨3708228,3979794⟩,
  ⟨3708183,3979751⟩,
  ⟨3708137,3979709⟩,
  ⟨3708091,3979667⟩,
  ⟨3708045,3979625⟩,
  ⟨3707999,3979583⟩,
  ⟨3707953,3979540⟩,
  ⟨3707907,3979498⟩,
  ⟨3707862,3979456⟩,
  ⟨3707816,3979414⟩,
  ⟨3707770,3979372⟩,
  ⟨3707724,3979330⟩,
  ⟨3707678,3979287⟩,
  ⟨3707633,3979245⟩,
  ⟨3707587,3979203⟩,
  ⟨3707541,3979161⟩,
  ⟨3707495,3979119⟩,
  ⟨3707449,3979077⟩,
  ⟨3707403,3979035⟩,
  ⟨3707358,3978992⟩,
  ⟨3707312,3978950⟩,
  ⟨3707266,3978908⟩,
  ⟨3707220,3978866⟩,
  ⟨3707175,3978824⟩,
  ⟨3707129,3978782⟩,
  ⟨3707083,3978740⟩,
  ⟨3707037,3978698⟩
]

theorem screenA606900Block11264_11296 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11264 screenA606900Boundary11296 screenA606900Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11264 screenA606900Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11296_11328 : List CellEndpoint := [
  ⟨3706991,3978656⟩,
  ⟨3706946,3978613⟩,
  ⟨3706900,3978571⟩,
  ⟨3706854,3978529⟩,
  ⟨3706808,3978487⟩,
  ⟨3706763,3978445⟩,
  ⟨3706717,3978403⟩,
  ⟨3706671,3978361⟩,
  ⟨3706625,3978319⟩,
  ⟨3706580,3978277⟩,
  ⟨3706534,3978235⟩,
  ⟨3706488,3978193⟩,
  ⟨3706443,3978151⟩,
  ⟨3706397,3978108⟩,
  ⟨3706351,3978066⟩,
  ⟨3706305,3978024⟩,
  ⟨3706260,3977982⟩,
  ⟨3706214,3977940⟩,
  ⟨3706168,3977898⟩,
  ⟨3706123,3977856⟩,
  ⟨3706077,3977814⟩,
  ⟨3706031,3977772⟩,
  ⟨3705985,3977730⟩,
  ⟨3705940,3977688⟩,
  ⟨3705894,3977646⟩,
  ⟨3705848,3977604⟩,
  ⟨3705803,3977562⟩,
  ⟨3705757,3977520⟩,
  ⟨3705711,3977478⟩,
  ⟨3705666,3977436⟩,
  ⟨3705620,3977394⟩,
  ⟨3705574,3977352⟩
]

theorem screenA606900Block11296_11328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11296 screenA606900Boundary11328 screenA606900Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11296 screenA606900Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11328_11360 : List CellEndpoint := [
  ⟨3705529,3977310⟩,
  ⟨3705483,3977268⟩,
  ⟨3705437,3977226⟩,
  ⟨3705392,3977184⟩,
  ⟨3705346,3977142⟩,
  ⟨3705300,3977100⟩,
  ⟨3705255,3977058⟩,
  ⟨3705209,3977016⟩,
  ⟨3705163,3976974⟩,
  ⟨3705118,3976932⟩,
  ⟨3705072,3976890⟩,
  ⟨3705026,3976848⟩,
  ⟨3704981,3976806⟩,
  ⟨3704935,3976764⟩,
  ⟨3704890,3976722⟩,
  ⟨3704844,3976680⟩,
  ⟨3704798,3976638⟩,
  ⟨3704753,3976596⟩,
  ⟨3704707,3976555⟩,
  ⟨3704662,3976513⟩,
  ⟨3704616,3976471⟩,
  ⟨3704570,3976429⟩,
  ⟨3704525,3976387⟩,
  ⟨3704479,3976345⟩,
  ⟨3704434,3976303⟩,
  ⟨3704388,3976261⟩,
  ⟨3704342,3976219⟩,
  ⟨3704297,3976177⟩,
  ⟨3704251,3976135⟩,
  ⟨3704206,3976093⟩,
  ⟨3704160,3976052⟩,
  ⟨3704114,3976010⟩
]

theorem screenA606900Block11328_11360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11328 screenA606900Boundary11360 screenA606900Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11328 screenA606900Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11360_11392 : List CellEndpoint := [
  ⟨3704069,3975968⟩,
  ⟨3704023,3975926⟩,
  ⟨3703978,3975884⟩,
  ⟨3703932,3975842⟩,
  ⟨3703887,3975800⟩,
  ⟨3703841,3975758⟩,
  ⟨3703796,3975716⟩,
  ⟨3703750,3975675⟩,
  ⟨3703704,3975633⟩,
  ⟨3703659,3975591⟩,
  ⟨3703613,3975549⟩,
  ⟨3703568,3975507⟩,
  ⟨3703522,3975465⟩,
  ⟨3703477,3975423⟩,
  ⟨3703431,3975382⟩,
  ⟨3703386,3975340⟩,
  ⟨3703340,3975298⟩,
  ⟨3703295,3975256⟩,
  ⟨3703249,3975214⟩,
  ⟨3703204,3975172⟩,
  ⟨3703158,3975131⟩,
  ⟨3703113,3975089⟩,
  ⟨3703067,3975047⟩,
  ⟨3703022,3975005⟩,
  ⟨3702976,3974963⟩,
  ⟨3702931,3974921⟩,
  ⟨3702885,3974880⟩,
  ⟨3702840,3974838⟩,
  ⟨3702794,3974796⟩,
  ⟨3702749,3974754⟩,
  ⟨3702703,3974712⟩,
  ⟨3702658,3974671⟩
]

theorem screenA606900Block11360_11392 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11360 screenA606900Boundary11392 screenA606900Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11360 screenA606900Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11392_11424 : List CellEndpoint := [
  ⟨3702612,3974629⟩,
  ⟨3702567,3974587⟩,
  ⟨3702521,3974545⟩,
  ⟨3702476,3974504⟩,
  ⟨3702431,3974462⟩,
  ⟨3702385,3974420⟩,
  ⟨3702340,3974378⟩,
  ⟨3702294,3974336⟩,
  ⟨3702249,3974295⟩,
  ⟨3702203,3974253⟩,
  ⟨3702158,3974211⟩,
  ⟨3702112,3974169⟩,
  ⟨3702067,3974128⟩,
  ⟨3702022,3974086⟩,
  ⟨3701976,3974044⟩,
  ⟨3701931,3974002⟩,
  ⟨3701885,3973961⟩,
  ⟨3701840,3973919⟩,
  ⟨3701795,3973877⟩,
  ⟨3701749,3973836⟩,
  ⟨3701704,3973794⟩,
  ⟨3701658,3973752⟩,
  ⟨3701613,3973710⟩,
  ⟨3701568,3973669⟩,
  ⟨3701522,3973627⟩,
  ⟨3701477,3973585⟩,
  ⟨3701431,3973544⟩,
  ⟨3701386,3973502⟩,
  ⟨3701341,3973460⟩,
  ⟨3701295,3973418⟩,
  ⟨3701250,3973377⟩,
  ⟨3701205,3973335⟩
]

theorem screenA606900Block11392_11424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11392 screenA606900Boundary11424 screenA606900Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11392 screenA606900Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11424_11456 : List CellEndpoint := [
  ⟨3701159,3973293⟩,
  ⟨3701114,3973252⟩,
  ⟨3701069,3973210⟩,
  ⟨3701023,3973168⟩,
  ⟨3700978,3973127⟩,
  ⟨3700933,3973085⟩,
  ⟨3700887,3973043⟩,
  ⟨3700842,3973002⟩,
  ⟨3700797,3972960⟩,
  ⟨3700751,3972918⟩,
  ⟨3700706,3972877⟩,
  ⟨3700661,3972835⟩,
  ⟨3700615,3972793⟩,
  ⟨3700570,3972752⟩,
  ⟨3700525,3972710⟩,
  ⟨3700479,3972669⟩,
  ⟨3700434,3972627⟩,
  ⟨3700389,3972585⟩,
  ⟨3700343,3972544⟩,
  ⟨3700298,3972502⟩,
  ⟨3700253,3972460⟩,
  ⟨3700208,3972419⟩,
  ⟨3700162,3972377⟩,
  ⟨3700117,3972336⟩,
  ⟨3700072,3972294⟩,
  ⟨3700026,3972252⟩,
  ⟨3699981,3972211⟩,
  ⟨3699936,3972169⟩,
  ⟨3699891,3972128⟩,
  ⟨3699845,3972086⟩,
  ⟨3699800,3972044⟩,
  ⟨3699755,3972003⟩
]

theorem screenA606900Block11424_11456 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11424 screenA606900Boundary11456 screenA606900Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11424 screenA606900Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11456_11488 : List CellEndpoint := [
  ⟨3699710,3971961⟩,
  ⟨3699664,3971920⟩,
  ⟨3699619,3971878⟩,
  ⟨3699574,3971837⟩,
  ⟨3699529,3971795⟩,
  ⟨3699483,3971753⟩,
  ⟨3699438,3971712⟩,
  ⟨3699393,3971670⟩,
  ⟨3699348,3971629⟩,
  ⟨3699303,3971587⟩,
  ⟨3699257,3971546⟩,
  ⟨3699212,3971504⟩,
  ⟨3699167,3971463⟩,
  ⟨3699122,3971421⟩,
  ⟨3699076,3971379⟩,
  ⟨3699031,3971338⟩,
  ⟨3698986,3971296⟩,
  ⟨3698941,3971255⟩,
  ⟨3698896,3971213⟩,
  ⟨3698850,3971172⟩,
  ⟨3698805,3971130⟩,
  ⟨3698760,3971089⟩,
  ⟨3698715,3971047⟩,
  ⟨3698670,3971006⟩,
  ⟨3698625,3970964⟩,
  ⟨3698579,3970923⟩,
  ⟨3698534,3970881⟩,
  ⟨3698489,3970840⟩,
  ⟨3698444,3970798⟩,
  ⟨3698399,3970757⟩,
  ⟨3698354,3970715⟩,
  ⟨3698308,3970674⟩
]

theorem screenA606900Block11456_11488 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11456 screenA606900Boundary11488 screenA606900Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11456 screenA606900Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11488_11520 : List CellEndpoint := [
  ⟨3698263,3970632⟩,
  ⟨3698218,3970591⟩,
  ⟨3698173,3970549⟩,
  ⟨3698128,3970508⟩,
  ⟨3698083,3970467⟩,
  ⟨3698037,3970425⟩,
  ⟨3697992,3970384⟩,
  ⟨3697947,3970342⟩,
  ⟨3697902,3970301⟩,
  ⟨3697857,3970259⟩,
  ⟨3697812,3970218⟩,
  ⟨3697767,3970176⟩,
  ⟨3697722,3970135⟩,
  ⟨3697676,3970094⟩,
  ⟨3697631,3970052⟩,
  ⟨3697586,3970011⟩,
  ⟨3697541,3969969⟩,
  ⟨3697496,3969928⟩,
  ⟨3697451,3969886⟩,
  ⟨3697406,3969845⟩,
  ⟨3697361,3969804⟩,
  ⟨3697316,3969762⟩,
  ⟨3697270,3969721⟩,
  ⟨3697225,3969679⟩,
  ⟨3697180,3969638⟩,
  ⟨3697135,3969597⟩,
  ⟨3697090,3969555⟩,
  ⟨3697045,3969514⟩,
  ⟨3697000,3969472⟩,
  ⟨3696955,3969431⟩,
  ⟨3696910,3969390⟩,
  ⟨3696865,3969348⟩
]

theorem screenA606900Block11488_11520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11488 screenA606900Boundary11520 screenA606900Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11488 screenA606900Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11520_11552 : List CellEndpoint := [
  ⟨3696820,3969307⟩,
  ⟨3696775,3969265⟩,
  ⟨3696730,3969224⟩,
  ⟨3696685,3969183⟩,
  ⟨3696640,3969141⟩,
  ⟨3696594,3969100⟩,
  ⟨3696549,3969059⟩,
  ⟨3696504,3969017⟩,
  ⟨3696459,3968976⟩,
  ⟨3696414,3968935⟩,
  ⟨3696369,3968893⟩,
  ⟨3696324,3968852⟩,
  ⟨3696279,3968811⟩,
  ⟨3696234,3968769⟩,
  ⟨3696189,3968728⟩,
  ⟨3696144,3968687⟩,
  ⟨3696099,3968645⟩,
  ⟨3696054,3968604⟩,
  ⟨3696009,3968563⟩,
  ⟨3695964,3968521⟩,
  ⟨3695919,3968480⟩,
  ⟨3695874,3968439⟩,
  ⟨3695829,3968397⟩,
  ⟨3695784,3968356⟩,
  ⟨3695739,3968315⟩,
  ⟨3695694,3968274⟩,
  ⟨3695649,3968232⟩,
  ⟨3695604,3968191⟩,
  ⟨3695559,3968150⟩,
  ⟨3695514,3968108⟩,
  ⟨3695469,3968067⟩,
  ⟨3695425,3968026⟩
]

theorem screenA606900Block11520_11552 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11520 screenA606900Boundary11552 screenA606900Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11520 screenA606900Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11552_11584 : List CellEndpoint := [
  ⟨3695380,3967985⟩,
  ⟨3695335,3967943⟩,
  ⟨3695290,3967902⟩,
  ⟨3695245,3967861⟩,
  ⟨3695200,3967820⟩,
  ⟨3695155,3967778⟩,
  ⟨3695110,3967737⟩,
  ⟨3695065,3967696⟩,
  ⟨3695020,3967655⟩,
  ⟨3694975,3967613⟩,
  ⟨3694930,3967572⟩,
  ⟨3694885,3967531⟩,
  ⟨3694840,3967490⟩,
  ⟨3694795,3967448⟩,
  ⟨3694751,3967407⟩,
  ⟨3694706,3967366⟩,
  ⟨3694661,3967325⟩,
  ⟨3694616,3967283⟩,
  ⟨3694571,3967242⟩,
  ⟨3694526,3967201⟩,
  ⟨3694481,3967160⟩,
  ⟨3694436,3967119⟩,
  ⟨3694391,3967077⟩,
  ⟨3694346,3967036⟩,
  ⟨3694302,3966995⟩,
  ⟨3694257,3966954⟩,
  ⟨3694212,3966913⟩,
  ⟨3694167,3966871⟩,
  ⟨3694122,3966830⟩,
  ⟨3694077,3966789⟩,
  ⟨3694032,3966748⟩,
  ⟨3693988,3966707⟩
]

theorem screenA606900Block11552_11584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11552 screenA606900Boundary11584 screenA606900Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11552 screenA606900Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11584_11616 : List CellEndpoint := [
  ⟨3693943,3966666⟩,
  ⟨3693898,3966624⟩,
  ⟨3693853,3966583⟩,
  ⟨3693808,3966542⟩,
  ⟨3693763,3966501⟩,
  ⟨3693719,3966460⟩,
  ⟨3693674,3966419⟩,
  ⟨3693629,3966377⟩,
  ⟨3693584,3966336⟩,
  ⟨3693539,3966295⟩,
  ⟨3693494,3966254⟩,
  ⟨3693450,3966213⟩,
  ⟨3693405,3966172⟩,
  ⟨3693360,3966131⟩,
  ⟨3693315,3966090⟩,
  ⟨3693270,3966048⟩,
  ⟨3693226,3966007⟩,
  ⟨3693181,3965966⟩,
  ⟨3693136,3965925⟩,
  ⟨3693091,3965884⟩,
  ⟨3693046,3965843⟩,
  ⟨3693002,3965802⟩,
  ⟨3692957,3965761⟩,
  ⟨3692912,3965720⟩,
  ⟨3692867,3965678⟩,
  ⟨3692822,3965637⟩,
  ⟨3692778,3965596⟩,
  ⟨3692733,3965555⟩,
  ⟨3692688,3965514⟩,
  ⟨3692643,3965473⟩,
  ⟨3692599,3965432⟩,
  ⟨3692554,3965391⟩
]

theorem screenA606900Block11584_11616 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11584 screenA606900Boundary11616 screenA606900Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11584 screenA606900Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11616_11648 : List CellEndpoint := [
  ⟨3692509,3965350⟩,
  ⟨3692464,3965309⟩,
  ⟨3692420,3965268⟩,
  ⟨3692375,3965227⟩,
  ⟨3692330,3965186⟩,
  ⟨3692285,3965145⟩,
  ⟨3692241,3965103⟩,
  ⟨3692196,3965062⟩,
  ⟨3692151,3965021⟩,
  ⟨3692106,3964980⟩,
  ⟨3692062,3964939⟩,
  ⟨3692017,3964898⟩,
  ⟨3691972,3964857⟩,
  ⟨3691928,3964816⟩,
  ⟨3691883,3964775⟩,
  ⟨3691838,3964734⟩,
  ⟨3691793,3964693⟩,
  ⟨3691749,3964652⟩,
  ⟨3691704,3964611⟩,
  ⟨3691659,3964570⟩,
  ⟨3691615,3964529⟩,
  ⟨3691570,3964488⟩,
  ⟨3691525,3964447⟩,
  ⟨3691481,3964406⟩,
  ⟨3691436,3964365⟩,
  ⟨3691391,3964324⟩,
  ⟨3691347,3964283⟩,
  ⟨3691302,3964242⟩,
  ⟨3691257,3964201⟩,
  ⟨3691213,3964160⟩,
  ⟨3691168,3964119⟩,
  ⟨3691123,3964078⟩
]

theorem screenA606900Block11616_11648 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11616 screenA606900Boundary11648 screenA606900Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11616 screenA606900Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11648_11680 : List CellEndpoint := [
  ⟨3691079,3964037⟩,
  ⟨3691034,3963996⟩,
  ⟨3690989,3963955⟩,
  ⟨3690945,3963914⟩,
  ⟨3690900,3963873⟩,
  ⟨3690855,3963833⟩,
  ⟨3690811,3963792⟩,
  ⟨3690766,3963751⟩,
  ⟨3690721,3963710⟩,
  ⟨3690677,3963669⟩,
  ⟨3690632,3963628⟩,
  ⟨3690588,3963587⟩,
  ⟨3690543,3963546⟩,
  ⟨3690498,3963505⟩,
  ⟨3690454,3963464⟩,
  ⟨3690409,3963423⟩,
  ⟨3690364,3963382⟩,
  ⟨3690320,3963341⟩,
  ⟨3690275,3963300⟩,
  ⟨3690231,3963260⟩,
  ⟨3690186,3963219⟩,
  ⟨3690141,3963178⟩,
  ⟨3690097,3963137⟩,
  ⟨3690052,3963096⟩,
  ⟨3690008,3963055⟩,
  ⟨3689963,3963014⟩,
  ⟨3689919,3962973⟩,
  ⟨3689874,3962932⟩,
  ⟨3689829,3962891⟩,
  ⟨3689785,3962851⟩,
  ⟨3689740,3962810⟩,
  ⟨3689696,3962769⟩
]

theorem screenA606900Block11648_11680 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11648 screenA606900Boundary11680 screenA606900Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11648 screenA606900Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11680_11712 : List CellEndpoint := [
  ⟨3689651,3962728⟩,
  ⟨3689607,3962687⟩,
  ⟨3689562,3962646⟩,
  ⟨3689517,3962605⟩,
  ⟨3689473,3962565⟩,
  ⟨3689428,3962524⟩,
  ⟨3689384,3962483⟩,
  ⟨3689339,3962442⟩,
  ⟨3689295,3962401⟩,
  ⟨3689250,3962360⟩,
  ⟨3689206,3962319⟩,
  ⟨3689161,3962279⟩,
  ⟨3689117,3962238⟩,
  ⟨3689072,3962197⟩,
  ⟨3689028,3962156⟩,
  ⟨3688983,3962115⟩,
  ⟨3688939,3962075⟩,
  ⟨3688894,3962034⟩,
  ⟨3688850,3961993⟩,
  ⟨3688805,3961952⟩,
  ⟨3688761,3961911⟩,
  ⟨3688716,3961870⟩,
  ⟨3688672,3961830⟩,
  ⟨3688627,3961789⟩,
  ⟨3688583,3961748⟩,
  ⟨3688538,3961707⟩,
  ⟨3688494,3961667⟩,
  ⟨3688449,3961626⟩,
  ⟨3688405,3961585⟩,
  ⟨3688360,3961544⟩,
  ⟨3688316,3961503⟩,
  ⟨3688271,3961463⟩
]

theorem screenA606900Block11680_11712 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11680 screenA606900Boundary11712 screenA606900Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11680 screenA606900Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11712_11744 : List CellEndpoint := [
  ⟨3688227,3961422⟩,
  ⟨3688182,3961381⟩,
  ⟨3688138,3961340⟩,
  ⟨3688094,3961300⟩,
  ⟨3688049,3961259⟩,
  ⟨3688005,3961218⟩,
  ⟨3687960,3961177⟩,
  ⟨3687916,3961137⟩,
  ⟨3687871,3961096⟩,
  ⟨3687827,3961055⟩,
  ⟨3687782,3961014⟩,
  ⟨3687738,3960974⟩,
  ⟨3687694,3960933⟩,
  ⟨3687649,3960892⟩,
  ⟨3687605,3960851⟩,
  ⟨3687560,3960811⟩,
  ⟨3687516,3960770⟩,
  ⟨3687472,3960729⟩,
  ⟨3687427,3960689⟩,
  ⟨3687383,3960648⟩,
  ⟨3687338,3960607⟩,
  ⟨3687294,3960566⟩,
  ⟨3687250,3960526⟩,
  ⟨3687205,3960485⟩,
  ⟨3687161,3960444⟩,
  ⟨3687116,3960404⟩,
  ⟨3687072,3960363⟩,
  ⟨3687028,3960322⟩,
  ⟨3686983,3960282⟩,
  ⟨3686939,3960241⟩,
  ⟨3686895,3960200⟩,
  ⟨3686850,3960160⟩
]

theorem screenA606900Block11712_11744 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11712 screenA606900Boundary11744 screenA606900Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11712 screenA606900Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11744_11776 : List CellEndpoint := [
  ⟨3686806,3960119⟩,
  ⟨3686761,3960078⟩,
  ⟨3686717,3960038⟩,
  ⟨3686673,3959997⟩,
  ⟨3686628,3959956⟩,
  ⟨3686584,3959916⟩,
  ⟨3686540,3959875⟩,
  ⟨3686495,3959834⟩,
  ⟨3686451,3959794⟩,
  ⟨3686407,3959753⟩,
  ⟨3686362,3959712⟩,
  ⟨3686318,3959672⟩,
  ⟨3686274,3959631⟩,
  ⟨3686229,3959590⟩,
  ⟨3686185,3959550⟩,
  ⟨3686141,3959509⟩,
  ⟨3686096,3959469⟩,
  ⟨3686052,3959428⟩,
  ⟨3686008,3959387⟩,
  ⟨3685963,3959347⟩,
  ⟨3685919,3959306⟩,
  ⟨3685875,3959266⟩,
  ⟨3685831,3959225⟩,
  ⟨3685786,3959184⟩,
  ⟨3685742,3959144⟩,
  ⟨3685698,3959103⟩,
  ⟨3685653,3959063⟩,
  ⟨3685609,3959022⟩,
  ⟨3685565,3958981⟩,
  ⟨3685521,3958941⟩,
  ⟨3685476,3958900⟩,
  ⟨3685432,3958860⟩
]

theorem screenA606900Block11744_11776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11744 screenA606900Boundary11776 screenA606900Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 11744 screenA606900Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows11264_11328 : List CellEndpoint := screenA606900Rows11264_11296++screenA606900Rows11296_11328
theorem screenA606900Block11264_11328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11264 screenA606900Boundary11328 screenA606900Rows11264_11328 :=
  screenA606900Block11264_11296.append screenA606900Block11296_11328

def screenA606900Rows11328_11392 : List CellEndpoint := screenA606900Rows11328_11360++screenA606900Rows11360_11392
theorem screenA606900Block11328_11392 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11328 screenA606900Boundary11392 screenA606900Rows11328_11392 :=
  screenA606900Block11328_11360.append screenA606900Block11360_11392

def screenA606900Rows11264_11392 : List CellEndpoint := screenA606900Rows11264_11328++screenA606900Rows11328_11392
theorem screenA606900Block11264_11392 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11264 screenA606900Boundary11392 screenA606900Rows11264_11392 :=
  screenA606900Block11264_11328.append screenA606900Block11328_11392

def screenA606900Rows11392_11456 : List CellEndpoint := screenA606900Rows11392_11424++screenA606900Rows11424_11456
theorem screenA606900Block11392_11456 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11392 screenA606900Boundary11456 screenA606900Rows11392_11456 :=
  screenA606900Block11392_11424.append screenA606900Block11424_11456

def screenA606900Rows11456_11520 : List CellEndpoint := screenA606900Rows11456_11488++screenA606900Rows11488_11520
theorem screenA606900Block11456_11520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11456 screenA606900Boundary11520 screenA606900Rows11456_11520 :=
  screenA606900Block11456_11488.append screenA606900Block11488_11520

def screenA606900Rows11392_11520 : List CellEndpoint := screenA606900Rows11392_11456++screenA606900Rows11456_11520
theorem screenA606900Block11392_11520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11392 screenA606900Boundary11520 screenA606900Rows11392_11520 :=
  screenA606900Block11392_11456.append screenA606900Block11456_11520

def screenA606900Rows11264_11520 : List CellEndpoint := screenA606900Rows11264_11392++screenA606900Rows11392_11520
theorem screenA606900Block11264_11520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11264 screenA606900Boundary11520 screenA606900Rows11264_11520 :=
  screenA606900Block11264_11392.append screenA606900Block11392_11520

def screenA606900Rows11520_11584 : List CellEndpoint := screenA606900Rows11520_11552++screenA606900Rows11552_11584
theorem screenA606900Block11520_11584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11520 screenA606900Boundary11584 screenA606900Rows11520_11584 :=
  screenA606900Block11520_11552.append screenA606900Block11552_11584

def screenA606900Rows11584_11648 : List CellEndpoint := screenA606900Rows11584_11616++screenA606900Rows11616_11648
theorem screenA606900Block11584_11648 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11584 screenA606900Boundary11648 screenA606900Rows11584_11648 :=
  screenA606900Block11584_11616.append screenA606900Block11616_11648

def screenA606900Rows11520_11648 : List CellEndpoint := screenA606900Rows11520_11584++screenA606900Rows11584_11648
theorem screenA606900Block11520_11648 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11520 screenA606900Boundary11648 screenA606900Rows11520_11648 :=
  screenA606900Block11520_11584.append screenA606900Block11584_11648

def screenA606900Rows11648_11712 : List CellEndpoint := screenA606900Rows11648_11680++screenA606900Rows11680_11712
theorem screenA606900Block11648_11712 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11648 screenA606900Boundary11712 screenA606900Rows11648_11712 :=
  screenA606900Block11648_11680.append screenA606900Block11680_11712

def screenA606900Rows11712_11776 : List CellEndpoint := screenA606900Rows11712_11744++screenA606900Rows11744_11776
theorem screenA606900Block11712_11776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11712 screenA606900Boundary11776 screenA606900Rows11712_11776 :=
  screenA606900Block11712_11744.append screenA606900Block11744_11776

def screenA606900Rows11648_11776 : List CellEndpoint := screenA606900Rows11648_11712++screenA606900Rows11712_11776
theorem screenA606900Block11648_11776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11648 screenA606900Boundary11776 screenA606900Rows11648_11776 :=
  screenA606900Block11648_11712.append screenA606900Block11712_11776

def screenA606900Rows11520_11776 : List CellEndpoint := screenA606900Rows11520_11648++screenA606900Rows11648_11776
theorem screenA606900Block11520_11776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11520 screenA606900Boundary11776 screenA606900Rows11520_11776 :=
  screenA606900Block11520_11648.append screenA606900Block11648_11776

def screenA606900Rows11264_11776 : List CellEndpoint := screenA606900Rows11264_11520++screenA606900Rows11520_11776
theorem screenA606900Block11264_11776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11264 screenA606900Boundary11776 screenA606900Rows11264_11776 :=
  screenA606900Block11264_11520.append screenA606900Block11520_11776

end V8.RealModel.ScreenGrid
