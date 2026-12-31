import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows07168_07200 : List CellEndpoint := [
  ⟨3793161,4057808⟩,
  ⟨3793092,4057743⟩,
  ⟨3793023,4057678⟩,
  ⟨3792953,4057613⟩,
  ⟨3792884,4057547⟩,
  ⟨3792814,4057482⟩,
  ⟨3792745,4057417⟩,
  ⟨3792676,4057352⟩,
  ⟨3792606,4057287⟩,
  ⟨3792537,4057222⟩,
  ⟨3792468,4057157⟩,
  ⟨3792398,4057092⟩,
  ⟨3792329,4057026⟩,
  ⟨3792260,4056961⟩,
  ⟨3792191,4056896⟩,
  ⟨3792121,4056831⟩,
  ⟨3792052,4056766⟩,
  ⟨3791983,4056701⟩,
  ⟨3791913,4056636⟩,
  ⟨3791844,4056571⟩,
  ⟨3791775,4056506⟩,
  ⟨3791706,4056441⟩,
  ⟨3791636,4056376⟩,
  ⟨3791567,4056311⟩,
  ⟨3791498,4056246⟩,
  ⟨3791429,4056181⟩,
  ⟨3791360,4056116⟩,
  ⟨3791290,4056051⟩,
  ⟨3791221,4055986⟩,
  ⟨3791152,4055921⟩,
  ⟨3791083,4055856⟩,
  ⟨3791014,4055791⟩
]

theorem screenA353500Block07168_07200 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07168 screenA353500Boundary07200 screenA353500Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7168 screenA353500Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07200_07232 : List CellEndpoint := [
  ⟨3790945,4055726⟩,
  ⟨3790876,4055662⟩,
  ⟨3790806,4055597⟩,
  ⟨3790737,4055532⟩,
  ⟨3790668,4055467⟩,
  ⟨3790599,4055402⟩,
  ⟨3790530,4055337⟩,
  ⟨3790461,4055272⟩,
  ⟨3790392,4055207⟩,
  ⟨3790323,4055142⟩,
  ⟨3790254,4055078⟩,
  ⟨3790185,4055013⟩,
  ⟨3790116,4054948⟩,
  ⟨3790047,4054883⟩,
  ⟨3789978,4054818⟩,
  ⟨3789909,4054754⟩,
  ⟨3789840,4054689⟩,
  ⟨3789771,4054624⟩,
  ⟨3789702,4054559⟩,
  ⟨3789633,4054494⟩,
  ⟨3789564,4054430⟩,
  ⟨3789495,4054365⟩,
  ⟨3789426,4054300⟩,
  ⟨3789357,4054235⟩,
  ⟨3789288,4054171⟩,
  ⟨3789219,4054106⟩,
  ⟨3789150,4054041⟩,
  ⟨3789081,4053977⟩,
  ⟨3789012,4053912⟩,
  ⟨3788943,4053847⟩,
  ⟨3788874,4053782⟩,
  ⟨3788806,4053718⟩
]

theorem screenA353500Block07200_07232 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07200 screenA353500Boundary07232 screenA353500Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7200 screenA353500Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07232_07264 : List CellEndpoint := [
  ⟨3788737,4053653⟩,
  ⟨3788668,4053588⟩,
  ⟨3788599,4053524⟩,
  ⟨3788530,4053459⟩,
  ⟨3788461,4053395⟩,
  ⟨3788392,4053330⟩,
  ⟨3788324,4053265⟩,
  ⟨3788255,4053201⟩,
  ⟨3788186,4053136⟩,
  ⟨3788117,4053071⟩,
  ⟨3788048,4053007⟩,
  ⟨3787980,4052942⟩,
  ⟨3787911,4052878⟩,
  ⟨3787842,4052813⟩,
  ⟨3787773,4052749⟩,
  ⟨3787705,4052684⟩,
  ⟨3787636,4052620⟩,
  ⟨3787567,4052555⟩,
  ⟨3787498,4052490⟩,
  ⟨3787430,4052426⟩,
  ⟨3787361,4052361⟩,
  ⟨3787292,4052297⟩,
  ⟨3787224,4052232⟩,
  ⟨3787155,4052168⟩,
  ⟨3787086,4052104⟩,
  ⟨3787018,4052039⟩,
  ⟨3786949,4051975⟩,
  ⟨3786880,4051910⟩,
  ⟨3786812,4051846⟩,
  ⟨3786743,4051781⟩,
  ⟨3786674,4051717⟩,
  ⟨3786606,4051652⟩
]

theorem screenA353500Block07232_07264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07232 screenA353500Boundary07264 screenA353500Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7232 screenA353500Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07264_07296 : List CellEndpoint := [
  ⟨3786537,4051588⟩,
  ⟨3786469,4051524⟩,
  ⟨3786400,4051459⟩,
  ⟨3786331,4051395⟩,
  ⟨3786263,4051330⟩,
  ⟨3786194,4051266⟩,
  ⟨3786126,4051202⟩,
  ⟨3786057,4051137⟩,
  ⟨3785989,4051073⟩,
  ⟨3785920,4051009⟩,
  ⟨3785852,4050944⟩,
  ⟨3785783,4050880⟩,
  ⟨3785715,4050816⟩,
  ⟨3785646,4050751⟩,
  ⟨3785578,4050687⟩,
  ⟨3785509,4050623⟩,
  ⟨3785441,4050558⟩,
  ⟨3785372,4050494⟩,
  ⟨3785304,4050430⟩,
  ⟨3785235,4050366⟩,
  ⟨3785167,4050301⟩,
  ⟨3785098,4050237⟩,
  ⟨3785030,4050173⟩,
  ⟨3784962,4050109⟩,
  ⟨3784893,4050044⟩,
  ⟨3784825,4049980⟩,
  ⟨3784756,4049916⟩,
  ⟨3784688,4049852⟩,
  ⟨3784620,4049788⟩,
  ⟨3784551,4049723⟩,
  ⟨3784483,4049659⟩,
  ⟨3784414,4049595⟩
]

theorem screenA353500Block07264_07296 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07264 screenA353500Boundary07296 screenA353500Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7264 screenA353500Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07296_07328 : List CellEndpoint := [
  ⟨3784346,4049531⟩,
  ⟨3784278,4049467⟩,
  ⟨3784209,4049403⟩,
  ⟨3784141,4049339⟩,
  ⟨3784073,4049274⟩,
  ⟨3784004,4049210⟩,
  ⟨3783936,4049146⟩,
  ⟨3783868,4049082⟩,
  ⟨3783800,4049018⟩,
  ⟨3783731,4048954⟩,
  ⟨3783663,4048890⟩,
  ⟨3783595,4048826⟩,
  ⟨3783526,4048762⟩,
  ⟨3783458,4048698⟩,
  ⟨3783390,4048634⟩,
  ⟨3783322,4048570⟩,
  ⟨3783254,4048506⟩,
  ⟨3783185,4048442⟩,
  ⟨3783117,4048377⟩,
  ⟨3783049,4048313⟩,
  ⟨3782981,4048249⟩,
  ⟨3782913,4048185⟩,
  ⟨3782844,4048121⟩,
  ⟨3782776,4048058⟩,
  ⟨3782708,4047994⟩,
  ⟨3782640,4047930⟩,
  ⟨3782572,4047866⟩,
  ⟨3782504,4047802⟩,
  ⟨3782436,4047738⟩,
  ⟨3782367,4047674⟩,
  ⟨3782299,4047610⟩,
  ⟨3782231,4047546⟩
]

theorem screenA353500Block07296_07328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07296 screenA353500Boundary07328 screenA353500Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7296 screenA353500Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07328_07360 : List CellEndpoint := [
  ⟨3782163,4047482⟩,
  ⟨3782095,4047418⟩,
  ⟨3782027,4047354⟩,
  ⟨3781959,4047290⟩,
  ⟨3781891,4047227⟩,
  ⟨3781823,4047163⟩,
  ⟨3781755,4047099⟩,
  ⟨3781687,4047035⟩,
  ⟨3781619,4046971⟩,
  ⟨3781551,4046907⟩,
  ⟨3781483,4046843⟩,
  ⟨3781415,4046780⟩,
  ⟨3781347,4046716⟩,
  ⟨3781279,4046652⟩,
  ⟨3781211,4046588⟩,
  ⟨3781143,4046524⟩,
  ⟨3781075,4046461⟩,
  ⟨3781007,4046397⟩,
  ⟨3780939,4046333⟩,
  ⟨3780871,4046269⟩,
  ⟨3780803,4046206⟩,
  ⟨3780735,4046142⟩,
  ⟨3780667,4046078⟩,
  ⟨3780599,4046014⟩,
  ⟨3780531,4045951⟩,
  ⟨3780464,4045887⟩,
  ⟨3780396,4045823⟩,
  ⟨3780328,4045760⟩,
  ⟨3780260,4045696⟩,
  ⟨3780192,4045632⟩,
  ⟨3780124,4045568⟩,
  ⟨3780056,4045505⟩
]

theorem screenA353500Block07328_07360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07328 screenA353500Boundary07360 screenA353500Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7328 screenA353500Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07360_07392 : List CellEndpoint := [
  ⟨3779989,4045441⟩,
  ⟨3779921,4045377⟩,
  ⟨3779853,4045314⟩,
  ⟨3779785,4045250⟩,
  ⟨3779717,4045187⟩,
  ⟨3779649,4045123⟩,
  ⟨3779582,4045059⟩,
  ⟨3779514,4044996⟩,
  ⟨3779446,4044932⟩,
  ⟨3779378,4044869⟩,
  ⟨3779311,4044805⟩,
  ⟨3779243,4044741⟩,
  ⟨3779175,4044678⟩,
  ⟨3779107,4044614⟩,
  ⟨3779040,4044551⟩,
  ⟨3778972,4044487⟩,
  ⟨3778904,4044424⟩,
  ⟨3778837,4044360⟩,
  ⟨3778769,4044297⟩,
  ⟨3778701,4044233⟩,
  ⟨3778634,4044170⟩,
  ⟨3778566,4044106⟩,
  ⟨3778498,4044043⟩,
  ⟨3778431,4043979⟩,
  ⟨3778363,4043916⟩,
  ⟨3778295,4043852⟩,
  ⟨3778228,4043789⟩,
  ⟨3778160,4043725⟩,
  ⟨3778093,4043662⟩,
  ⟨3778025,4043598⟩,
  ⟨3777957,4043535⟩,
  ⟨3777890,4043472⟩
]

theorem screenA353500Block07360_07392 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07360 screenA353500Boundary07392 screenA353500Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7360 screenA353500Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07392_07424 : List CellEndpoint := [
  ⟨3777822,4043408⟩,
  ⟨3777755,4043345⟩,
  ⟨3777687,4043281⟩,
  ⟨3777619,4043218⟩,
  ⟨3777552,4043155⟩,
  ⟨3777484,4043091⟩,
  ⟨3777417,4043028⟩,
  ⟨3777349,4042964⟩,
  ⟨3777282,4042901⟩,
  ⟨3777214,4042838⟩,
  ⟨3777147,4042774⟩,
  ⟨3777079,4042711⟩,
  ⟨3777012,4042648⟩,
  ⟨3776944,4042584⟩,
  ⟨3776877,4042521⟩,
  ⟨3776809,4042458⟩,
  ⟨3776742,4042395⟩,
  ⟨3776675,4042331⟩,
  ⟨3776607,4042268⟩,
  ⟨3776540,4042205⟩,
  ⟨3776472,4042142⟩,
  ⟨3776405,4042078⟩,
  ⟨3776337,4042015⟩,
  ⟨3776270,4041952⟩,
  ⟨3776203,4041889⟩,
  ⟨3776135,4041825⟩,
  ⟨3776068,4041762⟩,
  ⟨3776001,4041699⟩,
  ⟨3775933,4041636⟩,
  ⟨3775866,4041573⟩,
  ⟨3775798,4041509⟩,
  ⟨3775731,4041446⟩
]

theorem screenA353500Block07392_07424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07392 screenA353500Boundary07424 screenA353500Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7392 screenA353500Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07424_07456 : List CellEndpoint := [
  ⟨3775664,4041383⟩,
  ⟨3775596,4041320⟩,
  ⟨3775529,4041257⟩,
  ⟨3775462,4041194⟩,
  ⟨3775395,4041130⟩,
  ⟨3775327,4041067⟩,
  ⟨3775260,4041004⟩,
  ⟨3775193,4040941⟩,
  ⟨3775125,4040878⟩,
  ⟨3775058,4040815⟩,
  ⟨3774991,4040752⟩,
  ⟨3774924,4040689⟩,
  ⟨3774856,4040626⟩,
  ⟨3774789,4040563⟩,
  ⟨3774722,4040499⟩,
  ⟨3774655,4040436⟩,
  ⟨3774588,4040373⟩,
  ⟨3774520,4040310⟩,
  ⟨3774453,4040247⟩,
  ⟨3774386,4040184⟩,
  ⟨3774319,4040121⟩,
  ⟨3774252,4040058⟩,
  ⟨3774184,4039995⟩,
  ⟨3774117,4039932⟩,
  ⟨3774050,4039869⟩,
  ⟨3773983,4039806⟩,
  ⟨3773916,4039743⟩,
  ⟨3773849,4039680⟩,
  ⟨3773782,4039617⟩,
  ⟨3773715,4039554⟩,
  ⟨3773648,4039492⟩,
  ⟨3773580,4039429⟩
]

theorem screenA353500Block07424_07456 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07424 screenA353500Boundary07456 screenA353500Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7424 screenA353500Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07456_07488 : List CellEndpoint := [
  ⟨3773513,4039366⟩,
  ⟨3773446,4039303⟩,
  ⟨3773379,4039240⟩,
  ⟨3773312,4039177⟩,
  ⟨3773245,4039114⟩,
  ⟨3773178,4039051⟩,
  ⟨3773111,4038988⟩,
  ⟨3773044,4038925⟩,
  ⟨3772977,4038863⟩,
  ⟨3772910,4038800⟩,
  ⟨3772843,4038737⟩,
  ⟨3772776,4038674⟩,
  ⟨3772709,4038611⟩,
  ⟨3772642,4038548⟩,
  ⟨3772575,4038486⟩,
  ⟨3772508,4038423⟩,
  ⟨3772441,4038360⟩,
  ⟨3772374,4038297⟩,
  ⟨3772307,4038234⟩,
  ⟨3772240,4038172⟩,
  ⟨3772173,4038109⟩,
  ⟨3772107,4038046⟩,
  ⟨3772040,4037983⟩,
  ⟨3771973,4037920⟩,
  ⟨3771906,4037858⟩,
  ⟨3771839,4037795⟩,
  ⟨3771772,4037732⟩,
  ⟨3771705,4037670⟩,
  ⟨3771638,4037607⟩,
  ⟨3771572,4037544⟩,
  ⟨3771505,4037481⟩,
  ⟨3771438,4037419⟩
]

theorem screenA353500Block07456_07488 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07456 screenA353500Boundary07488 screenA353500Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7456 screenA353500Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07488_07520 : List CellEndpoint := [
  ⟨3771371,4037356⟩,
  ⟨3771304,4037293⟩,
  ⟨3771237,4037231⟩,
  ⟨3771171,4037168⟩,
  ⟨3771104,4037105⟩,
  ⟨3771037,4037043⟩,
  ⟨3770970,4036980⟩,
  ⟨3770904,4036917⟩,
  ⟨3770837,4036855⟩,
  ⟨3770770,4036792⟩,
  ⟨3770703,4036730⟩,
  ⟨3770637,4036667⟩,
  ⟨3770570,4036604⟩,
  ⟨3770503,4036542⟩,
  ⟨3770436,4036479⟩,
  ⟨3770370,4036417⟩,
  ⟨3770303,4036354⟩,
  ⟨3770236,4036292⟩,
  ⟨3770170,4036229⟩,
  ⟨3770103,4036166⟩,
  ⟨3770036,4036104⟩,
  ⟨3769969,4036041⟩,
  ⟨3769903,4035979⟩,
  ⟨3769836,4035916⟩,
  ⟨3769770,4035854⟩,
  ⟨3769703,4035791⟩,
  ⟨3769636,4035729⟩,
  ⟨3769570,4035666⟩,
  ⟨3769503,4035604⟩,
  ⟨3769436,4035541⟩,
  ⟨3769370,4035479⟩,
  ⟨3769303,4035417⟩
]

theorem screenA353500Block07488_07520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07488 screenA353500Boundary07520 screenA353500Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7488 screenA353500Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07520_07552 : List CellEndpoint := [
  ⟨3769237,4035354⟩,
  ⟨3769170,4035292⟩,
  ⟨3769103,4035229⟩,
  ⟨3769037,4035167⟩,
  ⟨3768970,4035104⟩,
  ⟨3768904,4035042⟩,
  ⟨3768837,4034980⟩,
  ⟨3768771,4034917⟩,
  ⟨3768704,4034855⟩,
  ⟨3768638,4034792⟩,
  ⟨3768571,4034730⟩,
  ⟨3768505,4034668⟩,
  ⟨3768438,4034605⟩,
  ⟨3768372,4034543⟩,
  ⟨3768305,4034481⟩,
  ⟨3768239,4034418⟩,
  ⟨3768172,4034356⟩,
  ⟨3768106,4034294⟩,
  ⟨3768039,4034231⟩,
  ⟨3767973,4034169⟩,
  ⟨3767907,4034107⟩,
  ⟨3767840,4034044⟩,
  ⟨3767774,4033982⟩,
  ⟨3767707,4033920⟩,
  ⟨3767641,4033858⟩,
  ⟨3767575,4033795⟩,
  ⟨3767508,4033733⟩,
  ⟨3767442,4033671⟩,
  ⟨3767375,4033609⟩,
  ⟨3767309,4033546⟩,
  ⟨3767243,4033484⟩,
  ⟨3767176,4033422⟩
]

theorem screenA353500Block07520_07552 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07520 screenA353500Boundary07552 screenA353500Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7520 screenA353500Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07552_07584 : List CellEndpoint := [
  ⟨3767110,4033360⟩,
  ⟨3767044,4033298⟩,
  ⟨3766977,4033235⟩,
  ⟨3766911,4033173⟩,
  ⟨3766845,4033111⟩,
  ⟨3766778,4033049⟩,
  ⟨3766712,4032987⟩,
  ⟨3766646,4032925⟩,
  ⟨3766579,4032862⟩,
  ⟨3766513,4032800⟩,
  ⟨3766447,4032738⟩,
  ⟨3766381,4032676⟩,
  ⟨3766314,4032614⟩,
  ⟨3766248,4032552⟩,
  ⟨3766182,4032490⟩,
  ⟨3766116,4032428⟩,
  ⟨3766049,4032365⟩,
  ⟨3765983,4032303⟩,
  ⟨3765917,4032241⟩,
  ⟨3765851,4032179⟩,
  ⟨3765785,4032117⟩,
  ⟨3765718,4032055⟩,
  ⟨3765652,4031993⟩,
  ⟨3765586,4031931⟩,
  ⟨3765520,4031869⟩,
  ⟨3765454,4031807⟩,
  ⟨3765388,4031745⟩,
  ⟨3765322,4031683⟩,
  ⟨3765255,4031621⟩,
  ⟨3765189,4031559⟩,
  ⟨3765123,4031497⟩,
  ⟨3765057,4031435⟩
]

theorem screenA353500Block07552_07584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07552 screenA353500Boundary07584 screenA353500Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7552 screenA353500Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07584_07616 : List CellEndpoint := [
  ⟨3764991,4031373⟩,
  ⟨3764925,4031311⟩,
  ⟨3764859,4031249⟩,
  ⟨3764793,4031187⟩,
  ⟨3764727,4031125⟩,
  ⟨3764661,4031063⟩,
  ⟨3764595,4031001⟩,
  ⟨3764529,4030939⟩,
  ⟨3764462,4030877⟩,
  ⟨3764396,4030816⟩,
  ⟨3764330,4030754⟩,
  ⟨3764264,4030692⟩,
  ⟨3764198,4030630⟩,
  ⟨3764132,4030568⟩,
  ⟨3764066,4030506⟩,
  ⟨3764000,4030444⟩,
  ⟨3763934,4030382⟩,
  ⟨3763868,4030321⟩,
  ⟨3763803,4030259⟩,
  ⟨3763737,4030197⟩,
  ⟨3763671,4030135⟩,
  ⟨3763605,4030073⟩,
  ⟨3763539,4030011⟩,
  ⟨3763473,4029950⟩,
  ⟨3763407,4029888⟩,
  ⟨3763341,4029826⟩,
  ⟨3763275,4029764⟩,
  ⟨3763209,4029702⟩,
  ⟨3763143,4029641⟩,
  ⟨3763077,4029579⟩,
  ⟨3763012,4029517⟩,
  ⟨3762946,4029455⟩
]

theorem screenA353500Block07584_07616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07584 screenA353500Boundary07616 screenA353500Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7584 screenA353500Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07616_07648 : List CellEndpoint := [
  ⟨3762880,4029394⟩,
  ⟨3762814,4029332⟩,
  ⟨3762748,4029270⟩,
  ⟨3762682,4029209⟩,
  ⟨3762616,4029147⟩,
  ⟨3762551,4029085⟩,
  ⟨3762485,4029023⟩,
  ⟨3762419,4028962⟩,
  ⟨3762353,4028900⟩,
  ⟨3762287,4028838⟩,
  ⟨3762222,4028777⟩,
  ⟨3762156,4028715⟩,
  ⟨3762090,4028653⟩,
  ⟨3762024,4028592⟩,
  ⟨3761959,4028530⟩,
  ⟨3761893,4028468⟩,
  ⟨3761827,4028407⟩,
  ⟨3761761,4028345⟩,
  ⟨3761696,4028284⟩,
  ⟨3761630,4028222⟩,
  ⟨3761564,4028160⟩,
  ⟨3761499,4028099⟩,
  ⟨3761433,4028037⟩,
  ⟨3761367,4027976⟩,
  ⟨3761301,4027914⟩,
  ⟨3761236,4027853⟩,
  ⟨3761170,4027791⟩,
  ⟨3761104,4027729⟩,
  ⟨3761039,4027668⟩,
  ⟨3760973,4027606⟩,
  ⟨3760908,4027545⟩,
  ⟨3760842,4027483⟩
]

theorem screenA353500Block07616_07648 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07616 screenA353500Boundary07648 screenA353500Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7616 screenA353500Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07648_07680 : List CellEndpoint := [
  ⟨3760776,4027422⟩,
  ⟨3760711,4027360⟩,
  ⟨3760645,4027299⟩,
  ⟨3760579,4027237⟩,
  ⟨3760514,4027176⟩,
  ⟨3760448,4027114⟩,
  ⟨3760383,4027053⟩,
  ⟨3760317,4026991⟩,
  ⟨3760252,4026930⟩,
  ⟨3760186,4026869⟩,
  ⟨3760120,4026807⟩,
  ⟨3760055,4026746⟩,
  ⟨3759989,4026684⟩,
  ⟨3759924,4026623⟩,
  ⟨3759858,4026561⟩,
  ⟨3759793,4026500⟩,
  ⟨3759727,4026439⟩,
  ⟨3759662,4026377⟩,
  ⟨3759596,4026316⟩,
  ⟨3759531,4026255⟩,
  ⟨3759465,4026193⟩,
  ⟨3759400,4026132⟩,
  ⟨3759334,4026070⟩,
  ⟨3759269,4026009⟩,
  ⟨3759204,4025948⟩,
  ⟨3759138,4025886⟩,
  ⟨3759073,4025825⟩,
  ⟨3759007,4025764⟩,
  ⟨3758942,4025702⟩,
  ⟨3758876,4025641⟩,
  ⟨3758811,4025580⟩,
  ⟨3758746,4025519⟩
]

theorem screenA353500Block07648_07680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07648 screenA353500Boundary07680 screenA353500Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7648 screenA353500Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07168_07232 : List CellEndpoint := screenA353500Rows07168_07200++screenA353500Rows07200_07232
theorem screenA353500Block07168_07232 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07168 screenA353500Boundary07232 screenA353500Rows07168_07232 :=
  screenA353500Block07168_07200.append screenA353500Block07200_07232

def screenA353500Rows07232_07296 : List CellEndpoint := screenA353500Rows07232_07264++screenA353500Rows07264_07296
theorem screenA353500Block07232_07296 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07232 screenA353500Boundary07296 screenA353500Rows07232_07296 :=
  screenA353500Block07232_07264.append screenA353500Block07264_07296

def screenA353500Rows07168_07296 : List CellEndpoint := screenA353500Rows07168_07232++screenA353500Rows07232_07296
theorem screenA353500Block07168_07296 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07168 screenA353500Boundary07296 screenA353500Rows07168_07296 :=
  screenA353500Block07168_07232.append screenA353500Block07232_07296

def screenA353500Rows07296_07360 : List CellEndpoint := screenA353500Rows07296_07328++screenA353500Rows07328_07360
theorem screenA353500Block07296_07360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07296 screenA353500Boundary07360 screenA353500Rows07296_07360 :=
  screenA353500Block07296_07328.append screenA353500Block07328_07360

def screenA353500Rows07360_07424 : List CellEndpoint := screenA353500Rows07360_07392++screenA353500Rows07392_07424
theorem screenA353500Block07360_07424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07360 screenA353500Boundary07424 screenA353500Rows07360_07424 :=
  screenA353500Block07360_07392.append screenA353500Block07392_07424

def screenA353500Rows07296_07424 : List CellEndpoint := screenA353500Rows07296_07360++screenA353500Rows07360_07424
theorem screenA353500Block07296_07424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07296 screenA353500Boundary07424 screenA353500Rows07296_07424 :=
  screenA353500Block07296_07360.append screenA353500Block07360_07424

def screenA353500Rows07168_07424 : List CellEndpoint := screenA353500Rows07168_07296++screenA353500Rows07296_07424
theorem screenA353500Block07168_07424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07168 screenA353500Boundary07424 screenA353500Rows07168_07424 :=
  screenA353500Block07168_07296.append screenA353500Block07296_07424

def screenA353500Rows07424_07488 : List CellEndpoint := screenA353500Rows07424_07456++screenA353500Rows07456_07488
theorem screenA353500Block07424_07488 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07424 screenA353500Boundary07488 screenA353500Rows07424_07488 :=
  screenA353500Block07424_07456.append screenA353500Block07456_07488

def screenA353500Rows07488_07552 : List CellEndpoint := screenA353500Rows07488_07520++screenA353500Rows07520_07552
theorem screenA353500Block07488_07552 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07488 screenA353500Boundary07552 screenA353500Rows07488_07552 :=
  screenA353500Block07488_07520.append screenA353500Block07520_07552

def screenA353500Rows07424_07552 : List CellEndpoint := screenA353500Rows07424_07488++screenA353500Rows07488_07552
theorem screenA353500Block07424_07552 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07424 screenA353500Boundary07552 screenA353500Rows07424_07552 :=
  screenA353500Block07424_07488.append screenA353500Block07488_07552

def screenA353500Rows07552_07616 : List CellEndpoint := screenA353500Rows07552_07584++screenA353500Rows07584_07616
theorem screenA353500Block07552_07616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07552 screenA353500Boundary07616 screenA353500Rows07552_07616 :=
  screenA353500Block07552_07584.append screenA353500Block07584_07616

def screenA353500Rows07616_07680 : List CellEndpoint := screenA353500Rows07616_07648++screenA353500Rows07648_07680
theorem screenA353500Block07616_07680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07616 screenA353500Boundary07680 screenA353500Rows07616_07680 :=
  screenA353500Block07616_07648.append screenA353500Block07648_07680

def screenA353500Rows07552_07680 : List CellEndpoint := screenA353500Rows07552_07616++screenA353500Rows07616_07680
theorem screenA353500Block07552_07680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07552 screenA353500Boundary07680 screenA353500Rows07552_07680 :=
  screenA353500Block07552_07616.append screenA353500Block07616_07680

def screenA353500Rows07424_07680 : List CellEndpoint := screenA353500Rows07424_07552++screenA353500Rows07552_07680
theorem screenA353500Block07424_07680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07424 screenA353500Boundary07680 screenA353500Rows07424_07680 :=
  screenA353500Block07424_07552.append screenA353500Block07552_07680

def screenA353500Rows07168_07680 : List CellEndpoint := screenA353500Rows07168_07424++screenA353500Rows07424_07680
theorem screenA353500Block07168_07680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07168 screenA353500Boundary07680 screenA353500Rows07168_07680 :=
  screenA353500Block07168_07424.append screenA353500Block07424_07680

end V8.RealModel.ScreenGrid
