import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows08192_08224 : List CellEndpoint := [
  ⟨3462458,3748908⟩,
  ⟨3462391,3748847⟩,
  ⟨3462325,3748786⟩,
  ⟨3462259,3748724⟩,
  ⟨3462192,3748663⟩,
  ⟨3462126,3748602⟩,
  ⟨3462059,3748541⟩,
  ⟨3461993,3748480⟩,
  ⟨3461927,3748418⟩,
  ⟨3461860,3748357⟩,
  ⟨3461794,3748296⟩,
  ⟨3461728,3748235⟩,
  ⟨3461661,3748174⟩,
  ⟨3461595,3748112⟩,
  ⟨3461529,3748051⟩,
  ⟨3461463,3747990⟩,
  ⟨3461396,3747929⟩,
  ⟨3461330,3747868⟩,
  ⟨3461264,3747807⟩,
  ⟨3461197,3747746⟩,
  ⟨3461131,3747685⟩,
  ⟨3461065,3747623⟩,
  ⟨3460999,3747562⟩,
  ⟨3460932,3747501⟩,
  ⟨3460866,3747440⟩,
  ⟨3460800,3747379⟩,
  ⟨3460734,3747318⟩,
  ⟨3460667,3747257⟩,
  ⟨3460601,3747196⟩,
  ⟨3460535,3747135⟩,
  ⟨3460469,3747074⟩,
  ⟨3460403,3747013⟩
]

theorem screenA135500Block08192_08224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary08224 screenA135500Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8192 screenA135500Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08224_08256 : List CellEndpoint := [
  ⟨3460336,3746952⟩,
  ⟨3460270,3746891⟩,
  ⟨3460204,3746830⟩,
  ⟨3460138,3746769⟩,
  ⟨3460072,3746708⟩,
  ⟨3460006,3746647⟩,
  ⟨3459939,3746586⟩,
  ⟨3459873,3746525⟩,
  ⟨3459807,3746464⟩,
  ⟨3459741,3746403⟩,
  ⟨3459675,3746342⟩,
  ⟨3459609,3746281⟩,
  ⟨3459543,3746220⟩,
  ⟨3459477,3746159⟩,
  ⟨3459410,3746098⟩,
  ⟨3459344,3746037⟩,
  ⟨3459278,3745976⟩,
  ⟨3459212,3745915⟩,
  ⟨3459146,3745854⟩,
  ⟨3459080,3745793⟩,
  ⟨3459014,3745733⟩,
  ⟨3458948,3745672⟩,
  ⟨3458882,3745611⟩,
  ⟨3458816,3745550⟩,
  ⟨3458750,3745489⟩,
  ⟨3458684,3745428⟩,
  ⟨3458618,3745367⟩,
  ⟨3458552,3745306⟩,
  ⟨3458486,3745246⟩,
  ⟨3458420,3745185⟩,
  ⟨3458354,3745124⟩,
  ⟨3458288,3745063⟩
]

theorem screenA135500Block08224_08256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08224 screenA135500Boundary08256 screenA135500Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8224 screenA135500Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08256_08288 : List CellEndpoint := [
  ⟨3458222,3745002⟩,
  ⟨3458156,3744941⟩,
  ⟨3458090,3744881⟩,
  ⟨3458024,3744820⟩,
  ⟨3457958,3744759⟩,
  ⟨3457892,3744698⟩,
  ⟨3457826,3744637⟩,
  ⟨3457760,3744577⟩,
  ⟨3457694,3744516⟩,
  ⟨3457628,3744455⟩,
  ⟨3457562,3744394⟩,
  ⟨3457497,3744334⟩,
  ⟨3457431,3744273⟩,
  ⟨3457365,3744212⟩,
  ⟨3457299,3744151⟩,
  ⟨3457233,3744091⟩,
  ⟨3457167,3744030⟩,
  ⟨3457101,3743969⟩,
  ⟨3457035,3743909⟩,
  ⟨3456970,3743848⟩,
  ⟨3456904,3743787⟩,
  ⟨3456838,3743726⟩,
  ⟨3456772,3743666⟩,
  ⟨3456706,3743605⟩,
  ⟨3456640,3743544⟩,
  ⟨3456575,3743484⟩,
  ⟨3456509,3743423⟩,
  ⟨3456443,3743363⟩,
  ⟨3456377,3743302⟩,
  ⟨3456311,3743241⟩,
  ⟨3456246,3743181⟩,
  ⟨3456180,3743120⟩
]

theorem screenA135500Block08256_08288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08256 screenA135500Boundary08288 screenA135500Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8256 screenA135500Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08288_08320 : List CellEndpoint := [
  ⟨3456114,3743059⟩,
  ⟨3456048,3742999⟩,
  ⟨3455982,3742938⟩,
  ⟨3455917,3742878⟩,
  ⟨3455851,3742817⟩,
  ⟨3455785,3742756⟩,
  ⟨3455720,3742696⟩,
  ⟨3455654,3742635⟩,
  ⟨3455588,3742575⟩,
  ⟨3455522,3742514⟩,
  ⟨3455457,3742454⟩,
  ⟨3455391,3742393⟩,
  ⟨3455325,3742332⟩,
  ⟨3455260,3742272⟩,
  ⟨3455194,3742211⟩,
  ⟨3455128,3742151⟩,
  ⟨3455063,3742090⟩,
  ⟨3454997,3742030⟩,
  ⟨3454931,3741969⟩,
  ⟨3454866,3741909⟩,
  ⟨3454800,3741848⟩,
  ⟨3454734,3741788⟩,
  ⟨3454669,3741727⟩,
  ⟨3454603,3741667⟩,
  ⟨3454537,3741607⟩,
  ⟨3454472,3741546⟩,
  ⟨3454406,3741486⟩,
  ⟨3454341,3741425⟩,
  ⟨3454275,3741365⟩,
  ⟨3454209,3741304⟩,
  ⟨3454144,3741244⟩,
  ⟨3454078,3741183⟩
]

theorem screenA135500Block08288_08320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08288 screenA135500Boundary08320 screenA135500Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8288 screenA135500Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08320_08352 : List CellEndpoint := [
  ⟨3454013,3741123⟩,
  ⟨3453947,3741063⟩,
  ⟨3453882,3741002⟩,
  ⟨3453816,3740942⟩,
  ⟨3453751,3740882⟩,
  ⟨3453685,3740821⟩,
  ⟨3453620,3740761⟩,
  ⟨3453554,3740700⟩,
  ⟨3453488,3740640⟩,
  ⟨3453423,3740580⟩,
  ⟨3453357,3740519⟩,
  ⟨3453292,3740459⟩,
  ⟨3453227,3740399⟩,
  ⟨3453161,3740338⟩,
  ⟨3453096,3740278⟩,
  ⟨3453030,3740218⟩,
  ⟨3452965,3740157⟩,
  ⟨3452899,3740097⟩,
  ⟨3452834,3740037⟩,
  ⟨3452768,3739977⟩,
  ⟨3452703,3739916⟩,
  ⟨3452637,3739856⟩,
  ⟨3452572,3739796⟩,
  ⟨3452507,3739735⟩,
  ⟨3452441,3739675⟩,
  ⟨3452376,3739615⟩,
  ⟨3452310,3739555⟩,
  ⟨3452245,3739494⟩,
  ⟨3452180,3739434⟩,
  ⟨3452114,3739374⟩,
  ⟨3452049,3739314⟩,
  ⟨3451984,3739254⟩
]

theorem screenA135500Block08320_08352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08320 screenA135500Boundary08352 screenA135500Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8320 screenA135500Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08352_08384 : List CellEndpoint := [
  ⟨3451918,3739193⟩,
  ⟨3451853,3739133⟩,
  ⟨3451788,3739073⟩,
  ⟨3451722,3739013⟩,
  ⟨3451657,3738953⟩,
  ⟨3451592,3738892⟩,
  ⟨3451526,3738832⟩,
  ⟨3451461,3738772⟩,
  ⟨3451396,3738712⟩,
  ⟨3451330,3738652⟩,
  ⟨3451265,3738592⟩,
  ⟨3451200,3738531⟩,
  ⟨3451134,3738471⟩,
  ⟨3451069,3738411⟩,
  ⟨3451004,3738351⟩,
  ⟨3450939,3738291⟩,
  ⟨3450873,3738231⟩,
  ⟨3450808,3738171⟩,
  ⟨3450743,3738111⟩,
  ⟨3450678,3738051⟩,
  ⟨3450612,3737991⟩,
  ⟨3450547,3737930⟩,
  ⟨3450482,3737870⟩,
  ⟨3450417,3737810⟩,
  ⟨3450351,3737750⟩,
  ⟨3450286,3737690⟩,
  ⟨3450221,3737630⟩,
  ⟨3450156,3737570⟩,
  ⟨3450091,3737510⟩,
  ⟨3450026,3737450⟩,
  ⟨3449960,3737390⟩,
  ⟨3449895,3737330⟩
]

theorem screenA135500Block08352_08384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08352 screenA135500Boundary08384 screenA135500Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8352 screenA135500Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08384_08416 : List CellEndpoint := [
  ⟨3449830,3737270⟩,
  ⟨3449765,3737210⟩,
  ⟨3449700,3737150⟩,
  ⟨3449635,3737090⟩,
  ⟨3449569,3737030⟩,
  ⟨3449504,3736970⟩,
  ⟨3449439,3736910⟩,
  ⟨3449374,3736850⟩,
  ⟨3449309,3736790⟩,
  ⟨3449244,3736730⟩,
  ⟨3449179,3736670⟩,
  ⟨3449114,3736610⟩,
  ⟨3449049,3736551⟩,
  ⟨3448984,3736491⟩,
  ⟨3448919,3736431⟩,
  ⟨3448854,3736371⟩,
  ⟨3448788,3736311⟩,
  ⟨3448723,3736251⟩,
  ⟨3448658,3736191⟩,
  ⟨3448593,3736131⟩,
  ⟨3448528,3736071⟩,
  ⟨3448463,3736011⟩,
  ⟨3448398,3735952⟩,
  ⟨3448333,3735892⟩,
  ⟨3448268,3735832⟩,
  ⟨3448203,3735772⟩,
  ⟨3448138,3735712⟩,
  ⟨3448073,3735652⟩,
  ⟨3448008,3735593⟩,
  ⟨3447943,3735533⟩,
  ⟨3447878,3735473⟩,
  ⟨3447813,3735413⟩
]

theorem screenA135500Block08384_08416 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08384 screenA135500Boundary08416 screenA135500Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8384 screenA135500Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08416_08448 : List CellEndpoint := [
  ⟨3447748,3735353⟩,
  ⟨3447683,3735293⟩,
  ⟨3447619,3735234⟩,
  ⟨3447554,3735174⟩,
  ⟨3447489,3735114⟩,
  ⟨3447424,3735054⟩,
  ⟨3447359,3734995⟩,
  ⟨3447294,3734935⟩,
  ⟨3447229,3734875⟩,
  ⟨3447164,3734815⟩,
  ⟨3447099,3734756⟩,
  ⟨3447034,3734696⟩,
  ⟨3446969,3734636⟩,
  ⟨3446905,3734576⟩,
  ⟨3446840,3734517⟩,
  ⟨3446775,3734457⟩,
  ⟨3446710,3734397⟩,
  ⟨3446645,3734338⟩,
  ⟨3446580,3734278⟩,
  ⟨3446515,3734218⟩,
  ⟨3446451,3734159⟩,
  ⟨3446386,3734099⟩,
  ⟨3446321,3734039⟩,
  ⟨3446256,3733980⟩,
  ⟨3446191,3733920⟩,
  ⟨3446127,3733860⟩,
  ⟨3446062,3733801⟩,
  ⟨3445997,3733741⟩,
  ⟨3445932,3733681⟩,
  ⟨3445867,3733622⟩,
  ⟨3445803,3733562⟩,
  ⟨3445738,3733502⟩
]

theorem screenA135500Block08416_08448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08416 screenA135500Boundary08448 screenA135500Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8416 screenA135500Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08448_08480 : List CellEndpoint := [
  ⟨3445673,3733443⟩,
  ⟨3445608,3733383⟩,
  ⟨3445544,3733324⟩,
  ⟨3445479,3733264⟩,
  ⟨3445414,3733205⟩,
  ⟨3445350,3733145⟩,
  ⟨3445285,3733085⟩,
  ⟨3445220,3733026⟩,
  ⟨3445155,3732966⟩,
  ⟨3445091,3732907⟩,
  ⟨3445026,3732847⟩,
  ⟨3444961,3732788⟩,
  ⟨3444897,3732728⟩,
  ⟨3444832,3732669⟩,
  ⟨3444767,3732609⟩,
  ⟨3444703,3732550⟩,
  ⟨3444638,3732490⟩,
  ⟨3444573,3732431⟩,
  ⟨3444509,3732371⟩,
  ⟨3444444,3732312⟩,
  ⟨3444379,3732252⟩,
  ⟨3444315,3732193⟩,
  ⟨3444250,3732133⟩,
  ⟨3444186,3732074⟩,
  ⟨3444121,3732014⟩,
  ⟨3444056,3731955⟩,
  ⟨3443992,3731895⟩,
  ⟨3443927,3731836⟩,
  ⟨3443863,3731776⟩,
  ⟨3443798,3731717⟩,
  ⟨3443734,3731658⟩,
  ⟨3443669,3731598⟩
]

theorem screenA135500Block08448_08480 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08448 screenA135500Boundary08480 screenA135500Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8448 screenA135500Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08480_08512 : List CellEndpoint := [
  ⟨3443604,3731539⟩,
  ⟨3443540,3731479⟩,
  ⟨3443475,3731420⟩,
  ⟨3443411,3731361⟩,
  ⟨3443346,3731301⟩,
  ⟨3443282,3731242⟩,
  ⟨3443217,3731183⟩,
  ⟨3443153,3731123⟩,
  ⟨3443088,3731064⟩,
  ⟨3443024,3731004⟩,
  ⟨3442959,3730945⟩,
  ⟨3442895,3730886⟩,
  ⟨3442830,3730826⟩,
  ⟨3442766,3730767⟩,
  ⟨3442701,3730708⟩,
  ⟨3442637,3730648⟩,
  ⟨3442572,3730589⟩,
  ⟨3442508,3730530⟩,
  ⟨3442444,3730471⟩,
  ⟨3442379,3730411⟩,
  ⟨3442315,3730352⟩,
  ⟨3442250,3730293⟩,
  ⟨3442186,3730233⟩,
  ⟨3442121,3730174⟩,
  ⟨3442057,3730115⟩,
  ⟨3441993,3730056⟩,
  ⟨3441928,3729996⟩,
  ⟨3441864,3729937⟩,
  ⟨3441799,3729878⟩,
  ⟨3441735,3729819⟩,
  ⟨3441671,3729760⟩,
  ⟨3441606,3729700⟩
]

theorem screenA135500Block08480_08512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08480 screenA135500Boundary08512 screenA135500Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8480 screenA135500Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08512_08544 : List CellEndpoint := [
  ⟨3441542,3729641⟩,
  ⟨3441478,3729582⟩,
  ⟨3441413,3729523⟩,
  ⟨3441349,3729464⟩,
  ⟨3441285,3729404⟩,
  ⟨3441220,3729345⟩,
  ⟨3441156,3729286⟩,
  ⟨3441092,3729227⟩,
  ⟨3441027,3729168⟩,
  ⟨3440963,3729108⟩,
  ⟨3440899,3729049⟩,
  ⟨3440834,3728990⟩,
  ⟨3440770,3728931⟩,
  ⟨3440706,3728872⟩,
  ⟨3440642,3728813⟩,
  ⟨3440577,3728754⟩,
  ⟨3440513,3728695⟩,
  ⟨3440449,3728635⟩,
  ⟨3440385,3728576⟩,
  ⟨3440320,3728517⟩,
  ⟨3440256,3728458⟩,
  ⟨3440192,3728399⟩,
  ⟨3440128,3728340⟩,
  ⟨3440063,3728281⟩,
  ⟨3439999,3728222⟩,
  ⟨3439935,3728163⟩,
  ⟨3439871,3728104⟩,
  ⟨3439807,3728045⟩,
  ⟨3439742,3727986⟩,
  ⟨3439678,3727927⟩,
  ⟨3439614,3727868⟩,
  ⟨3439550,3727809⟩
]

theorem screenA135500Block08512_08544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08512 screenA135500Boundary08544 screenA135500Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8512 screenA135500Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08544_08576 : List CellEndpoint := [
  ⟨3439486,3727750⟩,
  ⟨3439422,3727691⟩,
  ⟨3439357,3727632⟩,
  ⟨3439293,3727573⟩,
  ⟨3439229,3727514⟩,
  ⟨3439165,3727455⟩,
  ⟨3439101,3727396⟩,
  ⟨3439037,3727337⟩,
  ⟨3438973,3727278⟩,
  ⟨3438909,3727219⟩,
  ⟨3438844,3727160⟩,
  ⟨3438780,3727101⟩,
  ⟨3438716,3727042⟩,
  ⟨3438652,3726983⟩,
  ⟨3438588,3726924⟩,
  ⟨3438524,3726865⟩,
  ⟨3438460,3726806⟩,
  ⟨3438396,3726747⟩,
  ⟨3438332,3726688⟩,
  ⟨3438268,3726630⟩,
  ⟨3438204,3726571⟩,
  ⟨3438140,3726512⟩,
  ⟨3438076,3726453⟩,
  ⟨3438012,3726394⟩,
  ⟨3437948,3726335⟩,
  ⟨3437884,3726276⟩,
  ⟨3437820,3726217⟩,
  ⟨3437756,3726159⟩,
  ⟨3437692,3726100⟩,
  ⟨3437628,3726041⟩,
  ⟨3437564,3725982⟩,
  ⟨3437500,3725923⟩
]

theorem screenA135500Block08544_08576 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08544 screenA135500Boundary08576 screenA135500Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8544 screenA135500Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08576_08608 : List CellEndpoint := [
  ⟨3437436,3725864⟩,
  ⟨3437372,3725806⟩,
  ⟨3437308,3725747⟩,
  ⟨3437244,3725688⟩,
  ⟨3437180,3725629⟩,
  ⟨3437116,3725570⟩,
  ⟨3437052,3725512⟩,
  ⟨3436988,3725453⟩,
  ⟨3436924,3725394⟩,
  ⟨3436860,3725335⟩,
  ⟨3436796,3725277⟩,
  ⟨3436732,3725218⟩,
  ⟨3436669,3725159⟩,
  ⟨3436605,3725100⟩,
  ⟨3436541,3725042⟩,
  ⟨3436477,3724983⟩,
  ⟨3436413,3724924⟩,
  ⟨3436349,3724865⟩,
  ⟨3436285,3724807⟩,
  ⟨3436222,3724748⟩,
  ⟨3436158,3724689⟩,
  ⟨3436094,3724631⟩,
  ⟨3436030,3724572⟩,
  ⟨3435966,3724513⟩,
  ⟨3435902,3724454⟩,
  ⟨3435839,3724396⟩,
  ⟨3435775,3724337⟩,
  ⟨3435711,3724278⟩,
  ⟨3435647,3724220⟩,
  ⟨3435583,3724161⟩,
  ⟨3435520,3724103⟩,
  ⟨3435456,3724044⟩
]

theorem screenA135500Block08576_08608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08576 screenA135500Boundary08608 screenA135500Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8576 screenA135500Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08608_08640 : List CellEndpoint := [
  ⟨3435392,3723985⟩,
  ⟨3435328,3723927⟩,
  ⟨3435264,3723868⟩,
  ⟨3435201,3723809⟩,
  ⟨3435137,3723751⟩,
  ⟨3435073,3723692⟩,
  ⟨3435009,3723634⟩,
  ⟨3434946,3723575⟩,
  ⟨3434882,3723516⟩,
  ⟨3434818,3723458⟩,
  ⟨3434755,3723399⟩,
  ⟨3434691,3723341⟩,
  ⟨3434627,3723282⟩,
  ⟨3434563,3723224⟩,
  ⟨3434500,3723165⟩,
  ⟨3434436,3723107⟩,
  ⟨3434372,3723048⟩,
  ⟨3434309,3722990⟩,
  ⟨3434245,3722931⟩,
  ⟨3434181,3722873⟩,
  ⟨3434118,3722814⟩,
  ⟨3434054,3722755⟩,
  ⟨3433990,3722697⟩,
  ⟨3433927,3722639⟩,
  ⟨3433863,3722580⟩,
  ⟨3433800,3722522⟩,
  ⟨3433736,3722463⟩,
  ⟨3433672,3722405⟩,
  ⟨3433609,3722346⟩,
  ⟨3433545,3722288⟩,
  ⟨3433482,3722229⟩,
  ⟨3433418,3722171⟩
]

theorem screenA135500Block08608_08640 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08608 screenA135500Boundary08640 screenA135500Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8608 screenA135500Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08640_08672 : List CellEndpoint := [
  ⟨3433354,3722112⟩,
  ⟨3433291,3722054⟩,
  ⟨3433227,3721996⟩,
  ⟨3433164,3721937⟩,
  ⟨3433100,3721879⟩,
  ⟨3433037,3721820⟩,
  ⟨3432973,3721762⟩,
  ⟨3432910,3721703⟩,
  ⟨3432846,3721645⟩,
  ⟨3432782,3721587⟩,
  ⟨3432719,3721528⟩,
  ⟨3432655,3721470⟩,
  ⟨3432592,3721412⟩,
  ⟨3432528,3721353⟩,
  ⟨3432465,3721295⟩,
  ⟨3432401,3721237⟩,
  ⟨3432338,3721178⟩,
  ⟨3432274,3721120⟩,
  ⟨3432211,3721062⟩,
  ⟨3432147,3721003⟩,
  ⟨3432084,3720945⟩,
  ⟨3432021,3720887⟩,
  ⟨3431957,3720828⟩,
  ⟨3431894,3720770⟩,
  ⟨3431830,3720712⟩,
  ⟨3431767,3720653⟩,
  ⟨3431703,3720595⟩,
  ⟨3431640,3720537⟩,
  ⟨3431576,3720479⟩,
  ⟨3431513,3720420⟩,
  ⟨3431450,3720362⟩,
  ⟨3431386,3720304⟩
]

theorem screenA135500Block08640_08672 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08640 screenA135500Boundary08672 screenA135500Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8640 screenA135500Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08672_08704 : List CellEndpoint := [
  ⟨3431323,3720246⟩,
  ⟨3431259,3720187⟩,
  ⟨3431196,3720129⟩,
  ⟨3431133,3720071⟩,
  ⟨3431069,3720013⟩,
  ⟨3431006,3719954⟩,
  ⟨3430943,3719896⟩,
  ⟨3430879,3719838⟩,
  ⟨3430816,3719780⟩,
  ⟨3430753,3719722⟩,
  ⟨3430689,3719663⟩,
  ⟨3430626,3719605⟩,
  ⟨3430563,3719547⟩,
  ⟨3430499,3719489⟩,
  ⟨3430436,3719431⟩,
  ⟨3430373,3719373⟩,
  ⟨3430309,3719314⟩,
  ⟨3430246,3719256⟩,
  ⟨3430183,3719198⟩,
  ⟨3430119,3719140⟩,
  ⟨3430056,3719082⟩,
  ⟨3429993,3719024⟩,
  ⟨3429930,3718966⟩,
  ⟨3429866,3718907⟩,
  ⟨3429803,3718849⟩,
  ⟨3429740,3718791⟩,
  ⟨3429677,3718733⟩,
  ⟨3429613,3718675⟩,
  ⟨3429550,3718617⟩,
  ⟨3429487,3718559⟩,
  ⟨3429424,3718501⟩,
  ⟨3429361,3718443⟩
]

theorem screenA135500Block08672_08704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08672 screenA135500Boundary08704 screenA135500Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 8672 screenA135500Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows08192_08256 : List CellEndpoint := screenA135500Rows08192_08224++screenA135500Rows08224_08256
theorem screenA135500Block08192_08256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary08256 screenA135500Rows08192_08256 :=
  screenA135500Block08192_08224.append screenA135500Block08224_08256

def screenA135500Rows08256_08320 : List CellEndpoint := screenA135500Rows08256_08288++screenA135500Rows08288_08320
theorem screenA135500Block08256_08320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08256 screenA135500Boundary08320 screenA135500Rows08256_08320 :=
  screenA135500Block08256_08288.append screenA135500Block08288_08320

def screenA135500Rows08192_08320 : List CellEndpoint := screenA135500Rows08192_08256++screenA135500Rows08256_08320
theorem screenA135500Block08192_08320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary08320 screenA135500Rows08192_08320 :=
  screenA135500Block08192_08256.append screenA135500Block08256_08320

def screenA135500Rows08320_08384 : List CellEndpoint := screenA135500Rows08320_08352++screenA135500Rows08352_08384
theorem screenA135500Block08320_08384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08320 screenA135500Boundary08384 screenA135500Rows08320_08384 :=
  screenA135500Block08320_08352.append screenA135500Block08352_08384

def screenA135500Rows08384_08448 : List CellEndpoint := screenA135500Rows08384_08416++screenA135500Rows08416_08448
theorem screenA135500Block08384_08448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08384 screenA135500Boundary08448 screenA135500Rows08384_08448 :=
  screenA135500Block08384_08416.append screenA135500Block08416_08448

def screenA135500Rows08320_08448 : List CellEndpoint := screenA135500Rows08320_08384++screenA135500Rows08384_08448
theorem screenA135500Block08320_08448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08320 screenA135500Boundary08448 screenA135500Rows08320_08448 :=
  screenA135500Block08320_08384.append screenA135500Block08384_08448

def screenA135500Rows08192_08448 : List CellEndpoint := screenA135500Rows08192_08320++screenA135500Rows08320_08448
theorem screenA135500Block08192_08448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary08448 screenA135500Rows08192_08448 :=
  screenA135500Block08192_08320.append screenA135500Block08320_08448

def screenA135500Rows08448_08512 : List CellEndpoint := screenA135500Rows08448_08480++screenA135500Rows08480_08512
theorem screenA135500Block08448_08512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08448 screenA135500Boundary08512 screenA135500Rows08448_08512 :=
  screenA135500Block08448_08480.append screenA135500Block08480_08512

def screenA135500Rows08512_08576 : List CellEndpoint := screenA135500Rows08512_08544++screenA135500Rows08544_08576
theorem screenA135500Block08512_08576 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08512 screenA135500Boundary08576 screenA135500Rows08512_08576 :=
  screenA135500Block08512_08544.append screenA135500Block08544_08576

def screenA135500Rows08448_08576 : List CellEndpoint := screenA135500Rows08448_08512++screenA135500Rows08512_08576
theorem screenA135500Block08448_08576 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08448 screenA135500Boundary08576 screenA135500Rows08448_08576 :=
  screenA135500Block08448_08512.append screenA135500Block08512_08576

def screenA135500Rows08576_08640 : List CellEndpoint := screenA135500Rows08576_08608++screenA135500Rows08608_08640
theorem screenA135500Block08576_08640 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08576 screenA135500Boundary08640 screenA135500Rows08576_08640 :=
  screenA135500Block08576_08608.append screenA135500Block08608_08640

def screenA135500Rows08640_08704 : List CellEndpoint := screenA135500Rows08640_08672++screenA135500Rows08672_08704
theorem screenA135500Block08640_08704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08640 screenA135500Boundary08704 screenA135500Rows08640_08704 :=
  screenA135500Block08640_08672.append screenA135500Block08672_08704

def screenA135500Rows08576_08704 : List CellEndpoint := screenA135500Rows08576_08640++screenA135500Rows08640_08704
theorem screenA135500Block08576_08704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08576 screenA135500Boundary08704 screenA135500Rows08576_08704 :=
  screenA135500Block08576_08640.append screenA135500Block08640_08704

def screenA135500Rows08448_08704 : List CellEndpoint := screenA135500Rows08448_08576++screenA135500Rows08576_08704
theorem screenA135500Block08448_08704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08448 screenA135500Boundary08704 screenA135500Rows08448_08704 :=
  screenA135500Block08448_08576.append screenA135500Block08576_08704

def screenA135500Rows08192_08704 : List CellEndpoint := screenA135500Rows08192_08448++screenA135500Rows08448_08704
theorem screenA135500Block08192_08704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary08704 screenA135500Rows08192_08704 :=
  screenA135500Block08192_08448.append screenA135500Block08448_08704

end V8.RealModel.ScreenGrid
