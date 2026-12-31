import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows04096_04128 : List CellEndpoint := [
  ⟨3800123,4064283⟩,
  ⟨3800002,4064169⟩,
  ⟨3799881,4064055⟩,
  ⟨3799760,4063941⟩,
  ⟨3799639,4063827⟩,
  ⟨3799518,4063714⟩,
  ⟨3799397,4063600⟩,
  ⟨3799276,4063486⟩,
  ⟨3799156,4063372⟩,
  ⟨3799035,4063259⟩,
  ⟨3798914,4063145⟩,
  ⟨3798793,4063031⟩,
  ⟨3798673,4062918⟩,
  ⟨3798552,4062804⟩,
  ⟨3798431,4062691⟩,
  ⟨3798311,4062577⟩,
  ⟨3798190,4062464⟩,
  ⟨3798069,4062350⟩,
  ⟨3797949,4062237⟩,
  ⟨3797828,4062123⟩,
  ⟨3797708,4062010⟩,
  ⟨3797587,4061896⟩,
  ⟨3797467,4061783⟩,
  ⟨3797347,4061670⟩,
  ⟨3797226,4061556⟩,
  ⟨3797106,4061443⟩,
  ⟨3796985,4061330⟩,
  ⟨3796865,4061217⟩,
  ⟨3796745,4061103⟩,
  ⟨3796625,4060990⟩,
  ⟨3796504,4060877⟩,
  ⟨3796384,4060764⟩
]

theorem screenA125000Block04096_04128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary04128 screenA125000Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4096 screenA125000Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04128_04160 : List CellEndpoint := [
  ⟨3796264,4060651⟩,
  ⟨3796144,4060538⟩,
  ⟨3796024,4060424⟩,
  ⟨3795903,4060311⟩,
  ⟨3795783,4060198⟩,
  ⟨3795663,4060085⟩,
  ⟨3795543,4059972⟩,
  ⟨3795423,4059860⟩,
  ⟨3795303,4059747⟩,
  ⟨3795183,4059634⟩,
  ⟨3795063,4059521⟩,
  ⟨3794944,4059408⟩,
  ⟨3794824,4059295⟩,
  ⟨3794704,4059182⟩,
  ⟨3794584,4059070⟩,
  ⟨3794464,4058957⟩,
  ⟨3794344,4058844⟩,
  ⟨3794225,4058731⟩,
  ⟨3794105,4058619⟩,
  ⟨3793985,4058506⟩,
  ⟨3793866,4058393⟩,
  ⟨3793746,4058281⟩,
  ⟨3793626,4058168⟩,
  ⟨3793507,4058056⟩,
  ⟨3793387,4057943⟩,
  ⟨3793268,4057831⟩,
  ⟨3793148,4057718⟩,
  ⟨3793028,4057606⟩,
  ⟨3792909,4057493⟩,
  ⟨3792790,4057381⟩,
  ⟨3792670,4057268⟩,
  ⟨3792551,4057156⟩
]

theorem screenA125000Block04128_04160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04128 screenA125000Boundary04160 screenA125000Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4128 screenA125000Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04160_04192 : List CellEndpoint := [
  ⟨3792431,4057044⟩,
  ⟨3792312,4056931⟩,
  ⟨3792193,4056819⟩,
  ⟨3792073,4056707⟩,
  ⟨3791954,4056595⟩,
  ⟨3791835,4056482⟩,
  ⟨3791716,4056370⟩,
  ⟨3791596,4056258⟩,
  ⟨3791477,4056146⟩,
  ⟨3791358,4056034⟩,
  ⟨3791239,4055922⟩,
  ⟨3791120,4055810⟩,
  ⟨3791001,4055697⟩,
  ⟨3790882,4055585⟩,
  ⟨3790763,4055473⟩,
  ⟨3790644,4055361⟩,
  ⟨3790525,4055250⟩,
  ⟨3790406,4055138⟩,
  ⟨3790287,4055026⟩,
  ⟨3790168,4054914⟩,
  ⟨3790049,4054802⟩,
  ⟨3789930,4054690⟩,
  ⟨3789812,4054578⟩,
  ⟨3789693,4054467⟩,
  ⟨3789574,4054355⟩,
  ⟨3789455,4054243⟩,
  ⟨3789337,4054131⟩,
  ⟨3789218,4054020⟩,
  ⟨3789099,4053908⟩,
  ⟨3788981,4053796⟩,
  ⟨3788862,4053685⟩,
  ⟨3788743,4053573⟩
]

theorem screenA125000Block04160_04192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04160 screenA125000Boundary04192 screenA125000Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4160 screenA125000Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04192_04224 : List CellEndpoint := [
  ⟨3788625,4053461⟩,
  ⟨3788506,4053350⟩,
  ⟨3788388,4053238⟩,
  ⟨3788269,4053127⟩,
  ⟨3788151,4053015⟩,
  ⟨3788032,4052904⟩,
  ⟨3787914,4052793⟩,
  ⟨3787795,4052681⟩,
  ⟨3787677,4052570⟩,
  ⟨3787559,4052458⟩,
  ⟨3787440,4052347⟩,
  ⟨3787322,4052236⟩,
  ⟨3787204,4052124⟩,
  ⟨3787086,4052013⟩,
  ⟨3786967,4051902⟩,
  ⟨3786849,4051791⟩,
  ⟨3786731,4051680⟩,
  ⟨3786613,4051568⟩,
  ⟨3786495,4051457⟩,
  ⟨3786377,4051346⟩,
  ⟨3786259,4051235⟩,
  ⟨3786140,4051124⟩,
  ⟨3786022,4051013⟩,
  ⟨3785904,4050902⟩,
  ⟨3785786,4050791⟩,
  ⟨3785669,4050680⟩,
  ⟨3785551,4050569⟩,
  ⟨3785433,4050458⟩,
  ⟨3785315,4050347⟩,
  ⟨3785197,4050236⟩,
  ⟨3785079,4050125⟩,
  ⟨3784961,4050015⟩
]

theorem screenA125000Block04192_04224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04192 screenA125000Boundary04224 screenA125000Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4192 screenA125000Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04224_04256 : List CellEndpoint := [
  ⟨3784844,4049904⟩,
  ⟨3784726,4049793⟩,
  ⟨3784608,4049682⟩,
  ⟨3784490,4049571⟩,
  ⟨3784373,4049461⟩,
  ⟨3784255,4049350⟩,
  ⟨3784137,4049239⟩,
  ⟨3784020,4049129⟩,
  ⟨3783902,4049018⟩,
  ⟨3783785,4048907⟩,
  ⟨3783667,4048797⟩,
  ⟨3783550,4048686⟩,
  ⟨3783432,4048576⟩,
  ⟨3783315,4048465⟩,
  ⟨3783197,4048355⟩,
  ⟨3783080,4048244⟩,
  ⟨3782962,4048134⟩,
  ⟨3782845,4048023⟩,
  ⟨3782728,4047913⟩,
  ⟨3782610,4047803⟩,
  ⟨3782493,4047692⟩,
  ⟨3782376,4047582⟩,
  ⟨3782259,4047472⟩,
  ⟨3782141,4047361⟩,
  ⟨3782024,4047251⟩,
  ⟨3781907,4047141⟩,
  ⟨3781790,4047031⟩,
  ⟨3781673,4046921⟩,
  ⟨3781556,4046810⟩,
  ⟨3781439,4046700⟩,
  ⟨3781322,4046590⟩,
  ⟨3781205,4046480⟩
]

theorem screenA125000Block04224_04256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04224 screenA125000Boundary04256 screenA125000Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4224 screenA125000Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04256_04288 : List CellEndpoint := [
  ⟨3781088,4046370⟩,
  ⟨3780971,4046260⟩,
  ⟨3780854,4046150⟩,
  ⟨3780737,4046040⟩,
  ⟨3780620,4045930⟩,
  ⟨3780503,4045820⟩,
  ⟨3780386,4045710⟩,
  ⟨3780269,4045600⟩,
  ⟨3780152,4045490⟩,
  ⟨3780036,4045380⟩,
  ⟨3779919,4045271⟩,
  ⟨3779802,4045161⟩,
  ⟨3779685,4045051⟩,
  ⟨3779569,4044941⟩,
  ⟨3779452,4044831⟩,
  ⟨3779335,4044722⟩,
  ⟨3779219,4044612⟩,
  ⟨3779102,4044502⟩,
  ⟨3778986,4044393⟩,
  ⟨3778869,4044283⟩,
  ⟨3778753,4044173⟩,
  ⟨3778636,4044064⟩,
  ⟨3778520,4043954⟩,
  ⟨3778403,4043845⟩,
  ⟨3778287,4043735⟩,
  ⟨3778170,4043626⟩,
  ⟨3778054,4043516⟩,
  ⟨3777938,4043407⟩,
  ⟨3777821,4043297⟩,
  ⟨3777705,4043188⟩,
  ⟨3777589,4043079⟩,
  ⟨3777472,4042969⟩
]

theorem screenA125000Block04256_04288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04256 screenA125000Boundary04288 screenA125000Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4256 screenA125000Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04288_04320 : List CellEndpoint := [
  ⟨3777356,4042860⟩,
  ⟨3777240,4042751⟩,
  ⟨3777124,4042641⟩,
  ⟨3777008,4042532⟩,
  ⟨3776892,4042423⟩,
  ⟨3776775,4042314⟩,
  ⟨3776659,4042204⟩,
  ⟨3776543,4042095⟩,
  ⟨3776427,4041986⟩,
  ⟨3776311,4041877⟩,
  ⟨3776195,4041768⟩,
  ⟨3776079,4041659⟩,
  ⟨3775963,4041550⟩,
  ⟨3775847,4041441⟩,
  ⟨3775732,4041332⟩,
  ⟨3775616,4041223⟩,
  ⟨3775500,4041114⟩,
  ⟨3775384,4041005⟩,
  ⟨3775268,4040896⟩,
  ⟨3775152,4040787⟩,
  ⟨3775037,4040678⟩,
  ⟨3774921,4040569⟩,
  ⟨3774805,4040460⟩,
  ⟨3774690,4040352⟩,
  ⟨3774574,4040243⟩,
  ⟨3774458,4040134⟩,
  ⟨3774343,4040025⟩,
  ⟨3774227,4039917⟩,
  ⟨3774111,4039808⟩,
  ⟨3773996,4039699⟩,
  ⟨3773880,4039591⟩,
  ⟨3773765,4039482⟩
]

theorem screenA125000Block04288_04320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04288 screenA125000Boundary04320 screenA125000Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4288 screenA125000Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04320_04352 : List CellEndpoint := [
  ⟨3773649,4039373⟩,
  ⟨3773534,4039265⟩,
  ⟨3773419,4039156⟩,
  ⟨3773303,4039048⟩,
  ⟨3773188,4038939⟩,
  ⟨3773072,4038831⟩,
  ⟨3772957,4038722⟩,
  ⟨3772842,4038614⟩,
  ⟨3772726,4038505⟩,
  ⟨3772611,4038397⟩,
  ⟨3772496,4038288⟩,
  ⟨3772381,4038180⟩,
  ⟨3772266,4038072⟩,
  ⟨3772150,4037963⟩,
  ⟨3772035,4037855⟩,
  ⟨3771920,4037747⟩,
  ⟨3771805,4037639⟩,
  ⟨3771690,4037530⟩,
  ⟨3771575,4037422⟩,
  ⟨3771460,4037314⟩,
  ⟨3771345,4037206⟩,
  ⟨3771230,4037098⟩,
  ⟨3771115,4036990⟩,
  ⟨3771000,4036881⟩,
  ⟨3770885,4036773⟩,
  ⟨3770770,4036665⟩,
  ⟨3770655,4036557⟩,
  ⟨3770540,4036449⟩,
  ⟨3770426,4036341⟩,
  ⟨3770311,4036233⟩,
  ⟨3770196,4036125⟩,
  ⟨3770081,4036018⟩
]

theorem screenA125000Block04320_04352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04320 screenA125000Boundary04352 screenA125000Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4320 screenA125000Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04352_04384 : List CellEndpoint := [
  ⟨3769967,4035910⟩,
  ⟨3769852,4035802⟩,
  ⟨3769737,4035694⟩,
  ⟨3769623,4035586⟩,
  ⟨3769508,4035478⟩,
  ⟨3769393,4035371⟩,
  ⟨3769279,4035263⟩,
  ⟨3769164,4035155⟩,
  ⟨3769050,4035047⟩,
  ⟨3768935,4034940⟩,
  ⟨3768821,4034832⟩,
  ⟨3768706,4034724⟩,
  ⟨3768592,4034617⟩,
  ⟨3768477,4034509⟩,
  ⟨3768363,4034401⟩,
  ⟨3768248,4034294⟩,
  ⟨3768134,4034186⟩,
  ⟨3768020,4034079⟩,
  ⟨3767905,4033971⟩,
  ⟨3767791,4033864⟩,
  ⟨3767677,4033756⟩,
  ⟨3767563,4033649⟩,
  ⟨3767448,4033542⟩,
  ⟨3767334,4033434⟩,
  ⟨3767220,4033327⟩,
  ⟨3767106,4033220⟩,
  ⟨3766992,4033112⟩,
  ⟨3766878,4033005⟩,
  ⟨3766764,4032898⟩,
  ⟨3766650,4032790⟩,
  ⟨3766535,4032683⟩,
  ⟨3766421,4032576⟩
]

theorem screenA125000Block04352_04384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04352 screenA125000Boundary04384 screenA125000Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4352 screenA125000Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04384_04416 : List CellEndpoint := [
  ⟨3766307,4032469⟩,
  ⟨3766194,4032362⟩,
  ⟨3766080,4032254⟩,
  ⟨3765966,4032147⟩,
  ⟨3765852,4032040⟩,
  ⟨3765738,4031933⟩,
  ⟨3765624,4031826⟩,
  ⟨3765510,4031719⟩,
  ⟨3765396,4031612⟩,
  ⟨3765283,4031505⟩,
  ⟨3765169,4031398⟩,
  ⟨3765055,4031291⟩,
  ⟨3764941,4031184⟩,
  ⟨3764828,4031077⟩,
  ⟨3764714,4030970⟩,
  ⟨3764600,4030864⟩,
  ⟨3764487,4030757⟩,
  ⟨3764373,4030650⟩,
  ⟨3764260,4030543⟩,
  ⟨3764146,4030436⟩,
  ⟨3764032,4030330⟩,
  ⟨3763919,4030223⟩,
  ⟨3763805,4030116⟩,
  ⟨3763692,4030009⟩,
  ⟨3763579,4029903⟩,
  ⟨3763465,4029796⟩,
  ⟨3763352,4029690⟩,
  ⟨3763238,4029583⟩,
  ⟨3763125,4029476⟩,
  ⟨3763012,4029370⟩,
  ⟨3762898,4029263⟩,
  ⟨3762785,4029157⟩
]

theorem screenA125000Block04384_04416 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04384 screenA125000Boundary04416 screenA125000Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4384 screenA125000Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04416_04448 : List CellEndpoint := [
  ⟨3762672,4029050⟩,
  ⟨3762559,4028944⟩,
  ⟨3762445,4028837⟩,
  ⟨3762332,4028731⟩,
  ⟨3762219,4028625⟩,
  ⟨3762106,4028518⟩,
  ⟨3761993,4028412⟩,
  ⟨3761880,4028305⟩,
  ⟨3761766,4028199⟩,
  ⟨3761653,4028093⟩,
  ⟨3761540,4027987⟩,
  ⟨3761427,4027880⟩,
  ⟨3761314,4027774⟩,
  ⟨3761201,4027668⟩,
  ⟨3761088,4027562⟩,
  ⟨3760976,4027455⟩,
  ⟨3760863,4027349⟩,
  ⟨3760750,4027243⟩,
  ⟨3760637,4027137⟩,
  ⟨3760524,4027031⟩,
  ⟨3760411,4026925⟩,
  ⟨3760298,4026819⟩,
  ⟨3760186,4026713⟩,
  ⟨3760073,4026607⟩,
  ⟨3759960,4026501⟩,
  ⟨3759847,4026395⟩,
  ⟨3759735,4026289⟩,
  ⟨3759622,4026183⟩,
  ⟨3759509,4026077⟩,
  ⟨3759397,4025971⟩,
  ⟨3759284,4025865⟩,
  ⟨3759172,4025760⟩
]

theorem screenA125000Block04416_04448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04416 screenA125000Boundary04448 screenA125000Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4416 screenA125000Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04448_04480 : List CellEndpoint := [
  ⟨3759059,4025654⟩,
  ⟨3758947,4025548⟩,
  ⟨3758834,4025442⟩,
  ⟨3758722,4025337⟩,
  ⟨3758609,4025231⟩,
  ⟨3758497,4025125⟩,
  ⟨3758384,4025019⟩,
  ⟨3758272,4024914⟩,
  ⟨3758160,4024808⟩,
  ⟨3758047,4024703⟩,
  ⟨3757935,4024597⟩,
  ⟨3757823,4024491⟩,
  ⟨3757710,4024386⟩,
  ⟨3757598,4024280⟩,
  ⟨3757486,4024175⟩,
  ⟨3757374,4024069⟩,
  ⟨3757261,4023964⟩,
  ⟨3757149,4023858⟩,
  ⟨3757037,4023753⟩,
  ⟨3756925,4023648⟩,
  ⟨3756813,4023542⟩,
  ⟨3756701,4023437⟩,
  ⟨3756589,4023331⟩,
  ⟨3756477,4023226⟩,
  ⟨3756365,4023121⟩,
  ⟨3756253,4023016⟩,
  ⟨3756141,4022910⟩,
  ⟨3756029,4022805⟩,
  ⟨3755917,4022700⟩,
  ⟨3755805,4022595⟩,
  ⟨3755693,4022489⟩,
  ⟨3755581,4022384⟩
]

theorem screenA125000Block04448_04480 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04448 screenA125000Boundary04480 screenA125000Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4448 screenA125000Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04480_04512 : List CellEndpoint := [
  ⟨3755469,4022279⟩,
  ⟨3755357,4022174⟩,
  ⟨3755246,4022069⟩,
  ⟨3755134,4021964⟩,
  ⟨3755022,4021859⟩,
  ⟨3754910,4021754⟩,
  ⟨3754799,4021649⟩,
  ⟨3754687,4021544⟩,
  ⟨3754575,4021439⟩,
  ⟨3754464,4021334⟩,
  ⟨3754352,4021229⟩,
  ⟨3754240,4021124⟩,
  ⟨3754129,4021019⟩,
  ⟨3754017,4020914⟩,
  ⟨3753906,4020810⟩,
  ⟨3753794,4020705⟩,
  ⟨3753683,4020600⟩,
  ⟨3753571,4020495⟩,
  ⟨3753460,4020390⟩,
  ⟨3753348,4020286⟩,
  ⟨3753237,4020181⟩,
  ⟨3753126,4020076⟩,
  ⟨3753014,4019972⟩,
  ⟨3752903,4019867⟩,
  ⟨3752792,4019762⟩,
  ⟨3752680,4019658⟩,
  ⟨3752569,4019553⟩,
  ⟨3752458,4019449⟩,
  ⟨3752346,4019344⟩,
  ⟨3752235,4019240⟩,
  ⟨3752124,4019135⟩,
  ⟨3752013,4019031⟩
]

theorem screenA125000Block04480_04512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04480 screenA125000Boundary04512 screenA125000Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4480 screenA125000Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04512_04544 : List CellEndpoint := [
  ⟨3751902,4018926⟩,
  ⟨3751791,4018822⟩,
  ⟨3751680,4018717⟩,
  ⟨3751568,4018613⟩,
  ⟨3751457,4018508⟩,
  ⟨3751346,4018404⟩,
  ⟨3751235,4018300⟩,
  ⟨3751124,4018195⟩,
  ⟨3751013,4018091⟩,
  ⟨3750902,4017987⟩,
  ⟨3750792,4017883⟩,
  ⟨3750681,4017778⟩,
  ⟨3750570,4017674⟩,
  ⟨3750459,4017570⟩,
  ⟨3750348,4017466⟩,
  ⟨3750237,4017362⟩,
  ⟨3750126,4017257⟩,
  ⟨3750016,4017153⟩,
  ⟨3749905,4017049⟩,
  ⟨3749794,4016945⟩,
  ⟨3749683,4016841⟩,
  ⟨3749573,4016737⟩,
  ⟨3749462,4016633⟩,
  ⟨3749351,4016529⟩,
  ⟨3749241,4016425⟩,
  ⟨3749130,4016321⟩,
  ⟨3749020,4016217⟩,
  ⟨3748909,4016113⟩,
  ⟨3748798,4016009⟩,
  ⟨3748688,4015906⟩,
  ⟨3748577,4015802⟩,
  ⟨3748467,4015698⟩
]

theorem screenA125000Block04512_04544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04512 screenA125000Boundary04544 screenA125000Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4512 screenA125000Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04544_04576 : List CellEndpoint := [
  ⟨3748356,4015594⟩,
  ⟨3748246,4015490⟩,
  ⟨3748136,4015387⟩,
  ⟨3748025,4015283⟩,
  ⟨3747915,4015179⟩,
  ⟨3747804,4015075⟩,
  ⟨3747694,4014972⟩,
  ⟨3747584,4014868⟩,
  ⟨3747473,4014764⟩,
  ⟨3747363,4014661⟩,
  ⟨3747253,4014557⟩,
  ⟨3747143,4014454⟩,
  ⟨3747033,4014350⟩,
  ⟨3746922,4014247⟩,
  ⟨3746812,4014143⟩,
  ⟨3746702,4014039⟩,
  ⟨3746592,4013936⟩,
  ⟨3746482,4013833⟩,
  ⟨3746372,4013729⟩,
  ⟨3746262,4013626⟩,
  ⟨3746152,4013522⟩,
  ⟨3746042,4013419⟩,
  ⟨3745932,4013316⟩,
  ⟨3745822,4013212⟩,
  ⟨3745712,4013109⟩,
  ⟨3745602,4013006⟩,
  ⟨3745492,4012902⟩,
  ⟨3745382,4012799⟩,
  ⟨3745272,4012696⟩,
  ⟨3745162,4012593⟩,
  ⟨3745052,4012489⟩,
  ⟨3744943,4012386⟩
]

theorem screenA125000Block04544_04576 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04544 screenA125000Boundary04576 screenA125000Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4544 screenA125000Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04576_04608 : List CellEndpoint := [
  ⟨3744833,4012283⟩,
  ⟨3744723,4012180⟩,
  ⟨3744613,4012077⟩,
  ⟨3744504,4011974⟩,
  ⟨3744394,4011871⟩,
  ⟨3744284,4011768⟩,
  ⟨3744175,4011665⟩,
  ⟨3744065,4011562⟩,
  ⟨3743955,4011459⟩,
  ⟨3743846,4011356⟩,
  ⟨3743736,4011253⟩,
  ⟨3743627,4011150⟩,
  ⟨3743517,4011047⟩,
  ⟨3743408,4010944⟩,
  ⟨3743298,4010841⟩,
  ⟨3743189,4010738⟩,
  ⟨3743079,4010635⟩,
  ⟨3742970,4010533⟩,
  ⟨3742860,4010430⟩,
  ⟨3742751,4010327⟩,
  ⟨3742642,4010224⟩,
  ⟨3742532,4010121⟩,
  ⟨3742423,4010019⟩,
  ⟨3742314,4009916⟩,
  ⟨3742204,4009813⟩,
  ⟨3742095,4009711⟩,
  ⟨3741986,4009608⟩,
  ⟨3741877,4009505⟩,
  ⟨3741767,4009403⟩,
  ⟨3741658,4009300⟩,
  ⟨3741549,4009198⟩,
  ⟨3741440,4009095⟩
]

theorem screenA125000Block04576_04608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04576 screenA125000Boundary04608 screenA125000Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4576 screenA125000Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04096_04160 : List CellEndpoint := screenA125000Rows04096_04128++screenA125000Rows04128_04160
theorem screenA125000Block04096_04160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary04160 screenA125000Rows04096_04160 :=
  screenA125000Block04096_04128.append screenA125000Block04128_04160

def screenA125000Rows04160_04224 : List CellEndpoint := screenA125000Rows04160_04192++screenA125000Rows04192_04224
theorem screenA125000Block04160_04224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04160 screenA125000Boundary04224 screenA125000Rows04160_04224 :=
  screenA125000Block04160_04192.append screenA125000Block04192_04224

def screenA125000Rows04096_04224 : List CellEndpoint := screenA125000Rows04096_04160++screenA125000Rows04160_04224
theorem screenA125000Block04096_04224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary04224 screenA125000Rows04096_04224 :=
  screenA125000Block04096_04160.append screenA125000Block04160_04224

def screenA125000Rows04224_04288 : List CellEndpoint := screenA125000Rows04224_04256++screenA125000Rows04256_04288
theorem screenA125000Block04224_04288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04224 screenA125000Boundary04288 screenA125000Rows04224_04288 :=
  screenA125000Block04224_04256.append screenA125000Block04256_04288

def screenA125000Rows04288_04352 : List CellEndpoint := screenA125000Rows04288_04320++screenA125000Rows04320_04352
theorem screenA125000Block04288_04352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04288 screenA125000Boundary04352 screenA125000Rows04288_04352 :=
  screenA125000Block04288_04320.append screenA125000Block04320_04352

def screenA125000Rows04224_04352 : List CellEndpoint := screenA125000Rows04224_04288++screenA125000Rows04288_04352
theorem screenA125000Block04224_04352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04224 screenA125000Boundary04352 screenA125000Rows04224_04352 :=
  screenA125000Block04224_04288.append screenA125000Block04288_04352

def screenA125000Rows04096_04352 : List CellEndpoint := screenA125000Rows04096_04224++screenA125000Rows04224_04352
theorem screenA125000Block04096_04352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary04352 screenA125000Rows04096_04352 :=
  screenA125000Block04096_04224.append screenA125000Block04224_04352

def screenA125000Rows04352_04416 : List CellEndpoint := screenA125000Rows04352_04384++screenA125000Rows04384_04416
theorem screenA125000Block04352_04416 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04352 screenA125000Boundary04416 screenA125000Rows04352_04416 :=
  screenA125000Block04352_04384.append screenA125000Block04384_04416

def screenA125000Rows04416_04480 : List CellEndpoint := screenA125000Rows04416_04448++screenA125000Rows04448_04480
theorem screenA125000Block04416_04480 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04416 screenA125000Boundary04480 screenA125000Rows04416_04480 :=
  screenA125000Block04416_04448.append screenA125000Block04448_04480

def screenA125000Rows04352_04480 : List CellEndpoint := screenA125000Rows04352_04416++screenA125000Rows04416_04480
theorem screenA125000Block04352_04480 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04352 screenA125000Boundary04480 screenA125000Rows04352_04480 :=
  screenA125000Block04352_04416.append screenA125000Block04416_04480

def screenA125000Rows04480_04544 : List CellEndpoint := screenA125000Rows04480_04512++screenA125000Rows04512_04544
theorem screenA125000Block04480_04544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04480 screenA125000Boundary04544 screenA125000Rows04480_04544 :=
  screenA125000Block04480_04512.append screenA125000Block04512_04544

def screenA125000Rows04544_04608 : List CellEndpoint := screenA125000Rows04544_04576++screenA125000Rows04576_04608
theorem screenA125000Block04544_04608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04544 screenA125000Boundary04608 screenA125000Rows04544_04608 :=
  screenA125000Block04544_04576.append screenA125000Block04576_04608

def screenA125000Rows04480_04608 : List CellEndpoint := screenA125000Rows04480_04544++screenA125000Rows04544_04608
theorem screenA125000Block04480_04608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04480 screenA125000Boundary04608 screenA125000Rows04480_04608 :=
  screenA125000Block04480_04544.append screenA125000Block04544_04608

def screenA125000Rows04352_04608 : List CellEndpoint := screenA125000Rows04352_04480++screenA125000Rows04480_04608
theorem screenA125000Block04352_04608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04352 screenA125000Boundary04608 screenA125000Rows04352_04608 :=
  screenA125000Block04352_04480.append screenA125000Block04480_04608

def screenA125000Rows04096_04608 : List CellEndpoint := screenA125000Rows04096_04352++screenA125000Rows04352_04608
theorem screenA125000Block04096_04608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary04608 screenA125000Rows04096_04608 :=
  screenA125000Block04096_04352.append screenA125000Block04352_04608

end V8.RealModel.ScreenGrid
