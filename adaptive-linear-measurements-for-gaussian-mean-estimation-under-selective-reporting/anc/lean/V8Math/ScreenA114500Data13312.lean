import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows13312_13344 : List CellEndpoint := [
  ⟨3131188,3448941⟩,
  ⟨3131141,3448900⟩,
  ⟨3131095,3448860⟩,
  ⟨3131049,3448819⟩,
  ⟨3131003,3448779⟩,
  ⟨3130956,3448738⟩,
  ⟨3130910,3448697⟩,
  ⟨3130864,3448657⟩,
  ⟨3130818,3448616⟩,
  ⟨3130771,3448576⟩,
  ⟨3130725,3448535⟩,
  ⟨3130679,3448495⟩,
  ⟨3130633,3448454⟩,
  ⟨3130587,3448414⟩,
  ⟨3130540,3448373⟩,
  ⟨3130494,3448333⟩,
  ⟨3130448,3448292⟩,
  ⟨3130402,3448252⟩,
  ⟨3130355,3448211⟩,
  ⟨3130309,3448171⟩,
  ⟨3130263,3448130⟩,
  ⟨3130217,3448089⟩,
  ⟨3130171,3448049⟩,
  ⟨3130124,3448008⟩,
  ⟨3130078,3447968⟩,
  ⟨3130032,3447927⟩,
  ⟨3129986,3447887⟩,
  ⟨3129940,3447846⟩,
  ⟨3129893,3447806⟩,
  ⟨3129847,3447765⟩,
  ⟨3129801,3447725⟩,
  ⟨3129755,3447684⟩
]

theorem screenA114500Block13312_13344 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13312 screenA114500Boundary13344 screenA114500Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13312 screenA114500Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13344_13376 : List CellEndpoint := [
  ⟨3129709,3447644⟩,
  ⟨3129662,3447604⟩,
  ⟨3129616,3447563⟩,
  ⟨3129570,3447523⟩,
  ⟨3129524,3447482⟩,
  ⟨3129478,3447442⟩,
  ⟨3129432,3447401⟩,
  ⟨3129385,3447361⟩,
  ⟨3129339,3447320⟩,
  ⟨3129293,3447280⟩,
  ⟨3129247,3447239⟩,
  ⟨3129201,3447199⟩,
  ⟨3129155,3447158⟩,
  ⟨3129109,3447118⟩,
  ⟨3129062,3447077⟩,
  ⟨3129016,3447037⟩,
  ⟨3128970,3446997⟩,
  ⟨3128924,3446956⟩,
  ⟨3128878,3446916⟩,
  ⟨3128832,3446875⟩,
  ⟨3128786,3446835⟩,
  ⟨3128739,3446794⟩,
  ⟨3128693,3446754⟩,
  ⟨3128647,3446714⟩,
  ⟨3128601,3446673⟩,
  ⟨3128555,3446633⟩,
  ⟨3128509,3446592⟩,
  ⟨3128463,3446552⟩,
  ⟨3128417,3446511⟩,
  ⟨3128370,3446471⟩,
  ⟨3128324,3446431⟩,
  ⟨3128278,3446390⟩
]

theorem screenA114500Block13344_13376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13344 screenA114500Boundary13376 screenA114500Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13344 screenA114500Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13376_13408 : List CellEndpoint := [
  ⟨3128232,3446350⟩,
  ⟨3128186,3446309⟩,
  ⟨3128140,3446269⟩,
  ⟨3128094,3446229⟩,
  ⟨3128048,3446188⟩,
  ⟨3128002,3446148⟩,
  ⟨3127956,3446107⟩,
  ⟨3127909,3446067⟩,
  ⟨3127863,3446027⟩,
  ⟨3127817,3445986⟩,
  ⟨3127771,3445946⟩,
  ⟨3127725,3445906⟩,
  ⟨3127679,3445865⟩,
  ⟨3127633,3445825⟩,
  ⟨3127587,3445784⟩,
  ⟨3127541,3445744⟩,
  ⟨3127495,3445704⟩,
  ⟨3127449,3445663⟩,
  ⟨3127403,3445623⟩,
  ⟨3127357,3445583⟩,
  ⟨3127311,3445542⟩,
  ⟨3127265,3445502⟩,
  ⟨3127218,3445462⟩,
  ⟨3127172,3445421⟩,
  ⟨3127126,3445381⟩,
  ⟨3127080,3445341⟩,
  ⟨3127034,3445300⟩,
  ⟨3126988,3445260⟩,
  ⟨3126942,3445220⟩,
  ⟨3126896,3445179⟩,
  ⟨3126850,3445139⟩,
  ⟨3126804,3445099⟩
]

theorem screenA114500Block13376_13408 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13376 screenA114500Boundary13408 screenA114500Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13376 screenA114500Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13408_13440 : List CellEndpoint := [
  ⟨3126758,3445058⟩,
  ⟨3126712,3445018⟩,
  ⟨3126666,3444978⟩,
  ⟨3126620,3444937⟩,
  ⟨3126574,3444897⟩,
  ⟨3126528,3444857⟩,
  ⟨3126482,3444816⟩,
  ⟨3126436,3444776⟩,
  ⟨3126390,3444736⟩,
  ⟨3126344,3444695⟩,
  ⟨3126298,3444655⟩,
  ⟨3126252,3444615⟩,
  ⟨3126206,3444575⟩,
  ⟨3126160,3444534⟩,
  ⟨3126114,3444494⟩,
  ⟨3126068,3444454⟩,
  ⟨3126022,3444413⟩,
  ⟨3125976,3444373⟩,
  ⟨3125930,3444333⟩,
  ⟨3125884,3444293⟩,
  ⟨3125838,3444252⟩,
  ⟨3125792,3444212⟩,
  ⟨3125746,3444172⟩,
  ⟨3125700,3444132⟩,
  ⟨3125654,3444091⟩,
  ⟨3125608,3444051⟩,
  ⟨3125562,3444011⟩,
  ⟨3125516,3443971⟩,
  ⟨3125471,3443930⟩,
  ⟨3125425,3443890⟩,
  ⟨3125379,3443850⟩,
  ⟨3125333,3443810⟩
]

theorem screenA114500Block13408_13440 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13408 screenA114500Boundary13440 screenA114500Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13408 screenA114500Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13440_13472 : List CellEndpoint := [
  ⟨3125287,3443769⟩,
  ⟨3125241,3443729⟩,
  ⟨3125195,3443689⟩,
  ⟨3125149,3443649⟩,
  ⟨3125103,3443608⟩,
  ⟨3125057,3443568⟩,
  ⟨3125011,3443528⟩,
  ⟨3124965,3443488⟩,
  ⟨3124919,3443448⟩,
  ⟨3124873,3443407⟩,
  ⟨3124827,3443367⟩,
  ⟨3124782,3443327⟩,
  ⟨3124736,3443287⟩,
  ⟨3124690,3443247⟩,
  ⟨3124644,3443206⟩,
  ⟨3124598,3443166⟩,
  ⟨3124552,3443126⟩,
  ⟨3124506,3443086⟩,
  ⟨3124460,3443046⟩,
  ⟨3124414,3443005⟩,
  ⟨3124368,3442965⟩,
  ⟨3124322,3442925⟩,
  ⟨3124277,3442885⟩,
  ⟨3124231,3442845⟩,
  ⟨3124185,3442804⟩,
  ⟨3124139,3442764⟩,
  ⟨3124093,3442724⟩,
  ⟨3124047,3442684⟩,
  ⟨3124001,3442644⟩,
  ⟨3123955,3442604⟩,
  ⟨3123910,3442563⟩,
  ⟨3123864,3442523⟩
]

theorem screenA114500Block13440_13472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13440 screenA114500Boundary13472 screenA114500Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13440 screenA114500Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13472_13504 : List CellEndpoint := [
  ⟨3123818,3442483⟩,
  ⟨3123772,3442443⟩,
  ⟨3123726,3442403⟩,
  ⟨3123680,3442363⟩,
  ⟨3123634,3442323⟩,
  ⟨3123589,3442282⟩,
  ⟨3123543,3442242⟩,
  ⟨3123497,3442202⟩,
  ⟨3123451,3442162⟩,
  ⟨3123405,3442122⟩,
  ⟨3123359,3442082⟩,
  ⟨3123314,3442042⟩,
  ⟨3123268,3442001⟩,
  ⟨3123222,3441961⟩,
  ⟨3123176,3441921⟩,
  ⟨3123130,3441881⟩,
  ⟨3123084,3441841⟩,
  ⟨3123039,3441801⟩,
  ⟨3122993,3441761⟩,
  ⟨3122947,3441721⟩,
  ⟨3122901,3441681⟩,
  ⟨3122855,3441640⟩,
  ⟨3122809,3441600⟩,
  ⟨3122764,3441560⟩,
  ⟨3122718,3441520⟩,
  ⟨3122672,3441480⟩,
  ⟨3122626,3441440⟩,
  ⟨3122580,3441400⟩,
  ⟨3122535,3441360⟩,
  ⟨3122489,3441320⟩,
  ⟨3122443,3441280⟩,
  ⟨3122397,3441240⟩
]

theorem screenA114500Block13472_13504 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13472 screenA114500Boundary13504 screenA114500Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13472 screenA114500Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13504_13536 : List CellEndpoint := [
  ⟨3122351,3441200⟩,
  ⟨3122306,3441159⟩,
  ⟨3122260,3441119⟩,
  ⟨3122214,3441079⟩,
  ⟨3122168,3441039⟩,
  ⟨3122123,3440999⟩,
  ⟨3122077,3440959⟩,
  ⟨3122031,3440919⟩,
  ⟨3121985,3440879⟩,
  ⟨3121939,3440839⟩,
  ⟨3121894,3440799⟩,
  ⟨3121848,3440759⟩,
  ⟨3121802,3440719⟩,
  ⟨3121756,3440679⟩,
  ⟨3121711,3440639⟩,
  ⟨3121665,3440599⟩,
  ⟨3121619,3440559⟩,
  ⟨3121573,3440519⟩,
  ⟨3121528,3440479⟩,
  ⟨3121482,3440439⟩,
  ⟨3121436,3440399⟩,
  ⟨3121391,3440359⟩,
  ⟨3121345,3440319⟩,
  ⟨3121299,3440279⟩,
  ⟨3121253,3440239⟩,
  ⟨3121208,3440199⟩,
  ⟨3121162,3440159⟩,
  ⟨3121116,3440119⟩,
  ⟨3121070,3440079⟩,
  ⟨3121025,3440039⟩,
  ⟨3120979,3439999⟩,
  ⟨3120933,3439959⟩
]

theorem screenA114500Block13504_13536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13504 screenA114500Boundary13536 screenA114500Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13504 screenA114500Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13536_13568 : List CellEndpoint := [
  ⟨3120888,3439919⟩,
  ⟨3120842,3439879⟩,
  ⟨3120796,3439839⟩,
  ⟨3120751,3439799⟩,
  ⟨3120705,3439759⟩,
  ⟨3120659,3439719⟩,
  ⟨3120613,3439679⟩,
  ⟨3120568,3439639⟩,
  ⟨3120522,3439599⟩,
  ⟨3120476,3439559⟩,
  ⟨3120431,3439519⟩,
  ⟨3120385,3439479⟩,
  ⟨3120339,3439439⟩,
  ⟨3120294,3439399⟩,
  ⟨3120248,3439359⟩,
  ⟨3120202,3439319⟩,
  ⟨3120157,3439279⟩,
  ⟨3120111,3439239⟩,
  ⟨3120065,3439199⟩,
  ⟨3120020,3439159⟩,
  ⟨3119974,3439119⟩,
  ⟨3119928,3439079⟩,
  ⟨3119883,3439039⟩,
  ⟨3119837,3438999⟩,
  ⟨3119791,3438959⟩,
  ⟨3119746,3438920⟩,
  ⟨3119700,3438880⟩,
  ⟨3119655,3438840⟩,
  ⟨3119609,3438800⟩,
  ⟨3119563,3438760⟩,
  ⟨3119518,3438720⟩,
  ⟨3119472,3438680⟩
]

theorem screenA114500Block13536_13568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13536 screenA114500Boundary13568 screenA114500Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13536 screenA114500Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13568_13600 : List CellEndpoint := [
  ⟨3119426,3438640⟩,
  ⟨3119381,3438600⟩,
  ⟨3119335,3438560⟩,
  ⟨3119289,3438520⟩,
  ⟨3119244,3438481⟩,
  ⟨3119198,3438441⟩,
  ⟨3119153,3438401⟩,
  ⟨3119107,3438361⟩,
  ⟨3119061,3438321⟩,
  ⟨3119016,3438281⟩,
  ⟨3118970,3438241⟩,
  ⟨3118925,3438201⟩,
  ⟨3118879,3438161⟩,
  ⟨3118833,3438122⟩,
  ⟨3118788,3438082⟩,
  ⟨3118742,3438042⟩,
  ⟨3118697,3438002⟩,
  ⟨3118651,3437962⟩,
  ⟨3118606,3437922⟩,
  ⟨3118560,3437882⟩,
  ⟨3118514,3437842⟩,
  ⟨3118469,3437803⟩,
  ⟨3118423,3437763⟩,
  ⟨3118378,3437723⟩,
  ⟨3118332,3437683⟩,
  ⟨3118286,3437643⟩,
  ⟨3118241,3437603⟩,
  ⟨3118195,3437564⟩,
  ⟨3118150,3437524⟩,
  ⟨3118104,3437484⟩,
  ⟨3118059,3437444⟩,
  ⟨3118013,3437404⟩
]

theorem screenA114500Block13568_13600 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13568 screenA114500Boundary13600 screenA114500Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13568 screenA114500Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13600_13632 : List CellEndpoint := [
  ⟨3117968,3437364⟩,
  ⟨3117922,3437325⟩,
  ⟨3117876,3437285⟩,
  ⟨3117831,3437245⟩,
  ⟨3117785,3437205⟩,
  ⟨3117740,3437165⟩,
  ⟨3117694,3437125⟩,
  ⟨3117649,3437086⟩,
  ⟨3117603,3437046⟩,
  ⟨3117558,3437006⟩,
  ⟨3117512,3436966⟩,
  ⟨3117467,3436926⟩,
  ⟨3117421,3436887⟩,
  ⟨3117376,3436847⟩,
  ⟨3117330,3436807⟩,
  ⟨3117285,3436767⟩,
  ⟨3117239,3436727⟩,
  ⟨3117194,3436688⟩,
  ⟨3117148,3436648⟩,
  ⟨3117103,3436608⟩,
  ⟨3117057,3436568⟩,
  ⟨3117012,3436529⟩,
  ⟨3116966,3436489⟩,
  ⟨3116921,3436449⟩,
  ⟨3116875,3436409⟩,
  ⟨3116830,3436369⟩,
  ⟨3116784,3436330⟩,
  ⟨3116739,3436290⟩,
  ⟨3116693,3436250⟩,
  ⟨3116648,3436210⟩,
  ⟨3116602,3436171⟩,
  ⟨3116557,3436131⟩
]

theorem screenA114500Block13600_13632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13600 screenA114500Boundary13632 screenA114500Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13600 screenA114500Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13632_13664 : List CellEndpoint := [
  ⟨3116511,3436091⟩,
  ⟨3116466,3436051⟩,
  ⟨3116420,3436012⟩,
  ⟨3116375,3435972⟩,
  ⟨3116329,3435932⟩,
  ⟨3116284,3435892⟩,
  ⟨3116238,3435853⟩,
  ⟨3116193,3435813⟩,
  ⟨3116147,3435773⟩,
  ⟨3116102,3435734⟩,
  ⟨3116057,3435694⟩,
  ⟨3116011,3435654⟩,
  ⟨3115966,3435614⟩,
  ⟨3115920,3435575⟩,
  ⟨3115875,3435535⟩,
  ⟨3115829,3435495⟩,
  ⟨3115784,3435456⟩,
  ⟨3115738,3435416⟩,
  ⟨3115693,3435376⟩,
  ⟨3115648,3435336⟩,
  ⟨3115602,3435297⟩,
  ⟨3115557,3435257⟩,
  ⟨3115511,3435217⟩,
  ⟨3115466,3435178⟩,
  ⟨3115420,3435138⟩,
  ⟨3115375,3435098⟩,
  ⟨3115330,3435059⟩,
  ⟨3115284,3435019⟩,
  ⟨3115239,3434979⟩,
  ⟨3115193,3434940⟩,
  ⟨3115148,3434900⟩,
  ⟨3115103,3434860⟩
]

theorem screenA114500Block13632_13664 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13632 screenA114500Boundary13664 screenA114500Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13632 screenA114500Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13664_13696 : List CellEndpoint := [
  ⟨3115057,3434821⟩,
  ⟨3115012,3434781⟩,
  ⟨3114966,3434741⟩,
  ⟨3114921,3434702⟩,
  ⟨3114876,3434662⟩,
  ⟨3114830,3434622⟩,
  ⟨3114785,3434583⟩,
  ⟨3114740,3434543⟩,
  ⟨3114694,3434503⟩,
  ⟨3114649,3434464⟩,
  ⟨3114603,3434424⟩,
  ⟨3114558,3434384⟩,
  ⟨3114513,3434345⟩,
  ⟨3114467,3434305⟩,
  ⟨3114422,3434265⟩,
  ⟨3114377,3434226⟩,
  ⟨3114331,3434186⟩,
  ⟨3114286,3434147⟩,
  ⟨3114240,3434107⟩,
  ⟨3114195,3434067⟩,
  ⟨3114150,3434028⟩,
  ⟨3114104,3433988⟩,
  ⟨3114059,3433948⟩,
  ⟨3114014,3433909⟩,
  ⟨3113968,3433869⟩,
  ⟨3113923,3433830⟩,
  ⟨3113878,3433790⟩,
  ⟨3113832,3433750⟩,
  ⟨3113787,3433711⟩,
  ⟨3113742,3433671⟩,
  ⟨3113696,3433632⟩,
  ⟨3113651,3433592⟩
]

theorem screenA114500Block13664_13696 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13664 screenA114500Boundary13696 screenA114500Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13664 screenA114500Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13696_13728 : List CellEndpoint := [
  ⟨3113606,3433552⟩,
  ⟨3113560,3433513⟩,
  ⟨3113515,3433473⟩,
  ⟨3113470,3433434⟩,
  ⟨3113425,3433394⟩,
  ⟨3113379,3433355⟩,
  ⟨3113334,3433315⟩,
  ⟨3113289,3433275⟩,
  ⟨3113243,3433236⟩,
  ⟨3113198,3433196⟩,
  ⟨3113153,3433157⟩,
  ⟨3113107,3433117⟩,
  ⟨3113062,3433078⟩,
  ⟨3113017,3433038⟩,
  ⟨3112972,3432998⟩,
  ⟨3112926,3432959⟩,
  ⟨3112881,3432919⟩,
  ⟨3112836,3432880⟩,
  ⟨3112790,3432840⟩,
  ⟨3112745,3432801⟩,
  ⟨3112700,3432761⟩,
  ⟨3112655,3432722⟩,
  ⟨3112609,3432682⟩,
  ⟨3112564,3432643⟩,
  ⟨3112519,3432603⟩,
  ⟨3112474,3432564⟩,
  ⟨3112428,3432524⟩,
  ⟨3112383,3432485⟩,
  ⟨3112338,3432445⟩,
  ⟨3112293,3432405⟩,
  ⟨3112247,3432366⟩,
  ⟨3112202,3432326⟩
]

theorem screenA114500Block13696_13728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13696 screenA114500Boundary13728 screenA114500Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13696 screenA114500Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13728_13760 : List CellEndpoint := [
  ⟨3112157,3432287⟩,
  ⟨3112112,3432247⟩,
  ⟨3112066,3432208⟩,
  ⟨3112021,3432168⟩,
  ⟨3111976,3432129⟩,
  ⟨3111931,3432089⟩,
  ⟨3111886,3432050⟩,
  ⟨3111840,3432010⟩,
  ⟨3111795,3431971⟩,
  ⟨3111750,3431931⟩,
  ⟨3111705,3431892⟩,
  ⟨3111659,3431853⟩,
  ⟨3111614,3431813⟩,
  ⟨3111569,3431774⟩,
  ⟨3111524,3431734⟩,
  ⟨3111479,3431695⟩,
  ⟨3111433,3431655⟩,
  ⟨3111388,3431616⟩,
  ⟨3111343,3431576⟩,
  ⟨3111298,3431537⟩,
  ⟨3111253,3431497⟩,
  ⟨3111207,3431458⟩,
  ⟨3111162,3431418⟩,
  ⟨3111117,3431379⟩,
  ⟨3111072,3431339⟩,
  ⟨3111027,3431300⟩,
  ⟨3110982,3431261⟩,
  ⟨3110936,3431221⟩,
  ⟨3110891,3431182⟩,
  ⟨3110846,3431142⟩,
  ⟨3110801,3431103⟩,
  ⟨3110756,3431063⟩
]

theorem screenA114500Block13728_13760 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13728 screenA114500Boundary13760 screenA114500Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13728 screenA114500Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13760_13792 : List CellEndpoint := [
  ⟨3110710,3431024⟩,
  ⟨3110665,3430985⟩,
  ⟨3110620,3430945⟩,
  ⟨3110575,3430906⟩,
  ⟨3110530,3430866⟩,
  ⟨3110485,3430827⟩,
  ⟨3110440,3430787⟩,
  ⟨3110394,3430748⟩,
  ⟨3110349,3430709⟩,
  ⟨3110304,3430669⟩,
  ⟨3110259,3430630⟩,
  ⟨3110214,3430590⟩,
  ⟨3110169,3430551⟩,
  ⟨3110123,3430512⟩,
  ⟨3110078,3430472⟩,
  ⟨3110033,3430433⟩,
  ⟨3109988,3430393⟩,
  ⟨3109943,3430354⟩,
  ⟨3109898,3430315⟩,
  ⟨3109853,3430275⟩,
  ⟨3109808,3430236⟩,
  ⟨3109762,3430197⟩,
  ⟨3109717,3430157⟩,
  ⟨3109672,3430118⟩,
  ⟨3109627,3430078⟩,
  ⟨3109582,3430039⟩,
  ⟨3109537,3430000⟩,
  ⟨3109492,3429960⟩,
  ⟨3109447,3429921⟩,
  ⟨3109402,3429882⟩,
  ⟨3109356,3429842⟩,
  ⟨3109311,3429803⟩
]

theorem screenA114500Block13760_13792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13760 screenA114500Boundary13792 screenA114500Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13760 screenA114500Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13792_13824 : List CellEndpoint := [
  ⟨3109266,3429764⟩,
  ⟨3109221,3429724⟩,
  ⟨3109176,3429685⟩,
  ⟨3109131,3429645⟩,
  ⟨3109086,3429606⟩,
  ⟨3109041,3429567⟩,
  ⟨3108996,3429527⟩,
  ⟨3108951,3429488⟩,
  ⟨3108906,3429449⟩,
  ⟨3108860,3429409⟩,
  ⟨3108815,3429370⟩,
  ⟨3108770,3429331⟩,
  ⟨3108725,3429292⟩,
  ⟨3108680,3429252⟩,
  ⟨3108635,3429213⟩,
  ⟨3108590,3429174⟩,
  ⟨3108545,3429134⟩,
  ⟨3108500,3429095⟩,
  ⟨3108455,3429056⟩,
  ⟨3108410,3429016⟩,
  ⟨3108365,3428977⟩,
  ⟨3108320,3428938⟩,
  ⟨3108275,3428898⟩,
  ⟨3108230,3428859⟩,
  ⟨3108185,3428820⟩,
  ⟨3108140,3428781⟩,
  ⟨3108095,3428741⟩,
  ⟨3108050,3428702⟩,
  ⟨3108005,3428663⟩,
  ⟨3107960,3428623⟩,
  ⟨3107915,3428584⟩,
  ⟨3107870,3428545⟩
]

theorem screenA114500Block13792_13824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13792 screenA114500Boundary13824 screenA114500Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13792 screenA114500Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13312_13376 : List CellEndpoint := screenA114500Rows13312_13344++screenA114500Rows13344_13376
theorem screenA114500Block13312_13376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13312 screenA114500Boundary13376 screenA114500Rows13312_13376 :=
  screenA114500Block13312_13344.append screenA114500Block13344_13376

def screenA114500Rows13376_13440 : List CellEndpoint := screenA114500Rows13376_13408++screenA114500Rows13408_13440
theorem screenA114500Block13376_13440 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13376 screenA114500Boundary13440 screenA114500Rows13376_13440 :=
  screenA114500Block13376_13408.append screenA114500Block13408_13440

def screenA114500Rows13312_13440 : List CellEndpoint := screenA114500Rows13312_13376++screenA114500Rows13376_13440
theorem screenA114500Block13312_13440 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13312 screenA114500Boundary13440 screenA114500Rows13312_13440 :=
  screenA114500Block13312_13376.append screenA114500Block13376_13440

def screenA114500Rows13440_13504 : List CellEndpoint := screenA114500Rows13440_13472++screenA114500Rows13472_13504
theorem screenA114500Block13440_13504 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13440 screenA114500Boundary13504 screenA114500Rows13440_13504 :=
  screenA114500Block13440_13472.append screenA114500Block13472_13504

def screenA114500Rows13504_13568 : List CellEndpoint := screenA114500Rows13504_13536++screenA114500Rows13536_13568
theorem screenA114500Block13504_13568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13504 screenA114500Boundary13568 screenA114500Rows13504_13568 :=
  screenA114500Block13504_13536.append screenA114500Block13536_13568

def screenA114500Rows13440_13568 : List CellEndpoint := screenA114500Rows13440_13504++screenA114500Rows13504_13568
theorem screenA114500Block13440_13568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13440 screenA114500Boundary13568 screenA114500Rows13440_13568 :=
  screenA114500Block13440_13504.append screenA114500Block13504_13568

def screenA114500Rows13312_13568 : List CellEndpoint := screenA114500Rows13312_13440++screenA114500Rows13440_13568
theorem screenA114500Block13312_13568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13312 screenA114500Boundary13568 screenA114500Rows13312_13568 :=
  screenA114500Block13312_13440.append screenA114500Block13440_13568

def screenA114500Rows13568_13632 : List CellEndpoint := screenA114500Rows13568_13600++screenA114500Rows13600_13632
theorem screenA114500Block13568_13632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13568 screenA114500Boundary13632 screenA114500Rows13568_13632 :=
  screenA114500Block13568_13600.append screenA114500Block13600_13632

def screenA114500Rows13632_13696 : List CellEndpoint := screenA114500Rows13632_13664++screenA114500Rows13664_13696
theorem screenA114500Block13632_13696 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13632 screenA114500Boundary13696 screenA114500Rows13632_13696 :=
  screenA114500Block13632_13664.append screenA114500Block13664_13696

def screenA114500Rows13568_13696 : List CellEndpoint := screenA114500Rows13568_13632++screenA114500Rows13632_13696
theorem screenA114500Block13568_13696 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13568 screenA114500Boundary13696 screenA114500Rows13568_13696 :=
  screenA114500Block13568_13632.append screenA114500Block13632_13696

def screenA114500Rows13696_13760 : List CellEndpoint := screenA114500Rows13696_13728++screenA114500Rows13728_13760
theorem screenA114500Block13696_13760 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13696 screenA114500Boundary13760 screenA114500Rows13696_13760 :=
  screenA114500Block13696_13728.append screenA114500Block13728_13760

def screenA114500Rows13760_13824 : List CellEndpoint := screenA114500Rows13760_13792++screenA114500Rows13792_13824
theorem screenA114500Block13760_13824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13760 screenA114500Boundary13824 screenA114500Rows13760_13824 :=
  screenA114500Block13760_13792.append screenA114500Block13792_13824

def screenA114500Rows13696_13824 : List CellEndpoint := screenA114500Rows13696_13760++screenA114500Rows13760_13824
theorem screenA114500Block13696_13824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13696 screenA114500Boundary13824 screenA114500Rows13696_13824 :=
  screenA114500Block13696_13760.append screenA114500Block13760_13824

def screenA114500Rows13568_13824 : List CellEndpoint := screenA114500Rows13568_13696++screenA114500Rows13696_13824
theorem screenA114500Block13568_13824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13568 screenA114500Boundary13824 screenA114500Rows13568_13824 :=
  screenA114500Block13568_13696.append screenA114500Block13696_13824

def screenA114500Rows13312_13824 : List CellEndpoint := screenA114500Rows13312_13568++screenA114500Rows13568_13824
theorem screenA114500Block13312_13824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13312 screenA114500Boundary13824 screenA114500Rows13312_13824 :=
  screenA114500Block13312_13568.append screenA114500Block13568_13824

end V8.RealModel.ScreenGrid
