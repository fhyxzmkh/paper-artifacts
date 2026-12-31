import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows08192_08224 : List CellEndpoint := [
  ⟨3835679,4098155⟩,
  ⟨3835618,4098099⟩,
  ⟨3835558,4098042⟩,
  ⟨3835497,4097986⟩,
  ⟨3835437,4097929⟩,
  ⟨3835377,4097873⟩,
  ⟨3835316,4097816⟩,
  ⟨3835256,4097760⟩,
  ⟨3835196,4097703⟩,
  ⟨3835135,4097647⟩,
  ⟨3835075,4097590⟩,
  ⟨3835015,4097534⟩,
  ⟨3834954,4097478⟩,
  ⟨3834894,4097421⟩,
  ⟨3834834,4097365⟩,
  ⟨3834773,4097308⟩,
  ⟨3834713,4097252⟩,
  ⟨3834653,4097195⟩,
  ⟨3834593,4097139⟩,
  ⟨3834532,4097083⟩,
  ⟨3834472,4097026⟩,
  ⟨3834412,4096970⟩,
  ⟨3834351,4096913⟩,
  ⟨3834291,4096857⟩,
  ⟨3834231,4096801⟩,
  ⟨3834171,4096744⟩,
  ⟨3834111,4096688⟩,
  ⟨3834050,4096631⟩,
  ⟨3833990,4096575⟩,
  ⟨3833930,4096519⟩,
  ⟨3833870,4096462⟩,
  ⟨3833810,4096406⟩
]

theorem screenB531900Block08192_08224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary08224 screenB531900Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8192 screenB531900Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08224_08256 : List CellEndpoint := [
  ⟨3833749,4096350⟩,
  ⟨3833689,4096293⟩,
  ⟨3833629,4096237⟩,
  ⟨3833569,4096181⟩,
  ⟨3833509,4096125⟩,
  ⟨3833448,4096068⟩,
  ⟨3833388,4096012⟩,
  ⟨3833328,4095956⟩,
  ⟨3833268,4095899⟩,
  ⟨3833208,4095843⟩,
  ⟨3833148,4095787⟩,
  ⟨3833088,4095731⟩,
  ⟨3833028,4095674⟩,
  ⟨3832967,4095618⟩,
  ⟨3832907,4095562⟩,
  ⟨3832847,4095506⟩,
  ⟨3832787,4095449⟩,
  ⟨3832727,4095393⟩,
  ⟨3832667,4095337⟩,
  ⟨3832607,4095281⟩,
  ⟨3832547,4095224⟩,
  ⟨3832487,4095168⟩,
  ⟨3832427,4095112⟩,
  ⟨3832367,4095056⟩,
  ⟨3832307,4095000⟩,
  ⟨3832247,4094944⟩,
  ⟨3832187,4094887⟩,
  ⟨3832127,4094831⟩,
  ⟨3832067,4094775⟩,
  ⟨3832007,4094719⟩,
  ⟨3831947,4094663⟩,
  ⟨3831887,4094607⟩
]

theorem screenB531900Block08224_08256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08224 screenB531900Boundary08256 screenB531900Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8224 screenB531900Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08256_08288 : List CellEndpoint := [
  ⟨3831827,4094550⟩,
  ⟨3831767,4094494⟩,
  ⟨3831707,4094438⟩,
  ⟨3831647,4094382⟩,
  ⟨3831587,4094326⟩,
  ⟨3831527,4094270⟩,
  ⟨3831467,4094214⟩,
  ⟨3831407,4094158⟩,
  ⟨3831347,4094102⟩,
  ⟨3831287,4094046⟩,
  ⟨3831227,4093989⟩,
  ⟨3831167,4093933⟩,
  ⟨3831107,4093877⟩,
  ⟨3831047,4093821⟩,
  ⟨3830987,4093765⟩,
  ⟨3830928,4093709⟩,
  ⟨3830868,4093653⟩,
  ⟨3830808,4093597⟩,
  ⟨3830748,4093541⟩,
  ⟨3830688,4093485⟩,
  ⟨3830628,4093429⟩,
  ⟨3830568,4093373⟩,
  ⟨3830508,4093317⟩,
  ⟨3830449,4093261⟩,
  ⟨3830389,4093205⟩,
  ⟨3830329,4093149⟩,
  ⟨3830269,4093093⟩,
  ⟨3830209,4093037⟩,
  ⟨3830149,4092981⟩,
  ⟨3830089,4092925⟩,
  ⟨3830030,4092869⟩,
  ⟨3829970,4092813⟩
]

theorem screenB531900Block08256_08288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08256 screenB531900Boundary08288 screenB531900Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8256 screenB531900Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08288_08320 : List CellEndpoint := [
  ⟨3829910,4092757⟩,
  ⟨3829850,4092701⟩,
  ⟨3829790,4092646⟩,
  ⟨3829731,4092590⟩,
  ⟨3829671,4092534⟩,
  ⟨3829611,4092478⟩,
  ⟨3829551,4092422⟩,
  ⟨3829492,4092366⟩,
  ⟨3829432,4092310⟩,
  ⟨3829372,4092254⟩,
  ⟨3829312,4092198⟩,
  ⟨3829253,4092142⟩,
  ⟨3829193,4092087⟩,
  ⟨3829133,4092031⟩,
  ⟨3829073,4091975⟩,
  ⟨3829014,4091919⟩,
  ⟨3828954,4091863⟩,
  ⟨3828894,4091807⟩,
  ⟨3828835,4091752⟩,
  ⟨3828775,4091696⟩,
  ⟨3828715,4091640⟩,
  ⟨3828656,4091584⟩,
  ⟨3828596,4091528⟩,
  ⟨3828536,4091472⟩,
  ⟨3828477,4091417⟩,
  ⟨3828417,4091361⟩,
  ⟨3828357,4091305⟩,
  ⟨3828298,4091249⟩,
  ⟨3828238,4091194⟩,
  ⟨3828178,4091138⟩,
  ⟨3828119,4091082⟩,
  ⟨3828059,4091026⟩
]

theorem screenB531900Block08288_08320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08288 screenB531900Boundary08320 screenB531900Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8288 screenB531900Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08320_08352 : List CellEndpoint := [
  ⟨3828000,4090971⟩,
  ⟨3827940,4090915⟩,
  ⟨3827880,4090859⟩,
  ⟨3827821,4090803⟩,
  ⟨3827761,4090748⟩,
  ⟨3827702,4090692⟩,
  ⟨3827642,4090636⟩,
  ⟨3827583,4090581⟩,
  ⟨3827523,4090525⟩,
  ⟨3827463,4090469⟩,
  ⟨3827404,4090413⟩,
  ⟨3827344,4090358⟩,
  ⟨3827285,4090302⟩,
  ⟨3827225,4090246⟩,
  ⟨3827166,4090191⟩,
  ⟨3827106,4090135⟩,
  ⟨3827047,4090079⟩,
  ⟨3826987,4090024⟩,
  ⟨3826928,4089968⟩,
  ⟨3826868,4089913⟩,
  ⟨3826809,4089857⟩,
  ⟨3826749,4089801⟩,
  ⟨3826690,4089746⟩,
  ⟨3826630,4089690⟩,
  ⟨3826571,4089634⟩,
  ⟨3826512,4089579⟩,
  ⟨3826452,4089523⟩,
  ⟨3826393,4089468⟩,
  ⟨3826333,4089412⟩,
  ⟨3826274,4089357⟩,
  ⟨3826214,4089301⟩,
  ⟨3826155,4089245⟩
]

theorem screenB531900Block08320_08352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08320 screenB531900Boundary08352 screenB531900Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8320 screenB531900Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08352_08384 : List CellEndpoint := [
  ⟨3826096,4089190⟩,
  ⟨3826036,4089134⟩,
  ⟨3825977,4089079⟩,
  ⟨3825917,4089023⟩,
  ⟨3825858,4088968⟩,
  ⟨3825799,4088912⟩,
  ⟨3825739,4088857⟩,
  ⟨3825680,4088801⟩,
  ⟨3825621,4088746⟩,
  ⟨3825561,4088690⟩,
  ⟨3825502,4088635⟩,
  ⟨3825443,4088579⟩,
  ⟨3825383,4088524⟩,
  ⟨3825324,4088468⟩,
  ⟨3825265,4088413⟩,
  ⟨3825205,4088357⟩,
  ⟨3825146,4088302⟩,
  ⟨3825087,4088246⟩,
  ⟨3825027,4088191⟩,
  ⟨3824968,4088135⟩,
  ⟨3824909,4088080⟩,
  ⟨3824849,4088025⟩,
  ⟨3824790,4087969⟩,
  ⟨3824731,4087914⟩,
  ⟨3824672,4087858⟩,
  ⟨3824612,4087803⟩,
  ⟨3824553,4087748⟩,
  ⟨3824494,4087692⟩,
  ⟨3824435,4087637⟩,
  ⟨3824375,4087581⟩,
  ⟨3824316,4087526⟩,
  ⟨3824257,4087471⟩
]

theorem screenB531900Block08352_08384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08352 screenB531900Boundary08384 screenB531900Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8352 screenB531900Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08384_08416 : List CellEndpoint := [
  ⟨3824198,4087415⟩,
  ⟨3824138,4087360⟩,
  ⟨3824079,4087305⟩,
  ⟨3824020,4087249⟩,
  ⟨3823961,4087194⟩,
  ⟨3823902,4087139⟩,
  ⟨3823843,4087083⟩,
  ⟨3823783,4087028⟩,
  ⟨3823724,4086973⟩,
  ⟨3823665,4086917⟩,
  ⟨3823606,4086862⟩,
  ⟨3823547,4086807⟩,
  ⟨3823488,4086751⟩,
  ⟨3823428,4086696⟩,
  ⟨3823369,4086641⟩,
  ⟨3823310,4086586⟩,
  ⟨3823251,4086530⟩,
  ⟨3823192,4086475⟩,
  ⟨3823133,4086420⟩,
  ⟨3823074,4086365⟩,
  ⟨3823015,4086309⟩,
  ⟨3822955,4086254⟩,
  ⟨3822896,4086199⟩,
  ⟨3822837,4086144⟩,
  ⟨3822778,4086088⟩,
  ⟨3822719,4086033⟩,
  ⟨3822660,4085978⟩,
  ⟨3822601,4085923⟩,
  ⟨3822542,4085868⟩,
  ⟨3822483,4085812⟩,
  ⟨3822424,4085757⟩,
  ⟨3822365,4085702⟩
]

theorem screenB531900Block08384_08416 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08384 screenB531900Boundary08416 screenB531900Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8384 screenB531900Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08416_08448 : List CellEndpoint := [
  ⟨3822306,4085647⟩,
  ⟨3822247,4085592⟩,
  ⟨3822188,4085536⟩,
  ⟨3822129,4085481⟩,
  ⟨3822070,4085426⟩,
  ⟨3822011,4085371⟩,
  ⟨3821952,4085316⟩,
  ⟨3821893,4085261⟩,
  ⟨3821834,4085206⟩,
  ⟨3821775,4085150⟩,
  ⟨3821716,4085095⟩,
  ⟨3821657,4085040⟩,
  ⟨3821598,4084985⟩,
  ⟨3821539,4084930⟩,
  ⟨3821480,4084875⟩,
  ⟨3821421,4084820⟩,
  ⟨3821362,4084765⟩,
  ⟨3821303,4084710⟩,
  ⟨3821244,4084655⟩,
  ⟨3821185,4084600⟩,
  ⟨3821126,4084545⟩,
  ⟨3821068,4084489⟩,
  ⟨3821009,4084434⟩,
  ⟨3820950,4084379⟩,
  ⟨3820891,4084324⟩,
  ⟨3820832,4084269⟩,
  ⟨3820773,4084214⟩,
  ⟨3820714,4084159⟩,
  ⟨3820655,4084104⟩,
  ⟨3820597,4084049⟩,
  ⟨3820538,4083994⟩,
  ⟨3820479,4083939⟩
]

theorem screenB531900Block08416_08448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08416 screenB531900Boundary08448 screenB531900Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8416 screenB531900Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08448_08480 : List CellEndpoint := [
  ⟨3820420,4083884⟩,
  ⟨3820361,4083829⟩,
  ⟨3820302,4083774⟩,
  ⟨3820244,4083719⟩,
  ⟨3820185,4083664⟩,
  ⟨3820126,4083609⟩,
  ⟨3820067,4083554⟩,
  ⟨3820008,4083500⟩,
  ⟨3819949,4083445⟩,
  ⟨3819891,4083390⟩,
  ⟨3819832,4083335⟩,
  ⟨3819773,4083280⟩,
  ⟨3819714,4083225⟩,
  ⟨3819656,4083170⟩,
  ⟨3819597,4083115⟩,
  ⟨3819538,4083060⟩,
  ⟨3819479,4083005⟩,
  ⟨3819421,4082950⟩,
  ⟨3819362,4082896⟩,
  ⟨3819303,4082841⟩,
  ⟨3819244,4082786⟩,
  ⟨3819186,4082731⟩,
  ⟨3819127,4082676⟩,
  ⟨3819068,4082621⟩,
  ⟨3819010,4082566⟩,
  ⟨3818951,4082511⟩,
  ⟨3818892,4082457⟩,
  ⟨3818834,4082402⟩,
  ⟨3818775,4082347⟩,
  ⟨3818716,4082292⟩,
  ⟨3818658,4082237⟩,
  ⟨3818599,4082183⟩
]

theorem screenB531900Block08448_08480 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08448 screenB531900Boundary08480 screenB531900Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8448 screenB531900Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08480_08512 : List CellEndpoint := [
  ⟨3818540,4082128⟩,
  ⟨3818482,4082073⟩,
  ⟨3818423,4082018⟩,
  ⟨3818364,4081963⟩,
  ⟨3818306,4081909⟩,
  ⟨3818247,4081854⟩,
  ⟨3818188,4081799⟩,
  ⟨3818130,4081744⟩,
  ⟨3818071,4081690⟩,
  ⟨3818013,4081635⟩,
  ⟨3817954,4081580⟩,
  ⟨3817895,4081525⟩,
  ⟨3817837,4081471⟩,
  ⟨3817778,4081416⟩,
  ⟨3817720,4081361⟩,
  ⟨3817661,4081306⟩,
  ⟨3817603,4081252⟩,
  ⟨3817544,4081197⟩,
  ⟨3817486,4081142⟩,
  ⟨3817427,4081088⟩,
  ⟨3817368,4081033⟩,
  ⟨3817310,4080978⟩,
  ⟨3817251,4080924⟩,
  ⟨3817193,4080869⟩,
  ⟨3817134,4080814⟩,
  ⟨3817076,4080760⟩,
  ⟨3817017,4080705⟩,
  ⟨3816959,4080650⟩,
  ⟨3816900,4080596⟩,
  ⟨3816842,4080541⟩,
  ⟨3816783,4080486⟩,
  ⟨3816725,4080432⟩
]

theorem screenB531900Block08480_08512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08480 screenB531900Boundary08512 screenB531900Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8480 screenB531900Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08512_08544 : List CellEndpoint := [
  ⟨3816666,4080377⟩,
  ⟨3816608,4080323⟩,
  ⟨3816550,4080268⟩,
  ⟨3816491,4080213⟩,
  ⟨3816433,4080159⟩,
  ⟨3816374,4080104⟩,
  ⟨3816316,4080050⟩,
  ⟨3816257,4079995⟩,
  ⟨3816199,4079940⟩,
  ⟨3816141,4079886⟩,
  ⟨3816082,4079831⟩,
  ⟨3816024,4079777⟩,
  ⟨3815965,4079722⟩,
  ⟨3815907,4079668⟩,
  ⟨3815849,4079613⟩,
  ⟨3815790,4079559⟩,
  ⟨3815732,4079504⟩,
  ⟨3815673,4079450⟩,
  ⟨3815615,4079395⟩,
  ⟨3815557,4079341⟩,
  ⟨3815498,4079286⟩,
  ⟨3815440,4079232⟩,
  ⟨3815382,4079177⟩,
  ⟨3815323,4079123⟩,
  ⟨3815265,4079068⟩,
  ⟨3815207,4079014⟩,
  ⟨3815148,4078959⟩,
  ⟨3815090,4078905⟩,
  ⟨3815032,4078850⟩,
  ⟨3814973,4078796⟩,
  ⟨3814915,4078741⟩,
  ⟨3814857,4078687⟩
]

theorem screenB531900Block08512_08544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08512 screenB531900Boundary08544 screenB531900Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8512 screenB531900Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08544_08576 : List CellEndpoint := [
  ⟨3814799,4078632⟩,
  ⟨3814740,4078578⟩,
  ⟨3814682,4078524⟩,
  ⟨3814624,4078469⟩,
  ⟨3814565,4078415⟩,
  ⟨3814507,4078360⟩,
  ⟨3814449,4078306⟩,
  ⟨3814391,4078252⟩,
  ⟨3814333,4078197⟩,
  ⟨3814274,4078143⟩,
  ⟨3814216,4078088⟩,
  ⟨3814158,4078034⟩,
  ⟨3814100,4077980⟩,
  ⟨3814041,4077925⟩,
  ⟨3813983,4077871⟩,
  ⟨3813925,4077817⟩,
  ⟨3813867,4077762⟩,
  ⟨3813809,4077708⟩,
  ⟨3813750,4077654⟩,
  ⟨3813692,4077599⟩,
  ⟨3813634,4077545⟩,
  ⟨3813576,4077491⟩,
  ⟨3813518,4077436⟩,
  ⟨3813460,4077382⟩,
  ⟨3813402,4077328⟩,
  ⟨3813343,4077274⟩,
  ⟨3813285,4077219⟩,
  ⟨3813227,4077165⟩,
  ⟨3813169,4077111⟩,
  ⟨3813111,4077056⟩,
  ⟨3813053,4077002⟩,
  ⟨3812995,4076948⟩
]

theorem screenB531900Block08544_08576 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08544 screenB531900Boundary08576 screenB531900Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8544 screenB531900Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08576_08608 : List CellEndpoint := [
  ⟨3812937,4076894⟩,
  ⟨3812878,4076839⟩,
  ⟨3812820,4076785⟩,
  ⟨3812762,4076731⟩,
  ⟨3812704,4076677⟩,
  ⟨3812646,4076622⟩,
  ⟨3812588,4076568⟩,
  ⟨3812530,4076514⟩,
  ⟨3812472,4076460⟩,
  ⟨3812414,4076406⟩,
  ⟨3812356,4076351⟩,
  ⟨3812298,4076297⟩,
  ⟨3812240,4076243⟩,
  ⟨3812182,4076189⟩,
  ⟨3812124,4076135⟩,
  ⟨3812066,4076081⟩,
  ⟨3812008,4076026⟩,
  ⟨3811950,4075972⟩,
  ⟨3811892,4075918⟩,
  ⟨3811834,4075864⟩,
  ⟨3811776,4075810⟩,
  ⟨3811718,4075756⟩,
  ⟨3811660,4075702⟩,
  ⟨3811602,4075647⟩,
  ⟨3811544,4075593⟩,
  ⟨3811486,4075539⟩,
  ⟨3811428,4075485⟩,
  ⟨3811370,4075431⟩,
  ⟨3811312,4075377⟩,
  ⟨3811254,4075323⟩,
  ⟨3811196,4075269⟩,
  ⟨3811138,4075215⟩
]

theorem screenB531900Block08576_08608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08576 screenB531900Boundary08608 screenB531900Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8576 screenB531900Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08608_08640 : List CellEndpoint := [
  ⟨3811080,4075161⟩,
  ⟨3811022,4075107⟩,
  ⟨3810965,4075053⟩,
  ⟨3810907,4074998⟩,
  ⟨3810849,4074944⟩,
  ⟨3810791,4074890⟩,
  ⟨3810733,4074836⟩,
  ⟨3810675,4074782⟩,
  ⟨3810617,4074728⟩,
  ⟨3810559,4074674⟩,
  ⟨3810501,4074620⟩,
  ⟨3810444,4074566⟩,
  ⟨3810386,4074512⟩,
  ⟨3810328,4074458⟩,
  ⟨3810270,4074404⟩,
  ⟨3810212,4074350⟩,
  ⟨3810154,4074296⟩,
  ⟨3810097,4074242⟩,
  ⟨3810039,4074188⟩,
  ⟨3809981,4074134⟩,
  ⟨3809923,4074080⟩,
  ⟨3809865,4074026⟩,
  ⟨3809808,4073973⟩,
  ⟨3809750,4073919⟩,
  ⟨3809692,4073865⟩,
  ⟨3809634,4073811⟩,
  ⟨3809576,4073757⟩,
  ⟨3809519,4073703⟩,
  ⟨3809461,4073649⟩,
  ⟨3809403,4073595⟩,
  ⟨3809345,4073541⟩,
  ⟨3809288,4073487⟩
]

theorem screenB531900Block08608_08640 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08608 screenB531900Boundary08640 screenB531900Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8608 screenB531900Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08640_08672 : List CellEndpoint := [
  ⟨3809230,4073433⟩,
  ⟨3809172,4073379⟩,
  ⟨3809115,4073326⟩,
  ⟨3809057,4073272⟩,
  ⟨3808999,4073218⟩,
  ⟨3808941,4073164⟩,
  ⟨3808884,4073110⟩,
  ⟨3808826,4073056⟩,
  ⟨3808768,4073002⟩,
  ⟨3808711,4072949⟩,
  ⟨3808653,4072895⟩,
  ⟨3808595,4072841⟩,
  ⟨3808538,4072787⟩,
  ⟨3808480,4072733⟩,
  ⟨3808422,4072679⟩,
  ⟨3808365,4072626⟩,
  ⟨3808307,4072572⟩,
  ⟨3808249,4072518⟩,
  ⟨3808192,4072464⟩,
  ⟨3808134,4072411⟩,
  ⟨3808076,4072357⟩,
  ⟨3808019,4072303⟩,
  ⟨3807961,4072249⟩,
  ⟨3807904,4072195⟩,
  ⟨3807846,4072142⟩,
  ⟨3807788,4072088⟩,
  ⟨3807731,4072034⟩,
  ⟨3807673,4071980⟩,
  ⟨3807616,4071927⟩,
  ⟨3807558,4071873⟩,
  ⟨3807500,4071819⟩,
  ⟨3807443,4071766⟩
]

theorem screenB531900Block08640_08672 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08640 screenB531900Boundary08672 screenB531900Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8640 screenB531900Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08672_08704 : List CellEndpoint := [
  ⟨3807385,4071712⟩,
  ⟨3807328,4071658⟩,
  ⟨3807270,4071604⟩,
  ⟨3807213,4071551⟩,
  ⟨3807155,4071497⟩,
  ⟨3807098,4071443⟩,
  ⟨3807040,4071390⟩,
  ⟨3806983,4071336⟩,
  ⟨3806925,4071282⟩,
  ⟨3806868,4071229⟩,
  ⟨3806810,4071175⟩,
  ⟨3806753,4071121⟩,
  ⟨3806695,4071068⟩,
  ⟨3806638,4071014⟩,
  ⟨3806580,4070960⟩,
  ⟨3806523,4070907⟩,
  ⟨3806465,4070853⟩,
  ⟨3806408,4070800⟩,
  ⟨3806350,4070746⟩,
  ⟨3806293,4070692⟩,
  ⟨3806235,4070639⟩,
  ⟨3806178,4070585⟩,
  ⟨3806120,4070532⟩,
  ⟨3806063,4070478⟩,
  ⟨3806006,4070424⟩,
  ⟨3805948,4070371⟩,
  ⟨3805891,4070317⟩,
  ⟨3805833,4070264⟩,
  ⟨3805776,4070210⟩,
  ⟨3805719,4070157⟩,
  ⟨3805661,4070103⟩,
  ⟨3805604,4070050⟩
]

theorem screenB531900Block08672_08704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08672 screenB531900Boundary08704 screenB531900Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8672 screenB531900Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08704_08736 : List CellEndpoint := [
  ⟨3805546,4069996⟩,
  ⟨3805489,4069942⟩,
  ⟨3805432,4069889⟩,
  ⟨3805374,4069835⟩,
  ⟨3805317,4069782⟩,
  ⟨3805260,4069728⟩,
  ⟨3805202,4069675⟩,
  ⟨3805145,4069621⟩,
  ⟨3805088,4069568⟩,
  ⟨3805030,4069514⟩,
  ⟨3804973,4069461⟩,
  ⟨3804916,4069407⟩,
  ⟨3804858,4069354⟩,
  ⟨3804801,4069301⟩,
  ⟨3804744,4069247⟩,
  ⟨3804686,4069194⟩,
  ⟨3804629,4069140⟩,
  ⟨3804572,4069087⟩,
  ⟨3804514,4069033⟩,
  ⟨3804457,4068980⟩,
  ⟨3804400,4068926⟩,
  ⟨3804343,4068873⟩,
  ⟨3804285,4068820⟩,
  ⟨3804228,4068766⟩,
  ⟨3804171,4068713⟩,
  ⟨3804114,4068659⟩,
  ⟨3804056,4068606⟩,
  ⟨3803999,4068553⟩,
  ⟨3803942,4068499⟩,
  ⟨3803885,4068446⟩,
  ⟨3803827,4068392⟩,
  ⟨3803770,4068339⟩
]

theorem screenB531900Block08704_08736 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08704 screenB531900Boundary08736 screenB531900Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8704 screenB531900Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08736_08768 : List CellEndpoint := [
  ⟨3803713,4068286⟩,
  ⟨3803656,4068232⟩,
  ⟨3803599,4068179⟩,
  ⟨3803541,4068126⟩,
  ⟨3803484,4068072⟩,
  ⟨3803427,4068019⟩,
  ⟨3803370,4067966⟩,
  ⟨3803313,4067912⟩,
  ⟨3803256,4067859⟩,
  ⟨3803198,4067806⟩,
  ⟨3803141,4067752⟩,
  ⟨3803084,4067699⟩,
  ⟨3803027,4067646⟩,
  ⟨3802970,4067593⟩,
  ⟨3802913,4067539⟩,
  ⟨3802856,4067486⟩,
  ⟨3802798,4067433⟩,
  ⟨3802741,4067380⟩,
  ⟨3802684,4067326⟩,
  ⟨3802627,4067273⟩,
  ⟨3802570,4067220⟩,
  ⟨3802513,4067166⟩,
  ⟨3802456,4067113⟩,
  ⟨3802399,4067060⟩,
  ⟨3802342,4067007⟩,
  ⟨3802285,4066954⟩,
  ⟨3802228,4066900⟩,
  ⟨3802171,4066847⟩,
  ⟨3802114,4066794⟩,
  ⟨3802057,4066741⟩,
  ⟨3801999,4066688⟩,
  ⟨3801942,4066634⟩
]

theorem screenB531900Block08736_08768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08736 screenB531900Boundary08768 screenB531900Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8736 screenB531900Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08768_08800 : List CellEndpoint := [
  ⟨3801885,4066581⟩,
  ⟨3801828,4066528⟩,
  ⟨3801771,4066475⟩,
  ⟨3801714,4066422⟩,
  ⟨3801657,4066368⟩,
  ⟨3801600,4066315⟩,
  ⟨3801543,4066262⟩,
  ⟨3801486,4066209⟩,
  ⟨3801429,4066156⟩,
  ⟨3801372,4066103⟩,
  ⟨3801315,4066050⟩,
  ⟨3801258,4065996⟩,
  ⟨3801201,4065943⟩,
  ⟨3801145,4065890⟩,
  ⟨3801088,4065837⟩,
  ⟨3801031,4065784⟩,
  ⟨3800974,4065731⟩,
  ⟨3800917,4065678⟩,
  ⟨3800860,4065625⟩,
  ⟨3800803,4065572⟩,
  ⟨3800746,4065519⟩,
  ⟨3800689,4065466⟩,
  ⟨3800632,4065412⟩,
  ⟨3800575,4065359⟩,
  ⟨3800518,4065306⟩,
  ⟨3800461,4065253⟩,
  ⟨3800404,4065200⟩,
  ⟨3800348,4065147⟩,
  ⟨3800291,4065094⟩,
  ⟨3800234,4065041⟩,
  ⟨3800177,4064988⟩,
  ⟨3800120,4064935⟩
]

theorem screenB531900Block08768_08800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08768 screenB531900Boundary08800 screenB531900Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8768 screenB531900Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08800_08832 : List CellEndpoint := [
  ⟨3800063,4064882⟩,
  ⟨3800006,4064829⟩,
  ⟨3799950,4064776⟩,
  ⟨3799893,4064723⟩,
  ⟨3799836,4064670⟩,
  ⟨3799779,4064617⟩,
  ⟨3799722,4064564⟩,
  ⟨3799665,4064511⟩,
  ⟨3799609,4064458⟩,
  ⟨3799552,4064405⟩,
  ⟨3799495,4064352⟩,
  ⟨3799438,4064299⟩,
  ⟨3799381,4064246⟩,
  ⟨3799325,4064193⟩,
  ⟨3799268,4064141⟩,
  ⟨3799211,4064088⟩,
  ⟨3799154,4064035⟩,
  ⟨3799098,4063982⟩,
  ⟨3799041,4063929⟩,
  ⟨3798984,4063876⟩,
  ⟨3798927,4063823⟩,
  ⟨3798871,4063770⟩,
  ⟨3798814,4063717⟩,
  ⟨3798757,4063664⟩,
  ⟨3798700,4063611⟩,
  ⟨3798644,4063559⟩,
  ⟨3798587,4063506⟩,
  ⟨3798530,4063453⟩,
  ⟨3798473,4063400⟩,
  ⟨3798417,4063347⟩,
  ⟨3798360,4063294⟩,
  ⟨3798303,4063241⟩
]

theorem screenB531900Block08800_08832 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08800 screenB531900Boundary08832 screenB531900Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8800 screenB531900Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08832_08864 : List CellEndpoint := [
  ⟨3798247,4063189⟩,
  ⟨3798190,4063136⟩,
  ⟨3798133,4063083⟩,
  ⟨3798077,4063030⟩,
  ⟨3798020,4062977⟩,
  ⟨3797963,4062925⟩,
  ⟨3797907,4062872⟩,
  ⟨3797850,4062819⟩,
  ⟨3797793,4062766⟩,
  ⟨3797737,4062713⟩,
  ⟨3797680,4062661⟩,
  ⟨3797623,4062608⟩,
  ⟨3797567,4062555⟩,
  ⟨3797510,4062502⟩,
  ⟨3797454,4062449⟩,
  ⟨3797397,4062397⟩,
  ⟨3797340,4062344⟩,
  ⟨3797284,4062291⟩,
  ⟨3797227,4062238⟩,
  ⟨3797171,4062186⟩,
  ⟨3797114,4062133⟩,
  ⟨3797057,4062080⟩,
  ⟨3797001,4062028⟩,
  ⟨3796944,4061975⟩,
  ⟨3796888,4061922⟩,
  ⟨3796831,4061869⟩,
  ⟨3796775,4061817⟩,
  ⟨3796718,4061764⟩,
  ⟨3796662,4061711⟩,
  ⟨3796605,4061659⟩,
  ⟨3796549,4061606⟩,
  ⟨3796492,4061553⟩
]

theorem screenB531900Block08832_08864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08832 screenB531900Boundary08864 screenB531900Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8832 screenB531900Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08864_08896 : List CellEndpoint := [
  ⟨3796436,4061501⟩,
  ⟨3796379,4061448⟩,
  ⟨3796323,4061395⟩,
  ⟨3796266,4061343⟩,
  ⟨3796210,4061290⟩,
  ⟨3796153,4061237⟩,
  ⟨3796097,4061185⟩,
  ⟨3796040,4061132⟩,
  ⟨3795984,4061079⟩,
  ⟨3795927,4061027⟩,
  ⟨3795871,4060974⟩,
  ⟨3795814,4060922⟩,
  ⟨3795758,4060869⟩,
  ⟨3795701,4060816⟩,
  ⟨3795645,4060764⟩,
  ⟨3795589,4060711⟩,
  ⟨3795532,4060659⟩,
  ⟨3795476,4060606⟩,
  ⟨3795419,4060553⟩,
  ⟨3795363,4060501⟩,
  ⟨3795306,4060448⟩,
  ⟨3795250,4060396⟩,
  ⟨3795194,4060343⟩,
  ⟨3795137,4060291⟩,
  ⟨3795081,4060238⟩,
  ⟨3795025,4060186⟩,
  ⟨3794968,4060133⟩,
  ⟨3794912,4060081⟩,
  ⟨3794855,4060028⟩,
  ⟨3794799,4059976⟩,
  ⟨3794743,4059923⟩,
  ⟨3794686,4059871⟩
]

theorem screenB531900Block08864_08896 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08864 screenB531900Boundary08896 screenB531900Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8864 screenB531900Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08896_08928 : List CellEndpoint := [
  ⟨3794630,4059818⟩,
  ⟨3794574,4059766⟩,
  ⟨3794517,4059713⟩,
  ⟨3794461,4059661⟩,
  ⟨3794405,4059608⟩,
  ⟨3794348,4059556⟩,
  ⟨3794292,4059503⟩,
  ⟨3794236,4059451⟩,
  ⟨3794179,4059398⟩,
  ⟨3794123,4059346⟩,
  ⟨3794067,4059293⟩,
  ⟨3794010,4059241⟩,
  ⟨3793954,4059188⟩,
  ⟨3793898,4059136⟩,
  ⟨3793842,4059084⟩,
  ⟨3793785,4059031⟩,
  ⟨3793729,4058979⟩,
  ⟨3793673,4058926⟩,
  ⟨3793617,4058874⟩,
  ⟨3793560,4058822⟩,
  ⟨3793504,4058769⟩,
  ⟨3793448,4058717⟩,
  ⟨3793392,4058664⟩,
  ⟨3793335,4058612⟩,
  ⟨3793279,4058560⟩,
  ⟨3793223,4058507⟩,
  ⟨3793167,4058455⟩,
  ⟨3793111,4058403⟩,
  ⟨3793054,4058350⟩,
  ⟨3792998,4058298⟩,
  ⟨3792942,4058246⟩,
  ⟨3792886,4058193⟩
]

theorem screenB531900Block08896_08928 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08896 screenB531900Boundary08928 screenB531900Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8896 screenB531900Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08928_08960 : List CellEndpoint := [
  ⟨3792830,4058141⟩,
  ⟨3792773,4058089⟩,
  ⟨3792717,4058036⟩,
  ⟨3792661,4057984⟩,
  ⟨3792605,4057932⟩,
  ⟨3792549,4057879⟩,
  ⟨3792493,4057827⟩,
  ⟨3792437,4057775⟩,
  ⟨3792380,4057722⟩,
  ⟨3792324,4057670⟩,
  ⟨3792268,4057618⟩,
  ⟨3792212,4057566⟩,
  ⟨3792156,4057513⟩,
  ⟨3792100,4057461⟩,
  ⟨3792044,4057409⟩,
  ⟨3791988,4057357⟩,
  ⟨3791932,4057304⟩,
  ⟨3791876,4057252⟩,
  ⟨3791819,4057200⟩,
  ⟨3791763,4057148⟩,
  ⟨3791707,4057095⟩,
  ⟨3791651,4057043⟩,
  ⟨3791595,4056991⟩,
  ⟨3791539,4056939⟩,
  ⟨3791483,4056887⟩,
  ⟨3791427,4056834⟩,
  ⟨3791371,4056782⟩,
  ⟨3791315,4056730⟩,
  ⟨3791259,4056678⟩,
  ⟨3791203,4056626⟩,
  ⟨3791147,4056573⟩,
  ⟨3791091,4056521⟩
]

theorem screenB531900Block08928_08960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08928 screenB531900Boundary08960 screenB531900Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8928 screenB531900Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08960_08992 : List CellEndpoint := [
  ⟨3791035,4056469⟩,
  ⟨3790979,4056417⟩,
  ⟨3790923,4056365⟩,
  ⟨3790867,4056313⟩,
  ⟨3790811,4056261⟩,
  ⟨3790755,4056208⟩,
  ⟨3790699,4056156⟩,
  ⟨3790643,4056104⟩,
  ⟨3790587,4056052⟩,
  ⟨3790531,4056000⟩,
  ⟨3790475,4055948⟩,
  ⟨3790419,4055896⟩,
  ⟨3790363,4055844⟩,
  ⟨3790307,4055791⟩,
  ⟨3790251,4055739⟩,
  ⟨3790195,4055687⟩,
  ⟨3790139,4055635⟩,
  ⟨3790083,4055583⟩,
  ⟨3790028,4055531⟩,
  ⟨3789972,4055479⟩,
  ⟨3789916,4055427⟩,
  ⟨3789860,4055375⟩,
  ⟨3789804,4055323⟩,
  ⟨3789748,4055271⟩,
  ⟨3789692,4055219⟩,
  ⟨3789636,4055167⟩,
  ⟨3789580,4055115⟩,
  ⟨3789525,4055063⟩,
  ⟨3789469,4055011⟩,
  ⟨3789413,4054959⟩,
  ⟨3789357,4054907⟩,
  ⟨3789301,4054855⟩
]

theorem screenB531900Block08960_08992 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08960 screenB531900Boundary08992 screenB531900Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8960 screenB531900Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08992_09024 : List CellEndpoint := [
  ⟨3789245,4054803⟩,
  ⟨3789189,4054751⟩,
  ⟨3789134,4054699⟩,
  ⟨3789078,4054647⟩,
  ⟨3789022,4054595⟩,
  ⟨3788966,4054543⟩,
  ⟨3788910,4054491⟩,
  ⟨3788855,4054439⟩,
  ⟨3788799,4054387⟩,
  ⟨3788743,4054335⟩,
  ⟨3788687,4054283⟩,
  ⟨3788631,4054231⟩,
  ⟨3788576,4054179⟩,
  ⟨3788520,4054127⟩,
  ⟨3788464,4054075⟩,
  ⟨3788408,4054023⟩,
  ⟨3788353,4053971⟩,
  ⟨3788297,4053920⟩,
  ⟨3788241,4053868⟩,
  ⟨3788185,4053816⟩,
  ⟨3788130,4053764⟩,
  ⟨3788074,4053712⟩,
  ⟨3788018,4053660⟩,
  ⟨3787962,4053608⟩,
  ⟨3787907,4053556⟩,
  ⟨3787851,4053504⟩,
  ⟨3787795,4053453⟩,
  ⟨3787739,4053401⟩,
  ⟨3787684,4053349⟩,
  ⟨3787628,4053297⟩,
  ⟨3787572,4053245⟩,
  ⟨3787517,4053193⟩
]

theorem screenB531900Block08992_09024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08992 screenB531900Boundary09024 screenB531900Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 8992 screenB531900Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09024_09056 : List CellEndpoint := [
  ⟨3787461,4053142⟩,
  ⟨3787405,4053090⟩,
  ⟨3787350,4053038⟩,
  ⟨3787294,4052986⟩,
  ⟨3787238,4052934⟩,
  ⟨3787183,4052882⟩,
  ⟨3787127,4052831⟩,
  ⟨3787071,4052779⟩,
  ⟨3787016,4052727⟩,
  ⟨3786960,4052675⟩,
  ⟨3786904,4052624⟩,
  ⟨3786849,4052572⟩,
  ⟨3786793,4052520⟩,
  ⟨3786738,4052468⟩,
  ⟨3786682,4052416⟩,
  ⟨3786626,4052365⟩,
  ⟨3786571,4052313⟩,
  ⟨3786515,4052261⟩,
  ⟨3786460,4052209⟩,
  ⟨3786404,4052158⟩,
  ⟨3786348,4052106⟩,
  ⟨3786293,4052054⟩,
  ⟨3786237,4052003⟩,
  ⟨3786182,4051951⟩,
  ⟨3786126,4051899⟩,
  ⟨3786071,4051847⟩,
  ⟨3786015,4051796⟩,
  ⟨3785960,4051744⟩,
  ⟨3785904,4051692⟩,
  ⟨3785849,4051641⟩,
  ⟨3785793,4051589⟩,
  ⟨3785738,4051537⟩
]

theorem screenB531900Block09024_09056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09024 screenB531900Boundary09056 screenB531900Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9024 screenB531900Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09056_09088 : List CellEndpoint := [
  ⟨3785682,4051486⟩,
  ⟨3785627,4051434⟩,
  ⟨3785571,4051382⟩,
  ⟨3785515,4051331⟩,
  ⟨3785460,4051279⟩,
  ⟨3785405,4051227⟩,
  ⟨3785349,4051176⟩,
  ⟨3785294,4051124⟩,
  ⟨3785238,4051073⟩,
  ⟨3785183,4051021⟩,
  ⟨3785127,4050969⟩,
  ⟨3785072,4050918⟩,
  ⟨3785016,4050866⟩,
  ⟨3784961,4050814⟩,
  ⟨3784905,4050763⟩,
  ⟨3784850,4050711⟩,
  ⟨3784794,4050660⟩,
  ⟨3784739,4050608⟩,
  ⟨3784684,4050557⟩,
  ⟨3784628,4050505⟩,
  ⟨3784573,4050453⟩,
  ⟨3784517,4050402⟩,
  ⟨3784462,4050350⟩,
  ⟨3784407,4050299⟩,
  ⟨3784351,4050247⟩,
  ⟨3784296,4050196⟩,
  ⟨3784240,4050144⟩,
  ⟨3784185,4050093⟩,
  ⟨3784130,4050041⟩,
  ⟨3784074,4049990⟩,
  ⟨3784019,4049938⟩,
  ⟨3783964,4049887⟩
]

theorem screenB531900Block09056_09088 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09056 screenB531900Boundary09088 screenB531900Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9056 screenB531900Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09088_09120 : List CellEndpoint := [
  ⟨3783908,4049835⟩,
  ⟨3783853,4049784⟩,
  ⟨3783798,4049732⟩,
  ⟨3783742,4049681⟩,
  ⟨3783687,4049629⟩,
  ⟨3783632,4049578⟩,
  ⟨3783576,4049526⟩,
  ⟨3783521,4049475⟩,
  ⟨3783466,4049423⟩,
  ⟨3783410,4049372⟩,
  ⟨3783355,4049320⟩,
  ⟨3783300,4049269⟩,
  ⟨3783244,4049217⟩,
  ⟨3783189,4049166⟩,
  ⟨3783134,4049115⟩,
  ⟨3783079,4049063⟩,
  ⟨3783023,4049012⟩,
  ⟨3782968,4048960⟩,
  ⟨3782913,4048909⟩,
  ⟨3782858,4048857⟩,
  ⟨3782802,4048806⟩,
  ⟨3782747,4048755⟩,
  ⟨3782692,4048703⟩,
  ⟨3782637,4048652⟩,
  ⟨3782581,4048600⟩,
  ⟨3782526,4048549⟩,
  ⟨3782471,4048498⟩,
  ⟨3782416,4048446⟩,
  ⟨3782360,4048395⟩,
  ⟨3782305,4048344⟩,
  ⟨3782250,4048292⟩,
  ⟨3782195,4048241⟩
]

theorem screenB531900Block09088_09120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09088 screenB531900Boundary09120 screenB531900Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9088 screenB531900Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09120_09152 : List CellEndpoint := [
  ⟨3782140,4048190⟩,
  ⟨3782084,4048138⟩,
  ⟨3782029,4048087⟩,
  ⟨3781974,4048036⟩,
  ⟨3781919,4047984⟩,
  ⟨3781864,4047933⟩,
  ⟨3781809,4047882⟩,
  ⟨3781753,4047830⟩,
  ⟨3781698,4047779⟩,
  ⟨3781643,4047728⟩,
  ⟨3781588,4047676⟩,
  ⟨3781533,4047625⟩,
  ⟨3781478,4047574⟩,
  ⟨3781423,4047523⟩,
  ⟨3781368,4047471⟩,
  ⟨3781312,4047420⟩,
  ⟨3781257,4047369⟩,
  ⟨3781202,4047318⟩,
  ⟨3781147,4047266⟩,
  ⟨3781092,4047215⟩,
  ⟨3781037,4047164⟩,
  ⟨3780982,4047113⟩,
  ⟨3780927,4047061⟩,
  ⟨3780872,4047010⟩,
  ⟨3780817,4046959⟩,
  ⟨3780762,4046908⟩,
  ⟨3780706,4046856⟩,
  ⟨3780651,4046805⟩,
  ⟨3780596,4046754⟩,
  ⟨3780541,4046703⟩,
  ⟨3780486,4046652⟩,
  ⟨3780431,4046601⟩
]

theorem screenB531900Block09120_09152 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09120 screenB531900Boundary09152 screenB531900Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9120 screenB531900Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09152_09184 : List CellEndpoint := [
  ⟨3780376,4046549⟩,
  ⟨3780321,4046498⟩,
  ⟨3780266,4046447⟩,
  ⟨3780211,4046396⟩,
  ⟨3780156,4046345⟩,
  ⟨3780101,4046294⟩,
  ⟨3780046,4046242⟩,
  ⟨3779991,4046191⟩,
  ⟨3779936,4046140⟩,
  ⟨3779881,4046089⟩,
  ⟨3779826,4046038⟩,
  ⟨3779771,4045987⟩,
  ⟨3779716,4045936⟩,
  ⟨3779661,4045884⟩,
  ⟨3779606,4045833⟩,
  ⟨3779551,4045782⟩,
  ⟨3779496,4045731⟩,
  ⟨3779441,4045680⟩,
  ⟨3779386,4045629⟩,
  ⟨3779332,4045578⟩,
  ⟨3779277,4045527⟩,
  ⟨3779222,4045476⟩,
  ⟨3779167,4045425⟩,
  ⟨3779112,4045374⟩,
  ⟨3779057,4045322⟩,
  ⟨3779002,4045271⟩,
  ⟨3778947,4045220⟩,
  ⟨3778892,4045169⟩,
  ⟨3778837,4045118⟩,
  ⟨3778782,4045067⟩,
  ⟨3778728,4045016⟩,
  ⟨3778673,4044965⟩
]

theorem screenB531900Block09152_09184 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09152 screenB531900Boundary09184 screenB531900Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9152 screenB531900Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09184_09216 : List CellEndpoint := [
  ⟨3778618,4044914⟩,
  ⟨3778563,4044863⟩,
  ⟨3778508,4044812⟩,
  ⟨3778453,4044761⟩,
  ⟨3778398,4044710⟩,
  ⟨3778343,4044659⟩,
  ⟨3778289,4044608⟩,
  ⟨3778234,4044557⟩,
  ⟨3778179,4044506⟩,
  ⟨3778124,4044455⟩,
  ⟨3778069,4044404⟩,
  ⟨3778015,4044353⟩,
  ⟨3777960,4044302⟩,
  ⟨3777905,4044251⟩,
  ⟨3777850,4044200⟩,
  ⟨3777795,4044149⟩,
  ⟨3777741,4044099⟩,
  ⟨3777686,4044048⟩,
  ⟨3777631,4043997⟩,
  ⟨3777576,4043946⟩,
  ⟨3777521,4043895⟩,
  ⟨3777467,4043844⟩,
  ⟨3777412,4043793⟩,
  ⟨3777357,4043742⟩,
  ⟨3777302,4043691⟩,
  ⟨3777248,4043640⟩,
  ⟨3777193,4043589⟩,
  ⟨3777138,4043538⟩,
  ⟨3777083,4043488⟩,
  ⟨3777029,4043437⟩,
  ⟨3776974,4043386⟩,
  ⟨3776919,4043335⟩
]

theorem screenB531900Block09184_09216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09184 screenB531900Boundary09216 screenB531900Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9184 screenB531900Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows08192_08256 : List CellEndpoint := screenB531900Rows08192_08224++screenB531900Rows08224_08256
theorem screenB531900Block08192_08256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary08256 screenB531900Rows08192_08256 :=
  screenB531900Block08192_08224.append screenB531900Block08224_08256

def screenB531900Rows08256_08320 : List CellEndpoint := screenB531900Rows08256_08288++screenB531900Rows08288_08320
theorem screenB531900Block08256_08320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08256 screenB531900Boundary08320 screenB531900Rows08256_08320 :=
  screenB531900Block08256_08288.append screenB531900Block08288_08320

def screenB531900Rows08192_08320 : List CellEndpoint := screenB531900Rows08192_08256++screenB531900Rows08256_08320
theorem screenB531900Block08192_08320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary08320 screenB531900Rows08192_08320 :=
  screenB531900Block08192_08256.append screenB531900Block08256_08320

def screenB531900Rows08320_08384 : List CellEndpoint := screenB531900Rows08320_08352++screenB531900Rows08352_08384
theorem screenB531900Block08320_08384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08320 screenB531900Boundary08384 screenB531900Rows08320_08384 :=
  screenB531900Block08320_08352.append screenB531900Block08352_08384

def screenB531900Rows08384_08448 : List CellEndpoint := screenB531900Rows08384_08416++screenB531900Rows08416_08448
theorem screenB531900Block08384_08448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08384 screenB531900Boundary08448 screenB531900Rows08384_08448 :=
  screenB531900Block08384_08416.append screenB531900Block08416_08448

def screenB531900Rows08320_08448 : List CellEndpoint := screenB531900Rows08320_08384++screenB531900Rows08384_08448
theorem screenB531900Block08320_08448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08320 screenB531900Boundary08448 screenB531900Rows08320_08448 :=
  screenB531900Block08320_08384.append screenB531900Block08384_08448

def screenB531900Rows08192_08448 : List CellEndpoint := screenB531900Rows08192_08320++screenB531900Rows08320_08448
theorem screenB531900Block08192_08448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary08448 screenB531900Rows08192_08448 :=
  screenB531900Block08192_08320.append screenB531900Block08320_08448

def screenB531900Rows08448_08512 : List CellEndpoint := screenB531900Rows08448_08480++screenB531900Rows08480_08512
theorem screenB531900Block08448_08512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08448 screenB531900Boundary08512 screenB531900Rows08448_08512 :=
  screenB531900Block08448_08480.append screenB531900Block08480_08512

def screenB531900Rows08512_08576 : List CellEndpoint := screenB531900Rows08512_08544++screenB531900Rows08544_08576
theorem screenB531900Block08512_08576 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08512 screenB531900Boundary08576 screenB531900Rows08512_08576 :=
  screenB531900Block08512_08544.append screenB531900Block08544_08576

def screenB531900Rows08448_08576 : List CellEndpoint := screenB531900Rows08448_08512++screenB531900Rows08512_08576
theorem screenB531900Block08448_08576 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08448 screenB531900Boundary08576 screenB531900Rows08448_08576 :=
  screenB531900Block08448_08512.append screenB531900Block08512_08576

def screenB531900Rows08576_08640 : List CellEndpoint := screenB531900Rows08576_08608++screenB531900Rows08608_08640
theorem screenB531900Block08576_08640 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08576 screenB531900Boundary08640 screenB531900Rows08576_08640 :=
  screenB531900Block08576_08608.append screenB531900Block08608_08640

def screenB531900Rows08640_08704 : List CellEndpoint := screenB531900Rows08640_08672++screenB531900Rows08672_08704
theorem screenB531900Block08640_08704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08640 screenB531900Boundary08704 screenB531900Rows08640_08704 :=
  screenB531900Block08640_08672.append screenB531900Block08672_08704

def screenB531900Rows08576_08704 : List CellEndpoint := screenB531900Rows08576_08640++screenB531900Rows08640_08704
theorem screenB531900Block08576_08704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08576 screenB531900Boundary08704 screenB531900Rows08576_08704 :=
  screenB531900Block08576_08640.append screenB531900Block08640_08704

def screenB531900Rows08448_08704 : List CellEndpoint := screenB531900Rows08448_08576++screenB531900Rows08576_08704
theorem screenB531900Block08448_08704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08448 screenB531900Boundary08704 screenB531900Rows08448_08704 :=
  screenB531900Block08448_08576.append screenB531900Block08576_08704

def screenB531900Rows08192_08704 : List CellEndpoint := screenB531900Rows08192_08448++screenB531900Rows08448_08704
theorem screenB531900Block08192_08704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary08704 screenB531900Rows08192_08704 :=
  screenB531900Block08192_08448.append screenB531900Block08448_08704

def screenB531900Rows08704_08768 : List CellEndpoint := screenB531900Rows08704_08736++screenB531900Rows08736_08768
theorem screenB531900Block08704_08768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08704 screenB531900Boundary08768 screenB531900Rows08704_08768 :=
  screenB531900Block08704_08736.append screenB531900Block08736_08768

def screenB531900Rows08768_08832 : List CellEndpoint := screenB531900Rows08768_08800++screenB531900Rows08800_08832
theorem screenB531900Block08768_08832 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08768 screenB531900Boundary08832 screenB531900Rows08768_08832 :=
  screenB531900Block08768_08800.append screenB531900Block08800_08832

def screenB531900Rows08704_08832 : List CellEndpoint := screenB531900Rows08704_08768++screenB531900Rows08768_08832
theorem screenB531900Block08704_08832 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08704 screenB531900Boundary08832 screenB531900Rows08704_08832 :=
  screenB531900Block08704_08768.append screenB531900Block08768_08832

def screenB531900Rows08832_08896 : List CellEndpoint := screenB531900Rows08832_08864++screenB531900Rows08864_08896
theorem screenB531900Block08832_08896 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08832 screenB531900Boundary08896 screenB531900Rows08832_08896 :=
  screenB531900Block08832_08864.append screenB531900Block08864_08896

def screenB531900Rows08896_08960 : List CellEndpoint := screenB531900Rows08896_08928++screenB531900Rows08928_08960
theorem screenB531900Block08896_08960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08896 screenB531900Boundary08960 screenB531900Rows08896_08960 :=
  screenB531900Block08896_08928.append screenB531900Block08928_08960

def screenB531900Rows08832_08960 : List CellEndpoint := screenB531900Rows08832_08896++screenB531900Rows08896_08960
theorem screenB531900Block08832_08960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08832 screenB531900Boundary08960 screenB531900Rows08832_08960 :=
  screenB531900Block08832_08896.append screenB531900Block08896_08960

def screenB531900Rows08704_08960 : List CellEndpoint := screenB531900Rows08704_08832++screenB531900Rows08832_08960
theorem screenB531900Block08704_08960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08704 screenB531900Boundary08960 screenB531900Rows08704_08960 :=
  screenB531900Block08704_08832.append screenB531900Block08832_08960

def screenB531900Rows08960_09024 : List CellEndpoint := screenB531900Rows08960_08992++screenB531900Rows08992_09024
theorem screenB531900Block08960_09024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08960 screenB531900Boundary09024 screenB531900Rows08960_09024 :=
  screenB531900Block08960_08992.append screenB531900Block08992_09024

def screenB531900Rows09024_09088 : List CellEndpoint := screenB531900Rows09024_09056++screenB531900Rows09056_09088
theorem screenB531900Block09024_09088 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09024 screenB531900Boundary09088 screenB531900Rows09024_09088 :=
  screenB531900Block09024_09056.append screenB531900Block09056_09088

def screenB531900Rows08960_09088 : List CellEndpoint := screenB531900Rows08960_09024++screenB531900Rows09024_09088
theorem screenB531900Block08960_09088 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08960 screenB531900Boundary09088 screenB531900Rows08960_09088 :=
  screenB531900Block08960_09024.append screenB531900Block09024_09088

def screenB531900Rows09088_09152 : List CellEndpoint := screenB531900Rows09088_09120++screenB531900Rows09120_09152
theorem screenB531900Block09088_09152 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09088 screenB531900Boundary09152 screenB531900Rows09088_09152 :=
  screenB531900Block09088_09120.append screenB531900Block09120_09152

def screenB531900Rows09152_09216 : List CellEndpoint := screenB531900Rows09152_09184++screenB531900Rows09184_09216
theorem screenB531900Block09152_09216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09152 screenB531900Boundary09216 screenB531900Rows09152_09216 :=
  screenB531900Block09152_09184.append screenB531900Block09184_09216

def screenB531900Rows09088_09216 : List CellEndpoint := screenB531900Rows09088_09152++screenB531900Rows09152_09216
theorem screenB531900Block09088_09216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09088 screenB531900Boundary09216 screenB531900Rows09088_09216 :=
  screenB531900Block09088_09152.append screenB531900Block09152_09216

def screenB531900Rows08960_09216 : List CellEndpoint := screenB531900Rows08960_09088++screenB531900Rows09088_09216
theorem screenB531900Block08960_09216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08960 screenB531900Boundary09216 screenB531900Rows08960_09216 :=
  screenB531900Block08960_09088.append screenB531900Block09088_09216

def screenB531900Rows08704_09216 : List CellEndpoint := screenB531900Rows08704_08960++screenB531900Rows08960_09216
theorem screenB531900Block08704_09216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08704 screenB531900Boundary09216 screenB531900Rows08704_09216 :=
  screenB531900Block08704_08960.append screenB531900Block08960_09216

def screenB531900Rows08192_09216 : List CellEndpoint := screenB531900Rows08192_08704++screenB531900Rows08704_09216
theorem screenB531900Block08192_09216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary09216 screenB531900Rows08192_09216 :=
  screenB531900Block08192_08704.append screenB531900Block08704_09216

end V8.RealModel.ScreenGrid
